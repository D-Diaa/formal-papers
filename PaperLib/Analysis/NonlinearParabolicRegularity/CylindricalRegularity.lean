module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity.TailDecay
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity.Witnesses

import PaperLib.Analysis.NonlinearParabolicRegularity.AncientCylindricalWave
import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalComparison
import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalEllipticProof
import PaperLib.Analysis.NonlinearParabolicRegularity.FifeComparison
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.HalfCylinderCompactness
import PaperLib.Analysis.NonlinearParabolicRegularity.WaveConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Cylindrical Parabolic Regularity, Comparison, Blocking, and Mixed Elliptic Compactness

Unconditionally proved (under standard Lean axioms) nonlinear parabolic and mixed Dirichlet–Neumann
elliptic theorems
on unbounded Euclidean cylinders `D(Ω) = ℝ × Ω ⊆ ℝⁿ`, together with corollaries in Lean with
standard axioms for
uniqueness, front blocking, and Fife–McLeod forward wave convergence. Re-exports:

1. `PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity.TailDecay`: proved in
   standard Lean axioms, uniform left-tail decay from finite `L²` energy and bounded gradient.
2. `PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity.Witnesses`: proved in
   standard Lean axioms, base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* Under standard Lean axioms, decay (`TailDecay`):
  `uniform_left_decay_of_sq_integrable_and_grad_le`.
* Base-case (under standard Lean axioms) witnesses (`Witnesses`): `huxleyWave`,
  `isPosInvadingBistableWave_huxley`,
  `planarCylWave_huxley_witness`, `degenerateThresholdPoly_admissible`,
  `isWeakMixedCylCriticalPoint_axialCoord_unitBall`, `lieberman_axialCoord_unitBall_witness`,
  `isClassicalSlabStationarySeq_constOne`, `schauderCompactness_constOne_witness`,
  `dampedHuxley_asymptoticallyTrapped_not_zeroDefect`.
* Sharpness counterexamples (under standard Lean axioms) (`Witnesses`):
  `not_isInterfaceStationarySupersol_cusp`,
  `cosineMixedBoundary_not_strictlyConfined`, `not_isClassicalSlabStationarySeq_constZero`,
  `not_radiatesFromWaveAtBot_zero_huxley`, `not_isAsymptoticallyTrappedBetweenWaves_zero_huxley`,
  `not_isStationaryCylSol_const_half_huxley`, `not_isEntireCylSol_const_half_huxley`,
  `not_isPosInvadingBistableWave_const_half`, `not_isWeakMixedCylCriticalPoint_const_two`.
* Under standard Lean axioms, truncated ancient comparison and consequences:
  `fifeMcLeod_truncatedAncientCylindrical_comparison`, `max_zero_le_of_truncatedComparison`,
  `le_min_one_of_truncatedComparison`.
* Under standard Lean axioms, main theorems: `bhm_ancientCylindricalWave_exists`,
  `bhm_ancientCylindrical_comparison`, `bhm_cylindricalAsymptoticWave_convergence`,
  `lieberman_cylindricalMixedElliptic_regularity`,
  `gilbargTrudinger_halfCylinderSchauder_compactness`.
* Corollaries (under standard Lean axioms): `eq_of_radiatesFromWaveAtBot`,
  `exists_unique_ancientCylindricalWave`, `entire_cyl_le_extendRightByOne`,
  `entire_cyl_blocked_of_stationary_left_decay`, `entire_cyl_blocked_of_sq_integrable_stationary`,
  `cylindricalForwardWave_convergence`, `existsUnique_phaseShift_of_asymptoticWaveConvergence`,
  `existsUnique_phaseShift_of_forwardWaveConvergence`,
  `convergesToShiftedWaveAtTop_of_axialBarriers`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### Unconditionally proved (under standard Lean axioms) cylindrical regularity theorems -/

section CylindricalMainTheorems

/-- **Berestycki–Hamel–Matano Ancient Cylindrical Traveling-Wave Existence.**
Refs: Berestycki–Hamel–Matano, CPAM 62 (2009), 729–788; Chapuisat–Grenier, JDE 213 (2005). -/
theorem bhm_ancientCylindricalWave_exists
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsEntireCylSol Ω k f u ∧
      (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Ioo 0 1) ∧
      RadiatesFromWaveAtBot Ω φ c u := by
  exact bhm_ancientCylindricalWave_exists_proved hn hΩ hf hφ hk

/-- **Berestycki–Hamel–Matano / Chapuisat–Grenier Ancient Cylindrical Comparison.**
Refs: Berestycki–Hamel–Matano, CPAM 62 (2009), 729–788; Chapuisat–Grenier, JDE 213 (2005). -/
theorem bhm_ancientCylindrical_comparison
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSubsol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (hdom_u : AsymptoticallyDominatedByWave Ω φ c u) :
    (∀ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsEntireCylSupersol Ω k f v →
      (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x ∈ Set.Icc 0 1) →
      AsymptoticallyDominatesWave Ω φ c v →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ v t x) ∧
    (∀ (a : ℝ) (W : EuclideanSpace ℝ (Fin n) → ℝ),
      IsInterfaceStationarySupersol Ω a k f W →
      (∀ x ∈ closure (cylDomain Ω), W x ∈ Set.Icc 0 1) →
      AsymptoticallyDominatesWave Ω φ c (fun _ x ↦ W x) →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ W x) :=
  bhm_ancientCylindrical_comparison_proof hn hΩ hf hφ hk hu hb_u hdom_u

/-- **Fife–McLeod / Berestycki–Hamel–Matano Truncated Ancient Cylindrical Comparison.**
Refs: Fife–McLeod, ARMA 65 (1977), 335–361; Berestycki–Hamel–Matano (2009). -/
theorem fifeMcLeod_truncatedAncientCylindrical_comparison
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) :
    (∀ v_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsPositiveLocusCylSubsol Ω k f v_sub →
      AsymptoticallyDominatedByWave Ω φ c v_sub →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v_sub t x ≤ u t x) ∧
    (∀ v_sup : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsSubUnitLocusCylSupersol Ω k f v_sup →
      AsymptoticallyDominatesWave Ω φ c v_sup →
      ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ v_sup t x) :=
  ⟨fun _ hv hdom ↦
      truncatedAncientCylindrical_comparison_subsol hn hΩ hf hφ hk hu hb_u hr_u hv hdom,
    fun _ hv hdom ↦
      truncatedAncientCylindrical_comparison_supersol hn hΩ hf hφ hk hu hb_u hr_u hv hdom⟩

/-- **Berestycki–Hamel–Matano / Fife–McLeod Cylindrical Asymptotic Wave Convergence.**
Refs: Berestycki–Hamel–Matano (2009); Fife–McLeod, ARMA 65 (1977), 335–361. -/
theorem bhm_cylindricalAsymptoticWave_convergence
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ z_low z_high : ℝ} {q_low q_high : ℝ → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (htrap : IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_low q_high u) :
    ∃ β : ℝ, β ∈ Set.Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop Ω φ c β u :=
  bhm_cylindricalAsymptoticWave_convergence_proof hn hΩ hf hφ hk hu hb_u htrap

/-- **Lieberman / Gilbarg–Trudinger Cylindrical Mixed Dirichlet–Neumann Elliptic Regularity.**
Refs: G. M. Lieberman, JMAA 113 (1986), 422–440; Gilbarg–Trudinger (2001). -/
theorem lieberman_cylindricalMixedElliptic_regularity
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} {M_k : ℝ}
    (hk_cd : ContDiff ℝ 1 k) (hH_cd : ContDiff ℝ 2 H)
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k)
    {f : ℝ → ℝ} {L_f : NNReal} (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith L_f (deriv f))
    {R a : ℝ} (hRa : R < a) (hgradH : ∀ x ∈ cylSlab Ω R a, gradient H x = k x)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G) :
    ∃ w_star : EuclideanSpace ℝ (Fin n) → ℝ,
      (w_star =ᵐ[volume.restrict (cylSlab Ω R a)] w) ∧
      (gradient w_star =ᵐ[volume.restrict (cylSlab Ω R a)] G) ∧
      ContinuousOn w_star (closure (cylSlab Ω R a)) ∧
      (∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 w_star x) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = R → w_star x = 0) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_star x = 1) ∧
      IsStationaryCylSol Ω (Set.Ioo R a) k f w_star ∧
      (0 ≤ f 0 → f 1 ≤ 0 →
        ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a →
          w_star x ∈ Set.Ioo 0 1) :=
  lieberman_cylindricalMixedElliptic_regularity_proof
    hn hΩ hk_cd hH_cd hk_bdd hf_cd hf_lip hRa hgradH hw

/-- **Gilbarg–Trudinger / Lieberman Invading Half-Cylinder `C²_loc` Schauder Compactness.**
Refs: Gilbarg–Trudinger (2001), Ch. 6; G. M. Lieberman (2013). -/
theorem gilbargTrudinger_halfCylinderSchauder_compactness
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hk_cd : ContDiff ℝ 1 k)
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k)
    {f : ℝ → ℝ} {L_f : NNReal} (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith L_f (deriv f))
    {a : ℝ} {R_seq : ℕ → ℝ} {w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hseq : IsClassicalSlabStationarySeq Ω k f a R_seq w_seq) :
    ∃ (σ : ℕ → ℕ) (w_inf : EuclideanSpace ℝ (Fin n) → ℝ) (C_grad : ℝ),
      StrictMono σ ∧ 0 < C_grad ∧ ContinuousOn w_inf (closure (cylLeftHalf Ω a)) ∧
      (∀ x ∈ closure (cylLeftHalf Ω a), ContDiffAt ℝ 1 w_inf x) ∧
      (∀ x ∈ closure (cylLeftHalf Ω a), w_inf x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1) ∧
      IsStationaryCylSol Ω (Set.Iio a) k f w_inf ∧
      (∀ x ∈ closure (cylLeftHalf Ω a),
        Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 (w_inf x))) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ cylLeftHalf Ω a →
        ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x ∈ K,
          |w_seq (σ m) x - w_inf x| + ‖gradient (w_seq (σ m)) x - gradient w_inf x‖ +
            (∑ i : Fin n, ∑ j : Fin n,
              |hessianMatrix (w_seq (σ m)) x i j - hessianMatrix w_inf x i j|) < ε) ∧
      ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a - 1 → ‖gradient w_inf x‖ ≤ C_grad :=
  gilbargTrudinger_halfCylinderSchauder_compactness_proof hn hΩ hk_cd hk_bdd hf_cd hf_lip hseq

end CylindricalMainTheorems

/-! ### Corollaries (under standard Lean axioms) -/

section CylindricalCorollaries

variable {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
  (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} (hf : IsAdmissibleInvadingBistable f θ)
  {φ : ℝ → ℝ} {c : ℝ} (hφ : IsPosInvadingBistableWave f φ c)
  {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
  (hk : HasLocalizedCylDrift Ω k x₀)

include hn hΩ hf hφ hk

/-- Uniqueness of `[0, 1]`-valued classical entire cylindrical solutions radiating from `(φ, c)`. -/
theorem eq_of_radiatesFromWaveAtBot {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsEntireCylSol Ω k f u₁) (hu₂ : IsEntireCylSol Ω k f u₂)
    (hb₁ : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u₁ t x ∈ Icc 0 1)
    (hb₂ : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u₂ t x ∈ Icc 0 1)
    (hr₁ : RadiatesFromWaveAtBot Ω φ c u₁) (hr₂ : RadiatesFromWaveAtBot Ω φ c u₂) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u₁ t x = u₂ t x := fun t x hx ↦
  le_antisymm
    ((bhm_ancientCylindrical_comparison hn hΩ hf hφ hk (isEntireCylSubsol_of_isEntireCylSol hu₁)
      hb₁ (asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot hr₁)).1 u₂
      (isEntireCylSupersol_of_isEntireCylSol hu₂) hb₂
      (asymptoticallyDominatesWave_of_radiatesFromWaveAtBot hr₂) t x hx)
    ((bhm_ancientCylindrical_comparison hn hΩ hf hφ hk (isEntireCylSubsol_of_isEntireCylSol hu₂)
      hb₂ (asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot hr₂)).1 u₁
      (isEntireCylSupersol_of_isEntireCylSol hu₁) hb₁
      (asymptoticallyDominatesWave_of_radiatesFromWaveAtBot hr₁) t x hx)

/-- Existence and pointwise uniqueness of ancient cylindrical radiating waves. -/
theorem exists_unique_ancientCylindricalWave :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (IsEntireCylSol Ω k f u ∧
        (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Ioo 0 1) ∧
        RadiatesFromWaveAtBot Ω φ c u) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        IsEntireCylSol Ω k f v →
        (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x ∈ Icc 0 1) →
        RadiatesFromWaveAtBot Ω φ c v →
        ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), v t x = u t x := by
  obtain ⟨u, hu, hu_oo, hu_rad⟩ := bhm_ancientCylindricalWave_exists hn hΩ hf hφ hk
  exact ⟨u, ⟨hu, hu_oo, hu_rad⟩, fun v hv hv_cc hv_rad ↦
    eq_of_radiatesFromWaveAtBot hn hΩ hf hφ hk hv hu hv_cc
      (fun t x hx ↦ ⟨(hu_oo t x hx).1.le, (hu_oo t x hx).2.le⟩) hv_rad hu_rad⟩

/-- Dominance of ancient cylindrical waves by right-cap extensions `extendRightByOne a w_inf`. -/
theorem entire_cyl_le_extendRightByOne {a : ℝ} {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsStationaryCylSol Ω (Iio a) k f w_inf)
    (hcont : ContinuousOn w_inf
      {x : EuclideanSpace ℝ (Fin n) | x ∈ closure (cylDomain Ω) ∧ axialCoord x ≤ a})
    (hdiff_cap : ∀ x ∈ cylDomain Ω, axialCoord x = a → DifferentiableAt ℝ w_inf x)
    (hb_w : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → w_inf x ∈ Icc 0 1)
    (hcap1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ extendRightByOne a w_inf x :=
  (bhm_ancientCylindrical_comparison hn hΩ hf hφ hk (isEntireCylSubsol_of_isEntireCylSol hu) hb_u
    (asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot hr_u)).2 a (extendRightByOne a w_inf)
    (isInterfaceStationarySupersol_extendRightByOne
      (isAdmissibleInvadingBistable_iff.mp hf).2.2.2.2.1.le
      hsol hcont hdiff_cap (fun x hx hxa ↦ (hb_w x hx hxa).2) hcap1)
    (extendRightByOne_mem_Icc hb_w)
    (asymptoticallyDominatesWave_extendRightByOne hφ (fun x hx hxa ↦ (hb_w x hx hxa).1) hcap1)

/-- Permanent front blocking from uniform left-tail decay of a half-cylinder stationary solution
`w_inf` with cap value `1` at `x₁ = a`. -/
theorem entire_cyl_blocked_of_stationary_left_decay {a : ℝ} {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsStationaryCylSol Ω (Iio a) k f w_inf)
    (hcont : ContinuousOn w_inf
      {x : EuclideanSpace ℝ (Fin n) | x ∈ closure (cylDomain Ω) ∧ axialCoord x ≤ a})
    (hdiff_cap : ∀ x ∈ cylDomain Ω, axialCoord x = a → DifferentiableAt ℝ w_inf x)
    (hb_w : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → w_inf x ∈ Icc 0 1)
    (hcap1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1)
    (hdecay : ∀ η : ℝ, 0 < η → ∃ M_η ≤ a, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ≤ M_η → |w_inf x| < η)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) :
    ∀ η : ℝ, 0 < η → ∃ M_η : ℝ, ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ≤ M_η → u t x < η := by
  intro η hη; obtain ⟨M_η, hM_a, hM_η⟩ := hdecay η hη
  refine ⟨M_η, fun t x hx hax ↦ ?_⟩
  have hle := entire_cyl_le_extendRightByOne hn hΩ hf hφ hk hsol hcont hdiff_cap hb_w hcap1
    hu hb_u hr_u t x hx
  rw [extendRightByOne_of_le w_inf (hax.trans hM_a)] at hle
  exact hle.trans_lt ((le_abs_self (w_inf x)).trans_lt (hM_η x hx hax))

/-- Permanent front blocking from finite `L²` norm and bounded gradient on `cylLeftHalf Ω b`. -/
theorem entire_cyl_blocked_of_sq_integrable_stationary
    {a b C_grad : ℝ} (hba : b ≤ a) (hC : 0 < C_grad) {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsStationaryCylSol Ω (Iio a) k f w_inf)
    (hcont : ContinuousOn w_inf (closure (cylLeftHalf Ω a)))
    (hdiff_cap : ∀ x ∈ cylDomain Ω, axialCoord x = a → DifferentiableAt ℝ w_inf x)
    (hb_w : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → w_inf x ∈ Icc 0 1)
    (hcap1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1)
    (hgrad : ∀ x ∈ cylLeftHalf Ω b, ‖gradient w_inf x‖ ≤ C_grad)
    (hint : IntegrableOn (fun x ↦ w_inf x ^ 2) (cylLeftHalf Ω b) volume)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) :
    ∀ η : ℝ, 0 < η → ∃ M_η : ℝ, ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ≤ M_η → u t x < η := by
  have hn_pos : 0 < n := by omega
  have hcont_b : ContinuousOn w_inf (closure (cylLeftHalf Ω b)) :=
    hcont.mono (closure_mono fun x hx ↦
      let ⟨hx1, hx2⟩ := mem_cylLeftHalf_iff.mp hx
      mem_cylLeftHalf_iff.mpr ⟨hx1, hx2.trans_le hba⟩)
  have hdiff_b : ∀ x ∈ cylLeftHalf Ω b, DifferentiableAt ℝ w_inf x := fun x hx ↦
    let ⟨hx1, hx2⟩ := mem_cylLeftHalf_iff.mp hx
    ((isStationaryCylSol_iff.mp hsol).1 x
      (mem_cylSlice_iff.mpr ⟨hx1, hx2.trans_le hba⟩)).differentiableAt (by decide)
  have hdecay := uniform_left_decay_of_sq_integrable_and_grad_le hΩ.isSmoothBoundedDomain hC
    hcont_b hdiff_b hgrad hint
  exact entire_cyl_blocked_of_stationary_left_decay hn hΩ hf hφ hk hsol
    (by rwa [← closure_cylLeftHalf hn_pos]) hdiff_cap hb_w hcap1
    (fun η hη ↦ let ⟨M_η, hM_b, hM⟩ := hdecay η hη; ⟨M_η, hM_b.trans hba, hM⟩) hu hb_u hr_u

/-- Truncated lower bound `max 0 (v_sub t x) ≤ u t x` from truncated ancient comparison. -/
theorem max_zero_le_of_truncatedComparison {u v_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) (hv_sub : IsPositiveLocusCylSubsol Ω k f v_sub)
    (hdom : AsymptoticallyDominatedByWave Ω φ c v_sub) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), max 0 (v_sub t x) ≤ u t x :=
  fun t x hx ↦ max_le (hb_u t x hx).1
    ((fifeMcLeod_truncatedAncientCylindrical_comparison hn hΩ hf hφ hk hu hb_u hr_u).1
      v_sub hv_sub hdom t x hx)

/-- Truncated upper bound `u t x ≤ min 1 (v_sup t x)` from truncated ancient comparison. -/
theorem le_min_one_of_truncatedComparison {u v_sup : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u) (hv_sup : IsSubUnitLocusCylSupersol Ω k f v_sup)
    (hdom : AsymptoticallyDominatesWave Ω φ c v_sup) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ min 1 (v_sup t x) :=
  fun t x hx ↦ le_min (hb_u t x hx).2
    ((fifeMcLeod_truncatedAncientCylindrical_comparison hn hΩ hf hφ hk hu hb_u hr_u).2
      v_sup hv_sup hdom t x hx)

/-- Zero-defect cylindrical forward wave convergence from `IsTrappedBetweenShiftedWaves`. -/
theorem cylindricalForwardWave_convergence {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ z_low z_high : ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (htrap : IsTrappedBetweenShiftedWaves Ω φ c t₀ z_low z_high u) :
    ∃ β : ℝ, β ∈ Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop Ω φ c β u :=
  bhm_cylindricalAsymptoticWave_convergence hn hΩ hf hφ hk hu hb_u
    (isAsymptoticallyTrappedBetweenWaves_zero htrap)

/-- Global uniqueness of the forward asymptotic phase shift under asymptotic trapping. -/
theorem existsUnique_phaseShift_of_asymptoticWaveConvergence
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ z_low z_high : ℝ} {q_low q_high : ℝ → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (htrap : IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_low q_high u) :
    ∃! β : ℝ, ConvergesToShiftedWaveAtTop Ω φ c β u := by
  obtain ⟨β, _, hβ⟩ := bhm_cylindricalAsymptoticWave_convergence hn hΩ hf hφ hk hu hb_u htrap
  exact ⟨β, hβ, fun β' hβ' ↦
    (phaseShift_unique_of_convergesToShiftedWaveAtTop (by omega) hΩ.nonempty hφ hβ hβ').symm⟩

/-- Global uniqueness of the forward asymptotic phase shift under zero-defect trapping. -/
theorem existsUnique_phaseShift_of_forwardWaveConvergence
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ z_low z_high : ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (htrap : IsTrappedBetweenShiftedWaves Ω φ c t₀ z_low z_high u) :
    ∃! β : ℝ, ConvergesToShiftedWaveAtTop Ω φ c β u :=
  existsUnique_phaseShift_of_asymptoticWaveConvergence hn hΩ hf hφ hk hu hb_u
    (isAsymptoticallyTrappedBetweenWaves_zero htrap)

/-- Fife–McLeod forward cylindrical wave convergence from 1D axial barriers, yielding uniform
convergence to a globally unique shifted wave `φ(x₁ + c t + β)` with `β ∈ [z_low, z_high]`. -/
theorem convergesToShiftedWaveAtTop_of_axialBarriers
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1)
    (hr_u : RadiatesFromWaveAtBot Ω φ c u)
    {ξ_sub q_sub ξ_sup q_sup : ℝ → ℝ} {t₀ z_low z_high : ℝ}
    (hξ_sub_diff : Differentiable ℝ ξ_sub) (hq_sub_diff : Differentiable ℝ q_sub)
    (hq_sub_nonneg : ∀ t : ℝ, 0 ≤ q_sub t)
    (hξ_sub_bot : Tendsto (fun t ↦ ξ_sub t - c * t) atBot (𝓝 0))
    (hq_sub_bot : Tendsto q_sub atBot (𝓝 0))
    (hres_sub : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, 0 < φ (axialCoord x + ξ_sub t) - q_sub t →
      deriv φ (axialCoord x + ξ_sub t) * (deriv ξ_sub t - c + axialCoord (k x)) -
        deriv q_sub t ≤
        f (φ (axialCoord x + ξ_sub t) - q_sub t) - f (φ (axialCoord x + ξ_sub t)))
    (hξ_sup_diff : Differentiable ℝ ξ_sup) (hq_sup_diff : Differentiable ℝ q_sup)
    (hq_sup_nonneg : ∀ t : ℝ, 0 ≤ q_sup t)
    (hξ_sup_bot : Tendsto (fun t ↦ ξ_sup t - c * t) atBot (𝓝 0))
    (hq_sup_bot : Tendsto q_sup atBot (𝓝 0))
    (hres_sup : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, φ (axialCoord x + ξ_sup t) + q_sup t < 1 →
      f (φ (axialCoord x + ξ_sup t) + q_sup t) - f (φ (axialCoord x + ξ_sup t)) ≤
        deriv φ (axialCoord x + ξ_sup t) * (deriv ξ_sup t - c + axialCoord (k x)) +
          deriv q_sup t)
    (hq_sub_top : Tendsto q_sub atTop (𝓝 0)) (hq_sup_top : Tendsto q_sup atTop (𝓝 0))
    (hξ_low : ∀ t ≥ t₀, c * t + z_low ≤ ξ_sub t)
    (hξ_high : ∀ t ≥ t₀, ξ_sup t ≤ c * t + z_high) :
    ∃ β : ℝ, β ∈ Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop Ω φ c β u ∧
      ∀ β' : ℝ, ConvergesToShiftedWaveAtTop Ω φ c β' u → β' = β := by
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (isAdmissibleInvadingBistable_iff.mp hf).2.2.1.continuousOn
  obtain ⟨_, hφd, hdφd, hode, hmem, hderiv_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hφ_c2 : ContDiff ℝ 2 φ := by
    have hd2_cont : Continuous (deriv (deriv φ)) := by
      rw [show deriv (deriv φ) = fun z ↦ c * deriv φ z - f (φ z) from
        funext fun z ↦ by linarith [hode z]]
      exact (continuous_const.mul hdφd.continuous).sub
        (hf_cont.comp_continuous hφd.continuous fun z ↦ ⟨(hmem z).1.le, (hmem z).2.le⟩)
    exact contDiff_succ_iff_deriv.mpr ⟨hφd, fun h ↦ by simp at h,
      contDiff_succ_iff_deriv.mpr ⟨hdφd, fun h ↦ by simp at h, contDiff_zero.mpr hd2_cont⟩⟩
  have hφ_uc : UniformContinuous φ := uniformContinuous_of_isPosInvadingBistableWave hφ
  have hcmp := fifeMcLeod_truncatedAncientCylindrical_comparison hn hΩ hf hφ hk hu hb_u hr_u
  have hle_sub := hcmp.1 (axialSubBarrier φ ξ_sub q_sub)
    (isPositiveLocusCylSubsol_axialSubBarrier hφ_c2 (fun z ↦ (hmem z).2.le) hξ_sub_diff
      hq_sub_diff hq_sub_nonneg fun t x hx hpos ↦ by
        linarith [hode (axialCoord x + ξ_sub t), hres_sub t x hx hpos])
    (asymptoticallyDominatedByWave_axialSubBarrier Ω hφ_uc hξ_sub_bot hq_sub_bot)
  have hle_sup := hcmp.2 (axialSuperBarrier φ ξ_sup q_sup)
    (isSubUnitLocusCylSupersol_axialSuperBarrier hφ_c2 (fun z ↦ (hmem z).1.le) hξ_sup_diff
      hq_sup_diff hq_sup_nonneg fun t x hx hlt1 ↦ by
        linarith [hode (axialCoord x + ξ_sup t), hres_sup t x hx hlt1])
    (asymptoticallyDominatesWave_axialSuperBarrier Ω hφ_uc hξ_sup_bot hq_sup_bot)
  have hmono : Monotone φ := (strictMono_of_deriv_pos hderiv_pos).monotone
  have htrap : IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_sub q_sup u :=
    isAsymptoticallyTrappedBetweenWaves_iff.mpr ⟨hq_sub_top, hq_sup_top, fun t ht x hx ↦
      ⟨by linarith [hmono (show axialCoord x + c * t + z_low ≤ axialCoord x + ξ_sub t by
            linarith [hξ_low t ht]), hle_sub t x hx, axialSubBarrier_apply φ ξ_sub q_sub t x],
        by linarith [hmono (show axialCoord x + ξ_sup t ≤ axialCoord x + c * t + z_high by
            linarith [hξ_high t ht]), hle_sup t x hx, axialSuperBarrier_apply φ ξ_sup q_sup t x]⟩⟩
  obtain ⟨β, hβ_mem, hβ_conv⟩ := bhm_cylindricalAsymptoticWave_convergence hn hΩ hf hφ hk hu hb_u
    htrap
  exact ⟨β, hβ_mem, hβ_conv, fun β' hβ' ↦
    (phaseShift_unique_of_convergesToShiftedWaveAtTop (by omega) hΩ.nonempty hφ hβ_conv hβ').symm⟩

end CylindricalCorollaries

end TauCeti.PDE

end
