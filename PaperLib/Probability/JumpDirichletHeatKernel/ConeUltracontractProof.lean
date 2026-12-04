module

public import PaperLib.Probability.JumpDirichletHeatKernel.KilledSemigroupSpectrum
public import PaperLib.Probability.JumpDirichletHeatKernel.StableJumpUltracontract
public import PaperLib.Probability.JumpDirichletHeatKernel.GroundStateNash

/-!
# Kulczycki–Davies–Bañuelos–Chen–Song Intrinsic Ultracontractivity on Cone and Convex Domains

Unifies the symmetric isotropic $\alpha$-stable ($0 < \alpha < 2$) and Brownian ($\alpha = 2$)
proofs of intrinsic ultracontractivity for killed processes on bounded connected open domains
$D \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfying either Henrot–Pierre's uniform cone condition
`ProbabilityTheory.HasUniformConeCondition` or convexity `Convex ℝ D`.

## Main declarations

* `ProbabilityTheory.kulczycki_cone_intrinsicUltracontractivity_aux`: main proof kernel invoked by
  `ProbabilityTheory.kulczycki_cone_intrinsicUltracontractivity` in `StableExitTime`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

public section ConeUltracontractProof

/-- Intrinsic ultracontractivity for any isotropic $\alpha$-stable ($0 < \alpha < 2$) or Brownian
($\alpha = 2$) exit process on any nonempty bounded connected open set $D \subseteq \mathbb{R}^d$
satisfying either a uniform cone condition or convexity. -/
theorem kulczycki_cone_intrinsicUltracontractivity_aux {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_conn : IsConnected D)
    (hgeom : (∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ∀ T > 0, ∃ c ≥ 1,
      SatisfiesIntrinsicUltracontractivity (pD D) D
        (principalDirichletEigenvalue (pD D) D volume) T c φ := by
  obtain ⟨φ, eig, heig_pos, hφ_meas, hφ_cont, hφ_pos, hφ_zero_out, hφ_bdd, _, _, _, hφ_eigt,
      hIU_of_diag⟩ :=
    exists_groundState_and_iu_criterion hsys hD_ne hD_open hD_bdd hD_conn
  refine ⟨φ, hIU_of_diag ?_⟩
  rcases hsys.bochner_or_brownian with ⟨_, hp_gauss, _⟩ | ⟨hα, _⟩
  · have hcone_ex : ∃ ε : ℝ, HasUniformConeCondition D ε := by
      rcases hgeom with hcone | hconv
      · exact hcone
      · exact convex_hasUniformConeCondition hD_ne hD_open hD_bdd hconv
    obtain ⟨ε, hcone⟩ := hcone_ex
    exact diag_le_sq_of_brownian_uniformCone hsys hp_gauss hD_ne hD_open hD_bdd hcone heig_pos
      hφ_meas hφ_cont hφ_pos hφ_bdd hφ_eigt
  · exact diag_le_sq_of_survivalProb_le hsys hD_open
      (exists_survivalProb_le_mul_groundState_of_alpha_lt_two hsys hα hD_ne hD_open hD_bdd
        heig_pos hφ_meas hφ_cont hφ_pos hφ_zero_out hφ_bdd hφ_eigt)

end ConeUltracontractProof

end ProbabilityTheory
