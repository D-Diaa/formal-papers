module

public import PaperLib.Probability.BrownianMotion.SphericalCapIntertwining
public import Mathlib.Probability.HasLaw

import PaperLib.Meta.Megatheorem
import PaperLib.Probability.MarkovProcess.SphericalHeatPositivity
import PaperLib.Probability.MarkovProcess.SphericalUltraspherical
import PaperLib.Probability.BrownianMotion.SphericalCapRealization
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Canonical Spherical-Cap Intertwining Existence, Three-Way Couplings, and Law Uniqueness

Existence, three-way couplings, and stopped-law uniqueness for set-valued spherical-cap
intertwinings on `RoundSphere n = S^{n+1} ⊂ ℝ^{n+2}`:

1. **Standard-axiom structural properties**:
   - `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped`
     upgrades a.s. path continuity of any radial spherical-cap diffusion to `AEMeasurable` of the
     stopped pair `ω ↦ (τ ω, fun t ↦ R (min t (τ ω)) ω)` into `ℝ≥0 × (ℝ≥0 → ℝ)`.
   - `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped_cap`
     pushes forward `AEMeasurable` along `r ↦ sphereClosedCapCompact x r` to stopped
     compact-cap trajectories into `ℝ≥0 × (ℝ≥0 → NonemptyCompacts (RoundSphere n))`.
   - `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.probReal_hittingTime_le_eq_heatKernel`
     and `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.probReal_hittingTime_le_pos`
     identify the absorption-time CDF `P.real {ω | τ ω ≤ t}` for `t > 0` with
     `roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) t x (-x)` and prove that it is
     strictly positive for every `n : ℕ` and `t > 0`.
2. **Canonical existence and coupling megatheorems**:
   - `PaperLib.ProbabilityTheory.coulibaly_pasquier_miclo_sphericalCap_intertwining` (`n : ℕ`):
     existence of an accelerated spherical Brownian motion `X` started at `sphereNorthPole n`
     intertwined with a radial spherical-cap diffusion `(B, R, τ)` whose radius `R` is adapted to
     the natural filtration of `X` (Hsu 2002; Coulibaly-Pasquier & Miclo 2021; Rogers & Pitman
     1981).
   - `PaperLib.ProbabilityTheory.arnaudon_coulibaly_pasquier_miclo_three_couplings` (`1 ≤ n`):
     existence on a common probability space of an accelerated spherical Brownian motion `X`
     started at `sphereNorthPole n` together with the full coupling `(BN, R₁, τ₁)`, the
     reflection / local-time decoupling `(W, R₂, L, τ₂)`, and the antipodal spherical-cap
     diffusion `(Y, R₃, τ₃)`, together with Feller–Itô–McKean stopped-path law uniqueness against
     every radial spherical-cap diffusion `(B', R', τ')` (Arnaudon, Coulibaly-Pasquier & Miclo
     2023/2024; Lindvall & Rogers 1986; Itô & McKean 1974/1996; Revuz & Yor 1999).
3. **Ergonomic `@[megatheorem_corollary]` interfaces**:
   - `PaperLib.ProbabilityTheory.exists_isSphericalCapIntertwining_of_start`,
     `PaperLib.ProbabilityTheory.exists_isAcceleratedSphericalBrownianMotion`,
     `PaperLib.ProbabilityTheory.exists_isRadialCapDiffusion`.
   - `PaperLib.ProbabilityTheory.map_hittingTime_prod_stopped_eq_of_isRadialCapDiffusion`,
     `PaperLib.ProbabilityTheory.map_hittingTime_eq_of_isRadialCapDiffusion`,
     `PaperLib.ProbabilityTheory.exists_three_sphericalCap_couplings_compactLaw`,
     `PaperLib.ProbabilityTheory.separationDiscrepancy_sphericalHeatMeasure_eq_probReal_ge`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped`,
  `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped_cap`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.probReal_hittingTime_le_eq_heatKernel`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.probReal_hittingTime_le_pos`.
* `PaperLib.ProbabilityTheory.coulibaly_pasquier_miclo_sphericalCap_intertwining`,
  `PaperLib.ProbabilityTheory.arnaudon_coulibaly_pasquier_miclo_three_couplings`.
* `PaperLib.ProbabilityTheory.exists_isSphericalCapIntertwining_of_start`,
  `PaperLib.ProbabilityTheory.exists_isAcceleratedSphericalBrownianMotion`,
  `PaperLib.ProbabilityTheory.exists_isRadialCapDiffusion`,
  `PaperLib.ProbabilityTheory.map_hittingTime_prod_stopped_eq_of_isRadialCapDiffusion`,
  `PaperLib.ProbabilityTheory.map_hittingTime_eq_of_isRadialCapDiffusion`,
  `PaperLib.ProbabilityTheory.exists_three_sphericalCap_couplings_compactLaw`,
  `PaperLib.ProbabilityTheory.separationDiscrepancy_sphericalHeatMeasure_eq_probReal_ge`.

## References

* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics, vol. 38,
  American Mathematical Society, 2002 (DOI: `10.1090/gsm/038`).
* K. Coulibaly-Pasquier and L. Miclo, *On the evolution by duality of domains on manifolds*,
  Mém. Soc. Math. Fr. (N.S.) 171 (2021), 1–110 (DOI: `10.24033/msmf.479`).
* M. Arnaudon, K. Coulibaly-Pasquier, and L. Miclo, *Couplings of Brownian motions with
  set-valued dual processes on Riemannian manifolds*, J. Éc. polytech. — Math. 11 (2024)
  (DOI: `10.5802/jep.258`), and *Construction of set-valued dual processes on manifolds*,
  Forum Math. Sigma 11 (2023), Paper No. e48.
* L. C. G. Rogers and J. W. Pitman, *Markov Functions*, Ann. Probab. 9 (1981)
  (DOI: `10.1214/aop/1176994363`).
* T. Lindvall and L. C. G. Rogers, *Coupling of Multidimensional Diffusions by Reflection*,
  Ann. Probab. 14 (1986) (DOI: `10.1214/aop/1176992442`).
* K. Itô and H. P. McKean, Jr., *Diffusion Processes and Their Sample Paths*, Springer, 1974 /
  Classics in Mathematics, 1996 (DOI: `10.1007/978-3-642-62025-6`).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999
  (DOI: `10.1007/978-3-662-06400-9`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Standard-Axiom Structural Results -/

/-- For any radial spherical-cap diffusion `(B, R, τ)` (requiring only a.s. path continuity of `R`),
the stopped pair `ω ↦ (τ ω, fun t ↦ R (min t (τ ω)) ω)` is `AEMeasurable` into
`ℝ≥0 × (ℝ≥0 → ℝ)`. -/
theorem IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    AEMeasurable (fun ω ↦ (τ ω, fun t : ℝ≥0 ↦ R (min t (τ ω)) ω)) P := by
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ (m : ℝ≥0) / ((k : ℝ≥0) + 1)
  let approx : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    R (q k ⌊((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)⌋₊) ω
  have happrox : ∀ k t, Measurable (approx k t) := fun k t s hs ↦ by
    rw [show approx k t ⁻¹' s =
        ⋃ m : ℕ, {ω | ⌊((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)⌋₊ = m} ∩
          (R (q k m)) ⁻¹' s by ext; simp [approx]]
    exact MeasurableSet.iUnion fun m ↦ ((Nat.floor_mono.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (measurable_const.min hR.measurable_hittingTime))))
      (measurableSet_singleton m)).inter (hR.measurable _ hs)
  let g : Ω → ℝ≥0 → ℝ := fun ω t ↦ EReal.toReal (limsup (fun k ↦ (approx k t ω : EReal)) atTop)
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun t ↦
    measurable_ereal_toReal.comp (Measurable.limsup fun k ↦
      (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (happrox k t))
  refine ⟨fun ω ↦ (τ ω, g ω), hR.measurable_hittingTime.prodMk hg_meas, ?_⟩
  filter_upwards [hR.1.ae_continuous] with ω hω
  refine Prod.ext rfl (funext fun t ↦ ?_)
  have hlo : Tendsto (fun k : ℕ ↦ ((min t (τ ω) : ℝ≥0) : ℝ) - 1 / ((k : ℝ) + 1)) atTop
      (𝓝 ((min t (τ ω) : ℝ≥0) : ℝ)) := by
    simpa using (tendsto_const_nhds (x := ((min t (τ ω) : ℝ≥0) : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend : Tendsto (fun k ↦ approx k t ω) atTop (𝓝 (R (min t (τ ω)) ω)) := by
    refine hω.continuousAt.tendsto.comp (NNReal.tendsto_coe.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)))
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [q, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [sub_div' hk.ne', div_le_div_iff_of_pos_right hk]
      linarith [Nat.lt_floor_add_one (((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ))]
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [q, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hk]
      linarith [Nat.floor_le (a := ((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)) (by positivity)]
  have hlim_ereal :
      limsup (fun k ↦ (approx k t ω : EReal)) atTop = (R (min t (τ ω)) ω : EReal) :=
    (EReal.tendsto_coe.mpr htend).limsup_eq
  simp [g, hlim_ereal]

/-- For any radial spherical-cap diffusion `(B, R, τ)` and any Borel `MeasurableSpace` on
`NonemptyCompacts (RoundSphere n)`, the stopped compact-cap trajectory
`ω ↦ (τ ω, fun t ↦ sphereClosedCapCompact x (R (min t (τ ω)) ω))` is `AEMeasurable`. -/
theorem IsRadialCapDiffusion.aemeasurable_hittingTime_prod_stopped_cap {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} (hR : IsRadialCapDiffusion n P ℱ B R τ)
    [MeasurableSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))]
    [BorelSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))]
    (x : RoundSphere n) :
    AEMeasurable
      (fun ω ↦ (τ ω, fun t : ℝ≥0 ↦ sphereClosedCapCompact x (R (min t (τ ω)) ω))) P := by
  let Φ : ℝ≥0 × (ℝ≥0 → ℝ) →
      ℝ≥0 × (ℝ≥0 → TopologicalSpace.NonemptyCompacts (RoundSphere n)) :=
    fun p ↦ (p.1, fun t ↦ sphereClosedCapCompact x (p.2 t))
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.mpr fun t ↦
    (lipschitzWith_sphereClosedCapCompact x).continuous.measurable.comp
      ((measurable_pi_apply t).comp measurable_snd))
  exact hΦ.comp_aemeasurable hR.aemeasurable_hittingTime_prod_stopped

/-- **Exact absorption-time CDF** for any spherical-cap intertwining `(X, B, R, τ)` started at
`x : RoundSphere n`: for every `t > 0`,
`P.real {ω | τ ω ≤ t} = roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) t x (-x)`. -/
theorem IsSphericalCapIntertwining.probReal_hittingTime_le_eq_heatKernel {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}
    (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | τ ω ≤ t} =
      TauCeti.roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) (t : ℝ) x (-x) := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  have hsplit : {ω | τ ω ≤ t} ∪ {ω | t < τ ω} = Set.univ := by
    ext ω
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt (τ ω) t⟩
  have hdisj : Disjoint {ω | τ ω ≤ t} {ω | t < τ ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_le.mpr (show t < τ ω from h2) h1
  have hsum_meas : P {ω | τ ω ≤ t} + P {ω | t < τ ω} = 1 := by
    rw [← measure_union hdisj (hI.radial.measurable_hittingTime measurableSet_Ioi),
      hsplit, measure_univ]
  have hsum_real : P.real {ω | τ ω ≤ t} + P.real {ω | t < τ ω} = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      hsum_meas, ENNReal.toReal_one]
  linarith [hI.probReal_gt_eq_one_sub_heatKernel ht]

/-- **Strict positivity of the absorption-time CDF** for any spherical-cap intertwining
`(X, B, R, τ)` on `RoundSphere n`: for every `n : ℕ` and `t > 0`,
`0 < P.real {ω | τ ω ≤ t}`. -/
theorem IsSphericalCapIntertwining.probReal_hittingTime_le_pos {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}
    (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) {t : ℝ≥0} (ht : 0 < t) :
    0 < P.real {ω | τ ω ≤ t} := by
  have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hk_pos : 0 < sphericalHeatKernel (n + 1) (t : ℝ) x (-x) :=
    sphericalHeatKernel_antipode_pos (Nat.succ_pos n) ht_real x
  have hcdf : P.real {ω | τ ω ≤ t} =
      TauCeti.roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) (t : ℝ) x (-x) :=
    hI.probReal_hittingTime_le_eq_heatKernel ht
  have hprod_nn :
      0 ≤ TauCeti.roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) (t : ℝ) x (-x) := by
    rw [← hcdf]
    exact measureReal_nonneg
  have hvol_pos : 0 < TauCeti.roundSphereVolume (n + 1) := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hzero | hneg
    · have hk_eq := sphericalHeatKernel_of_pos (n + 1) ht_real x (-x)
      rw [hzero, inv_zero, zero_mul] at hk_eq
      exact hk_pos.ne' hk_eq
    · nlinarith
  rw [hcdf]
  exact mul_pos hvol_pos hk_pos

/-! ### 2. Canonical Coulibaly-Pasquier–Miclo and Arnaudon–Coulibaly-Pasquier–Miclo Pillars -/

/-- **Coulibaly-Pasquier–Miclo Spherical-Cap Intertwining Existence Theorem**: for every integer
`n : ℕ`, there exists a probability space `(Ω, mΩ, P)` equipped with filtrations `(ℱX, ℱR)`
carrying everywhere-continuous processes `X : ℝ≥0 → Ω → RoundSphere n` and `B, R : ℝ≥0 → Ω → ℝ`
and a stopping time `τ : Ω → ℝ≥0` such that `(X, B, R, τ)` is a spherical-cap intertwining started
at `sphereNorthPole n` relative to `(ℱX, ℱR)` and `R` is adapted to the natural filtration
generated by `X`.

*Literature reference*: E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in
Mathematics, vol. 38, American Mathematical Society, 2002, Chapter 3; K. Coulibaly-Pasquier and
L. Miclo, *On the evolution by duality of domains on manifolds*, Mém. Soc. Math. Fr. (N.S.) 171
(2021), 1–110, Section 3.1; L. C. G. Rogers and J. W. Pitman, *Markov Functions*, Ann. Probab. 9
(1981). -/
megatheorem coulibaly_pasquier_miclo_sphericalCap_intertwining (n : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱX ℱR : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (X : ℝ≥0 → Ω → RoundSphere n) (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R t ω)) ∧
      IsSphericalCapIntertwining P ℱX ℱR X B R τ (sphereNorthPole n) ∧
      ∀ t : ℝ≥0, Measurable[⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance] (R t)

universe u in
/-- **Arnaudon–Coulibaly-Pasquier–Miclo Three-Way Spherical-Cap Coupling and Law Uniqueness
Theorem**: for every integer `n ≥ 1`, there exists a probability space `(Ω, mΩ, P)` equipped with
filtrations `(ℱ, ℱY)` carrying an everywhere-continuous `ℱ`-accelerated spherical Brownian motion
`X` on `RoundSphere n` started at `sphereNorthPole n`, a full-coupled spherical-cap process
`(BN, R₁, τ₁)`, a reflection-coupled spherical-cap process `(W, R₂, L, τ₂)`, and an antipodal
spherical-cap diffusion `(Y, R₃, τ₃)` relative to `(ℱ, ℱY)` with everywhere-continuous trajectories
`Y, R₁, R₂, R₃`, such that for every radial spherical-cap diffusion `(B', R', τ')` on any filtered
probability space `(Ω', mΩ', ℱ', P')`, the stopped pairs `(τᵢ, Rᵢ(· ∧ τᵢ))` (`i = 1, 2, 3`) and
`(τ', R'(· ∧ τ'))` all share the exact same law on `ℝ≥0 × (ℝ≥0 → ℝ)`.

*Literature reference*: M. Arnaudon, K. Coulibaly-Pasquier, and L. Miclo, *Couplings of Brownian
motions with set-valued dual processes on Riemannian manifolds*, J. Éc. polytech. — Math. 11
(2024) (DOI: `10.5802/jep.258`), and *Construction of set-valued dual processes on manifolds*,
Forum Math. Sigma 11 (2023), Paper No. e48; K. Coulibaly-Pasquier and L. Miclo, Mém. Soc. Math.
Fr. (N.S.) 171 (2021), 1–110; T. Lindvall and L. C. G. Rogers, *Coupling of Multidimensional
Diffusions by Reflection*, Ann. Probab. 14 (1986); K. Itô and H. P. McKean, Jr., *Diffusion
Processes and Their Sample Paths*, Springer, 1974 / Classics in Mathematics, 1996, Section 4.6;
D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Chapters IX and XI. -/
megatheorem arnaudon_coulibaly_pasquier_miclo_three_couplings {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ ℱY : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (X Y : ℝ≥0 → Ω → RoundSphere n)
      (BN R₁ W R₂ L R₃ : ℝ≥0 → Ω → ℝ) (τ₁ τ₂ τ₃ : Ω → ℝ≥0),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₁ t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₂ t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₃ t ω)) ∧
      IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁ ∧
      IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂ ∧
      IsAntipodalSphericalCapDiffusion P ℱ ℱY X Y R₃ τ₃ ∧
      ∀ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ')
        (P' : Measure Ω') (B' R' : ℝ≥0 → Ω' → ℝ) (τ' : Ω' → ℝ≥0),
        IsRadialCapDiffusion n P' ℱ' B' R' τ' →
        P.map (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦ R₁ (min t (τ₁ ω)) ω)) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦ R' (min t (τ' ω)) ω)) ∧
        P.map (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦ R₂ (min t (τ₂ ω)) ω)) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦ R' (min t (τ' ω)) ω)) ∧
        P.map (fun ω ↦ (τ₃ ω, fun t : ℝ≥0 ↦ R₃ (min t (τ₃ ω)) ω)) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦ R' (min t (τ' ω)) ω))

/-! ### 3. Ergonomic Corollaries -/

/-- Existence of a spherical-cap intertwining started at an arbitrary point `x : RoundSphere n`
(by transporting `coulibaly_pasquier_miclo_sphericalCap_intertwining` along an orthogonal linear
isometry `U ∈ O(n + 2)` mapping `sphereNorthPole n` to `x`). -/
@[megatheorem_corollary]
theorem exists_isSphericalCapIntertwining_of_start (n : ℕ) (x : RoundSphere n) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱX ℱR : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (X : ℝ≥0 → Ω → RoundSphere n) (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R t ω)) ∧
      IsSphericalCapIntertwining P ℱX ℱR X B R τ x := by
  obtain ⟨Ω, mΩ, ℱX, ℱR, P, X, B, R, τ, hXc, hBc, hRc, hI, -⟩ :=
    coulibaly_pasquier_miclo_sphericalCap_intertwining n
  have hinner :
      ⟪(sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 2))), (sphereNorthPole n : _)⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (x : _)⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (sphereNorthPole n), norm_eq_of_mem_sphere x]
  obtain ⟨U, hUx, -⟩ := exists_linearIsometryEquiv_sphere_eq_of_inner_eq hinner
  refine ⟨Ω, mΩ, ℱX, ℱR, P, fun t ω ↦ U.unitSphereEquiv (X t ω), B, R, τ,
    fun ω ↦ U.isometry_unitSphereEquiv.continuous.comp (hXc ω), hBc, hRc, ?_⟩
  simpa [hUx] using hI.map_unitSphereEquiv U

/-- Existence of an everywhere-continuous accelerated spherical Brownian motion on `RoundSphere n`
started at any `x : RoundSphere n`. -/
@[megatheorem_corollary]
theorem exists_isAcceleratedSphericalBrownianMotion (n : ℕ) (x : RoundSphere n) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (X : ℝ≥0 → Ω → RoundSphere n),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      IsAcceleratedSphericalBrownianMotion P ℱ X x := by
  obtain ⟨Ω, mΩ, ℱX, _, P, X, _, _, _, hXc, _, _, hI⟩ :=
    exists_isSphericalCapIntertwining_of_start n x
  exact ⟨Ω, mΩ, ℱX, P, X, hXc, hI.bm⟩

/-- Existence of an everywhere-continuous radial spherical-cap diffusion `(B, R, τ)` at dimension
parameter `n : ℕ`. -/
@[megatheorem_corollary]
theorem exists_isRadialCapDiffusion (n : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0),
      (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R t ω)) ∧
      IsRadialCapDiffusion n P ℱ B R τ := by
  obtain ⟨Ω, mΩ, _, ℱR, P, _, B, R, τ, _, hBc, hRc, hI, _⟩ :=
    coulibaly_pasquier_miclo_sphericalCap_intertwining n
  exact ⟨Ω, mΩ, ℱR, P, B, R, τ, hBc, hRc, hI.radial⟩

universe u in
/-- **Stopped-path law uniqueness for radial spherical-cap diffusions** (`1 ≤ n`): any two radial
spherical-cap diffusions `(B₁, R₁, τ₁)` and `(B₂, R₂, τ₂)` at dimension parameter `n ≥ 1` induce
the exact same probability law for `(τᵢ, Rᵢ(· ∧ τᵢ))` on `ℝ≥0 × (ℝ≥0 → ℝ)`. -/
@[megatheorem_corollary]
theorem map_hittingTime_prod_stopped_eq_of_isRadialCapDiffusion {n : ℕ} (hn : 1 ≤ n)
    {Ω₁ Ω₂ : Type u} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁ R₁ : ℝ≥0 → Ω₁ → ℝ} {τ₁ : Ω₁ → ℝ≥0}
    {B₂ R₂ : ℝ≥0 → Ω₂ → ℝ} {τ₂ : Ω₂ → ℝ≥0}
    (hR₁ : IsRadialCapDiffusion n P₁ ℱ₁ B₁ R₁ τ₁)
    (hR₂ : IsRadialCapDiffusion n P₂ ℱ₂ B₂ R₂ τ₂) :
    P₁.map (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦ R₁ (min t (τ₁ ω)) ω)) =
      P₂.map (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦ R₂ (min t (τ₂ ω)) ω)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, huniq⟩ :=
    arnaudon_coulibaly_pasquier_miclo_three_couplings.{u} hn
  rw [← (huniq Ω₁ mΩ₁ ℱ₁ P₁ B₁ R₁ τ₁ hR₁).1, (huniq Ω₂ mΩ₂ ℱ₂ P₂ B₂ R₂ τ₂ hR₂).1]

universe u in
/-- **Hitting-time law uniqueness for radial spherical-cap diffusions** (`1 ≤ n`): any two radial
spherical-cap diffusions at dimension parameter `n ≥ 1` have identically distributed hitting times
`τ₁` and `τ₂`. -/
@[megatheorem_corollary]
theorem map_hittingTime_eq_of_isRadialCapDiffusion {n : ℕ} (hn : 1 ≤ n)
    {Ω₁ Ω₂ : Type u} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁ R₁ : ℝ≥0 → Ω₁ → ℝ} {τ₁ : Ω₁ → ℝ≥0}
    {B₂ R₂ : ℝ≥0 → Ω₂ → ℝ} {τ₂ : Ω₂ → ℝ≥0}
    (hR₁ : IsRadialCapDiffusion n P₁ ℱ₁ B₁ R₁ τ₁)
    (hR₂ : IsRadialCapDiffusion n P₂ ℱ₂ B₂ R₂ τ₂) :
    P₁.map τ₁ = P₂.map τ₂ := by
  have heq := map_hittingTime_prod_stopped_eq_of_isRadialCapDiffusion hn hR₁ hR₂
  have hfst := congrArg (Measure.map Prod.fst) heq
  rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      hR₁.aemeasurable_hittingTime_prod_stopped,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      hR₂.aemeasurable_hittingTime_prod_stopped] at hfst

universe u in
/-- **Three-way spherical-cap coupling realization with uniform absorption and identical compact-cap
laws**: for `1 ≤ n` and any Borel `MeasurableSpace` on `NonemptyCompacts (RoundSphere n)`, there
exists a common probability space carrying accelerated spherical Brownian motion `X` started at
`sphereNorthPole n` and the full coupling `(BN, R₁, τ₁)`, reflection coupling `(W, R₂, L, τ₂)`, and
antipodal spherical diffusion `(Y, R₃, τ₃)` such that:
1. `X(τᵢ)` is uniformly distributed on `RoundSphere n` for `i = 1, 2, 3`;
2. for every radial spherical-cap diffusion `(B', R', τ')`, the stopped compact-cap trajectories
   `(τᵢ, t ↦ sphereClosedCapCompact x₀ (Rᵢ (min t τᵢ)))` (`i = 1, 2, 3`) and
   `(τ', t ↦ sphereClosedCapCompact x₀ (R' (min t τ')))` all induce the exact same probability
   distribution. -/
@[megatheorem_corollary]
theorem exists_three_sphericalCap_couplings_compactLaw {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))]
    [BorelSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ ℱY : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (X Y : ℝ≥0 → Ω → RoundSphere n)
      (BN R₁ W R₂ L R₃ : ℝ≥0 → Ω → ℝ) (τ₁ τ₂ τ₃ : Ω → ℝ≥0),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₁ t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₂ t ω)) ∧
      (∀ ω, Continuous (fun t ↦ R₃ t ω)) ∧
      IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁ ∧
      IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂ ∧
      IsAntipodalSphericalCapDiffusion P ℱ ℱY X Y R₃ τ₃ ∧
      HasLaw (fun ω ↦ X (τ₁ ω) ω) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P ∧
      HasLaw (fun ω ↦ X (τ₂ ω) ω) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P ∧
      HasLaw (fun ω ↦ X (τ₃ ω) ω) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P ∧
      ∀ {Ω' : Type u} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
        {P' : Measure Ω'} {B' R' : ℝ≥0 → Ω' → ℝ} {τ' : Ω' → ℝ≥0},
        IsRadialCapDiffusion n P' ℱ' B' R' τ' →
        P.map (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R₁ (min t (τ₁ ω)) ω))) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R' (min t (τ' ω)) ω))) ∧
        P.map (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R₂ (min t (τ₂ ω)) ω))) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R' (min t (τ' ω)) ω))) ∧
        P.map (fun ω ↦ (τ₃ ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R₃ (min t (τ₃ ω)) ω))) =
          P'.map (fun ω ↦ (τ' ω, fun t : ℝ≥0 ↦
            sphereClosedCapCompact (sphereNorthPole n) (R' (min t (τ' ω)) ω))) := by
  obtain ⟨Ω, mΩ, ℱ, ℱY, P, X, Y, BN, R₁, W, R₂, L, R₃, τ₁, τ₂, τ₃,
    hXc, hYc, hR₁c, hR₂c, hR₃c, hfull, hrefl, hanti, huniq⟩ :=
    arnaudon_coulibaly_pasquier_miclo_three_couplings.{u} hn
  obtain ⟨𝒢₁, B₁, hI₁⟩ := hfull.exists_intertwining
  obtain ⟨𝒢₂, B₂, hI₂⟩ := hrefl.exists_intertwining
  obtain ⟨B₃, hI₃⟩ := hanti.exists_intertwining
  refine ⟨Ω, mΩ, ℱ, ℱY, P, X, Y, BN, R₁, W, R₂, L, R₃, τ₁, τ₂, τ₃,
    hXc, hYc, hR₁c, hR₂c, hR₃c, hfull, hrefl, hanti,
    hI₁.hasLaw_at_hittingTime, hI₂.hasLaw_at_hittingTime, hI₃.hasLaw_at_hittingTime,
    fun {Ω' mΩ' ℱ' P' B' R' τ'} hR' ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := huniq Ω' mΩ' ℱ' P' B' R' τ' hR'
  exact ⟨map_stopped_sphereClosedCapCompact_eq (sphereNorthPole n)
      hI₁.radial.aemeasurable_hittingTime_prod_stopped hR'.aemeasurable_hittingTime_prod_stopped h1,
    map_stopped_sphereClosedCapCompact_eq (sphereNorthPole n)
      hI₂.radial.aemeasurable_hittingTime_prod_stopped hR'.aemeasurable_hittingTime_prod_stopped h2,
    map_stopped_sphereClosedCapCompact_eq (sphereNorthPole n)
      hI₃.radial.aemeasurable_hittingTime_prod_stopped hR'.aemeasurable_hittingTime_prod_stopped h3⟩

universe u in
/-- **Heat-measure separation identity from any radial spherical-cap diffusion** (`1 ≤ n`): for any
starting point `x : RoundSphere n`, any `t > 0`, and any radial spherical-cap diffusion
`(B, R, τ)` at dimension parameter `n ≥ 1`, the separation discrepancy of the canonical heat
measure `sphericalHeatMeasure (n + 1) t x` equals `P.real {ω | t ≤ τ ω}`. -/
@[megatheorem_corollary]
theorem separationDiscrepancy_sphericalHeatMeasure_eq_probReal_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} (hR : IsRadialCapDiffusion n P ℱ B R τ)
    (x : RoundSphere n) {t : ℝ≥0} (ht : 0 < t) :
    separationDiscrepancy (sphericalHeatMeasure (n + 1) (t : ℝ) x)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) =
      P.real {ω | t ≤ τ ω} := by
  obtain ⟨Ω₀, mΩ₀, ℱ₀, _, P₀, X₀, _, _, R₁, _, _, _, _, τ₁, _, _,
    _, _, _, _, _, hfull, _, _, huniq⟩ :=
    arnaudon_coulibaly_pasquier_miclo_three_couplings.{u} hn
  obtain ⟨𝒢₁, B₁, hI₁⟩ := hfull.exists_intertwining
  have hinner :
      ⟪(sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 2))), (sphereNorthPole n : _)⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (x : _)⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (sphereNorthPole n), norm_eq_of_mem_sphere x]
  obtain ⟨U, hUx, -⟩ := exists_linearIsometryEquiv_sphere_eq_of_inner_eq hinner
  have hIx : IsSphericalCapIntertwining P₀ ℱ₀ 𝒢₁ (fun s ω ↦ U.unitSphereEquiv (X₀ s ω))
      B₁ R₁ τ₁ x := by
    simpa [hUx] using hI₁.map_unitSphereEquiv U
  have hlaw : P₀.map τ₁ = P.map τ := by
    have hfst := congrArg (Measure.map Prod.fst) (huniq Ω mΩ ℱ P B R τ hR).1
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hI₁.radial.aemeasurable_hittingTime_prod_stopped,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hR.aemeasurable_hittingTime_prod_stopped] at hfst
  have hsep : separationDiscrepancy (sphericalHeatMeasure (n + 1) (t : ℝ) x)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) = P₀.real {ω | t ≤ τ₁ ω} := by
    rw [← hIx.bm.map_eq_sphericalHeatMeasure ht, hIx.separationDiscrepancy_eq_probReal_ge t]
  rw [hsep, measureReal_def, measureReal_def]
  congr 1
  change P₀ (τ₁ ⁻¹' Set.Ici t) = P (τ ⁻¹' Set.Ici t)
  rw [← Measure.map_apply hI₁.radial.measurable_hittingTime measurableSet_Ici, hlaw,
    Measure.map_apply hR.measurable_hittingTime measurableSet_Ici]

end PaperLib.ProbabilityTheory

end
