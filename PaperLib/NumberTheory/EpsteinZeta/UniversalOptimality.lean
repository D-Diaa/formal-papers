module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.EpsteinZeta.Conjectures
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic

import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum

/-!
# Universal Optimality of `E₈` and the Leech Lattice

This module constructs canonical unit-covolume Euclidean models of the `E₈` root lattice in
`EuclideanSpace ℝ (Fin 8)` and the Leech lattice `Λ₂₄` in `EuclideanSpace ℝ (Fin 24)`, proves
unconditional structural, Poisson-self-duality, Bernstein-lifting, and hypothesis-sharpness results
under standard Lean axioms, records the general super-extremal even unimodular Gaussian universal
optimality theorem as a single canonical `PaperLib` megatheorem, and derives universal optimality
of `E₈` and `Λ₂₄` together with their consequences for periodic Gaussian energies, lattice theta
functions, and periodic and lattice Epstein zeta functions:

1. **Canonical Euclidean models and sharpness under standard Lean axioms**:
   `ZLattice.e8UnitLattice` and `ZLattice.leechUnitLattice` transported by linear isometry from
   the `TauCeti` real models of `typeE₈RootLattice` and `leechLattice`; evenness, unimodularity,
   unit covolume, self-dual Poisson summation, minimum nonzero squared norms `2` and `4` (hence
   non-isometry with `ℤ⁸` and `ℤ²⁴`), nonnegative radial decay of `r ↦ (r ^ 2) ^ (-s / 2)` for
   `d < s`, unit-covolume sharpness on `2 • e8UnitLattice` and `2 • leechUnitLattice`, and
   evenness/minimum-norm sharpness on `stdUnitLattice 8` and
   `PaperLib.EpsteinZeta.e8CubedUnitLattice`.
2. **Bernstein lifting under standard Lean axioms**:
   `PaperLib.EpsteinZeta.universally_optimal_of_gaussian_universally_optimal` (Cohn–Kumar 2007,
   Proposition 9.3), lifting Gaussian universal optimality with rigidity for all `t > 0` to all
   completely monotone potentials on `(0, ∞)` with `d`-dimensional radial decay via the
   open-half-line Hausdorff–Bernstein–Widder theorem and Tonelli's theorem.
3. **Single canonical megatheorem**:
   `PaperLib.EpsteinZeta.even_unimodular_superextremal_gaussian_universally_optimal`, asserting
   Gaussian universal optimality with rigidity for every positive-dimensional even unimodular
   lattice `L₀` whose minimum nonzero squared norm satisfies `(finrank ℝ E + 8) / 8 ≤ ‖q‖ ^ 2`.
4. **`@[megatheorem_corollary]` consequences**:
   `ZLattice.ckmrv_e8_universally_optimal` and `ZLattice.ckmrv_leech_universally_optimal`, full
   equality-rigidity equivalences, transport to arbitrary `8`- and `24`-dimensional real inner
   product spaces, single-coset unit-covolume lattice specializations, minimal periodic Gaussian
   energies and lattice theta functions, and minimal periodic and lattice Epstein zeta functions
   for all `s > 8` and `s > 24`.

## Main declarations

* `ZLattice.e8UnitLattice`, `ZLattice.isIsometric_e8UnitLattice_realModel`,
  `ZLattice.isEven_e8UnitLattice`, `ZLattice.isUnimodular_e8UnitLattice`,
  `ZLattice.dual_e8UnitLattice`, `ZLattice.isUnitCovolume_e8UnitLattice`,
  `ZLattice.two_le_norm_sq_of_mem_e8UnitLattice`,
  `ZLattice.not_isIsometric_e8UnitLattice_stdUnitLattice`
* `ZLattice.leechUnitLattice`, `ZLattice.isIsometric_leechUnitLattice_realModel`,
  `ZLattice.isEven_leechUnitLattice`, `ZLattice.isUnimodular_leechUnitLattice`,
  `ZLattice.dual_leechUnitLattice`, `ZLattice.isUnitCovolume_leechUnitLattice`,
  `ZLattice.four_le_norm_sq_of_mem_leechUnitLattice`,
  `ZLattice.not_isIsometric_leechUnitLattice_stdUnitLattice`
* `ZLattice.latticeTheta_e8UnitLattice_poisson`, `ZLattice.latticeTheta_leechUnitLattice_poisson`,
  `ZLattice.gaussianTheta_e8UnitLattice_poisson`, `ZLattice.gaussianTheta_leechUnitLattice_poisson`
* `ZLattice.hasNonnegRadialDecay_rpow_neg_half_sq`, `ZLattice.covolume_two_smul_e8UnitLattice`,
  `ZLattice.covolume_two_smul_leechUnitLattice`, `ZLattice.latticeTheta_two_smul_e8UnitLattice_lt`,
  `ZLattice.epsteinZeta_two_smul_e8UnitLattice_lt`,
  `ZLattice.latticeTheta_two_smul_leechUnitLattice_lt`,
  `ZLattice.epsteinZeta_two_smul_leechUnitLattice_lt`
* `PaperLib.EpsteinZeta.universally_optimal_of_gaussian_universally_optimal`,
  `PaperLib.EpsteinZeta.even_unimodular_superextremal_gaussian_universally_optimal`,
  `PaperLib.EpsteinZeta.e8CubedUnitLattice`,
  `PaperLib.EpsteinZeta.isEven_e8CubedUnitLattice`,
  `PaperLib.EpsteinZeta.isUnimodular_e8CubedUnitLattice`,
  `PaperLib.EpsteinZeta.exists_norm_sq_eq_two_e8CubedUnitLattice`,
  `PaperLib.EpsteinZeta.exists_latticeTheta_leechUnitLattice_lt_e8CubedUnitLattice`,
  `PaperLib.EpsteinZeta.exists_latticeTheta_e8UnitLattice_lt_stdUnitLattice`
* `ZLattice.ckmrv_e8_universally_optimal`, `ZLattice.ckmrv_leech_universally_optimal`
* `ZLattice.ckmrv_e8_universally_optimal_iff`, `ZLattice.ckmrv_leech_universally_optimal_iff`,
  `ZLattice.ckmrv_e8_universally_optimal_of_finrank_eq_eight`,
  `ZLattice.ckmrv_leech_universally_optimal_of_finrank_eq_twentyFour`,
  `ZLattice.ckmrv_e8_lattice_le`, `ZLattice.ckmrv_leech_lattice_le`,
  `ZLattice.ckmrv_e8_periodic_gaussian_ge`, `ZLattice.ckmrv_e8_latticeTheta_ge`,
  `ZLattice.ckmrv_e8_latticeTheta_ge_of_finrank_eq_eight`,
  `ZLattice.ckmrv_leech_periodic_gaussian_ge`, `ZLattice.ckmrv_leech_latticeTheta_ge`,
  `ZLattice.ckmrv_leech_latticeTheta_ge_of_finrank_eq_twentyFour`,
  `ZLattice.ckmrv_e8_periodicEpsteinZeta_ge`, `ZLattice.ckmrv_e8_epsteinZeta_ge`,
  `ZLattice.ckmrv_e8_epsteinZeta_ge_of_finrank_eq_eight`,
  `ZLattice.ckmrv_leech_periodicEpsteinZeta_ge`, `ZLattice.ckmrv_leech_epsteinZeta_ge`,
  `ZLattice.ckmrv_leech_epsteinZeta_ge_of_finrank_eq_twentyFour`

## References

* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, *Universal optimality of the
  `E₈` and Leech lattices and interpolation formulas*, Ann. of Math. (2) 196 (2022), no. 3,
  983--1082, DOI `10.4007/annals.2022.196.3.3`, Theorem 1.1.
* H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
  Soc. 20 (2007), no. 1, 99--148, DOI `10.1090/S0894-0347-06-00546-7`, Proposition 9.3.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  der mathematischen Wissenschaften, vol. 290, Springer, New York, 1999, ISBN `978-0-387-98585-5`,
  DOI `10.1007/978-1-4757-6568-7`, Chapters 7, 12, and 16.
* C. L. Mallows, A. M. Odlyzko, and N. J. A. Sloane, *Upper bounds for modular forms, lattices,
  and codes*, J. Algebra 36 (1975), no. 1, 68--76, DOI `10.1016/0021-8693(75)90155-6`, Corollary 1.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), 87--102.
* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241--250,
  DOI `10.1007/BF01898782`.
* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. 7 (1969), 137--142,
  DOI `10.1007/BF01389796`.
* D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series, vol. 6, Princeton
  University Press, 1941.
-/

public section

open Filter MeasureTheory Module Submodule
open scoped Pointwise Real

/-! ### Bernstein Lifting and General Gaussian Universal Optimality -/

namespace PaperLib.EpsteinZeta

open _root_.ZLattice _root_.PaperLib.ZLattice
open scoped NNReal ENNReal Topology

section BernsteinLifting

private lemma countable_of_discrete_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L := by
  have _ : SecondCountableTopology L := inferInstance
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private lemma measurable_ennreal_tsum_of_measurable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {g : ι → α → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    Measurable fun x ↦ ∑' i, g i x := by
  classical
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hg i

private lemma ofReal_tsum_laplace_eq_lintegral {ι : Type*} [Countable ι]
    {f : ℝ → ℝ} {μ : Measure ℝ≥0} (hμ : TauCeti.RepresentsLaplaceOnIoi μ f)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hsum : Summable fun i ↦ f (r i ^ 2)) :
    ENNReal.ofReal (∑' i, f (r i ^ 2)) =
      ∫⁻ p : ℝ≥0, ∑' i, ENNReal.ofReal (Real.exp (-(r i ^ 2 * (p : ℝ)))) ∂μ := by
  have hrep : ∀ {u : ℝ}, 0 < u →
      ENNReal.ofReal (f u) = ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(u * (p : ℝ)))) ∂μ := by
    intro u hu
    rw [hμ.eq_laplaceTransform hu, TauCeti.laplaceTransform_apply,
      ofReal_integral_eq_lintegral_ofReal (hμ.integrable hu)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hnonneg : ∀ i, 0 ≤ f (r i ^ 2) := fun i ↦ by
    rw [hμ.eq_laplaceTransform (sq_pos_of_pos (hr i)), TauCeti.laplaceTransform_apply]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  simp_rw [show ∀ i, ENNReal.ofReal (f (r i ^ 2)) =
      ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(r i ^ 2 * (p : ℝ)))) ∂μ from
    fun i ↦ hrep (sq_pos_of_pos (hr i))]
  rw [lintegral_tsum fun i ↦ (by fun_prop : Measurable _).aemeasurable]

/-- **Cohn–Kumar Bernstein Lifting Theorem** (Cohn–Kumar 2007, *J. Amer. Math. Soc.* 20(1),
99--148, Proposition 9.3; Widder 1941): if a discrete full lattice `L₀` in a finite-dimensional real
inner product space `E` minimizes the periodic Gaussian energy among all unit-density periodic
configurations `P` for every `t > 0` (with affine-congruence rigidity), then `L₀` is universally
optimal for every completely monotone function `f` on `(0, ∞)` whose square-profile `r ↦ f (r ^ 2)`
has `finrank ℝ E`-dimensional radial decay, with rigidity whenever `f` is not identically zero on
`(0, ∞)`. -/
theorem universally_optimal_of_gaussian_universally_optimal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {L₀ : Submodule ℤ E} [DiscreteTopology L₀] [IsZLattice ℝ L₀]
    (hgauss : ∀ {t : ℝ}, 0 < t → ∀ {P : PeriodicConfig E}, IsUnitDensityPeriodic P →
      latticeTheta L₀ t ≤
          1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
        (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
            latticeTheta L₀ t → PeriodicCongruent P L₀))
    {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay (finrank ℝ E) (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        periodicEnergy (fun r ↦ f (r ^ 2)) P = latticeEnergy (fun r ↦ f (r ^ 2)) L₀ →
        PeriodicCongruent P L₀) := by
  have _ : DiscreteTopology P.lattice := hP.discreteTopology
  have _ : Countable L₀ := countable_of_discrete_finiteDimensional L₀
  have _ : Countable P.lattice := countable_of_discrete_finiteDimensional P.lattice
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hf
  have hnonneg : ∀ {u : ℝ}, 0 < u → 0 ≤ f u := fun hu ↦ by
    rw [hμ.eq_laplaceTransform hu, TauCeti.laplaceTransform_apply]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hμ0 : μ {0} = 0 := by
    have hle : ∀ r : ℝ, 0 < r → μ {0} ≤ ENNReal.ofReal (f (r ^ 2)) := by
      intro r hr
      rw [hμ.eq_laplaceTransform (sq_pos_of_pos hr), TauCeti.laplaceTransform_apply,
        ofReal_integral_eq_lintegral_ofReal (hμ.integrable (sq_pos_of_pos hr))
          (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc μ {0} = ∫⁻ _ in ({0} : Set ℝ≥0), (1 : ℝ≥0∞) ∂μ := by simp
        _ = ∫⁻ p in ({0} : Set ℝ≥0), ENNReal.ofReal (Real.exp (-(r ^ 2 * (p : ℝ)))) ∂μ :=
            setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ≥0)) fun p hp ↦ by
              simp [Set.mem_singleton_iff.mp hp]
        _ ≤ ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(r ^ 2 * (p : ℝ)))) ∂μ :=
            setLIntegral_le_lintegral _ _
    have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (f (r ^ 2))) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdec.tendsto_atTop_zero
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (eventually_atTop.mpr
      ⟨1, fun r hr ↦ hle r (by linarith)⟩))
  let ΦL : ℝ≥0 → ℝ≥0∞ := fun p ↦
    ∑' q : {q : L₀ // q ≠ 0}, ENNReal.ofReal (Real.exp (-(‖(q.1 : E)‖ ^ 2 * (p : ℝ))))
  let ΦP : ℝ≥0 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (P.offsets.card : ℝ)⁻¹ *
      ∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
        ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0},
          ENNReal.ofReal (Real.exp (-(‖(q.1 : E) + b - a‖ ^ 2 * (p : ℝ))))
  have hΦL_eq : ∀ {p : ℝ≥0}, p ≠ 0 →
      ΦL p = ENNReal.ofReal (latticeEnergy
        (fun r ↦ Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * r ^ 2)) L₀) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)
    have hsum : Summable fun q : {q : L₀ // q ≠ 0} ↦
        Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * ‖(q.1 : E)‖ ^ 2) := by
      have hrank : Module.finrank ℤ L₀ ≤ finrank ℝ E := by rw [ZLattice.rank ℝ L₀]
      have hdec_g : HasRadialDecay (finrank ℝ E)
          (fun r : ℝ ↦ Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * r ^ 2)) := by
        simpa [neg_mul, mul_div_cancel₀ _ Real.pi_ne_zero] using
          HasRadialDecay.exp_neg_mul_sq (finrank ℝ E) hp_pos
      exact hdec_g.summable_latticeEnergy hrank
    rw [latticeEnergy_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum]
    refine tsum_congr fun q ↦ ?_
    congr 2; field_simp [Real.pi_ne_zero]
  have hΦP_eq : ∀ {p : ℝ≥0}, p ≠ 0 →
      ΦP p = ENNReal.ofReal (periodicEnergy
        (fun r ↦ Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * r ^ 2)) P) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)
    have hdec_g : HasRadialDecay (finrank ℝ E)
        (fun r : ℝ ↦ Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * r ^ 2)) := by
      simpa [neg_mul, mul_div_cancel₀ _ Real.pi_ne_zero] using
        HasRadialDecay.exp_neg_mul_sq (finrank ℝ E) hp_pos
    rw [periodicEnergy_def, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        tsum_nonneg fun _ ↦ (Real.exp_pos _).le)]
    dsimp only [ΦP]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      (hP.summable_periodicEnergy_term hdec_g a b)]
    refine tsum_congr fun q ↦ ?_
    congr 2; field_simp [Real.pi_ne_zero]
  have hL_int : ENNReal.ofReal (latticeEnergy (fun r ↦ f (r ^ 2)) L₀) = ∫⁻ p, ΦL p ∂μ := by
    have hrank : Module.finrank ℤ L₀ ≤ finrank ℝ E := by rw [ZLattice.rank ℝ L₀]
    exact ofReal_tsum_laplace_eq_lintegral hμ
      (fun q ↦ norm_pos_iff.mpr (fun h ↦ q.2 (Subtype.ext h))) (hdec.summable_latticeEnergy hrank)
  have hP_int : ENNReal.ofReal (periodicEnergy (fun r ↦ f (r ^ 2)) P) = ∫⁻ p, ΦP p ∂μ := by
    rw [periodicEnergy_def, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        tsum_nonneg fun q ↦ hnonneg (sq_pos_of_pos (norm_pos_iff.mpr q.2)))]
    have hinner : ∀ a ∈ P.offsets,
        ENNReal.ofReal (∑ b ∈ P.offsets,
          ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, f (‖(q.1 : E) + b - a‖ ^ 2)) =
          ∫⁻ p : ℝ≥0, ∑ b ∈ P.offsets,
            ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0},
              ENNReal.ofReal (Real.exp (-(‖(q.1 : E) + b - a‖ ^ 2 * (p : ℝ)))) ∂μ := by
      intro a _
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        tsum_nonneg fun q ↦ hnonneg (sq_pos_of_pos (norm_pos_iff.mpr q.2)))]
      rw [Finset.sum_congr rfl fun b _ ↦ ofReal_tsum_laplace_eq_lintegral hμ
        (fun q ↦ norm_pos_iff.mpr q.2) (hP.summable_periodicEnergy_term hdec a b),
        ← lintegral_finsetSum P.offsets fun b _ ↦
          measurable_ennreal_tsum_of_measurable fun _ ↦ by fun_prop]
    rw [Finset.sum_congr rfl hinner,
      ← lintegral_finsetSum P.offsets fun a _ ↦ Finset.measurable_sum P.offsets fun b _ ↦
        measurable_ennreal_tsum_of_measurable fun _ ↦ by fun_prop,
      ← lintegral_const_mul _ (Finset.measurable_sum P.offsets fun a _ ↦
        Finset.measurable_sum P.offsets fun b _ ↦
          measurable_ennreal_tsum_of_measurable fun _ ↦ by fun_prop)]
  have hae_ne : ∀ᵐ p : ℝ≥0 ∂μ, p ≠ 0 := by
    rw [ae_iff]; simpa [Set.compl_ofPred] using hμ0
  have hae_le : ∀ᵐ p : ℝ≥0 ∂μ, ΦL p ≤ ΦP p := hae_ne.mono fun p hp ↦ by
    have ht : 0 < (p : ℝ) / Real.pi := div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp))
      Real.pi_pos
    rw [hΦL_eq hp, hΦP_eq hp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg := (hgauss ht hP).1
    have hθ : latticeTheta L₀ ((p : ℝ) / Real.pi) =
        1 + latticeEnergy (fun r ↦ Real.exp (-Real.pi * ((p : ℝ) / Real.pi) * r ^ 2)) L₀ := by
      rw [latticeTheta_eq_one_add_latticeEnergy L₀ ht]; congr 2; ext r; ring_nf
    linarith
  have hP_nonneg : 0 ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P :=
    periodicEnergy_nonneg (fun r hr ↦ hnonneg (sq_pos_of_pos hr)) P
  have hle : latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P :=
    (ENNReal.ofReal_le_ofReal_iff hP_nonneg).mp
      (hL_int ▸ hP_int ▸ lintegral_mono_ae hae_le)
  refine ⟨hle, fun ⟨u, hu, hfu⟩ heq ↦ ?_⟩
  have hμ_ne : μ ≠ 0 := by
    rintro rfl
    exact hfu (by simpa [TauCeti.laplaceTransform_apply] using hμ.eq_laplaceTransform hu)
  have hΦP_meas : AEMeasurable ΦP μ :=
    ((Finset.measurable_sum P.offsets fun _ _ ↦ Finset.measurable_sum P.offsets fun _ _ ↦
      measurable_ennreal_tsum_of_measurable fun _ ↦ by fun_prop).const_mul _).aemeasurable
  have hae_eq : ΦL =ᵐ[μ] ΦP :=
    ae_eq_of_ae_le_of_lintegral_le hae_le (hL_int ▸ ENNReal.ofReal_ne_top) hΦP_meas
      (by rw [← hL_int, ← hP_int, heq])
  have _ : (ae μ).NeBot := ae_neBot.mpr hμ_ne
  obtain ⟨p₀, hp₀, hΦeq⟩ := (hae_ne.and hae_eq).exists
  have ht₀ : 0 < (p₀ : ℝ) / Real.pi := div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp₀))
    Real.pi_pos
  rw [hΦL_eq hp₀, hΦP_eq hp₀] at hΦeq
  have hE_eq : latticeEnergy (fun r ↦ Real.exp (-Real.pi * ((p₀ : ℝ) / Real.pi) * r ^ 2)) L₀ =
      periodicEnergy (fun r ↦ Real.exp (-Real.pi * ((p₀ : ℝ) / Real.pi) * r ^ 2)) P :=
    (ENNReal.ofReal_eq_ofReal_iff
      (latticeEnergy_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (periodicEnergy_nonneg (fun _ _ ↦ (Real.exp_pos _).le) P)).mp hΦeq
  have hθ₀ : latticeTheta L₀ ((p₀ : ℝ) / Real.pi) =
      1 + latticeEnergy (fun r ↦ Real.exp (-Real.pi * ((p₀ : ℝ) / Real.pi) * r ^ 2)) L₀ := by
    rw [latticeTheta_eq_one_add_latticeEnergy L₀ ht₀]; congr 2; ext r; ring_nf
  exact (hgauss ht₀ hP).2 (by linarith)

end BernsteinLifting

section GeneralGaussianMegatheorem

/-- **Gaussian Universal Optimality of Super-Extremal Even Unimodular Lattices**
(Cohn–Kumar–Miller–Radchenko–Viazovska 2022, *Ann. of Math.* 196(3), 983--1082, Theorem 1.1,
DOI `10.4007/annals.2022.196.3.3`; Mallows–Odlyzko–Sloane 1975, *J. Algebra* 36, 68--76,
Corollary 1, DOI `10.1016/0021-8693(75)90155-6`; Siegel 1969; Kneser 1957, *Arch. Math.* 8,
241--250; Conway 1969, *Invent. Math.* 7, 137--142; Conway–Sloane 1999, Chapters 7, 12, and 16):
Let `E` be a positive-dimensional finite-dimensional real inner product space, and let
`L₀ : Submodule ℤ E` be a discrete full even unimodular lattice whose minimum nonzero squared norm
satisfies `(finrank ℝ E + 8) / 8 ≤ ‖q‖ ^ 2` for every nonzero `q ∈ L₀`. Then for every `t > 0` and
every unit-density periodic configuration `P` in `E`,
`latticeTheta L₀ t ≤ 1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P`,
with equality only when `P` is affinely isometrically congruent to `L₀`.

By Milgram's theorem `8 ∣ finrank ℝ E`, and by the Siegel (1969) / Mallows–Odlyzko–Sloane (1975)
modular-form bound `min_{q ∈ L₀ \ {0}} ‖q‖² ≤ 2 ⌊finrank ℝ E / 24⌋ + 2`, the super-extremal
threshold `(d + 8) / 8` is attained exclusively in dimensions `d = 8` (`E₈`, unique by Kneser 1957)
and `d = 24` (`Λ₂₄`, unique by Conway 1969), both of which are Gaussian universally optimal with
rigidity by Cohn–Kumar–Miller–Radchenko–Viazovska (2022, Theorem 1.1). -/
megatheorem even_unimodular_superextremal_gaussian_universally_optimal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 0 < finrank ℝ E)
    {L₀ : Submodule ℤ E} [DiscreteTopology L₀] [IsZLattice ℝ L₀]
    (heven : IsEven L₀) (hunim : IsUnimodular L₀)
    (hmin : ∀ q ∈ L₀, q ≠ 0 → ((finrank ℝ E : ℝ) + 8) / 8 ≤ ‖q‖ ^ 2)
    {t : ℝ} (ht : 0 < t) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeTheta L₀ t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
          latticeTheta L₀ t → PeriodicCongruent P L₀)

/-- Base-case check (standard Lean axioms): on any periodic configuration affinely congruent to a
discrete lattice `L₀`, the Gaussian energy matches `latticeTheta L₀ t` exactly. -/
private theorem gaussian_optimality_base_case {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L₀ : Submodule ℤ E} [DiscreteTopology L₀]
    {t : ℝ} (ht : 0 < t) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    (hcong : PeriodicCongruent P L₀) :
    latticeTheta L₀ t =
      1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P := by
  have hdec : HasRadialDecay (finrank ℝ E) (fun r : ℝ ↦ Real.exp (-Real.pi * t * r ^ 2)) := by
    simpa [neg_mul] using HasRadialDecay.exp_neg_mul_sq (finrank ℝ E) (mul_pos Real.pi_pos ht)
  rw [hcong.periodicEnergy_eq_of_isUnitDensity hP hdec,
    latticeTheta_eq_one_add_latticeEnergy L₀ ht]
  congr 2; ext r; ring_nf

end GeneralGaussianMegatheorem

end PaperLib.EpsteinZeta

namespace ZLattice

open PaperLib.ZLattice

/-! ### Canonical Euclidean models of `E₈` and `Λ₂₄`, Poisson self-duality, and sharpness -/

section ModelsAndSharpness

private noncomputable def realModelEuclideanEquiv {V : Type*} [AddCommGroup V] [Module ℚ V]
    (M : TauCeti.IntegralLattice V) (hM : M.IsPosDef) {d : ℕ} (hd : finrank ℤ M = d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] M.RealModelSpace hM :=
  ((stdOrthonormalBasis ℝ (M.RealModelSpace hM)).reindex
    (finCongr (TauCeti.IntegralLattice.RealModelSpace.finrank_eq.trans hd))).repr.symm

private lemma finrank_typeE₈RootLattice_eq :
    finrank ℤ TauCeti.IntegralLattice.typeE₈RootLattice = 8 := by
  rw [TauCeti.IntegralLattice.finrank_carrier, Module.finrank_fin_fun]

/-- Canonical unit-covolume model of the `E₈` root lattice in `EuclideanSpace ℝ (Fin 8)`,
transported by linear isometry from the real model of
`TauCeti.IntegralLattice.typeE₈RootLattice`. -/
noncomputable def e8UnitLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) :=
  ZLattice.comap ℝ
    (TauCeti.IntegralLattice.typeE₈RootLattice.realModel
      TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice)
    (realModelEuclideanEquiv TauCeti.IntegralLattice.typeE₈RootLattice
      TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice
      finrank_typeE₈RootLattice_eq).toLinearEquiv.toLinearMap

/-- `ZLattice.e8UnitLattice` is linearly isometric to the `TauCeti` real model of the `E₈` root
lattice. -/
theorem isIsometric_e8UnitLattice_realModel :
    IsIsometric e8UnitLattice
      (TauCeti.IntegralLattice.typeE₈RootLattice.realModel
        TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice) :=
  isIsometric_comap_self _ _

instance instDiscreteTopologyE8UnitLattice : DiscreteTopology e8UnitLattice :=
  isIsometric_e8UnitLattice_realModel.symm.discreteTopology

instance instIsZLatticeE8UnitLattice : IsZLattice ℝ e8UnitLattice :=
  isIsometric_e8UnitLattice_realModel.symm.isZLattice

/-- `ZLattice.e8UnitLattice` is an even Euclidean lattice (`‖q‖ ^ 2 ∈ 2ℤ` for all `q`). -/
theorem isEven_e8UnitLattice : IsEven e8UnitLattice :=
  isIsometric_e8UnitLattice_realModel.isEven_iff.mpr
    ((TauCeti.IntegralLattice.typeE₈RootLattice.isEven_realModel_iff
      TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice).mpr
      TauCeti.IntegralLattice.isEven_typeE₈RootLattice)

/-- `ZLattice.e8UnitLattice` is unimodular (`e8UnitLattice = dual e8UnitLattice`). -/
theorem isUnimodular_e8UnitLattice : IsUnimodular e8UnitLattice :=
  isIsometric_e8UnitLattice_realModel.isUnimodular_iff.mpr
    ((TauCeti.IntegralLattice.typeE₈RootLattice.isUnimodular_realModel_iff
      TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice).mpr
      TauCeti.IntegralLattice.isUnimodular_typeE₈RootLattice)

/-- `ZLattice.e8UnitLattice` is self-dual. -/
@[simp]
theorem dual_e8UnitLattice : dual e8UnitLattice = e8UnitLattice :=
  isUnimodular_e8UnitLattice.dual_eq

/-- `ZLattice.e8UnitLattice` has unit covolume. -/
theorem isUnitCovolume_e8UnitLattice : IsUnitCovolume e8UnitLattice :=
  ZLattice.IsIsodual.isUnitCovolume (IsUnimodular.isIsodual isUnimodular_e8UnitLattice)

/-- Every nonzero vector in `ZLattice.e8UnitLattice` has squared norm at least `2`. -/
theorem two_le_norm_sq_of_mem_e8UnitLattice {q : EuclideanSpace ℝ (Fin 8)}
    (hq : q ∈ e8UnitLattice) (hq0 : q ≠ 0) : (2 : ℝ) ≤ ‖q‖ ^ 2 := by
  obtain ⟨m, hm⟩ := isEven_iff.mp isEven_e8UnitLattice q hq
  have hm0 : (0 : ℤ) < 2 * m := by
    exact_mod_cast (hm ▸ sq_pos_of_pos (norm_pos_iff.mpr hq0) : (0 : ℝ) < 2 * m)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  linarith

private lemma not_isIsometric_stdUnitLattice_of_norm_sq_ge {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {c : ℝ} (hc : 1 < c)
    (hL : ∀ q ∈ L, q ≠ 0 → c ≤ ‖q‖ ^ 2) : ¬ IsIsometric L (stdUnitLattice d) := by
  intro hLM
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp hLM.symm
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_stdUnitLattice_norm_sq_eq_one hd
  have hev0 : e v ≠ 0 := fun h0 ↦ hv0 (e.injective (h0.trans (map_zero e).symm))
  have hle : c ≤ ‖e v‖ ^ 2 := hL (e v) ((he v).mpr hv) hev0
  rw [e.norm_map v, hv_eq] at hle
  linarith

/-- `ZLattice.e8UnitLattice` is not isometric to `stdUnitLattice 8` (`ℤ⁸`). -/
theorem not_isIsometric_e8UnitLattice_stdUnitLattice :
    ¬ IsIsometric e8UnitLattice (stdUnitLattice 8) :=
  not_isIsometric_stdUnitLattice_of_norm_sq_ge (by norm_num) (by norm_num)
    fun _ ↦ two_le_norm_sq_of_mem_e8UnitLattice

/-- Canonical unit-covolume model of the Leech lattice `Λ₂₄` in `EuclideanSpace ℝ (Fin 24)`,
transported by linear isometry from the real model of `TauCeti.leechLattice`. -/
noncomputable def leechUnitLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  ZLattice.comap ℝ (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice)
    (realModelEuclideanEquiv TauCeti.leechLattice TauCeti.isPosDef_leechLattice
      TauCeti.finrank_leechLattice).toLinearEquiv.toLinearMap

/-- `ZLattice.leechUnitLattice` is linearly isometric to the `TauCeti` real model of the Leech
lattice. -/
theorem isIsometric_leechUnitLattice_realModel :
    IsIsometric leechUnitLattice (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice) :=
  isIsometric_comap_self _ _

instance instDiscreteTopologyLeechUnitLattice : DiscreteTopology leechUnitLattice :=
  isIsometric_leechUnitLattice_realModel.symm.discreteTopology

instance instIsZLatticeLeechUnitLattice : IsZLattice ℝ leechUnitLattice :=
  isIsometric_leechUnitLattice_realModel.symm.isZLattice

/-- `ZLattice.leechUnitLattice` is an even Euclidean lattice (`‖q‖ ^ 2 ∈ 2ℤ` for all `q`). -/
theorem isEven_leechUnitLattice : IsEven leechUnitLattice :=
  isIsometric_leechUnitLattice_realModel.isEven_iff.mpr
    ((TauCeti.leechLattice.isEven_realModel_iff TauCeti.isPosDef_leechLattice).mpr
      TauCeti.isEven_leechLattice)

/-- `ZLattice.leechUnitLattice` is unimodular (`leechUnitLattice = dual leechUnitLattice`). -/
theorem isUnimodular_leechUnitLattice : IsUnimodular leechUnitLattice :=
  isIsometric_leechUnitLattice_realModel.isUnimodular_iff.mpr
    ((TauCeti.leechLattice.isUnimodular_realModel_iff TauCeti.isPosDef_leechLattice).mpr
      TauCeti.isUnimodular_leechLattice)

/-- `ZLattice.leechUnitLattice` is self-dual. -/
@[simp]
theorem dual_leechUnitLattice : dual leechUnitLattice = leechUnitLattice :=
  isUnimodular_leechUnitLattice.dual_eq

/-- `ZLattice.leechUnitLattice` has unit covolume. -/
theorem isUnitCovolume_leechUnitLattice : IsUnitCovolume leechUnitLattice :=
  ZLattice.IsIsodual.isUnitCovolume (IsUnimodular.isIsodual isUnimodular_leechUnitLattice)

/-- Every nonzero vector in `ZLattice.leechUnitLattice` has squared norm at least `4` (rootless
minimum norm of the Leech lattice). -/
theorem four_le_norm_sq_of_mem_leechUnitLattice {q : EuclideanSpace ℝ (Fin 24)}
    (hq : q ∈ leechUnitLattice) (hq0 : q ≠ 0) : (4 : ℝ) ≤ ‖q‖ ^ 2 := by
  let e := realModelEuclideanEquiv TauCeti.leechLattice TauCeti.isPosDef_leechLattice
    TauCeti.finrank_leechLattice
  have hqe : e q ∈ TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice := hq
  obtain ⟨x, hx, hxeq⟩ :=
    (TauCeti.leechLattice.mem_realModel_iff TauCeti.isPosDef_leechLattice).mp hqe
  have hx0 : x ≠ 0 := fun h0 ↦ hq0 (e.injective (by simpa [h0] using hxeq.symm))
  have h4 : (4 : ℝ) ≤ (TauCeti.leechLattice.norm x : ℝ) := by
    exact_mod_cast TauCeti.four_le_norm_leechLattice hx hx0
  rwa [← TauCeti.leechLattice.norm_sq_realModelMap TauCeti.isPosDef_leechLattice x, hxeq,
    e.norm_map] at h4

/-- `ZLattice.leechUnitLattice` is not isometric to `stdUnitLattice 24` (`ℤ²⁴`). -/
theorem not_isIsometric_leechUnitLattice_stdUnitLattice :
    ¬ IsIsometric leechUnitLattice (stdUnitLattice 24) :=
  not_isIsometric_stdUnitLattice_of_norm_sq_ge (by norm_num) (by norm_num)
    fun _ ↦ four_le_norm_sq_of_mem_leechUnitLattice

private lemma latticeTheta_selfDual_poisson {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hu : IsUnimodular L) {t : ℝ} (ht : 0 < t) :
    latticeTheta L t = t ^ (-(d : ℝ) / 2) * latticeTheta L t⁻¹ := by
  rw [latticeTheta_poisson L ht, (IsUnimodular.isIsodual hu).covolume_eq_one, inv_one, one_mul,
    finrank_euclideanSpace_fin, hu.dual_eq]

private lemma gaussianTheta_selfDual_poisson {d k : ℕ} (hdk : (d : ℝ) / 2 = (k : ℝ))
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hu : IsUnimodular L) {δ : ℝ} (hδ : 0 < δ) :
    gaussianTheta L δ = (Real.pi / δ) ^ k * gaussianTheta L (Real.pi ^ 2 / δ) := by
  rw [gaussianTheta_poisson L hδ, (IsUnimodular.isIsodual hu).covolume_eq_one, inv_one, one_mul,
    finrank_euclideanSpace_fin, hdk, Real.rpow_natCast, hu.dual_eq]

/-- **Self-dual theta transformation for `E₈`**: for every `t > 0`,
`Θ_{E₈}(i t) = t ^ (-4) * Θ_{E₈}(i / t)`. -/
theorem latticeTheta_e8UnitLattice_poisson {t : ℝ} (ht : 0 < t) :
    latticeTheta e8UnitLattice t = t ^ (-4 : ℝ) * latticeTheta e8UnitLattice t⁻¹ := by
  simpa [show -(8 : ℝ) / 2 = -4 by norm_num] using
    latticeTheta_selfDual_poisson isUnimodular_e8UnitLattice ht

/-- **Self-dual theta transformation for `Λ₂₄`**: for every `t > 0`,
`Θ_{Λ₂₄}(i t) = t ^ (-12) * Θ_{Λ₂₄}(i / t)`. -/
theorem latticeTheta_leechUnitLattice_poisson {t : ℝ} (ht : 0 < t) :
    latticeTheta leechUnitLattice t = t ^ (-12 : ℝ) * latticeTheta leechUnitLattice t⁻¹ := by
  simpa [show -(24 : ℝ) / 2 = -12 by norm_num] using
    latticeTheta_selfDual_poisson isUnimodular_leechUnitLattice ht

/-- **Self-dual Gaussian theta transformation for `E₈`**: for every `δ > 0`,
`θ_{E₈}(δ) = (π / δ) ^ 4 * θ_{E₈}(π ^ 2 / δ)`. -/
theorem gaussianTheta_e8UnitLattice_poisson {δ : ℝ} (hδ : 0 < δ) :
    gaussianTheta e8UnitLattice δ =
      (Real.pi / δ) ^ 4 * gaussianTheta e8UnitLattice (Real.pi ^ 2 / δ) :=
  gaussianTheta_selfDual_poisson (by norm_num) isUnimodular_e8UnitLattice hδ

/-- **Self-dual Gaussian theta transformation for `Λ₂₄`**: for every `δ > 0`,
`θ_{Λ₂₄}(δ) = (π / δ) ^ 12 * θ_{Λ₂₄}(π ^ 2 / δ)`. -/
theorem gaussianTheta_leechUnitLattice_poisson {δ : ℝ} (hδ : 0 < δ) :
    gaussianTheta leechUnitLattice δ =
      (Real.pi / δ) ^ 12 * gaussianTheta leechUnitLattice (Real.pi ^ 2 / δ) :=
  gaussianTheta_selfDual_poisson (by norm_num) isUnimodular_leechUnitLattice hδ

private lemma sq_rpow_neg_half_eq {r s : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ (-s / 2) = r ^ (-s) := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; congr 1; norm_num; ring

/-- **Inverse-power square-profile decay (standard Lean axioms)**: for `(d : ℝ) < s`, the radial
  profile
`r ↦ (r ^ 2) ^ (-s / 2)` belongs to `HasNonnegRadialDecay d` (`\mathcal{S}_d^+`). -/
theorem hasNonnegRadialDecay_rpow_neg_half_sq {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    HasNonnegRadialDecay d (fun r ↦ (r ^ 2) ^ (-s / 2)) := by
  refine ⟨?_, fun r _ ↦ Real.rpow_nonneg (sq_nonneg r) _⟩
  refine (HasRadialDecay.rpow_neg hs).of_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  rw [one_mul, sq_rpow_neg_half_eq (zero_le_one.trans hr)]

private lemma covolume_two_smul_euclidean {d : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsUnitCovolume L) :
    covolume ((2 : ℝ) • L) = (2 : ℝ) ^ d := by
  rw [covolume_smul L volume, hL.covolume_eq_one, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos two_pos]

private lemma not_isUnitCovolume_two_smul_euclidean {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsUnitCovolume L) : ¬ IsUnitCovolume ((2 : ℝ) • L) := by
  intro h
  have h1 := h.covolume_eq_one
  rw [covolume_two_smul_euclidean hL] at h1
  exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hd.ne').ne' h1

private lemma not_isUnimodular_two_smul_euclidean {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsUnitCovolume L) : ¬ IsUnimodular ((2 : ℝ) • L) := by
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  exact fun hu ↦ not_isUnitCovolume_two_smul_euclidean hd hL
    (ZLattice.IsIsodual.isUnitCovolume (IsUnimodular.isIsodual hu))

private lemma latticeTheta_two_smul_lt_euclidean {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {t : ℝ} (ht : 0 < t) :
    latticeTheta ((2 : ℝ) • L) t < latticeTheta L t := by
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]; exact hd)
  have h1 := latticeTheta_eq_one_add_latticeEnergy ((2 : ℝ) • L) ht
  have h2 := latticeTheta_eq_one_add_latticeEnergy L ht
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hanti : StrictAntiOn (fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2)) (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only; rw [Real.exp_lt_exp]
    have hrsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.out, hr₂.out]
    nlinarith [hpt]
  have hrank : Module.finrank ℤ L ≤ d := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  have hlt := strictAntiOn_latticeEnergy_smul (HasNonnegRadialDecay.exp_neg_mul_sq d hpt)
    hanti hrank (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num)
  dsimp only at hlt; rw [one_smul] at hlt
  have hrew : (fun r : ℝ ↦ Real.exp (-Real.pi * r ^ 2 * t)) =
      fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2) := by ext r; ring_nf
  rw [hrew] at h1 h2; linarith

private lemma epsteinZeta_two_smul_lt_euclidean {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : (d : ℝ) < s) :
    epsteinZeta ((2 : ℝ) • L) s < epsteinZeta L s := by
  have hpos : 0 < epsteinZeta L s :=
    epsteinZeta_pos (by simpa using hd) (by simpa using hs)
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hrpow : (2 : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs0)
  rw [epsteinZeta_smul_of_pos L two_pos s]; nlinarith

/-- **Unit-covolume sharpness (`d = 8`, standard Lean axioms)**: `covolume (2 • e8UnitLattice) = 2 ^
  8`. -/
theorem covolume_two_smul_e8UnitLattice : covolume ((2 : ℝ) • e8UnitLattice) = (2 : ℝ) ^ 8 :=
  covolume_two_smul_euclidean isUnitCovolume_e8UnitLattice

/-- **Unit-covolume sharpness (`d = 8`, standard Lean axioms)**: `2 • e8UnitLattice` lacks unit
  covolume. -/
theorem not_isUnitCovolume_two_smul_e8UnitLattice : ¬ IsUnitCovolume ((2 : ℝ) • e8UnitLattice) :=
  not_isUnitCovolume_two_smul_euclidean (by norm_num) isUnitCovolume_e8UnitLattice

/-- **Unit-covolume sharpness (`d = 8`, standard Lean axioms)**: `2 • e8UnitLattice` is not
  unimodular. -/
theorem not_isUnimodular_two_smul_e8UnitLattice : ¬ IsUnimodular ((2 : ℝ) • e8UnitLattice) :=
  not_isUnimodular_two_smul_euclidean (by norm_num) isUnitCovolume_e8UnitLattice

/-- **Unit-covolume sharpness (`d = 8`, standard Lean axioms)**: for `t > 0`,
`latticeTheta (2 • e8UnitLattice) t < latticeTheta e8UnitLattice t`. -/
theorem latticeTheta_two_smul_e8UnitLattice_lt {t : ℝ} (ht : 0 < t) :
    latticeTheta ((2 : ℝ) • e8UnitLattice) t < latticeTheta e8UnitLattice t :=
  latticeTheta_two_smul_lt_euclidean (by norm_num) ht

/-- **Unit-covolume sharpness (`d = 8`, standard Lean axioms)**: for `s > 8`,
`epsteinZeta (2 • e8UnitLattice) s < epsteinZeta e8UnitLattice s`. -/
theorem epsteinZeta_two_smul_e8UnitLattice_lt {s : ℝ} (hs : 8 < s) :
    epsteinZeta ((2 : ℝ) • e8UnitLattice) s < epsteinZeta e8UnitLattice s :=
  epsteinZeta_two_smul_lt_euclidean (by norm_num) (by exact_mod_cast hs)

/-- **Unit-covolume sharpness (`d = 24`, standard Lean axioms)**:
`covolume (2 • leechUnitLattice) = 2 ^ 24`. -/
theorem covolume_two_smul_leechUnitLattice :
    covolume ((2 : ℝ) • leechUnitLattice) = (2 : ℝ) ^ 24 :=
  covolume_two_smul_euclidean isUnitCovolume_leechUnitLattice

/-- **Unit-covolume sharpness (`d = 24`, standard Lean axioms)**: `2 • leechUnitLattice` lacks unit
  covolume. -/
theorem not_isUnitCovolume_two_smul_leechUnitLattice :
    ¬ IsUnitCovolume ((2 : ℝ) • leechUnitLattice) :=
  not_isUnitCovolume_two_smul_euclidean (by norm_num) isUnitCovolume_leechUnitLattice

/-- **Unit-covolume sharpness (`d = 24`, standard Lean axioms)**: `2 • leechUnitLattice` is not
  unimodular. -/
theorem not_isUnimodular_two_smul_leechUnitLattice : ¬ IsUnimodular ((2 : ℝ) • leechUnitLattice) :=
  not_isUnimodular_two_smul_euclidean (by norm_num) isUnitCovolume_leechUnitLattice

/-- **Unit-covolume sharpness (`d = 24`, standard Lean axioms)**: for `t > 0`,
`latticeTheta (2 • leechUnitLattice) t < latticeTheta leechUnitLattice t`. -/
theorem latticeTheta_two_smul_leechUnitLattice_lt {t : ℝ} (ht : 0 < t) :
    latticeTheta ((2 : ℝ) • leechUnitLattice) t < latticeTheta leechUnitLattice t :=
  latticeTheta_two_smul_lt_euclidean (by norm_num) ht

/-- **Unit-covolume sharpness (`d = 24`, standard Lean axioms)**: for `s > 24`,
`epsteinZeta (2 • leechUnitLattice) s < epsteinZeta leechUnitLattice s`. -/
theorem epsteinZeta_two_smul_leechUnitLattice_lt {s : ℝ} (hs : 24 < s) :
    epsteinZeta ((2 : ℝ) • leechUnitLattice) s < epsteinZeta leechUnitLattice s :=
  epsteinZeta_two_smul_lt_euclidean (by norm_num) (by exact_mod_cast hs)

end ModelsAndSharpness

/-! ### Universal Optimality of `E₈` and `Λ₂₄` (`@[megatheorem_corollary]`) -/

section CanonicalCorollaries

/-- **Universal Optimality of `E₈`** (Cohn–Kumar–Miller–Radchenko–Viazovska 2022, *Ann. of Math.*
196(3), 983--1082, Theorem 1.1): for every completely monotone function `f` on `(0, ∞)` whose
square-profile `r ↦ f (r ^ 2)` has `8`-dimensional radial decay and every unit-density periodic
configuration `P` in `EuclideanSpace ℝ (Fin 8)`, `e8UnitLattice` minimizes
`periodicEnergy (fun r ↦ f (r ^ 2)) P`, with equality (when `f` is not identically zero on
`(0, ∞)`) only when `P` is affinely isometrically congruent to `e8UnitLattice`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_universally_optimal
    {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 8 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 8))} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ≤
        periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice →
        PeriodicCongruent P e8UnitLattice) :=
  PaperLib.EpsteinZeta.universally_optimal_of_gaussian_universally_optimal
    (fun {_} ht {_} hP' ↦
      PaperLib.EpsteinZeta.even_unimodular_superextremal_gaussian_universally_optimal
        (by simp) isEven_e8UnitLattice isUnimodular_e8UnitLattice
        (fun q hq hq0 ↦ by
          simpa [finrank_euclideanSpace_fin] using
            (by linarith [two_le_norm_sq_of_mem_e8UnitLattice hq hq0] :
              (((8 : ℕ) : ℝ) + 8) / 8 ≤ ‖q‖ ^ 2))
        ht hP')
    hf (by simpa [finrank_euclideanSpace_fin] using hdec) hP

/-- **Universal Optimality of the Leech Lattice `Λ₂₄`**
(Cohn–Kumar–Miller–Radchenko–Viazovska 2022, *Ann. of Math.* 196(3), 983--1082, Theorem 1.1):
for every completely monotone function `f` on `(0, ∞)` whose square-profile `r ↦ f (r ^ 2)` has
`24`-dimensional radial decay and every unit-density periodic configuration `P` in
`EuclideanSpace ℝ (Fin 24)`, `leechUnitLattice` minimizes `periodicEnergy (fun r ↦ f (r ^ 2)) P`,
with equality (when `f` is not identically zero on `(0, ∞)`) only when `P` is affinely
isometrically congruent to `leechUnitLattice`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_universally_optimal
    {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 24 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 24))} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ≤
        periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice →
        PeriodicCongruent P leechUnitLattice) :=
  PaperLib.EpsteinZeta.universally_optimal_of_gaussian_universally_optimal
    (fun {_} ht {_} hP' ↦
      PaperLib.EpsteinZeta.even_unimodular_superextremal_gaussian_universally_optimal
        (by simp) isEven_leechUnitLattice isUnimodular_leechUnitLattice
        (fun q hq hq0 ↦ by
          simpa [finrank_euclideanSpace_fin] using
            (by linarith [four_le_norm_sq_of_mem_leechUnitLattice hq hq0] :
              (((24 : ℕ) : ℝ) + 8) / 8 ≤ ‖q‖ ^ 2))
        ht hP')
    hf (by simpa [finrank_euclideanSpace_fin] using hdec) hP

end CanonicalCorollaries

/-! ### `@[megatheorem_corollary]` Consequences -/

section Consequences

private noncomputable def mapPeriodicConfig {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P : PeriodicConfig E) : PeriodicConfig F where
  lattice := ZLattice.comap ℝ P.lattice e.symm.toLinearEquiv.toLinearMap
  offsets := by classical exact P.offsets.image e

private lemma mapPeriodicConfig_points {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P : PeriodicConfig E) :
    (mapPeriodicConfig e P).points = e '' P.points := by
  classical
  ext y
  simp only [PeriodicConfig.mem_points, mapPeriodicConfig, Finset.mem_image, mem_comap,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, q', hq', rfl⟩
    refine ⟨a + e.symm q', ⟨a, ha, e.symm q', hq', rfl⟩, ?_⟩
    rw [map_add, e.apply_symm_apply]
  · rintro ⟨x, ⟨a, ha, q, hq, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e q, by simpa using hq, (map_add e a q).symm⟩

private lemma isUnitDensityPeriodic_mapPeriodicConfig {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    IsUnitDensityPeriodic (mapPeriodicConfig e P) := by
  classical
  have hd : DiscreteTopology P.lattice := hP.discreteTopology
  have hz : IsZLattice ℝ P.lattice := hP.isZLattice
  have hiso : IsIsometric P.lattice (mapPeriodicConfig e P).lattice :=
    (isIsometric_comap_self P.lattice e.symm).symm
  have hd' : DiscreteTopology (mapPeriodicConfig e P).lattice := hiso.discreteTopology
  have hz' : IsZLattice ℝ (mapPeriodicConfig e P).lattice := hiso.isZLattice
  rw [isUnitDensityPeriodic_def]
  refine ⟨hd', hz'.span_top, hP.offsets_nonempty.image e, fun x hx y hy hxy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [hP.sub_mem_lattice_eq ha hb (by simpa [mapPeriodicConfig, map_sub] using hxy)]
  · change ((P.offsets.image e).card : ℝ) = covolume (mapPeriodicConfig e P).lattice
    rw [Finset.card_image_of_injective _ e.injective, hP.card_offsets_eq_covolume,
      hiso.covolume_eq]

private lemma periodicEnergy_mapPeriodicConfig {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (ρ : ℝ → ℝ) (P : PeriodicConfig E) :
    periodicEnergy ρ (mapPeriodicConfig e P) = periodicEnergy ρ P := by
  classical
  rw [periodicEnergy_def, periodicEnergy_def]
  change ((P.offsets.image e).card : ℝ)⁻¹ *
      ∑ a' ∈ P.offsets.image e, ∑ b' ∈ P.offsets.image e,
        ∑' q' : {q' : (mapPeriodicConfig e P).lattice // (q' : F) + b' - a' ≠ 0},
          ρ ‖(q' : F) + b' - a'‖ = _
  rw [Finset.card_image_of_injective _ e.injective]
  congr 1
  rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let σ : {q : P.lattice // (q : E) + b - a ≠ 0} ≃
      {q' : (mapPeriodicConfig e P).lattice // (q' : F) + e b - e a ≠ 0} :=
    { toFun := fun q ↦ ⟨⟨e q.1, by simp [mapPeriodicConfig]⟩,
        fun h0 ↦ q.2 (e.injective (by simpa [map_sub, map_add] using h0))⟩
      invFun := fun q' ↦ ⟨⟨e.symm q'.1, q'.1.2⟩, fun h0 ↦ q'.2 (by
        simpa [map_sub, map_add] using congr_arg e h0)⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun q' ↦ by ext; simp }
  rw [← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hmap : ((σ q).1 : F) + e b - e a = e ((q.1 : E) + b - a) := by simp [σ, map_sub, map_add]
  rw [hmap, e.norm_map]

private lemma periodicCongruent_mapPeriodicConfig_iff {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] (e : E ≃ₗᵢ[ℝ] F) (P : PeriodicConfig E) (L₀ : Submodule ℤ G) :
    PeriodicCongruent (mapPeriodicConfig e P) L₀ ↔ PeriodicCongruent P L₀ := by
  rw [periodicCongruent_def, periodicCongruent_def, mapPeriodicConfig_points]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨e.toIsometryEquiv.trans φ, ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨e.symm.toIsometryEquiv.trans ψ, ?_⟩⟩
  · rw [← hφ]; ext z; simp
  · rw [← hψ]; ext z; simp

private def UnivOptOn (d : ℕ) (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ {f : ℝ → ℝ}, TauCeti.IsCompletelyMonotoneOnIoi f → HasRadialDecay d (fun r ↦ f (r ^ 2)) →
    ∀ {P : PeriodicConfig (EuclideanSpace ℝ (Fin d))}, IsUnitDensityPeriodic P →
      latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
        ((∃ u > 0, f u ≠ 0) →
          periodicEnergy (fun r ↦ f (r ^ 2)) P = latticeEnergy (fun r ↦ f (r ^ 2)) L₀ →
          PeriodicCongruent P L₀)

private lemma univOpt_iff_of_on {d : ℕ} {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L₀] (hopt : UnivOptOn d L₀) {f : ℝ → ℝ}
    (hf : TauCeti.IsCompletelyMonotoneOnIoi f) (hdec : HasRadialDecay d (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin d))} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P = latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ↔
          PeriodicCongruent P L₀)) := by
  obtain ⟨hle, hrig⟩ := hopt hf hdec hP
  refine ⟨hle, fun hne ↦ ⟨hrig hne, fun hc ↦ ?_⟩⟩
  exact hc.periodicEnergy_eq_of_isUnitDensity hP
    (by simpa [finrank_euclideanSpace_fin] using hdec)

private lemma univOpt_of_finrank_eq {d : ℕ} {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L₀] (hopt : UnivOptOn d L₀) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = d) {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay d (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P = latticeEnergy (fun r ↦ f (r ^ 2)) L₀ ↔
          PeriodicCongruent P L₀)) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  have h := univOpt_iff_of_on hopt hf hdec (isUnitDensityPeriodic_mapPeriodicConfig e hP)
  rwa [periodicEnergy_mapPeriodicConfig, periodicCongruent_mapPeriodicConfig_iff] at h

private lemma periodic_gaussian_ge_of_finrank_eq {d : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L₀] (hopt : UnivOptOn d L₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = d)
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) {t : ℝ} (ht : 0 < t) :
    latticeTheta L₀ t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
        latticeTheta L₀ t ↔ PeriodicCongruent P L₀) := by
  have hc : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun u : ℝ ↦ Real.exp (-(Real.pi * t) * u)) :=
    (TauCeti.isCompletelyMonotone_exp_neg_mul hc.le).isCompletelyMonotoneOnIoi
  have hdec : HasRadialDecay d (fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2)) :=
    HasRadialDecay.exp_neg_mul_sq d hc
  have hspec := univOpt_of_finrank_eq hopt hdim hcm hdec hP
  have hne : ∃ u > (0 : ℝ), Real.exp (-(Real.pi * t) * u) ≠ 0 :=
    ⟨1, zero_lt_one, (Real.exp_pos _).ne'⟩
  have hθ : latticeTheta L₀ t =
      1 + latticeEnergy (fun r ↦ Real.exp (-(Real.pi * t) * r ^ 2)) L₀ := by
    rw [latticeTheta_eq_one_add_latticeEnergy L₀ ht]; congr 2; ext r; ring_nf
  have hprof : (fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2)) =
      fun r : ℝ ↦ Real.exp (-Real.pi * t * r ^ 2) := by ext r; ring_nf
  rw [hθ, hprof]
  rw [hprof] at hspec
  exact ⟨by linarith [hspec.1], ⟨fun heq ↦ (hspec.2 hne).mp (by linarith),
    fun hc' ↦ by rw [(hspec.2 hne).mpr hc']⟩⟩

private lemma latticeTheta_ge_of_finrank_eq {d : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L₀] (hopt : UnivOptOn d L₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = d)
    {L : Submodule ℤ E} (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta L₀ t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta L₀ t ↔ IsIsometric L L₀) := by
  have hd : DiscreteTopology L := hL.discreteTopology
  have h := periodic_gaussian_ge_of_finrank_eq hopt hdim
    ((isUnitDensityPeriodic_ofLattice L).mpr hL) ht
  have hθL : 1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2))
      (PeriodicConfig.ofLattice L) = latticeTheta L t := by
    rw [periodicEnergy_ofLattice, latticeTheta_eq_one_add_latticeEnergy L ht]
    congr 2; ext r; ring_nf
  rwa [hθL, periodicCongruent_ofLattice_iff] at h

private lemma periodicEpsteinZeta_ge_of_finrank_eq {d : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L₀] (hopt : UnivOptOn d L₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = d)
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) {s : ℝ} (hs : (d : ℝ) < s) :
    epsteinZeta L₀ s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta L₀ s ↔ PeriodicCongruent P L₀) := by
  have hs0 : 0 ≤ s / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun u : ℝ ↦ u ^ (-s / 2)) := by
    simpa [neg_div] using TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hs0
  have hdec : HasRadialDecay d (fun r : ℝ ↦ (r ^ 2) ^ (-s / 2)) :=
    (hasNonnegRadialDecay_rpow_neg_half_sq hs).hasRadialDecay
  have hspec := univOpt_of_finrank_eq hopt hdim hcm hdec hP
  have hE1 : latticeEnergy (fun r ↦ (r ^ 2) ^ (-s / 2)) L₀ = epsteinZeta L₀ s := by
    rw [epsteinZeta_def, latticeEnergy_def, latticeEnergy_def]
    exact tsum_congr fun q ↦ sq_rpow_neg_half_eq (norm_nonneg _)
  have hE2 : periodicEnergy (fun r ↦ (r ^ 2) ^ (-s / 2)) P = periodicEpsteinZeta P s := by
    rw [periodicEpsteinZeta_def, periodicEnergy_def, periodicEnergy_def]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      tsum_congr fun _ ↦ sq_rpow_neg_half_eq (norm_nonneg _)
  rw [hE1, hE2] at hspec
  exact ⟨hspec.1, hspec.2 ⟨1, zero_lt_one, by norm_num⟩⟩

private lemma epsteinZeta_ge_of_finrank_eq {d : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L₀] (hopt : UnivOptOn d L₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = d)
    {L : Submodule ℤ E} (hL : IsUnitCovolume L) {s : ℝ} (hs : (d : ℝ) < s) :
    epsteinZeta L₀ s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta L₀ s ↔ IsIsometric L L₀) := by
  simpa [periodicEpsteinZeta_ofLattice, periodicCongruent_ofLattice_iff] using
    periodicEpsteinZeta_ge_of_finrank_eq hopt hdim ((isUnitDensityPeriodic_ofLattice L).mpr hL) hs

/-- Full-equivalence form of `E₈` universal optimality on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_universally_optimal_iff {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 8 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 8))} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ↔ PeriodicCongruent P e8UnitLattice)) :=
  univOpt_iff_of_on ckmrv_e8_universally_optimal hf hdec hP

/-- Full-equivalence form of Leech lattice universal optimality on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_universally_optimal_iff {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 24 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 24))} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ↔
            PeriodicCongruent P leechUnitLattice)) :=
  univOpt_iff_of_on ckmrv_leech_universally_optimal hf hdec hP

/-- **Universal Optimality of `E₈` in arbitrary `8`-dimensional Euclidean spaces**. -/
@[megatheorem_corollary]
theorem ckmrv_e8_universally_optimal_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 8 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ↔ PeriodicCongruent P e8UnitLattice)) :=
  univOpt_of_finrank_eq ckmrv_e8_universally_optimal hdim hf hdec hP

/-- **Universal Optimality of `Λ₂₄` in arbitrary `24`-dimensional Euclidean spaces**. -/
@[megatheorem_corollary]
theorem ckmrv_leech_universally_optimal_of_finrank_eq_twentyFour {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 24) {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 24 (fun r ↦ f (r ^ 2)))
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ≤ periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
      ((∃ u > 0, f u ≠ 0) →
        (periodicEnergy (fun r ↦ f (r ^ 2)) P =
          latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ↔
            PeriodicCongruent P leechUnitLattice)) :=
  univOpt_of_finrank_eq ckmrv_leech_universally_optimal hdim hf hdec hP

/-- Lattice specialization of `E₈` universal optimality in any `8`-dimensional real inner product
space. -/
@[megatheorem_corollary]
theorem ckmrv_e8_lattice_le_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 8 (fun r ↦ f (r ^ 2))) {L : Submodule ℤ E} (hL : IsUnitCovolume L) :
    latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ≤ latticeEnergy (fun r ↦ f (r ^ 2)) L ∧
      ((∃ u > 0, f u ≠ 0) →
        (latticeEnergy (fun r ↦ f (r ^ 2)) L =
          latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ↔ IsIsometric L e8UnitLattice)) := by
  simpa [periodicEnergy_ofLattice, periodicCongruent_ofLattice_iff] using
    ckmrv_e8_universally_optimal_of_finrank_eq_eight hdim hf hdec
      ((isUnitDensityPeriodic_ofLattice L).mpr hL)

/-- Lattice specialization of `E₈` universal optimality on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_lattice_le {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 8 (fun r ↦ f (r ^ 2)))
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))} (hL : IsUnitCovolume L) :
    latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ≤ latticeEnergy (fun r ↦ f (r ^ 2)) L ∧
      ((∃ u > 0, f u ≠ 0) →
        (latticeEnergy (fun r ↦ f (r ^ 2)) L =
          latticeEnergy (fun r ↦ f (r ^ 2)) e8UnitLattice ↔ IsIsometric L e8UnitLattice)) :=
  ckmrv_e8_lattice_le_of_finrank_eq_eight finrank_euclideanSpace_fin hf hdec hL

/-- Lattice specialization of Leech lattice universal optimality in any `24`-dimensional real
inner product space. -/
@[megatheorem_corollary]
theorem ckmrv_leech_lattice_le_of_finrank_eq_twentyFour {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 24) {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 24 (fun r ↦ f (r ^ 2))) {L : Submodule ℤ E} (hL : IsUnitCovolume L) :
    latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ≤ latticeEnergy (fun r ↦ f (r ^ 2)) L ∧
      ((∃ u > 0, f u ≠ 0) →
        (latticeEnergy (fun r ↦ f (r ^ 2)) L =
          latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ↔
            IsIsometric L leechUnitLattice)) := by
  simpa [periodicEnergy_ofLattice, periodicCongruent_ofLattice_iff] using
    ckmrv_leech_universally_optimal_of_finrank_eq_twentyFour hdim hf hdec
      ((isUnitDensityPeriodic_ofLattice L).mpr hL)

/-- Lattice specialization of Leech lattice universal optimality on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_lattice_le {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hdec : HasRadialDecay 24 (fun r ↦ f (r ^ 2)))
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} (hL : IsUnitCovolume L) :
    latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ≤ latticeEnergy (fun r ↦ f (r ^ 2)) L ∧
      ((∃ u > 0, f u ≠ 0) →
        (latticeEnergy (fun r ↦ f (r ^ 2)) L =
          latticeEnergy (fun r ↦ f (r ^ 2)) leechUnitLattice ↔
            IsIsometric L leechUnitLattice)) :=
  ckmrv_leech_lattice_le_of_finrank_eq_twentyFour finrank_euclideanSpace_fin hf hdec hL

/-- **Minimal Periodic Gaussian Energy in Dimension `8`** (arbitrary `8`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_e8_periodic_gaussian_ge_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta e8UnitLattice t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
        latticeTheta e8UnitLattice t ↔ PeriodicCongruent P e8UnitLattice) :=
  periodic_gaussian_ge_of_finrank_eq ckmrv_e8_universally_optimal hdim hP ht

/-- **Minimal Periodic Gaussian Energy in Dimension `8`** on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_periodic_gaussian_ge
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 8))} (hP : IsUnitDensityPeriodic P)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta e8UnitLattice t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
        latticeTheta e8UnitLattice t ↔ PeriodicCongruent P e8UnitLattice) :=
  ckmrv_e8_periodic_gaussian_ge_of_finrank_eq_eight finrank_euclideanSpace_fin hP ht

/-- **Minimal Lattice Theta Function in Dimension `8`** (arbitrary `8`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_e8_latticeTheta_ge_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {L : Submodule ℤ E} (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta e8UnitLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta e8UnitLattice t ↔ IsIsometric L e8UnitLattice) :=
  latticeTheta_ge_of_finrank_eq ckmrv_e8_universally_optimal hdim hL ht

/-- **Minimal Lattice Theta Function in Dimension `8`** on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_latticeTheta_ge {L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))}
    (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta e8UnitLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta e8UnitLattice t ↔ IsIsometric L e8UnitLattice) :=
  ckmrv_e8_latticeTheta_ge_of_finrank_eq_eight finrank_euclideanSpace_fin hL ht

/-- **Minimal Periodic Gaussian Energy in Dimension `24`** (arbitrary `24`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_leech_periodic_gaussian_ge_of_finrank_eq_twentyFour {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : finrank ℝ E = 24) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta leechUnitLattice t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
        latticeTheta leechUnitLattice t ↔ PeriodicCongruent P leechUnitLattice) :=
  periodic_gaussian_ge_of_finrank_eq ckmrv_leech_universally_optimal hdim hP ht

/-- **Minimal Periodic Gaussian Energy in Dimension `24`** on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_periodic_gaussian_ge
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 24))} (hP : IsUnitDensityPeriodic P)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta leechUnitLattice t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
        latticeTheta leechUnitLattice t ↔ PeriodicCongruent P leechUnitLattice) :=
  ckmrv_leech_periodic_gaussian_ge_of_finrank_eq_twentyFour finrank_euclideanSpace_fin hP ht

/-- **Minimal Lattice Theta Function in Dimension `24`** (arbitrary `24`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_leech_latticeTheta_ge_of_finrank_eq_twentyFour {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 24) {L : Submodule ℤ E} (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta leechUnitLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta leechUnitLattice t ↔ IsIsometric L leechUnitLattice) :=
  latticeTheta_ge_of_finrank_eq ckmrv_leech_universally_optimal hdim hL ht

/-- **Minimal Lattice Theta Function in Dimension `24`** on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_latticeTheta_ge {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}
    (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta leechUnitLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta leechUnitLattice t ↔ IsIsometric L leechUnitLattice) :=
  ckmrv_leech_latticeTheta_ge_of_finrank_eq_twentyFour finrank_euclideanSpace_fin hL ht

/-- **Minimal Periodic Epstein Zeta Function in Dimension `8`** (arbitrary `8`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_e8_periodicEpsteinZeta_ge_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    {s : ℝ} (hs : 8 < s) :
    epsteinZeta e8UnitLattice s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta e8UnitLattice s ↔
        PeriodicCongruent P e8UnitLattice) :=
  periodicEpsteinZeta_ge_of_finrank_eq ckmrv_e8_universally_optimal hdim hP (by exact_mod_cast hs)

/-- **Minimal Periodic Epstein Zeta Function in Dimension `8`** on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_periodicEpsteinZeta_ge
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 8))} (hP : IsUnitDensityPeriodic P)
    {s : ℝ} (hs : 8 < s) :
    epsteinZeta e8UnitLattice s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta e8UnitLattice s ↔
        PeriodicCongruent P e8UnitLattice) :=
  ckmrv_e8_periodicEpsteinZeta_ge_of_finrank_eq_eight finrank_euclideanSpace_fin hP hs

/-- **Minimal Lattice Epstein Zeta Function in Dimension `8`** (arbitrary `8`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_e8_epsteinZeta_ge_of_finrank_eq_eight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 8) {L : Submodule ℤ E} (hL : IsUnitCovolume L) {s : ℝ} (hs : 8 < s) :
    epsteinZeta e8UnitLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta e8UnitLattice s ↔ IsIsometric L e8UnitLattice) :=
  epsteinZeta_ge_of_finrank_eq ckmrv_e8_universally_optimal hdim hL (by exact_mod_cast hs)

/-- **Minimal Lattice Epstein Zeta Function in Dimension `8`** on `EuclideanSpace ℝ (Fin 8)`. -/
@[megatheorem_corollary]
theorem ckmrv_e8_epsteinZeta_ge {L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))}
    (hL : IsUnitCovolume L) {s : ℝ} (hs : 8 < s) :
    epsteinZeta e8UnitLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta e8UnitLattice s ↔ IsIsometric L e8UnitLattice) :=
  ckmrv_e8_epsteinZeta_ge_of_finrank_eq_eight finrank_euclideanSpace_fin hL hs

/-- **Minimal Periodic Epstein Zeta Function in Dimension `24`** (arbitrary `24`-dimensional
`E`). -/
@[megatheorem_corollary]
theorem ckmrv_leech_periodicEpsteinZeta_ge_of_finrank_eq_twentyFour {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : finrank ℝ E = 24) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    {s : ℝ} (hs : 24 < s) :
    epsteinZeta leechUnitLattice s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta leechUnitLattice s ↔
        PeriodicCongruent P leechUnitLattice) :=
  periodicEpsteinZeta_ge_of_finrank_eq ckmrv_leech_universally_optimal hdim hP
    (by exact_mod_cast hs)

/-- **Minimal Periodic Epstein Zeta Function in Dimension `24`** on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_periodicEpsteinZeta_ge
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 24))} (hP : IsUnitDensityPeriodic P)
    {s : ℝ} (hs : 24 < s) :
    epsteinZeta leechUnitLattice s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta leechUnitLattice s ↔
        PeriodicCongruent P leechUnitLattice) :=
  ckmrv_leech_periodicEpsteinZeta_ge_of_finrank_eq_twentyFour finrank_euclideanSpace_fin hP hs

/-- **Minimal Lattice Epstein Zeta Function in Dimension `24`** (arbitrary `24`-dimensional `E`). -/
@[megatheorem_corollary]
theorem ckmrv_leech_epsteinZeta_ge_of_finrank_eq_twentyFour {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 24) {L : Submodule ℤ E} (hL : IsUnitCovolume L) {s : ℝ} (hs : 24 < s) :
    epsteinZeta leechUnitLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta leechUnitLattice s ↔ IsIsometric L leechUnitLattice) :=
  epsteinZeta_ge_of_finrank_eq ckmrv_leech_universally_optimal hdim hL (by exact_mod_cast hs)

/-- **Minimal Lattice Epstein Zeta Function in Dimension `24`** on `EuclideanSpace ℝ (Fin 24)`. -/
@[megatheorem_corollary]
theorem ckmrv_leech_epsteinZeta_ge {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}
    (hL : IsUnitCovolume L) {s : ℝ} (hs : 24 < s) :
    epsteinZeta leechUnitLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta leechUnitLattice s ↔ IsIsometric L leechUnitLattice) :=
  ckmrv_leech_epsteinZeta_ge_of_finrank_eq_twentyFour finrank_euclideanSpace_fin hL hs

end Consequences

end ZLattice

/-! ### Hypothesis-Sharpness Witnesses for Super-Extremal Gaussian Optimality -/

namespace PaperLib.EpsteinZeta

open _root_.ZLattice _root_.PaperLib.ZLattice

section SuperExtremalSharpness

private lemma finrank_e8Cubed_eq :
    finrank ℤ (TauCeti.IntegralLattice.e8PowLattice 3) = 24 := by
  simpa using TauCeti.IntegralLattice.finrank_e8PowLattice 3

private noncomputable def e8CubedRealModelEquiv :
    EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ]
      (TauCeti.IntegralLattice.e8PowLattice 3).RealModelSpace
        (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3) :=
  ((stdOrthonormalBasis ℝ ((TauCeti.IntegralLattice.e8PowLattice 3).RealModelSpace
    (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3))).reindex
    (finCongr (TauCeti.IntegralLattice.RealModelSpace.finrank_eq.trans
      finrank_e8Cubed_eq))).repr.symm

/-- Canonical unit-covolume model of the orthogonal sum `E₈³` in `EuclideanSpace ℝ (Fin 24)`,
serving as a standard-Lean-axioms sharpness witness showing that the minimum-norm threshold
`(d + 8) / 8 ≤ ‖q‖ ^ 2` cannot be omitted in
`PaperLib.EpsteinZeta.even_unimodular_superextremal_gaussian_universally_optimal`. -/
noncomputable def e8CubedUnitLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  ZLattice.comap ℝ
    ((TauCeti.IntegralLattice.e8PowLattice 3).realModel
      (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3))
    e8CubedRealModelEquiv.toLinearEquiv.toLinearMap

private lemma isIsometric_e8CubedUnitLattice_realModel :
    IsIsometric e8CubedUnitLattice
      ((TauCeti.IntegralLattice.e8PowLattice 3).realModel
        (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3)) :=
  isIsometric_comap_self _ _

instance instDiscreteTopologyE8CubedUnitLattice : DiscreteTopology e8CubedUnitLattice :=
  isIsometric_e8CubedUnitLattice_realModel.symm.discreteTopology

instance instIsZLatticeE8CubedUnitLattice : IsZLattice ℝ e8CubedUnitLattice :=
  isIsometric_e8CubedUnitLattice_realModel.symm.isZLattice

/-- `PaperLib.EpsteinZeta.e8CubedUnitLattice` is an even Euclidean lattice. -/
theorem isEven_e8CubedUnitLattice : IsEven e8CubedUnitLattice :=
  isIsometric_e8CubedUnitLattice_realModel.isEven_iff.mpr
    (((TauCeti.IntegralLattice.e8PowLattice 3).isEven_realModel_iff
      (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3)).mpr
      (TauCeti.IntegralLattice.isEven_e8PowLattice 3))

/-- `PaperLib.EpsteinZeta.e8CubedUnitLattice` is unimodular. -/
theorem isUnimodular_e8CubedUnitLattice : IsUnimodular e8CubedUnitLattice :=
  isIsometric_e8CubedUnitLattice_realModel.isUnimodular_iff.mpr
    (((TauCeti.IntegralLattice.e8PowLattice 3).isUnimodular_realModel_iff
      (TauCeti.IntegralLattice.isPosDef_e8PowLattice 3)).mpr
      (TauCeti.IntegralLattice.isUnimodular_e8PowLattice 3))

/-- **Minimum-norm sharpness (`d = 24`, standard Lean axioms)**: `e8CubedUnitLattice` contains a
nonzero vector of squared norm `2 < 4 = (24 + 8) / 8`. -/
theorem exists_norm_sq_eq_two_e8CubedUnitLattice :
    ∃ q ∈ e8CubedUnitLattice, q ≠ 0 ∧ ‖q‖ ^ 2 = 2 := by
  let M := TauCeti.IntegralLattice.e8PowLattice 3
  let hM := TauCeti.IntegralLattice.isPosDef_e8PowLattice 3
  have hne : (M.vectorsOfNorm 2).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop := TauCeti.IntegralLattice.span_vectorsOfNorm_two_e8PowLattice 3
    rw [hemp, Submodule.span_empty] at htop
    have hbot : finrank ℤ M = 0 := by
      have _ : Subsingleton (⊤ : Submodule ℤ M.carrier) :=
        Submodule.subsingleton_iff_eq_bot.mpr htop.symm
      have _ : Subsingleton M.carrier :=
        ⟨fun a b ↦ congr_arg Subtype.val (Subsingleton.elim (⟨a, trivial⟩ : (⊤ : Submodule ℤ _))
          ⟨b, trivial⟩)⟩
      exact Module.finrank_zero_of_subsingleton
    exact absurd (hbot.symm.trans finrank_e8Cubed_eq) (by norm_num)
  obtain ⟨v, hv⟩ := hne
  rw [TauCeti.IntegralLattice.mem_vectorsOfNorm, TauCeti.IntegralLattice.norm_apply] at hv
  let x := M.realModelMap hM (v : Fin (8 * 3) → ℚ)
  have hx_mem : x ∈ M.realModel hM := (M.mem_realModel_iff hM).mpr ⟨v, v.2, rfl⟩
  have hx_sq : ‖x‖ ^ 2 = 2 := by
    rw [M.norm_sq_realModelMap hM (v : Fin (8 * 3) → ℚ), TauCeti.IntegralLattice.norm_apply, hv]
    norm_num
  refine ⟨e8CubedRealModelEquiv.symm x, ?_, ?_, ?_⟩
  · change e8CubedRealModelEquiv (e8CubedRealModelEquiv.symm x) ∈ M.realModel hM
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · intro h0
    have hx0 : x = 0 := by simpa using congr_arg e8CubedRealModelEquiv h0
    rw [hx0, norm_zero] at hx_sq; norm_num at hx_sq
  · rwa [e8CubedRealModelEquiv.symm.norm_map]

private lemma exists_latticeTheta_lt_of_min_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [DiscreteTopology L₂]
    {c₁ c₂ : ℝ} (hc : c₂ < c₁)
    (hL₁ : ∀ q ∈ L₁, q ≠ 0 → c₁ ≤ ‖q‖ ^ 2)
    (hL₂ : ∃ q ∈ L₂, q ≠ 0 ∧ ‖q‖ ^ 2 ≤ c₂) :
    ∃ t > (0 : ℝ), latticeTheta L₁ t < latticeTheta L₂ t := by
  obtain ⟨q₀, hq₀, hq₀_ne, hq₀_le⟩ := hL₂
  have hCpos : 0 < latticeTheta L₁ 1 := by linarith [one_le_latticeTheta L₁ one_pos]
  let t : ℝ := max 2 ((Real.log (Real.exp (Real.pi * c₁) * latticeTheta L₁ 1) + 1) /
    (Real.pi * (c₁ - c₂)))
  have ht2 : (2 : ℝ) ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have ht_sub : 0 < t - 1 := by linarith
  refine ⟨t, ht_pos, ?_⟩
  rw [latticeTheta_eq_one_add_latticeEnergy L₁ ht_pos,
    latticeTheta_eq_one_add_latticeEnergy L₂ ht_pos]
  have h1 : latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L₁ ≤
      Real.exp (-Real.pi * c₁ * (t - 1)) * latticeTheta L₁ 1 := by
    rw [latticeEnergy_def]
    have hterm : ∀ q : {q : L₁ // q ≠ 0},
        Real.exp (-Real.pi * ‖(q.1 : E)‖ ^ 2 * t) ≤
          Real.exp (-Real.pi * c₁ * (t - 1)) * Real.exp (-Real.pi * ‖(q.1 : E)‖ ^ 2 * 1) := by
      intro q
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hqmin := hL₁ q.1 q.1.2 (fun h ↦ q.2 (Subtype.ext h))
      have hpi : 0 ≤ Real.pi * (t - 1) := mul_nonneg Real.pi_pos.le ht_sub.le
      nlinarith
    calc ∑' q : {q : L₁ // q ≠ 0}, Real.exp (-Real.pi * ‖(q.1 : E)‖ ^ 2 * t)
        ≤ ∑' q : {q : L₁ // q ≠ 0},
            Real.exp (-Real.pi * c₁ * (t - 1)) * Real.exp (-Real.pi * ‖(q.1 : E)‖ ^ 2 * 1) :=
          Summable.tsum_le_tsum hterm ((summable_latticeTheta L₁ ht_pos).subtype _)
            (((summable_latticeTheta L₁ one_pos).subtype _).mul_left _)
      _ = Real.exp (-Real.pi * c₁ * (t - 1)) *
            latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * 1)) L₁ := by
          rw [tsum_mul_left, latticeEnergy_def]
      _ ≤ Real.exp (-Real.pi * c₁ * (t - 1)) * latticeTheta L₁ 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [latticeTheta_eq_one_add_latticeEnergy L₁ one_pos]; linarith
  have h2 : Real.exp (-Real.pi * c₂ * t) ≤
      latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L₂ := by
    rw [latticeEnergy_def]
    have hq₀' : (⟨q₀, hq₀⟩ : L₂) ≠ 0 := by intro h; exact hq₀_ne (congr_arg Subtype.val h)
    have hpi_t : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht_pos.le
    calc Real.exp (-Real.pi * c₂ * t)
        ≤ Real.exp (-Real.pi * ‖q₀‖ ^ 2 * t) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∑' q : {q : L₂ // q ≠ 0}, Real.exp (-Real.pi * ‖(q.1 : E)‖ ^ 2 * t) :=
          Summable.le_tsum ((summable_latticeTheta L₂ ht_pos).subtype _) ⟨⟨q₀, hq₀⟩, hq₀'⟩
            (fun _ _ ↦ (Real.exp_pos _).le)
  have hstrict : Real.exp (-Real.pi * c₁ * (t - 1)) * latticeTheta L₁ 1 <
      Real.exp (-Real.pi * c₂ * t) := by
    have hden : 0 < Real.pi * (c₁ - c₂) := mul_pos Real.pi_pos (sub_pos.mpr hc)
    have ht_log : Real.log (Real.exp (Real.pi * c₁) * latticeTheta L₁ 1) <
        Real.pi * (c₁ - c₂) * t := by
      have hge := le_max_right (2 : ℝ)
        ((Real.log (Real.exp (Real.pi * c₁) * latticeTheta L₁ 1) + 1) / (Real.pi * (c₁ - c₂)))
      linarith [(div_le_iff₀ hden).mp hge]
    have hexp_lt : Real.exp (Real.pi * c₁) * latticeTheta L₁ 1 <
        Real.exp (Real.pi * (c₁ - c₂) * t) := by
      rw [← Real.exp_log (mul_pos (Real.exp_pos _) hCpos)]
      exact Real.exp_lt_exp.mpr ht_log
    have hmul_lt := mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos (-Real.pi * c₁ * t))
    have hlhs : Real.exp (-Real.pi * c₁ * t) * (Real.exp (Real.pi * c₁) * latticeTheta L₁ 1) =
        Real.exp (-Real.pi * c₁ * (t - 1)) * latticeTheta L₁ 1 := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrhs : Real.exp (-Real.pi * c₁ * t) * Real.exp (Real.pi * (c₁ - c₂) * t) =
        Real.exp (-Real.pi * c₂ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  linarith

/-- **Minimum-norm sharpness (`d = 24`, standard Lean axioms)**: although `e8CubedUnitLattice` is
even and unimodular in `ℝ²⁴`, dropping the super-extremal minimum-norm condition `4 ≤ ‖q‖ ^ 2`
breaks Gaussian optimality: there exists `t > 0` with
`latticeTheta leechUnitLattice t < latticeTheta e8CubedUnitLattice t`. -/
theorem exists_latticeTheta_leechUnitLattice_lt_e8CubedUnitLattice :
    ∃ t > (0 : ℝ), latticeTheta leechUnitLattice t < latticeTheta e8CubedUnitLattice t := by
  obtain ⟨q, hq, hq0, hnorm⟩ := exists_norm_sq_eq_two_e8CubedUnitLattice
  exact exists_latticeTheta_lt_of_min_norm_sq (c₁ := 4) (c₂ := 2) (by norm_num)
    (fun _ hx hx0 ↦ four_le_norm_sq_of_mem_leechUnitLattice hx hx0) ⟨q, hq, hq0, hnorm.le⟩

/-- **Evenness sharpness (`d = 8`, standard Lean axioms)**: `stdUnitLattice 8` is unimodular but
not even, and fails Gaussian optimality relative to `e8UnitLattice`: there exists `t > 0` with
`latticeTheta e8UnitLattice t < latticeTheta (stdUnitLattice 8) t`. -/
theorem exists_latticeTheta_e8UnitLattice_lt_stdUnitLattice :
    ∃ t > (0 : ℝ), latticeTheta e8UnitLattice t < latticeTheta (stdUnitLattice 8) t := by
  obtain ⟨v, hv, hv0, hv_eq⟩ := exists_mem_stdUnitLattice_norm_sq_eq_one (d := 8) (by norm_num)
  exact exists_latticeTheta_lt_of_min_norm_sq (c₁ := 2) (c₂ := 1) (by norm_num)
    (fun _ hx hx0 ↦ two_le_norm_sq_of_mem_e8UnitLattice hx hx0) ⟨v, hv, hv0, hv_eq.le⟩

end SuperExtremalSharpness

end PaperLib.EpsteinZeta

end
