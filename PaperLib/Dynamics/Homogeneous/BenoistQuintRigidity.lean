module

public import PaperLib.Dynamics.Homogeneous.SanovTorusAction
public import PaperLib.Dynamics.Homogeneous.SanovZariskiDensity
public import PaperLib.Dynamics.Homogeneous.StationaryRandomWalk
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HomogeneousOrbit
public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Dynamics.Homogeneous.AffineSpecialLinear
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Real.Irrational

/-!
# Benoist–Quint Stiffness and Sanov Torus Orbit Dichotomy

This module formulates the general Benoist–Quint stationary-measure and orbit-closure stiffness
pillar for Zariski-dense $\mathrm{SL}_d(\mathbb{R})$-driven random walks on finite-volume
homogeneous spaces $G / \Lambda$ of connected finite-dimensional smooth real Lie groups, derives
both the $\mathrm{SL}_d(\mathbb{R})/\Lambda$ homogeneous stiffness theorem and the
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ torus stiffness theorem as formal corollaries, proves
base-case, sharpness, and non-vacuity results strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and establishes the exact finite/dense orbit dichotomy for
Sanov's thin subgroup on $\mathbb{T}^2$:

1. **Base, sharpness, and non-vacuity witnesses** (strictly under standard Lean axioms
   `propext`, `Classical.choice`, `Quot.sound`):
   - `infinite_fin_addCircle`: infinitude of $\mathbb{T}^d$ for $d \ge 1$;
   - `addHaarProbMeasure_singleton_fin_addCircle`: non-atomicity of Haar measure on $\mathbb{T}^d$;
   - `isErgodicStationaryMeasure_dirac_of_fixed`: every Dirac mass at a $G$-fixed point is an
     extremal ergodic $\mu$-stationary Borel probability measure;
   - `benoistQuint_lieGroup_stiffness_trivialHom`: unconditional base case of
     `benoistQuint_lieGroup_stiffness` for the trivial homomorphism $\rho = 1$;
   - `exists_stationary_not_homogeneous_dirac_one`: sharpness witness showing ergodicity cannot
     be omitted from `benoistQuint_lieGroup_stiffness`;
   - `isErgodicStationaryMeasure_thinSanov_dirac_zero`: sharpness witness showing $\delta_0$ on
     $\mathbb{T}^2$ is ergodic stationary for the symmetric 4-step Sanov walk;
   - `thinSanovStationaryWalk`: non-vacuity witness for `StationaryRandomWalk` pairing the
     symmetric Sanov walk with normalized Haar measure on $\mathbb{T}^2$.
2. **General Benoist–Quint Lie-group stiffness pillar and corollaries**:
   - `benoistQuint_lieGroup_stiffness`: stationary-measure and orbit-closure stiffness for
     $\rho_* \mu_0$ on $G / \Lambda$ for any connected finite-dimensional smooth real Lie group
     $G$, finite-covolume measure lattice $\Lambda \le G$, and continuous homomorphism
     $\rho : \mathrm{SL}_d(\mathbb{R}) \to G$ ($d \ge 2$);
   - `benoistQuint_homogeneous_stiffness`: corollary for $G = \mathrm{SL}_d(\mathbb{R})$ and
     $\rho = \mathrm{id}$;
   - `benoistQuint_torus_stiffness`: corollary via $G = \mathrm{ASL}_d(\mathbb{R}) =
     \mathrm{SL}_d(\mathbb{R}) \ltimes \mathbb{R}^d$, $\Lambda = \mathrm{ASL}_d(\mathbb{Z})$, and
     the closed equivariant torus fiber $\mathbb{T}^d \hookrightarrow G / \Lambda$.
3. **Sanov torus dichotomy**:
   - `benoistQuint_thinSanov_torus_dichotomy`: exact finite/dense orbit dichotomy on $\mathbb{T}^2$
     for `thinSanovSubgroup` and uniqueness of the non-atomic ergodic stationary Haar measure for
     `thinSanovStepMeasure`.

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.thinSanovStationaryWalk`

## Main results

- `PaperLib.Dynamics.BenoistQuint.infinite_fin_addCircle`
- `PaperLib.Dynamics.BenoistQuint.addHaarProbMeasure_singleton_fin_addCircle`
- `PaperLib.Dynamics.BenoistQuint.isErgodicStationaryMeasure_dirac_of_fixed`
- `PaperLib.Dynamics.BenoistQuint.benoistQuint_lieGroup_stiffness_trivialHom`
- `PaperLib.Dynamics.BenoistQuint.exists_stationary_not_homogeneous_dirac_one`
- `PaperLib.Dynamics.BenoistQuint.isErgodicStationaryMeasure_thinSanov_dirac_zero`
- `PaperLib.Dynamics.BenoistQuint.dirac_zero_ne_addHaarProbMeasure_torus`
- `PaperLib.Dynamics.BenoistQuint.stepMeasure_thinSanovStationaryWalk`
- `PaperLib.Dynamics.BenoistQuint.stationaryMeasure_thinSanovStationaryWalk`
- `PaperLib.Dynamics.BenoistQuint.benoistQuint_lieGroup_stiffness`
- `PaperLib.Dynamics.BenoistQuint.benoistQuint_homogeneous_stiffness`
- `PaperLib.Dynamics.BenoistQuint.benoistQuint_torus_stiffness`
- `PaperLib.Dynamics.BenoistQuint.benoistQuint_thinSanov_torus_dichotomy`

## References

* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162, Theorems 1.1, 1.3, and Corollary 1.4.
  DOI: `10.4007/annals.2011.174.2.8`, MR2831114, Zbl 1236.37005.
* Y. Benoist and J.-F. Quint, *Stationary measures and invariant subsets of homogeneous spaces
  (III)*, Ann. of Math. (2) 178 (2013), no. 3, 1017–1059, Theorems 1.1 and 1.3.
  DOI: `10.4007/annals.2013.178.3.5`, MR3092475, Zbl 1295.37004.
* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), vol. 62, Springer, Cham, 2016, ISBN 978-3-319-47719-0.
  DOI: `10.1007/978-3-319-47721-3`.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal Manifold NNReal Pointwise PaperLib.Dynamics.BenoistQuint

namespace PaperLib.Dynamics.BenoistQuint

/-! ### 1. Standard-Axioms Torus Infinitude, Fixed-Point Ergodicity, and Sharpness Witnesses -/

section StandardWitnesses

/-- For every dimension `d ≥ 1`, the torus `Fin d → AddCircle (1 : ℝ)` is infinite. -/
theorem infinite_fin_addCircle {d : ℕ} (hd : 1 ≤ d) :
    Infinite (Fin d → AddCircle (1 : ℝ)) := by
  let f : ℕ → AddCircle (1 : ℝ) :=
    fun n ↦ (((1 / (n + 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hm_mem : 1 / (m + 2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]
      linarith
    have hn_mem : 1 / (n + 2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]
      linarith
    have heq : 1 / (m + 2 : ℝ) = 1 / (n + 2 : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hm_mem hn_mem).mp hmn
    rw [one_div, one_div, _root_.inv_inj] at heq
    exact Nat.cast_injective (R := ℝ) (add_right_cancel heq)
  have : Infinite (AddCircle (1 : ℝ)) := Infinite.of_injective f hf_inj
  let i₀ : Fin d := ⟨0, by omega⟩
  exact Infinite.of_injective (Function.const (Fin d))
    fun u v huv ↦ congrFun huv i₀

/-- For every dimension `d ≥ 1`, the normalized Haar probability measure on
`Fin d → AddCircle (1 : ℝ)` is atomless (`μ {x} = 0` for every point `x`). -/
theorem addHaarProbMeasure_singleton_fin_addCircle {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → AddCircle (1 : ℝ)) :
    Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ)) {x} = 0 := by
  let μ := Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ))
  have : Infinite (Fin d → AddCircle (1 : ℝ)) := infinite_fin_addCircle hd
  by_contra hne
  have hlt : μ {x} < ⊤ := measure_lt_top μ {x}
  have hr_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne hlt.ne
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ {x}).toReal)
  let ι : ℕ ↪ (Fin d → AddCircle (1 : ℝ)) := Infinite.natEmbedding _
  let S : Finset (Fin d → AddCircle (1 : ℝ)) := (Finset.range n).image ι
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_range]
  have hsum : μ (S : Set (Fin d → AddCircle (1 : ℝ))) = ∑ y ∈ S, μ {y} := by
    have hset : (S : Set (Fin d → AddCircle (1 : ℝ))) = ⋃ y ∈ S, {y} := by
      ext z
      simp
    rw [hset]
    refine measure_biUnion_finset (fun y _ z _ hyz ↦ disjoint_singleton.mpr hyz)
      fun y _ ↦ measurableSet_singleton y
  have hconst : ∀ y ∈ S, μ {y} = μ {x} := fun y _ ↦
    (Measure.addHaar_singleton μ y).trans (Measure.addHaar_singleton μ x).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hle : (n : ℝ≥0∞) * μ {x} ≤ 1 := by
    rw [← hsum]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hle_real : (n : ℝ) * (μ {x}).toReal ≤ 1 := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hlt_real : 1 < (n : ℝ) * (μ {x}).toReal := (div_lt_iff₀ hr_pos).mp hn
  linarith

/-- Every Dirac mass `Measure.dirac x₀` supported at a `G`-fixed point `x₀ : X` is an extremal
`μ`-ergodic stationary Borel probability measure for any probability measure `μ` on `G`. -/
theorem isErgodicStationaryMeasure_dirac_of_fixed {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X] [MeasurableSMul₂ G X]
    (μ : Measure G) [IsProbabilityMeasure μ] (x₀ : X) (hx₀ : ∀ g : G, g • x₀ = x₀) :
    IsErgodicStationaryMeasure μ (Measure.dirac x₀) := by
  rw [isErgodicStationaryMeasure_iff]
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, ?_⟩
  · rw [ProbabilityTheory.isActionStationary_iff]
    ext s hs
    rw [actionConv_apply μ (Measure.dirac x₀) hs]
    have hcongr : (fun g : G ↦ (Measure.dirac x₀) ((g • ·) ⁻¹' s)) =
        fun _ ↦ Measure.dirac x₀ s := by
      funext g
      rw [Measure.dirac_apply' _ (hs.preimage (measurable_const_smul g)),
        Measure.dirac_apply' _ hs]
      by_cases hx : x₀ ∈ s
      · rw [Set.indicator_of_mem (by simpa [hx₀ g] using hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (by simpa [hx₀ g] using hx), Set.indicator_of_notMem hx]
    rw [hcongr]
    simp
  · intro ν₁ ν₂ t hprob₁ hprob₂ _ _ ht0 ht1 hcomb
    have hx₀_meas : MeasurableSet ({x₀} : Set X) := measurableSet_singleton x₀
    have hcompl : Measure.dirac x₀ ({x₀} : Set X)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hx₀_meas.compl]
      simp
    have heval := congrArg (fun m : Measure X ↦ m ({x₀} : Set X)ᶜ) hcomb
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, hcompl] at heval
    have ht_ne : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
    have ht1_ne : ENNReal.ofReal (1 - t) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne'
    have hzero_sum := eq_comm.mp heval
    rw [add_eq_zero, mul_eq_zero, mul_eq_zero] at hzero_sum
    have hν₁_compl : ν₁ ({x₀} : Set X)ᶜ = 0 := hzero_sum.1.resolve_left ht_ne
    have hν₂_compl : ν₂ ({x₀} : Set X)ᶜ = 0 := hzero_sum.2.resolve_left ht1_ne
    have hdirac_of_compl : ∀ (η : Measure X), IsProbabilityMeasure η →
        η ({x₀} : Set X)ᶜ = 0 → η = Measure.dirac x₀ := by
      intro η hprobη hη_compl
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases hx : x₀ ∈ s
      · have hsc : η sᶜ = 0 :=
          measure_mono_null (fun _ hy ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
            rintro rfl
            exact hy hx) hη_compl
        have huniv : η s + η sᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self]
          exact @measure_univ X _ η hprobη
        rw [hsc, add_zero] at huniv
        simp [hx, huniv]
      · have hs0 : η s = 0 :=
          measure_mono_null (fun _ hy ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
            rintro rfl
            exact hx hy) hη_compl
        simp [hx, hs0]
    exact ⟨hdirac_of_compl ν₁ hprob₁ hν₁_compl,
      hdirac_of_compl ν₂ hprob₂ hν₂_compl⟩

private lemma support_dirac_eq_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    (Measure.dirac x₀).support = {x₀} := by
  ext y
  rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hy
    have hpos := h ({x₀}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hy)
    rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl] at hpos
    simp at hpos
  · rintro rfl U hU
    have hmem : y ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
    have hpos : (0 : ℝ≥0∞) < Measure.dirac y (interior U) := by
      rw [Measure.dirac_apply' _ isOpen_interior.measurableSet, Set.indicator_of_mem hmem]
      exact zero_lt_one
    exact hpos.trans_le (measure_mono interior_subset)

/-- **Standard-axioms base case for `benoistQuint_lieGroup_stiffness` (`ρ = 1`)**: when the
homomorphism `ρ : SL_d(ℝ) →* G` is trivial, the pushforward step measure is `δ₁` with
support subgroup `⊥`, every `δ₁`-ergodic stationary Borel probability measure on a
Hausdorff second-countable quotient `G ⧸ Λ` is a Dirac mass `δ_{gΛ}` (`L = ⊥`), and every
`⊥`-orbit closure is the singleton `{x}` supporting `δ_x`. -/
theorem benoistQuint_lieGroup_stiffness_trivialHom
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Λ : Subgroup G) [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    [T2Space (G ⧸ Λ)] [SecondCountableTopology (G ⧸ Λ)]
    {d : ℕ} [MeasurableSpace (SpecialLinearGroup (Fin d) ℝ)]
    (μ₀ : Measure (SpecialLinearGroup (Fin d) ℝ)) [IsProbabilityMeasure μ₀] :
    (∀ ν : Measure (G ⧸ Λ),
      IsErgodicStationaryMeasure
        (Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀) ν →
      ∃ (L : Subgroup G) (g : G),
        supportSubgroup (Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀) ≤ L ∧
        IsClosed (L : Set G) ∧
        IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Λ)) ∧
        ∃ (μL : @Measure (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g)
            (borel (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g))),
          @IsProbabilityMeasure _ (borel _) μL ∧
          @SMulInvariantMeasure L
            (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g) _ (borel _) μL ∧
          @Measure.map _ _ (borel _) _ (Dynamics.homogeneousOrbitMap L Λ g) μL = ν ∧
          ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Λ)) ∧
    (∀ x : G ⧸ Λ, ∃ (L : Subgroup G) (νL : Measure (G ⧸ Λ)),
      supportSubgroup (Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀) ≤ L ∧
      IsClosed (L : Set G) ∧
      closure (MulAction.orbit
        (supportSubgroup (Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀)) x) =
        MulAction.orbit L x ∧
      IsProbabilityMeasure νL ∧
      SMulInvariantMeasure L (G ⧸ Λ) νL ∧
      νL.support = MulAction.orbit L x) := by
  have hmap1 :
      Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀ = Measure.dirac (1 : G) := by
    change Measure.map (fun _ : SpecialLinearGroup (Fin d) ℝ ↦ (1 : G)) μ₀ = Measure.dirac 1
    rw [Measure.map_const, measure_univ, one_smul]
  have hsupp_bot :
      supportSubgroup (Measure.map (1 : SpecialLinearGroup (Fin d) ℝ →* G) μ₀) = ⊥ := by
    refine le_antisymm (supportSubgroup_le.mpr ?_) bot_le
    rw [hmap1, support_dirac_eq_singleton]
    exact Set.singleton_subset_iff.mpr (Subgroup.one_mem ⊥)
  have horb_bot : ∀ x : G ⧸ Λ, MulAction.orbit (⊥ : Subgroup G) x = {x} := fun x ↦ by
    ext y
    simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      have hg1 : g = 1 := Subgroup.mem_bot.mp hg
      subst hg1
      exact one_smul G x
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have hbot_inv :
      ∀ (m : Measure (G ⧸ Λ)), SMulInvariantMeasure (⊥ : Subgroup G) (G ⧸ Λ) m :=
    fun m ↦ ⟨fun ⟨g, hg⟩ s _ ↦ by
      have hg1 : (⟨g, hg⟩ : (⊥ : Subgroup G)) = 1 := Subtype.ext (Subgroup.mem_bot.mp hg)
      rw [hg1]
      have hpre : ((1 : (⊥ : Subgroup G)) • ·) ⁻¹' s = s := by ext x; simp
      rw [hpre]⟩
  have hbot_closed : IsClosed ((⊥ : Subgroup G) : Set G) := by
    have : ((⊥ : Subgroup G) : Set G) = {1} := by ext g; simp
    rw [this]; exact isClosed_singleton
  refine ⟨?_, ?_⟩
  · intro ν hstat
    rw [hmap1] at hstat
    have hprob : IsProbabilityMeasure ν := hstat.isProbabilityMeasure
    obtain ⟨x₀, hx₀_supp⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
    have hopen_one : ∀ U : Set (G ⧸ Λ), IsOpen U → x₀ ∈ U → ν U = 1 := by
      intro U hU_open hx₀U
      have hU_meas : MeasurableSet U := hU_open.measurableSet
      have hpos : 0 < ν U :=
        (Measure.mem_support_iff_forall x₀).mp hx₀_supp U (hU_open.mem_nhds hx₀U)
      have hle1 : ν U ≤ 1 := (measure_mono (Set.subset_univ U)).trans_eq measure_univ
      by_contra hne1
      have hlt1 : ν U < 1 := lt_of_le_of_ne hle1 hne1
      have hcompl_pos : 0 < ν Uᶜ := by
        have hsum : ν U + ν Uᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hU_meas.compl, Set.union_compl_self,
            measure_univ]
        by_contra h0
        have hc0 : ν Uᶜ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        rw [hc0, add_zero] at hsum
        exact hne1 hsum
      let t : ℝ := (ν U).toReal
      have hU_ne_top : ν U ≠ ⊤ := (lt_of_lt_of_le hlt1 le_top).ne
      have ht0 : 0 < t := ENNReal.toReal_pos hpos.ne' hU_ne_top
      have ht1 : t < 1 := by
        have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
        simpa [t] using this
      have hofReal_t : ENNReal.ofReal t = ν U := ENNReal.ofReal_toReal hU_ne_top
      have hofReal_1t : ENNReal.ofReal (1 - t) = ν Uᶜ := by
        have hsum : ν U + ν Uᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hU_meas.compl, Set.union_compl_self,
            measure_univ]
        have hsum_r : t + (ν Uᶜ).toReal = 1 := by
          have := congrArg ENNReal.toReal hsum
          rw [ENNReal.toReal_add hU_ne_top (measure_ne_top ν Uᶜ), ENNReal.toReal_one] at this
          exact this
        rw [show 1 - t = (ν Uᶜ).toReal by linarith,
          ENNReal.ofReal_toReal (measure_ne_top ν Uᶜ)]
      let ν₁ : Measure (G ⧸ Λ) := (ν U)⁻¹ • ν.restrict U
      let ν₂ : Measure (G ⧸ Λ) := (ν Uᶜ)⁻¹ • ν.restrict Uᶜ
      have hprob₁ : IsProbabilityMeasure ν₁ := ⟨by
        simp [ν₁, ENNReal.inv_mul_cancel hpos.ne' hU_ne_top]⟩
      have hprob₂ : IsProbabilityMeasure ν₂ := ⟨by
        simp [ν₂, ENNReal.inv_mul_cancel hcompl_pos.ne' (measure_ne_top ν Uᶜ)]⟩
      have hstat₁ : ProbabilityTheory.IsActionStationary (Measure.dirac (1 : G)) ν₁ := by
        rw [ProbabilityTheory.isActionStationary_iff]; exact actionConv_dirac_one ν₁
      have hstat₂ : ProbabilityTheory.IsActionStationary (Measure.dirac (1 : G)) ν₂ := by
        rw [ProbabilityTheory.isActionStationary_iff]; exact actionConv_dirac_one ν₂
      have hcomb : ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ := by
        ext s hs
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, ν₁, ν₂,
          hofReal_t, hofReal_1t]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hU_ne_top, one_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hcompl_pos.ne' (measure_ne_top ν Uᶜ), one_mul,
          Measure.restrict_apply hs, Measure.restrict_apply hs,
          ← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
            disjoint_compl_right) (hs.inter hU_meas.compl),
          ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      have hν₁_eq : ν₁ = ν :=
        ((isErgodicStationaryMeasure_iff.mp hstat).2.2
          ν₁ ν₂ t hprob₁ hprob₂ hstat₁ hstat₂ ht0 ht1 hcomb).1
      have hzero : ν Uᶜ = 0 := by
        rw [← hν₁_eq]
        simp [ν₁, Measure.restrict_apply hU_meas.compl]
      exact hcompl_pos.ne' hzero
    have hsupp_sub : ν.support ⊆ {x₀} := by
      intro y hy
      by_contra hyx₀
      obtain ⟨U, V, hU, hV, hx₀U, hyV, hdisj⟩ := t2_separation (Ne.symm hyx₀)
      have hU1 : ν U = 1 := hopen_one U hU hx₀U
      have hUc0 : ν Uᶜ = 0 := by
        have hsum : ν U + ν Uᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hU.measurableSet.compl, Set.union_compl_self,
            measure_univ]
        rw [hU1] at hsum
        exact (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp
          (hsum.trans (add_zero 1).symm)
      have hV0 : ν V = 0 := measure_mono_null hdisj.subset_compl_left hUc0
      exact ((Measure.mem_support_iff_forall y).mp hy V (hV.mem_nhds hyV)).ne' hV0
    have hcompl0 : ν ({x₀} : Set (G ⧸ Λ))ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) Measure.measure_compl_support
    have hν_dirac : ν = Measure.dirac x₀ := by
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases hx : x₀ ∈ s
      · have hsc : ν sᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) hcompl0
        have huniv : ν s + ν sᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, measure_univ]
        rw [hsc, add_zero] at huniv
        simp [hx, huniv]
      · have hsub : s ⊆ ({x₀} : Set (G ⧸ Λ))ᶜ := fun y hy hyeq ↦
          hx (by rwa [Set.mem_singleton_iff.mp hyeq] at hy)
        have hs0 : ν s = 0 := measure_mono_null hsub hcompl0
        simp [hx, hs0]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x₀
    let Q := (⊥ : Subgroup G) ⧸ Dynamics.orbitStabilizerSubgroup (⊥ : Subgroup G) Λ g
    let _ : MeasurableSpace Q := borel Q
    have : BorelSpace Q := ⟨rfl⟩
    refine ⟨⊥, g, hsupp_bot.le, hbot_closed, by rw [horb_bot]; exact isClosed_singleton,
      Measure.dirac (1 : Q), Measure.dirac.isProbabilityMeasure, ?_, ?_, ?_⟩
    · refine ⟨fun ⟨a, ha⟩ s _ ↦ ?_⟩
      have ha1 : (⟨a, ha⟩ : (⊥ : Subgroup G)) = 1 := Subtype.ext (Subgroup.mem_bot.mp ha)
      rw [ha1]
      have hpre : ((1 : (⊥ : Subgroup G)) • ·) ⁻¹' s = s := by ext q; simp
      rw [hpre]
    · have hι_meas : Measurable (Dynamics.homogeneousOrbitMap (⊥ : Subgroup G) Λ g) :=
        (Dynamics.continuous_homogeneousOrbitMap (⊥ : Subgroup G) Λ g).measurable
      have h1 : Dynamics.homogeneousOrbitMap (⊥ : Subgroup G) Λ g (1 : Q) =
          QuotientGroup.mk g := by
        change Dynamics.homogeneousOrbitMap (⊥ : Subgroup G) Λ g (QuotientGroup.mk 1) =
          QuotientGroup.mk g
        rw [Dynamics.homogeneousOrbitMap_mk]
        simp
      rw [hν_dirac, Measure.map_dirac' hι_meas (1 : Q), h1]
    · rw [hν_dirac, support_dirac_eq_singleton, horb_bot]
  · intro x
    refine ⟨⊥, Measure.dirac x, hsupp_bot.le, hbot_closed, ?_,
      Measure.dirac.isProbabilityMeasure, hbot_inv (Measure.dirac x), ?_⟩
    · rw [hsupp_bot, horb_bot, isClosed_singleton.closure_eq]
    · rw [support_dirac_eq_singleton, horb_bot]

/-- **Hypothesis-sharpness witness for `benoistQuint_lieGroup_stiffness`**: dropping ergodicity
(replacing `IsErgodicStationaryMeasure` by `IsProbabilityMeasure ∧ IsActionStationary`) breaks the
homogeneity conclusion even on the circle quotient `Multiplicative ℝ ⧸ intMulSubgroup` with
`ρ = 1` (`μ = δ₁`), witnessed by the irrational two-point average
$\frac{1}{2}\delta_{\overline{0}} + \frac{1}{2}\delta_{\overline{\sqrt{2}}}$. -/
theorem exists_stationary_not_homogeneous_dirac_one :
    ∃ ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup),
      IsProbabilityMeasure ν ∧
      ProbabilityTheory.IsActionStationary (Measure.dirac (1 : Multiplicative ℝ)) ν ∧
      ¬ Dynamics.IsHomogeneousProbabilityMeasure QuotientGroup.intMulSubgroup ν := by
  let ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd 0)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac
        (QuotientGroup.mk (Multiplicative.ofAdd (Real.sqrt 2)))
  have hprob : IsProbabilityMeasure ν :=
    Dynamics.isProbabilityMeasure_twoPointCircleMeasure (Real.sqrt 2)
  refine ⟨ν, hprob, ?_,
    Dynamics.not_isHomogeneousProbabilityMeasure_twoPoint_of_irrational irrational_sqrt_two⟩
  rw [ProbabilityTheory.isActionStationary_iff]
  exact actionConv_dirac_one ν

/-- Sharpness witness showing that non-atomicity cannot be omitted in torus stiffness: `δ₀` is an
ergodic `thinSanovStepMeasure`-stationary Borel probability measure on `𝕋²`. -/
theorem isErgodicStationaryMeasure_thinSanov_dirac_zero :
    IsErgodicStationaryMeasure thinSanovStepMeasure
      (Measure.dirac (0 : Fin 2 → AddCircle (1 : ℝ))) := by
  refine isErgodicStationaryMeasure_dirac_of_fixed thinSanovStepMeasure 0 fun γ ↦ ?_
  ext i
  simp [slnTorus_smul_apply]

/-- On `𝕋²`, the ergodic stationary Dirac mass `δ₀` is distinct from normalized Haar
probability measure, confirming sharpness of the non-atomicity hypothesis. -/
theorem dirac_zero_ne_addHaarProbMeasure_torus :
    Measure.dirac (0 : Fin 2 → AddCircle (1 : ℝ)) ≠
      Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ)) := by
  intro hEq
  have h1 : (Measure.dirac (0 : Fin 2 → AddCircle (1 : ℝ))) {0} = 1 := by simp
  have h0 : Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ)) {0} = 0 :=
    addHaarProbMeasure_singleton_fin_addCircle (by decide) 0
  rw [hEq, h0] at h1
  exact zero_ne_one h1

/-- Non-vacuity witness for `StationaryRandomWalk` on `SL₂(ℤ) ↷ 𝕋²`, pairing
`thinSanovStepMeasure` with normalized Haar probability measure on `𝕋²`. -/
noncomputable def thinSanovStationaryWalk :
    StationaryRandomWalk (SpecialLinearGroup (Fin 2) ℤ) (Fin 2 → AddCircle (1 : ℝ)) where
  stepMeasure := thinSanovStepMeasure
  stationaryMeasure := Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ))
  isProb_step := isProbabilityMeasure_thinSanovStepMeasure
  isProb_stationary := inferInstance
  stationary := isActionStationary_of_smulInvariantMeasure thinSanovStepMeasure
    (Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ)))

@[simp]
theorem stepMeasure_thinSanovStationaryWalk :
    thinSanovStationaryWalk.stepMeasure = thinSanovStepMeasure := by rfl

@[simp]
theorem stationaryMeasure_thinSanovStationaryWalk :
    thinSanovStationaryWalk.stationaryMeasure =
      Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ)) := by rfl

end StandardWitnesses

/-! ### 2. General Benoist–Quint Lie-Group Stiffness Pillar and Corollaries -/

section Pillars

/-- **Benoist–Quint Lie-Group Stationary-Measure and Orbit-Closure Stiffness.** Let $G$ be a
connected finite-dimensional smooth real Lie group, $\Lambda \le G$ a finite-covolume measure
lattice with respect to a regular Haar measure $\mu_{\mathrm{Haar}}$ on $G$, $d \ge 2$,
$\rho : \mathrm{SL}_d(\mathbb{R}) \to G$ a continuous group homomorphism, and $\mu_0$ a compactly
supported Borel probability measure on $\mathrm{SL}_d(\mathbb{R})$ whose support-generated subgroup
$\Gamma_{\mu_0}$ is Zariski-dense in $\mathrm{SL}_d(\mathbb{R})$. Let $\mu = \rho_* \mu_0$ and
$\Gamma_\mu = \langle \mathrm{supp}(\mu) \rangle \le G$. Then:
1. Every $\mu$-ergodic stationary Borel probability measure $\nu$ on $G/\Lambda$ is homogeneous and
   supported on a closed $L$-orbit $L \cdot g\Lambda$ for a closed subgroup $L \le G$ containing
   $\Gamma_\mu$ (in particular, $\nu$ is $L$-invariant and $\Gamma_\mu$-invariant).
2. For every $x \in G/\Lambda$, there exist a closed subgroup $L \le G$ containing $\Gamma_\mu$ and
   an $L$-invariant Borel probability measure $\nu_L$ on $G/\Lambda$ with
   $\overline{\Gamma_\mu \cdot x} = L \cdot x$ and $\mathrm{supp}(\nu_L) = L \cdot x$.

References:
* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162, Theorems 1.1 and 1.3.
  DOI: `10.4007/annals.2011.174.2.8`, MR2831114, Zbl 1236.37005.
* Y. Benoist and J.-F. Quint, *Stationary measures and invariant subsets of homogeneous spaces
  (III)*, Ann. of Math. (2) 178 (2013), no. 3, 1017–1059, Theorems 1.1 and 1.3.
  DOI: `10.4007/annals.2013.178.3.5`, MR3092475, Zbl 1295.37004.
* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), vol. 62, Springer, Cham, 2016, ISBN 978-3-319-47719-0.
  DOI: `10.1007/978-3-319-47721-3`. -/
megatheorem benoistQuint_lieGroup_stiffness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μHaar : Measure G) [μHaar.IsHaarMeasure] [μHaar.Regular]
    (Λ : Subgroup G) (hΛ : Λ.IsMeasureLattice μHaar)
    [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SpecialLinearGroup (Fin d) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin d) ℝ)]
    (ρ : SpecialLinearGroup (Fin d) ℝ →* G) (hρ : Continuous ρ)
    (μ₀ : Measure (SpecialLinearGroup (Fin d) ℝ)) [IsProbabilityMeasure μ₀]
    (hsupp : IsCompact (Measure.support μ₀))
    (hzar : IsZariskiDenseSL (supportSubgroup μ₀)) :
    (∀ ν : Measure (G ⧸ Λ),
      IsErgodicStationaryMeasure (Measure.map ρ μ₀) ν →
      ∃ (L : Subgroup G) (g : G),
        supportSubgroup (Measure.map ρ μ₀) ≤ L ∧
        IsClosed (L : Set G) ∧
        IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Λ)) ∧
        ∃ (μL : @Measure (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g)
            (borel (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g))),
          @IsProbabilityMeasure _ (borel _) μL ∧
          @SMulInvariantMeasure L
            (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g) _ (borel _) μL ∧
          @Measure.map _ _ (borel _) _ (Dynamics.homogeneousOrbitMap L Λ g) μL = ν ∧
          ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Λ)) ∧
    (∀ x : G ⧸ Λ, ∃ (L : Subgroup G) (νL : Measure (G ⧸ Λ)),
      supportSubgroup (Measure.map ρ μ₀) ≤ L ∧
      IsClosed (L : Set G) ∧
      closure (MulAction.orbit (supportSubgroup (Measure.map ρ μ₀)) x) = MulAction.orbit L x ∧
      IsProbabilityMeasure νL ∧
      SMulInvariantMeasure L (G ⧸ Λ) νL ∧
      νL.support = MulAction.orbit L x)

private lemma smulInvariantMeasure_map_homogeneousOrbitMap
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (Λ L : Subgroup G) (g : G)
    [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    (μL : @Measure (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g)
      (borel (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g)))
    (hμL_inv : @SMulInvariantMeasure L
      (L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g) _ (borel _) μL) :
    SMulInvariantMeasure L (G ⧸ Λ)
      (@Measure.map _ _ (borel _) _ (Dynamics.homogeneousOrbitMap L Λ g) μL) := by
  let Q := L ⧸ Dynamics.orbitStabilizerSubgroup L Λ g
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hι_meas : Measurable (Dynamics.homogeneousOrbitMap L Λ g) :=
    (Dynamics.continuous_homogeneousOrbitMap L Λ g).measurable
  refine ⟨fun l s hs ↦ ?_⟩
  rw [Measure.map_apply hι_meas (hs.preimage (measurable_const_smul l)),
    Measure.map_apply hι_meas hs]
  have hpre : Dynamics.homogeneousOrbitMap L Λ g ⁻¹' ((l • ·) ⁻¹' s) =
      (l • ·) ⁻¹' (Dynamics.homogeneousOrbitMap L Λ g ⁻¹' s) := by
    ext y
    simp only [Set.mem_preimage, Dynamics.homogeneousOrbitMap_smul]
  rw [hpre]
  exact @SMulInvariantMeasure.measure_preimage_smul L Q _ (borel Q) _ hμL_inv l _
    (hs.preimage hι_meas)

private lemma support_map_of_isCompact_support
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) {m : Measure X} (hsupp : IsCompact m.support) :
    (Measure.map f m).support = f '' m.support := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed (hsupp.image hf).isClosed ?_
    change Measure.map f m (f '' m.support)ᶜ = 0
    rw [Measure.map_apply hf.measurable (hsupp.image hf).isClosed.measurableSet.compl]
    have hsub : f ⁻¹' (f '' m.support)ᶜ ⊆ m.supportᶜ :=
      fun x hx hmem ↦ hx ⟨x, hmem, rfl⟩
    exact measure_mono_null hsub Measure.measure_compl_support
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hV_open, hfxV⟩ := mem_nhds_iff.mp hU
    have hpos : 0 < m (f ⁻¹' V) :=
      (Measure.mem_support_iff_forall x).mp hx (f ⁻¹' V) ((hV_open.preimage hf).mem_nhds hfxV)
    rw [← Measure.map_apply hf.measurable hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hVU)

private lemma supportSubgroup_map_of_isCompact_support
    {G H : Type*} [TopologicalSpace G] [Group G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [Group H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    {f : G →* H} (hf : Continuous f) {m : Measure G} (hsupp : IsCompact m.support) :
    supportSubgroup (Measure.map f m) = (supportSubgroup m).map f := by
  refine le_antisymm (supportSubgroup_le.mpr ?_)
    (Subgroup.map_le_iff_le_comap.mpr (supportSubgroup_le.mpr ?_))
  · rw [support_map_of_isCompact_support hf hsupp]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_supportSubgroup m hx, rfl⟩
  · intro x hx
    exact subset_supportSubgroup (Measure.map f m)
      (by rw [support_map_of_isCompact_support hf hsupp]; exact ⟨x, hx, rfl⟩)

/-- **Benoist–Quint Homogeneous Stiffness and Orbit-Closure Rigidity.** Let $d \ge 2$,
$\Lambda < \mathrm{SL}_d(\mathbb{R})$ be a finite-covolume measure lattice, and $\mu$ be a
compactly supported Borel probability measure on $\mathrm{SL}_d(\mathbb{R})$ whose support
subgroup $\Gamma_\mu$ is Zariski-dense in $\mathrm{SL}_d(\mathbb{R})$. Then every $\mu$-ergodic
stationary Borel probability measure on $\mathrm{SL}_d(\mathbb{R})/\Lambda$ is
$\Gamma_\mu$-invariant and homogeneous, and every $\Gamma_\mu$-orbit closure in
$\mathrm{SL}_d(\mathbb{R})/\Lambda$ equals a closed $L$-orbit supporting an $L$-invariant
probability measure of full support for a closed subgroup $L \ge \Gamma_\mu$.

References:
* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162, Theorems 1.1 and 1.3.
* Y. Benoist and J.-F. Quint, *Stationary measures and invariant subsets of homogeneous spaces
  (III)*, Ann. of Math. (2) 178 (2013), no. 3, 1017–1059. -/
@[megatheorem_corollary]
theorem benoistQuint_homogeneous_stiffness
    {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SpecialLinearGroup (Fin d) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin d) ℝ)]
    (μHaar : Measure (SpecialLinearGroup (Fin d) ℝ))
    [μHaar.IsHaarMeasure] [μHaar.Regular]
    (Λ : Subgroup (SpecialLinearGroup (Fin d) ℝ)) (hΛ : Λ.IsMeasureLattice μHaar)
    [MeasurableSpace (SpecialLinearGroup (Fin d) ℝ ⧸ Λ)]
    [BorelSpace (SpecialLinearGroup (Fin d) ℝ ⧸ Λ)]
    (μ : Measure (SpecialLinearGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
    (hsupp : IsCompact (Measure.support μ))
    (hzar : IsZariskiDenseSL (supportSubgroup μ)) :
    (∀ ν, IsErgodicStationaryMeasure μ ν →
      SMulInvariantMeasure (supportSubgroup μ) (SpecialLinearGroup (Fin d) ℝ ⧸ Λ) ν ∧
        Dynamics.IsHomogeneousProbabilityMeasure Λ ν) ∧
    (∀ x, ∃ (L : Subgroup (SpecialLinearGroup (Fin d) ℝ))
        (νL : Measure (SpecialLinearGroup (Fin d) ℝ ⧸ Λ)),
      supportSubgroup μ ≤ L ∧
      IsClosed (L : Set (SpecialLinearGroup (Fin d) ℝ)) ∧
      closure (MulAction.orbit (supportSubgroup μ) x) = MulAction.orbit L x ∧
      IsProbabilityMeasure νL ∧
      SMulInvariantMeasure L (SpecialLinearGroup (Fin d) ℝ ⧸ Λ) νL ∧
      νL.support = MulAction.orbit L x) := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedSpace
  have : ConnectedSpace (SpecialLinearGroup (Fin d) ℝ) :=
    Dynamics.connectedSpace_specialLinearGroup d
  have hbq := benoistQuint_lieGroup_stiffness (E := Dynamics.slLieModel d)
    (G := SpecialLinearGroup (Fin d) ℝ) μHaar Λ hΛ hd
    (MonoidHom.id (SpecialLinearGroup (Fin d) ℝ)) continuous_id μ hsupp hzar
  have hmap_id : Measure.map (MonoidHom.id (SpecialLinearGroup (Fin d) ℝ)) μ = μ :=
    Measure.map_id
  rw [hmap_id] at hbq
  refine ⟨?_, hbq.2⟩
  intro ν hstat
  obtain ⟨L, g, hsupp_le_L, hL_closed, hL_orb_closed, μL, hμL_prob, hμL_inv, hμL_map, _⟩ :=
    hbq.1 ν hstat
  have hL_inv : SMulInvariantMeasure L (SpecialLinearGroup (Fin d) ℝ ⧸ Λ) ν := by
    rw [← hμL_map]
    exact smulInvariantMeasure_map_homogeneousOrbitMap Λ L g μL hμL_inv
  refine ⟨⟨fun γ s hs ↦ ?_⟩, ?_⟩
  · exact @SMulInvariantMeasure.measure_preimage_smul L _ _ _ _ hL_inv
      ⟨γ.1, hsupp_le_L γ.2⟩ s hs
  · rw [Dynamics.isHomogeneousProbabilityMeasure_iff]
    exact ⟨hstat.isProbabilityMeasure, L, g, hL_closed, hL_orb_closed,
      μL, hμL_prob, hμL_inv, hμL_map⟩

private lemma discreteTopology_specialLinearIntSubgroup (d : ℕ) :
    ∃ U : Set (SpecialLinearGroup (Fin d) ℝ),
      IsOpen U ∧ (1 : SpecialLinearGroup (Fin d) ℝ) ∈ U ∧
      U ∩ (Dynamics.specialLinearIntSubgroup d : Set (SpecialLinearGroup (Fin d) ℝ)) = {1} := by
  let U : Set (SpecialLinearGroup (Fin d) ℝ) :=
    ⋂ i : Fin d, ⋂ j : Fin d,
      {g : SpecialLinearGroup (Fin d) ℝ |
        |(g : Matrix (Fin d) (Fin d) ℝ) i j -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j| < (1 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j |>.comp (continuous_apply i |>.comp
        Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)).sub continuous_const).abs
        continuous_const
  refine ⟨U, hU_open, ?_, ?_⟩
  · simp [U]
  · ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      SetLike.mem_coe, U]
    constructor
    · rintro ⟨hgU, hgZ⟩
      obtain ⟨M, rfl⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff g).mp hgZ
      apply Subtype.ext
      ext i j
      have hlt : |((M : Matrix (Fin d) (Fin d) ℤ) i j : ℝ) -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j| < 1 / 2 := by
        simpa using hgU i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Int.coe_castRingHom, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hlt ⊢
        have hlt' : |((M : Matrix (Fin d) (Fin d) ℤ) i i - 1 : ℤ)| < (1 : ℝ) := by
          push_cast; linarith [hlt]
        have hzero : ((M : Matrix (Fin d) (Fin d) ℤ) i i - 1 : ℤ) = 0 :=
          Int.abs_lt_one_iff.mp (by exact_mod_cast hlt')
        exact_mod_cast (sub_eq_zero.mp hzero)
      · simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Int.coe_castRingHom, Matrix.SpecialLinearGroup.coe_one,
          Matrix.one_apply_ne hij, sub_zero] at hlt ⊢
        have hlt' : |((M : Matrix (Fin d) (Fin d) ℤ) i j : ℤ)| < (1 : ℝ) := by
          push_cast; linarith [hlt]
        have hzero : (M : Matrix (Fin d) (Fin d) ℤ) i j = 0 :=
          Int.abs_lt_one_iff.mp (by exact_mod_cast hlt')
        exact_mod_cast hzero
    · rintro rfl
      refine ⟨fun i j ↦ by simp, (Dynamics.specialLinearIntSubgroup d).one_mem⟩

private lemma closed_subgroup_orbit_subset_range_dichotomy
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : Subgroup (SpecialLinearGroup (Fin d) ℝ)} (hzar : IsZariskiDenseSL Γ)
    {L : Subgroup (AffineSL d)} (hL_closed : IsClosed (L : Set (AffineSL d)))
    (hΓ_le_L : Γ.map (affineSLLinearHom d) ≤ L)
    {g : AffineSL d}
    (horb_sub : MulAction.orbit L (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d) ⊆
      Set.range (torusToAffineSLQuotient d)) :
    (∀ w : Fin d → ℝ, (⟨1, w⟩ : AffineSL d) ∈ L) ∨ Countable L := by
  have hg_range : (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d) ∈
      Set.range (torusToAffineSLQuotient d) :=
    horb_sub ⟨1, one_smul _ _⟩
  have hg_lin : g.linear ∈ Dynamics.specialLinearIntSubgroup d :=
    mem_range_torusToAffineSLQuotient_iff.mp hg_range
  have hL_lin : ∀ h ∈ L, h.linear ∈ Dynamics.specialLinearIntSubgroup d := by
    intro h hhL
    have hhg : (QuotientGroup.mk (h * g) : AffineSL d ⧸ affineSLIntSubgroup d) ∈
        Set.range (torusToAffineSLQuotient d) :=
      horb_sub ⟨⟨h, hhL⟩, rfl⟩
    have hmul := mem_range_torusToAffineSLQuotient_iff.mp hhg
    rw [affineSL_mul_linear] at hmul
    simpa [mul_inv_cancel_right] using
      (Dynamics.specialLinearIntSubgroup d).mul_mem hmul
        ((Dynamics.specialLinearIntSubgroup d).inv_mem hg_lin)
  let W : AddSubgroup (Fin d → ℝ) :=
    { carrier := {v : Fin d → ℝ | (⟨1, v⟩ : AffineSL d) ∈ L}
      zero_mem' := by
        have h1 : (⟨1, 0⟩ : AffineSL d) = 1 :=
          AffineSL.ext (affineSL_one_linear d).symm (affineSL_one_trans d).symm
        change (⟨1, 0⟩ : AffineSL d) ∈ L
        rw [h1]; exact L.one_mem
      add_mem' := fun {a b} ha hb ↦ by
        have hmul : (⟨1, a⟩ : AffineSL d) * ⟨1, b⟩ = ⟨1, a + b⟩ :=
          AffineSL.ext (by simp) (by
            rw [affineSL_mul_trans, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec])
        change (⟨1, a + b⟩ : AffineSL d) ∈ L
        rw [← hmul]; exact L.mul_mem ha hb
      neg_mem' := fun {a} ha ↦ by
        have hinv : (⟨1, a⟩ : AffineSL d)⁻¹ = ⟨1, -a⟩ :=
          AffineSL.ext (by simp) (by
            rw [affineSL_inv_trans, inv_one, Matrix.SpecialLinearGroup.coe_one,
              Matrix.one_mulVec])
        change (⟨1, -a⟩ : AffineSL d) ∈ L
        rw [← hinv]; exact L.inv_mem ha }
  have hW_closed : IsClosed (W : Set (Fin d → ℝ)) := by
    have hcont : Continuous (fun v : Fin d → ℝ ↦ (⟨1, v⟩ : AffineSL d)) := by
      have hfun : (fun v : Fin d → ℝ ↦ (⟨1, v⟩ : AffineSL d)) =
          (affineSLHomeomorphProd d).symm ∘ (fun v : Fin d → ℝ ↦ (1, v)) := by
        funext v; exact (affineSLHomeomorphProd_symm_apply (1, v)).symm
      rw [hfun]
      exact (affineSLHomeomorphProd d).symm.continuous.comp
        (continuous_const.prodMk continuous_id)
    exact hL_closed.preimage hcont
  have hW_inv : ∀ γ ∈ Γ, ∀ v ∈ W, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v ∈ W := by
    intro γ hγ v hv
    have hγL : affineSLLinearHom d γ ∈ L := hΓ_le_L ⟨γ, hγ, rfl⟩
    have hconj :
        affineSLLinearHom d γ * (⟨1, v⟩ : AffineSL d) * (affineSLLinearHom d γ)⁻¹ =
        ⟨1, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v⟩ := by
      refine AffineSL.ext ?_ ?_
      · simp
      · simp [Matrix.mulVec_zero]
    change (⟨1, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v⟩ : AffineSL d) ∈ L
    rw [← hconj]
    exact L.mul_mem (L.mul_mem hγL hv) (L.inv_mem hγL)
  rcases eq_top_or_discrete_of_closed_zariskiDense_invariant hd hzar hW_closed hW_inv with
    hW_top | hW_disc
  · left
    intro w
    have : w ∈ W := hW_top ▸ AddSubgroup.mem_top w
    exact this
  · right
    obtain ⟨U_SL, hUSL_open, h1USL, hUSL_inter⟩ := discreteTopology_specialLinearIntSubgroup d
    have h0_open_W : IsOpen ({(0 : W)} : Set W) := isOpen_discrete _
    rw [isOpen_induced_iff] at h0_open_W
    obtain ⟨U_W, hUW_open, hUW_eq⟩ := h0_open_W
    have h0UW : (0 : Fin d → ℝ) ∈ U_W := by
      have : (0 : W) ∈ (Subtype.val : W → (Fin d → ℝ)) ⁻¹' U_W := by rw [hUW_eq]; rfl
      exact this
    let U : Set (AffineSL d) := (affineSLHomeomorphProd d) ⁻¹' (U_SL ×ˢ U_W)
    have hU_open : IsOpen U :=
      (hUSL_open.prod hUW_open).preimage (affineSLHomeomorphProd d).continuous
    have hpre_one : (Subtype.val : L → AffineSL d) ⁻¹' U = {1} := by
      ext ⟨h, hhL⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Subtype.ext_iff,
        OneMemClass.coe_one, U, affineSLHomeomorphProd_apply]
      constructor
      · rintro ⟨hlinU, htrU⟩
        have hlin1 : h.linear = 1 := by
          have hmem : h.linear ∈ U_SL ∩ (Dynamics.specialLinearIntSubgroup d : Set _) :=
            ⟨hlinU, hL_lin h hhL⟩
          rwa [hUSL_inter, Set.mem_singleton_iff] at hmem
        have hh_eq : h = ⟨1, h.trans⟩ := AffineSL.ext hlin1 rfl
        have htrW : h.trans ∈ W := hh_eq ▸ hhL
        have htr0 : h.trans = 0 := by
          have hmem : (⟨h.trans, htrW⟩ : W) ∈
              (Subtype.val : W → (Fin d → ℝ)) ⁻¹' U_W := htrU
          rw [hUW_eq, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
          exact hmem
        exact AffineSL.ext (hlin1.trans (affineSL_one_linear d).symm)
          (htr0.trans (affineSL_one_trans d).symm)
      · rintro rfl
        exact ⟨by simpa using h1USL, by simpa using h0UW⟩
    have : DiscreteTopology L :=
      discreteTopology_of_isOpen_singleton_one
        (hpre_one ▸ hU_open.preimage continuous_subtype_val)
    exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private lemma isErgodicStationaryMeasure_map_torusToAffineSLQuotient
    {d : ℕ}
    [MeasurableSpace (SpecialLinearGroup (Fin d) ℤ)]
    [BorelSpace (SpecialLinearGroup (Fin d) ℤ)]
    (μ : Measure (SpecialLinearGroup (Fin d) ℤ)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin d → AddCircle (1 : ℝ)))
    (hstat : IsErgodicStationaryMeasure μ ν) :
    IsErgodicStationaryMeasure
      (Measure.map (affineSLLinearHom d) (Measure.map (slzToSLR d) μ))
      (Measure.map (torusToAffineSLQuotient d) ν) := by
  let ι := torusToAffineSLQuotient d
  let φ : SpecialLinearGroup (Fin d) ℤ →* AffineSL d := (affineSLLinearHom d).comp (slzToSLR d)
  have hφ_cont : Continuous φ := continuous_of_discreteTopology
  have hμA_eq : Measure.map (affineSLLinearHom d) (Measure.map (slzToSLR d) μ) =
      Measure.map φ μ := by
    rw [Measure.map_map (continuous_affineSLLinearHom d).measurable
      (continuous_of_discreteTopology (f := slzToSLR d)).measurable]
    rfl
  rw [hμA_eq]
  have hι_ce : Topology.IsClosedEmbedding ι := isClosedEmbedding_torusToAffineSLQuotient d
  have hι_me : MeasurableEmbedding ι := hι_ce.measurableEmbedding
  have hprob_ν : IsProbabilityMeasure ν := hstat.isProbabilityMeasure
  have hprob_νA : IsProbabilityMeasure (Measure.map ι ν) :=
    (Measure.isProbabilityMeasure_map_iff hι_me.measurable.aemeasurable).mpr hprob_ν
  have hprob_μA : IsProbabilityMeasure (Measure.map φ μ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).mpr inferInstance
  have hstat_νA :
      ProbabilityTheory.IsActionStationary (Measure.map φ μ) (Measure.map ι ν) := by
    rw [ProbabilityTheory.isActionStationary_iff]
    ext s hs
    rw [actionConv_apply (Measure.map φ μ) (Measure.map ι ν) hs]
    have hf_meas :
        Measurable (fun g : AffineSL d ↦ (Measure.map ι ν) ((g • ·) ⁻¹' s)) := by
      have hact : Measurable (fun p : AffineSL d × (AffineSL d ⧸ affineSLIntSubgroup d) ↦
          p.1 • p.2) := measurable_smul
      exact measurable_measure_prodMk_left (hs.preimage hact)
    rw [lintegral_map hf_meas hφ_cont.measurable]
    have hcongr : ∀ γ : SpecialLinearGroup (Fin d) ℤ,
        (Measure.map ι ν) ((φ γ • ·) ⁻¹' s) =
        ν ((γ • ·) ⁻¹' (ι ⁻¹' s)) := fun γ ↦ by
      rw [Measure.map_apply hι_me.measurable (hs.preimage (measurable_const_smul (φ γ)))]
      congr 1
      ext x
      simp only [Set.mem_preimage, φ, MonoidHom.comp_apply, ι]
      rw [← torusToAffineSLQuotient_smul]
    simp_rw [hcongr]
    rw [← actionConv_apply μ ν (hs.preimage hι_me.measurable),
      ProbabilityTheory.isActionStationary_iff.mp hstat.isActionStationary,
      Measure.map_apply hι_me.measurable hs]
  rw [isErgodicStationaryMeasure_iff]
  refine ⟨hprob_νA, hstat_νA, ?_⟩
  intro η₁ η₂ t hprob₁ hprob₂ hstat₁ hstat₂ ht0 ht1 hcomb
  have hrange_meas : MeasurableSet (Set.range ι) := hι_ce.isClosed_range.measurableSet
  have hνA_compl : (Measure.map ι ν) (Set.range ι)ᶜ = 0 := by
    rw [Measure.map_apply hι_me.measurable hrange_meas.compl]
    have : ι ⁻¹' (Set.range ι)ᶜ = ∅ := by ext x; simp
    rw [this, measure_empty]
  have heval := congrArg (fun m ↦ m (Set.range ι)ᶜ) hcomb
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul] at heval
  change (Measure.map ι ν) (Set.range ι)ᶜ = _ at heval
  rw [hνA_compl] at heval
  have ht_ne : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
  have ht1_ne : ENNReal.ofReal (1 - t) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne'
  have hzero := eq_comm.mp heval
  rw [add_eq_zero, mul_eq_zero, mul_eq_zero] at hzero
  have hη₁_compl : η₁ (Set.range ι)ᶜ = 0 := hzero.1.resolve_left ht_ne
  have hη₂_compl : η₂ (Set.range ι)ᶜ = 0 := hzero.2.resolve_left ht1_ne
  have hmap_comap : ∀ (η : Measure (AffineSL d ⧸ affineSLIntSubgroup d)),
      η (Set.range ι)ᶜ = 0 → Measure.map ι (Measure.comap ι η) = η := fun η hηc ↦ by
    ext s hs
    rw [Measure.map_apply hι_me.measurable hs, hι_me.comap_apply,
      Set.image_preimage_eq_inter_range]
    have hdiff : η (s \ Set.range ι) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl s (Set.range ι)) hηc
    have h1 : η (s ∩ Set.range ι) = η ((s ∩ Set.range ι) ∪ (s \ Set.range ι)) := by
      rw [measure_union (Disjoint.mono Set.inter_subset_right
        (Set.sdiff_subset_compl s (Set.range ι)) disjoint_compl_right)
        (hs.diff hrange_meas), hdiff, add_zero]
    rwa [Set.inter_union_sdiff] at h1
  have hcomap_prob : ∀ (η : Measure (AffineSL d ⧸ affineSLIntSubgroup d)),
      IsProbabilityMeasure η → η (Set.range ι)ᶜ = 0 →
      IsProbabilityMeasure (Measure.comap ι η) := fun η hηp hηc ↦ ⟨by
    rw [hι_me.comap_apply, Set.image_univ]
    have hsum : η (Set.range ι) + η (Set.range ι)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hrange_meas.compl, Set.union_compl_self]
      exact @measure_univ _ _ η hηp
    rwa [hηc, add_zero] at hsum⟩
  have hcomap_stat : ∀ (η : Measure (AffineSL d ⧸ affineSLIntSubgroup d)),
      IsProbabilityMeasure η → η (Set.range ι)ᶜ = 0 →
      ProbabilityTheory.IsActionStationary (Measure.map φ μ) η →
      ProbabilityTheory.IsActionStationary μ (Measure.comap ι η) := fun η hηp hηc hηs ↦ by
    have : IsProbabilityMeasure (Measure.comap ι η) := hcomap_prob η hηp hηc
    rw [ProbabilityTheory.isActionStationary_iff]
    ext A hA
    have hιA_meas : MeasurableSet (ι '' A) := hι_me.measurableSet_image.mpr hA
    rw [actionConv_apply μ (Measure.comap ι η) hA, hι_me.comap_apply]
    have hstep := congrArg (fun m ↦ m (ι '' A))
      (ProbabilityTheory.isActionStationary_iff.mp hηs)
    rw [actionConv_apply (Measure.map φ μ) η hιA_meas] at hstep
    have hf_meas : Measurable (fun g : AffineSL d ↦ η ((g • ·) ⁻¹' (ι '' A))) := by
      have hact : Measurable (fun p : AffineSL d × (AffineSL d ⧸ affineSLIntSubgroup d) ↦
          p.1 • p.2) := measurable_smul
      exact measurable_measure_prodMk_left (hιA_meas.preimage hact)
    rw [lintegral_map hf_meas hφ_cont.measurable] at hstep
    rw [← hstep]
    refine lintegral_congr fun γ ↦ ?_
    rw [hι_me.comap_apply]
    have hset :
        ((φ γ • ·) ⁻¹' (ι '' A)) ∩ Set.range ι = ι '' ((γ • ·) ⁻¹' A) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨⟨a, haA, hφa⟩, ⟨x, rfl⟩⟩
        refine ⟨x, ?_, rfl⟩
        have heq : ι (γ • x) = ι a := by
          simpa only [φ, MonoidHom.comp_apply, ι, torusToAffineSLQuotient_smul] using hφa.symm
        rwa [hι_me.injective heq]
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨⟨γ • x, hxA, by simp [φ, ι, torusToAffineSLQuotient_smul]⟩,
          ⟨x, rfl⟩⟩
    have hdiff : η (((φ γ • ·) ⁻¹' (ι '' A)) \ Set.range ι) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hηc
    have hpre_meas : MeasurableSet ((φ γ • ·) ⁻¹' (ι '' A)) :=
      hιA_meas.preimage (measurable_const_smul (φ γ))
    rw [← hset]
    have h1 : η (((φ γ • ·) ⁻¹' (ι '' A)) ∩ Set.range ι) =
        η ((((φ γ • ·) ⁻¹' (ι '' A)) ∩ Set.range ι) ∪
          (((φ γ • ·) ⁻¹' (ι '' A)) \ Set.range ι)) := by
      rw [measure_union (Disjoint.mono Set.inter_subset_right
        (Set.sdiff_subset_compl _ _) disjoint_compl_right)
        (hpre_meas.diff hrange_meas), hdiff, add_zero]
    rwa [Set.inter_union_sdiff] at h1
  let ν₁ := Measure.comap ι η₁
  let ν₂ := Measure.comap ι η₂
  have hν_comb : ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ := by
    ext A hA
    have hιA_meas : MeasurableSet (ι '' A) := hι_me.measurableSet_image.mpr hA
    have hcomb_eval := congrArg (fun m ↦ m (ι '' A)) hcomb
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul] at hcomb_eval ⊢
    rw [Measure.map_apply hι_me.measurable hιA_meas, Set.preimage_image_eq A hι_me.injective]
      at hcomb_eval
    simpa only [ν₁, ν₂, hι_me.comap_apply] using hcomb_eval
  obtain ⟨hν₁_eq, hν₂_eq⟩ := (isErgodicStationaryMeasure_iff.mp hstat).2.2 ν₁ ν₂ t
    (hcomap_prob η₁ hprob₁ hη₁_compl) (hcomap_prob η₂ hprob₂ hη₂_compl)
    (hcomap_stat η₁ hprob₁ hη₁_compl hstat₁)
    (hcomap_stat η₂ hprob₂ hη₂_compl hstat₂)
    ht0 ht1 hν_comb
  exact ⟨by rw [← hmap_comap η₁ hη₁_compl, ← hν₁_eq],
    by rw [← hmap_comap η₂ hη₂_compl, ← hν₂_eq]⟩

/-- **Benoist–Quint Torus Stiffness and Orbit-Closure Dichotomy.** Let $d \ge 2$ and let $\mu$ be
a compactly supported Borel probability measure on $\mathrm{SL}_d(\mathbb{Z})$ whose support
subgroup $\Gamma_\mu$ has Zariski-dense image in $\mathrm{SL}_d(\mathbb{R})$. Then every
non-atomic $\mu$-ergodic stationary Borel probability measure on $\mathbb{T}^d =
(\mathbb{R}/\mathbb{Z})^d$ equals normalized Haar probability measure and is
$\Gamma_\mu$-invariant, and every non-torsion point $x \in \mathbb{T}^d \setminus
(\mathbb{Q}/\mathbb{Z})^d$ has dense $\Gamma_\mu$-orbit.

References:
* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162, Corollary 1.4.
* Y. Benoist and J.-F. Quint, *Stationary measures and invariant subsets of homogeneous spaces
  (III)*, Ann. of Math. (2) 178 (2013), no. 3, 1017–1059. -/
@[megatheorem_corollary]
theorem benoistQuint_torus_stiffness
    {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SpecialLinearGroup (Fin d) ℤ)]
    [BorelSpace (SpecialLinearGroup (Fin d) ℤ)]
    (μ : Measure (SpecialLinearGroup (Fin d) ℤ)) [IsProbabilityMeasure μ]
    (hsupp : IsCompact (Measure.support μ))
    (hzar : IsZariskiDenseSL ((supportSubgroup μ).map (slzToSLR d))) :
    (∀ ν : Measure (Fin d → AddCircle (1 : ℝ)),
      (∀ x, ν {x} = 0) →
      IsErgodicStationaryMeasure μ ν →
      ν = Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ)) ∧
        SMulInvariantMeasure (supportSubgroup μ) (Fin d → AddCircle (1 : ℝ)) ν) ∧
    (∀ x : Fin d → AddCircle (1 : ℝ),
      ¬ IsRationalTorusPoint x → Dense (MulAction.orbit (supportSubgroup μ) x)) := by
  let _ : NormedAddCommGroup (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
    Matrix.linftyOpNormedSpace
  obtain ⟨μASL, hHaar, hReg, hLat⟩ :=
    exists_haar_isMeasureLattice_affineSLIntSubgroup (d := d) (by omega)
  let μ₀ : Measure (SpecialLinearGroup (Fin d) ℝ) := Measure.map (slzToSLR d) μ
  have hslz_cont : Continuous (slzToSLR d) := continuous_of_discreteTopology
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hslz_cont.measurable.aemeasurable).mpr inferInstance
  have hμ₀_supp : IsCompact μ₀.support := by
    rw [support_map_of_isCompact_support hslz_cont hsupp]
    exact hsupp.image hslz_cont
  have hμ₀_sg : supportSubgroup μ₀ = (supportSubgroup μ).map (slzToSLR d) :=
    supportSubgroup_map_of_isCompact_support hslz_cont hsupp
  have hμ₀_zar : IsZariskiDenseSL (supportSubgroup μ₀) := hμ₀_sg ▸ hzar
  let ρ := affineSLLinearHom d
  have hρ_cont : Continuous ρ := continuous_affineSLLinearHom d
  have hμA_sg : supportSubgroup (Measure.map ρ μ₀) = (supportSubgroup μ₀).map ρ :=
    supportSubgroup_map_of_isCompact_support hρ_cont hμ₀_supp
  obtain ⟨hBQ_meas, hBQ_orb⟩ := benoistQuint_lieGroup_stiffness (E := affineSLLieModel d)
    (G := AffineSL d) μASL (affineSLIntSubgroup d) hLat hd ρ hρ_cont μ₀ hμ₀_supp hμ₀_zar
  let ι := torusToAffineSLQuotient d
  have hι_ce : Topology.IsClosedEmbedding ι := isClosedEmbedding_torusToAffineSLQuotient d
  have hι_me : MeasurableEmbedding ι := hι_ce.measurableEmbedding
  refine ⟨?_, ?_⟩
  · intro ν hnoatom hstat
    have hprob_ν : IsProbabilityMeasure ν := hstat.isProbabilityMeasure
    let νA := Measure.map ι ν
    have hstatA : IsErgodicStationaryMeasure (Measure.map ρ μ₀) νA :=
      isErgodicStationaryMeasure_map_torusToAffineSLQuotient μ ν hstat
    obtain ⟨L, g, hsupp_le_L, hL_closed, _, μL, _, hμL_inv, hμL_map, hνA_supp⟩ :=
      hBQ_meas νA hstatA
    have hνA_inv : SMulInvariantMeasure L (AffineSL d ⧸ affineSLIntSubgroup d) νA := by
      rw [← hμL_map]
      exact smulInvariantMeasure_map_homogeneousOrbitMap (affineSLIntSubgroup d) L g μL hμL_inv
    have hνA_compl : νA (Set.range ι)ᶜ = 0 := by
      rw [Measure.map_apply hι_me.measurable hι_ce.isClosed_range.measurableSet.compl]
      have : ι ⁻¹' (Set.range ι)ᶜ = ∅ := by ext x; simp
      rw [this, measure_empty]
    have horb_sub :
        MulAction.orbit L (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d) ⊆
        Set.range ι := by
      rw [← hνA_supp]
      exact Measure.support_subset_of_isClosed hι_ce.isClosed_range hνA_compl
    rcases closed_subgroup_orbit_subset_range_dichotomy hd hμ₀_zar hL_closed
        (hμA_sg ▸ hsupp_le_L) horb_sub with htrans_in_L | hL_countable
    · have hadd_inv : Measure.IsAddLeftInvariant ν := by
        refine ⟨fun a ↦ ?_⟩
        ext s hs
        rw [Measure.map_apply (continuous_const_add a).measurable hs]
        let w : Fin d → ℝ := fun i ↦ Quotient.out (a i)
        have haw : a = fun i ↦ (w i : AddCircle (1 : ℝ)) :=
          funext fun i ↦ (Quotient.out_eq _).symm
        let l : L := ⟨⟨1, w⟩, htrans_in_L w⟩
        have hιs_meas : MeasurableSet (ι '' s) := hι_me.measurableSet_image.mpr hs
        have hpre_eq : (l • ·) ⁻¹' (ι '' s) = ι '' ((a + ·) ⁻¹' s) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_image, Subgroup.smul_def, l]
          constructor
          · rintro ⟨x, hx, hly⟩
            have hy_eq : y = ι (x - a) := by
              have h1 : (⟨1, -w⟩ : AffineSL d) • ((⟨1, w⟩ : AffineSL d) • y) = y := by
                rw [← mul_smul]
                have hmul : (⟨1, -w⟩ : AffineSL d) * ⟨1, w⟩ = 1 :=
                  AffineSL.ext (by simp) (by
                    rw [affineSL_mul_trans, Matrix.SpecialLinearGroup.coe_one,
                      Matrix.one_mulVec, neg_add_cancel, affineSL_one_trans])
                rw [hmul, one_smul]
              rw [← h1, ← hly]
              have htr := torusToAffineSLQuotient_trans_smul d (-w) x
              rw [← htr]
              congr 1; ext i; rw [haw]; simp [sub_eq_add_neg]
            refine ⟨x - a, ?_, hy_eq.symm⟩
            simpa [add_sub_cancel] using hx
          · rintro ⟨x, hx, rfl⟩
            refine ⟨a + x, hx, ?_⟩
            have htr := torusToAffineSLQuotient_trans_smul d w x
            rw [← htr]
            congr 1; ext i; rw [haw]; simp [add_comm]
        have hinv_l := @SMulInvariantMeasure.measure_preimage_smul L _ _ _ _ hνA_inv l _ hιs_meas
        rw [hpre_eq] at hinv_l
        have hνA_img : ∀ t : Set (Fin d → AddCircle (1 : ℝ)), MeasurableSet t →
            νA (ι '' t) = ν t := fun t ht ↦ by
          rw [Measure.map_apply hι_me.measurable (hι_me.measurableSet_image.mpr ht),
            Set.preimage_image_eq t hι_me.injective]
        rw [hνA_img _ (hs.preimage (continuous_const_add a).measurable), hνA_img _ hs] at hinv_l
        exact hinv_l
      have hν_eq : ν = Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ)) := by
        have hsmul := Measure.isAddLeftInvariant_eq_smul ν
          (Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ)))
        have hc : Measure.addHaarScalarFactor ν
            (Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ))) = 1 := by
          have huniv := congrArg (fun m ↦ m Set.univ) hsmul
          simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
          exact ENNReal.coe_eq_one.mp huniv.symm
        rw [hc, one_smul] at hsmul
        exact hsmul
      refine ⟨hν_eq, ⟨fun γ s hs ↦ ?_⟩⟩
      rw [hν_eq]
      exact measure_preimage_smul (Dynamics.addHaarProbMeasure (Fin d → AddCircle (1 : ℝ)))
        (γ : SpecialLinearGroup (Fin d) ℤ) s
    · exfalso
      have hνA_noatom : ∀ y : AffineSL d ⧸ affineSLIntSubgroup d, νA {y} = 0 := fun y ↦ by
        rw [Measure.map_apply hι_me.measurable (measurableSet_singleton y)]
        by_cases hy : y ∈ Set.range ι
        · obtain ⟨x, rfl⟩ := hy
          have hpre : ι ⁻¹' {ι x} = {x} := by
            ext z; simp [hι_me.injective.eq_iff]
          rw [hpre, hnoatom x]
        · have hpre : ι ⁻¹' {y} = ∅ := by
            ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            intro h; exact hy ⟨z, h⟩
          rw [hpre, measure_empty]
      have horb_cnt : (MulAction.orbit L
          (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d)).Countable :=
        Set.countable_range _
      have hmeas_zero : νA νA.support = 0 := by
        rw [hνA_supp]
        have hunion : MulAction.orbit L
            (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d) =
            ⋃ y ∈ MulAction.orbit L
              (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d), {y} := by
          ext z; simp
        rw [hunion]
        exact (MeasureTheory.measure_biUnion_null_iff horb_cnt).mpr fun y _ ↦ hνA_noatom y
      have hmeas_one : νA νA.support = 1 := by
        have hsum : νA νA.support + νA νA.supportᶜ = 1 := by
          rw [← measure_union disjoint_compl_right Measure.isClosed_support.measurableSet.compl,
            Set.union_compl_self, measure_univ]
        rwa [Measure.measure_compl_support, add_zero] at hsum
      exact zero_ne_one (hmeas_zero.symm.trans hmeas_one)
  · intro x hnotrat
    obtain ⟨L, νL, hsupp_le_L, hL_closed, hclos_eq, hνL_prob, hνL_inv, hνL_supp⟩ :=
      hBQ_orb (ι x)
    have horb_img : MulAction.orbit (supportSubgroup (Measure.map ρ μ₀)) (ι x) =
        ι '' MulAction.orbit (supportSubgroup μ) x := by
      rw [hμA_sg, hμ₀_sg]
      ext y
      simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, SetLike.exists, Subgroup.mem_map,
        Set.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, rfl⟩
        exact ⟨γ • x, ⟨γ, hγ, rfl⟩, torusToAffineSLQuotient_smul d γ x⟩
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨ρ (slzToSLR d γ), ⟨slzToSLR d γ, ⟨γ, hγ, rfl⟩, rfl⟩,
          (torusToAffineSLQuotient_smul d γ x).symm⟩
    have horb_sub : MulAction.orbit L (ι x) ⊆ Set.range ι := by
      rw [← hclos_eq, horb_img]
      exact closure_minimal (Set.image_subset_range _ _) hι_ce.isClosed_range
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ι x)
    rcases closed_subgroup_orbit_subset_range_dichotomy hd hμ₀_zar hL_closed
        (hμA_sg ▸ hsupp_le_L) (hg ▸ horb_sub) with htrans_in_L | hL_countable
    · have hrange_sub : Set.range ι ⊆ MulAction.orbit L (ι x) := by
        rintro _ ⟨y, rfl⟩
        let w : Fin d → ℝ := fun i ↦ Quotient.out (y i - x i)
        refine ⟨⟨⟨1, w⟩, htrans_in_L w⟩, ?_⟩
        change (⟨1, w⟩ : AffineSL d) • ι x = ι y
        rw [← torusToAffineSLQuotient_trans_smul d w x]
        congr 1; ext i; simp [w, Quotient.out_eq]
      have hclos_img : closure (ι '' MulAction.orbit (supportSubgroup μ) x) =
          ι '' closure (MulAction.orbit (supportSubgroup μ) x) :=
        hι_ce.closure_image_eq _
      rw [horb_img, hclos_img] at hclos_eq
      rw [dense_iff_closure_eq]
      ext y
      simp only [Set.mem_univ, iff_true]
      have hy : ι y ∈ ι '' closure (MulAction.orbit (supportSubgroup μ) x) := by
        rw [hclos_eq]
        exact hrange_sub ⟨y, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hy
      rwa [hι_me.injective hzy] at hz
    · exfalso
      have horb_cnt : (MulAction.orbit L (ι x)).Countable := Set.countable_range _
      have hmeas_one : νL (MulAction.orbit L (ι x)) = 1 := by
        rw [← hνL_supp]
        have hsum : νL νL.support + νL νL.supportᶜ = 1 := by
          rw [← measure_union disjoint_compl_right Measure.isClosed_support.measurableSet.compl,
            Set.union_compl_self, measure_univ]
        rwa [Measure.measure_compl_support, add_zero] at hsum
      have hex_pos : ∃ y ∈ MulAction.orbit L (ι x), νL {y} ≠ 0 := by
        by_contra hall; push Not at hall
        have hunion : MulAction.orbit L (ι x) = ⋃ y ∈ MulAction.orbit L (ι x), {y} := by
          ext z; simp
        have h0 : νL (MulAction.orbit L (ι x)) = 0 := by
          rw [hunion]; exact (MeasureTheory.measure_biUnion_null_iff horb_cnt).mpr hall
        exact zero_ne_one (h0.symm.trans hmeas_one)
      obtain ⟨y, ⟨l₀, rfl⟩, hy_ne⟩ := hex_pos
      have hconst : ∀ z ∈ MulAction.orbit L (ι x), νL {z} = νL {l₀ • ι x} := by
        rintro _ ⟨l, rfl⟩
        have hpre : ((l * l₀⁻¹) • ·) ⁻¹' ({l • ι x} : Set _) = {l₀ • ι x} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro h
            have h1 := congrArg ((l * l₀⁻¹)⁻¹ • ·) h
            simpa [mul_smul, inv_smul_smul, _root_.mul_inv_rev] using h1
          · rintro rfl
            simp [mul_smul]
        have hinv := @SMulInvariantMeasure.measure_preimage_smul L _ _ _ _ hνL_inv
          (l * l₀⁻¹) {l • ι x} (measurableSet_singleton _)
        rw [hpre] at hinv
        exact hinv.symm
      have horbL_fin : (MulAction.orbit L (ι x)).Finite := by
        by_contra hinf
        have : Infinite (MulAction.orbit L (ι x)) := Set.infinite_coe_iff.mpr hinf
        have hlt : νL {l₀ • ι x} < ⊤ := measure_lt_top νL _
        have hr_pos : 0 < (νL {l₀ • ι x}).toReal := ENNReal.toReal_pos hy_ne hlt.ne
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (νL {l₀ • ι x}).toReal)
        let emb : ℕ ↪ MulAction.orbit L (ι x) := Infinite.natEmbedding _
        let f : ℕ ↪ (AffineSL d ⧸ affineSLIntSubgroup d) :=
          ⟨fun k ↦ (emb k).1, Subtype.val_injective.comp emb.injective⟩
        let S : Finset (AffineSL d ⧸ affineSLIntSubgroup d) := (Finset.range n).map f
        have hcard : S.card = n := by
          rw [Finset.card_map, Finset.card_range]
        have hsum : νL (S : Set _) = ∑ z ∈ S, νL {z} := by
          have hset : (S : Set _) = ⋃ z ∈ S, {z} := by ext w; simp
          rw [hset]
          exact measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
            fun a _ ↦ measurableSet_singleton a
        have hS_const : ∀ z ∈ S, νL {z} = νL {l₀ • ι x} := fun z hz ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hz
          exact hconst _ (emb k).2
        rw [Finset.sum_congr rfl hS_const, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
        have hle : (n : ℝ≥0∞) * νL {l₀ • ι x} ≤ 1 := by
          rw [← hsum]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        have hle_real : (n : ℝ) * (νL {l₀ • ι x}).toReal ≤ 1 := by
          simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top hle
        have hlt_real : 1 < (n : ℝ) * (νL {l₀ • ι x}).toReal := (div_lt_iff₀ hr_pos).mp hn
        linarith
      have hfin_orb : (MulAction.orbit (supportSubgroup μ) x).Finite := by
        have hsub : ι '' MulAction.orbit (supportSubgroup μ) x ⊆ MulAction.orbit L (ι x) := by
          rw [← hclos_eq, horb_img]
          exact subset_closure
        exact (horbL_fin.subset hsub).of_finite_image hι_me.injective.injOn
      exact hnotrat (isRationalTorusPoint_of_finite_orbit_zariskiDense hd hzar hfin_orb)

end Pillars

/-! ### 3. Sanov Thin-Subgroup Torus Orbit Dichotomy and Joint Non-Vacuity -/

section SanovDichotomy

/-- **Benoist–Quint Sanov Torus Dichotomy**: for `thinSanovStepMeasure` and `thinSanovSubgroup`
acting on `𝕋² = Fin 2 → AddCircle (1 : ℝ)`, every non-atomic ergodic stationary Borel
probability measure equals normalized Haar probability measure and is
`thinSanovSubgroup`-invariant, and every orbit is finite iff its basepoint is rational torsion
and dense iff it is not rational torsion. -/
@[megatheorem_corollary]
theorem benoistQuint_thinSanov_torus_dichotomy :
    (∀ ν : Measure (Fin 2 → AddCircle (1 : ℝ)),
      (∀ x, ν {x} = 0) →
      IsErgodicStationaryMeasure thinSanovStepMeasure ν →
      ν = Dynamics.addHaarProbMeasure (Fin 2 → AddCircle (1 : ℝ)) ∧
        SMulInvariantMeasure thinSanovSubgroup (Fin 2 → AddCircle (1 : ℝ)) ν) ∧
    (∀ x : Fin 2 → AddCircle (1 : ℝ),
      ((MulAction.orbit thinSanovSubgroup x).Finite ↔ IsRationalTorusPoint x) ∧
      (Dense (MulAction.orbit thinSanovSubgroup x) ↔ ¬ IsRationalTorusPoint x)) := by
  have hzar :
      IsZariskiDenseSL ((supportSubgroup thinSanovStepMeasure).map (slzToSLR 2)) := by
    rw [supportSubgroup_thinSanovStepMeasure]
    exact isZariskiDenseSL_thinSanovSubgroup
  obtain ⟨hmeas, hdense⟩ := benoistQuint_torus_stiffness (d := 2) (by decide)
    thinSanovStepMeasure isCompact_support_thinSanovStepMeasure hzar
  refine ⟨?_, ?_⟩
  · intro ν hnoatom hstat
    obtain ⟨hhaar, hinv⟩ := hmeas ν hnoatom hstat
    refine ⟨hhaar, ⟨fun g s hs ↦ ?_⟩⟩
    have hg : (g : SpecialLinearGroup (Fin 2) ℤ) ∈ supportSubgroup thinSanovStepMeasure := by
      rw [supportSubgroup_thinSanovStepMeasure]
      exact g.2
    exact @SMulInvariantMeasure.measure_preimage_smul
      (supportSubgroup thinSanovStepMeasure) (Fin 2 → AddCircle (1 : ℝ)) _ _ _ hinv
      ⟨g.1, hg⟩ s hs
  · intro x
    have hfin := finite_orbit_thinSanovSubgroup_iff_isRationalTorusPoint x
    refine ⟨hfin, ⟨?_, ?_⟩⟩
    · intro hd_orb hrat
      have hfinite : (MulAction.orbit thinSanovSubgroup x).Finite := hfin.mpr hrat
      have hclosed : IsClosed (MulAction.orbit thinSanovSubgroup x) := hfinite.isClosed
      have huniv : MulAction.orbit thinSanovSubgroup x = Set.univ := by
        rw [← hclosed.closure_eq]
        exact hd_orb.closure_eq
      have hinf_univ : (Set.univ : Set (Fin 2 → AddCircle (1 : ℝ))).Infinite := by
        have : Infinite (Fin 2 → AddCircle (1 : ℝ)) := infinite_fin_addCircle (by decide)
        exact Set.infinite_univ
      exact hinf_univ (huniv ▸ hfinite)
    · intro hnotrat
      have hd_supp := hdense x hnotrat
      have horb_eq : MulAction.orbit (supportSubgroup thinSanovStepMeasure) x =
          MulAction.orbit thinSanovSubgroup x := by
        ext y
        simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, SetLike.exists,
          supportSubgroup_thinSanovStepMeasure]
      rwa [horb_eq] at hd_supp

example :
    IsProbabilityMeasure thinSanovStepMeasure ∧
      IsCompact (Measure.support thinSanovStepMeasure) ∧
      IsZariskiDenseSL ((supportSubgroup thinSanovStepMeasure).map (slzToSLR 2)) ∧
      ¬ IsRationalTorusPoint
        (fun i : Fin 2 ↦ if i = 0 then (Real.sqrt 2 : AddCircle (1 : ℝ)) else 0) := by
  refine ⟨isProbabilityMeasure_thinSanovStepMeasure,
    isCompact_support_thinSanovStepMeasure, ?_, ?_⟩
  · rw [supportSubgroup_thinSanovStepMeasure]
    exact isZariskiDenseSL_thinSanovSubgroup
  · intro hrat
    obtain ⟨q, hq, hqx⟩ := hrat.exists_pos_nsmul_eq_zero
    have h0 :
        (q • (fun i : Fin 2 ↦ if i = 0 then (Real.sqrt 2 : AddCircle (1 : ℝ)) else 0)) 0 =
        0 := by
      rw [hqx, Pi.zero_apply]
    simp only [Pi.smul_apply, ↓reduceIte] at h0
    rw [nsmul_coe_addCircle] at h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    rw [zsmul_one] at hk
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt : Real.sqrt 2 = (((k : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff hq_pos.ne').mpr (by linarith)
    exact irrational_sqrt_two ⟨(k : ℚ) / (q : ℚ), hsqrt.symm⟩

end SanovDichotomy

end PaperLib.Dynamics.BenoistQuint
