module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Jewett's Cone Topology on Regular Finite Borel Measures

Let $K$ be a topological measurable space. This module introduces the positive cone
`MeasureTheory.ConeMeasure K` of regular finite Borel measures on $K$, equipped with addition,
nonnegative real scalar multiplication, total mass $\mu(K) \in \mathbb{R}$, and Jewett's cone
topology induced by total mass together with integration against compactly supported continuous
real functions $C_c(K, \mathbb{R})$.

When $K$ is locally compact Hausdorff with its Borel $\sigma$-algebra, the cone topology is
Hausdorff, addition and $\mathbb{R}_{\ge 0}$-scalar multiplication are continuous, the canonical
embedding into the normed space `MeasureTheory.VectorMeasure.regularSubmodule K ℂ` is injective and
linear over $\mathbb{R}_{\ge 0}$, the Dirac embedding $x \mapsto \delta_x$ is continuous, the
probability slice $\mathcal{P}(K) = \{\mu \mid \mu(K) = 1\}$ is closed, and Jewett's density
theorem shows that the subcone $M_F^+(K)$ of finite nonnegative combinations of Dirac masses is
dense in `MeasureTheory.ConeMeasure K`.

When $K$ is compact Hausdorff with its Borel $\sigma$-algebra, Dunkl's theorem shows that
cone-topology convergence coincides with weak* convergence against $C(K, \mathbb{R})$ and
$C(K, \mathbb{C})$, and that every mass-bounded sublevel set $\{\mu \mid \mu(K) \le C\}$ is
compact (via Tychonoff's theorem and the Riesz–Markov–Kakutani representation theorem). In
particular, $\mathcal{P}(K)$ is compact and `MeasureTheory.ConeMeasure K` is locally compact.

## Main declarations

- `MeasureTheory.ConeMeasure`: structure of regular finite measures on $K$, with `CoeOut` to
  `Measure K`, `AddCommMonoid`, `Module ℝ≥0`, `ConeMeasure.mass`, and `@[simp]` lemmas.
- `MeasureTheory.ConeMeasure.instTopologicalSpace`, `MeasureTheory.ConeMeasure.tendsto_iff`,
  `MeasureTheory.ConeMeasure.continuous_mass`,
  `MeasureTheory.ConeMeasure.continuous_integral_compactlySupported`,
  `MeasureTheory.ConeMeasure.instT2Space`, `MeasureTheory.ConeMeasure.instContinuousAdd`,
  `MeasureTheory.ConeMeasure.instContinuousSMul`: Jewett's cone topology and topological cone
  structure.
- `MeasureTheory.ConeMeasure.toRegularSubmodule`,
  `MeasureTheory.ConeMeasure.toRegularSubmodule_injective`,
  `MeasureTheory.ConeMeasure.toRegularSubmodule_add`,
  `MeasureTheory.ConeMeasure.toRegularSubmodule_smul`: canonical embedding into complex scalar
  measures of regular variation (`MeasureTheory.VectorMeasure.regularSubmodule K ℂ`).
- `MeasureTheory.ConeMeasure.dirac`, `MeasureTheory.ConeMeasure.continuous_dirac`,
  `MeasureTheory.ConeMeasure.probSet`, `MeasureTheory.ConeMeasure.isClosed_probSet`,
  `MeasureTheory.ConeMeasure.dirac_mem_probSet`, `MeasureTheory.ConeMeasure.finiteSupportSet`,
  `MeasureTheory.ConeMeasure.dense_finiteSupportSet`: Dirac measures, probability measures, and
  Jewett's density theorem.
- `MeasureTheory.ConeMeasure.tendsto_iff_forall_continuousMap_tendsto`,
  `MeasureTheory.ConeMeasure.tendsto_iff_forall_continuousMap_complex_tendsto`,
  `MeasureTheory.ConeMeasure.isCompact_mass_le`, `MeasureTheory.ConeMeasure.isCompact_probSet`,
  `MeasureTheory.ConeMeasure.instLocallyCompactSpace`: Dunkl's theorem on compact Hausdorff
  spaces.
- `MeasureTheory.ConeMeasure.dirac_punit_ne_zero`,
  `MeasureTheory.ConeMeasure.not_compactSpace_punit`: positive non-degeneracy witness and
  negative compactness witness without mass bounds.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped CompactlySupported ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: The Cone of Regular Finite Borel Measures -/

section ConeMeasure

/-- A regular finite Borel measure on a topological measurable space $K$. -/
@[ext]
structure ConeMeasure (K : Type*) [TopologicalSpace K] [MeasurableSpace K] where
  /-- The underlying measure on $K$. -/
  toMeasure : Measure K
  /-- Finiteness of the underlying measure. -/
  [isFiniteMeasure : IsFiniteMeasure toMeasure]
  /-- Inner and outer regularity of the underlying measure. -/
  [regular : toMeasure.Regular]

attribute [instance] ConeMeasure.isFiniteMeasure ConeMeasure.regular

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]

namespace ConeMeasure

/-- Coercion from `ConeMeasure K` to `Measure K`. -/
instance instCoeOutMeasure : CoeOut (ConeMeasure K) (Measure K) where
  coe := ConeMeasure.toMeasure

@[simp]
theorem coe_mk (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] :
    (({ toMeasure := μ } : ConeMeasure K) : Measure K) = μ :=
  rfl

/-- `ConeMeasure.toMeasure` is injective. -/
theorem toMeasure_injective :
    Function.Injective (ConeMeasure.toMeasure : ConeMeasure K → Measure K) :=
  fun _ _ h ↦ ConeMeasure.ext h

/-- Coercion to `Measure K` is injective. -/
theorem coe_injective : Function.Injective (fun μ : ConeMeasure K ↦ (μ : Measure K)) :=
  toMeasure_injective

/-- The zero measure in `ConeMeasure K`. -/
instance instZero : Zero (ConeMeasure K) where
  zero := ⟨0⟩

@[simp]
theorem coe_zero : ((0 : ConeMeasure K) : Measure K) = 0 :=
  rfl

/-- Addition of regular finite measures in `ConeMeasure K`. -/
instance instAdd : Add (ConeMeasure K) where
  add μ ν :=
    { toMeasure := (μ : Measure K) + (ν : Measure K)
      isFiniteMeasure := inferInstance
      regular :=
        { outerRegular := fun {A} hA r hr ↦ by
            rw [add_apply] at hr
            have hfin : (μ : Measure K) A + (ν : Measure K) A < ⊤ :=
              hr.trans_le le_top
            have hμfin : (μ : Measure K) A ≠ ⊤ :=
              ne_top_of_lt (lt_of_le_of_lt le_self_add hfin)
            have hνfin : (ν : Measure K) A ≠ ⊤ :=
              ne_top_of_lt (lt_of_le_of_lt le_add_self hfin)
            obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_pos_sum_of_countable
              (tsub_pos_iff_lt.mpr hr).ne' (Fin 2)
            let δ := min (ε 0) (ε 1)
            have hδ : 0 < δ := lt_min (hε0 0) (hε0 1)
            obtain ⟨U₁, hAU₁, hU₁o, hU₁lt⟩ := μ.regular.outerRegular hA ((μ : Measure K) A + δ)
              (ENNReal.lt_add_right hμfin (ENNReal.coe_ne_zero.mpr (ne_of_gt hδ)))
            obtain ⟨U₂, hAU₂, hU₂o, hU₂lt⟩ := ν.regular.outerRegular hA ((ν : Measure K) A + δ)
              (ENNReal.lt_add_right hνfin (ENNReal.coe_ne_zero.mpr (ne_of_gt hδ)))
            refine ⟨U₁ ∩ U₂, Set.subset_inter hAU₁ hAU₂, hU₁o.inter hU₂o, ?_⟩
            rw [add_apply]
            calc (μ : Measure K) (U₁ ∩ U₂) + (ν : Measure K) (U₁ ∩ U₂)
                ≤ (μ : Measure K) U₁ + (ν : Measure K) U₂ :=
                  add_le_add (measure_mono Set.inter_subset_left)
                    (measure_mono Set.inter_subset_right)
              _ < ((μ : Measure K) A + δ) + ((ν : Measure K) A + δ) :=
                  ENNReal.add_lt_add hU₁lt hU₂lt
              _ = ((μ : Measure K) A + (ν : Measure K) A) + (δ + δ) := by ac_rfl
              _ ≤ ((μ : Measure K) A + (ν : Measure K) A) + ((ε 0 : ℝ≥0∞) + (ε 1 : ℝ≥0∞)) :=
                  add_le_add le_rfl (add_le_add
                    (ENNReal.coe_le_coe.mpr (min_le_left _ _))
                    (ENNReal.coe_le_coe.mpr (min_le_right _ _)))
              _ < ((μ : Measure K) A + (ν : Measure K) A) +
                    (r - ((μ : Measure K) A + (ν : Measure K) A)) := by
                  have hε' : ((ε 0 : ℝ≥0∞) + (ε 1 : ℝ≥0∞)) <
                      r - ((μ : Measure K) A + (ν : Measure K) A) := by
                    simpa [tsum_fintype, Fin.sum_univ_two] using hε
                  exact ENNReal.add_lt_add_left hfin.ne hε'
              _ = r := add_tsub_cancel_of_le hr.le
          innerRegular := fun {A} hA r hr ↦ by
            rw [add_apply] at hr
            by_cases hμ0 : (μ : Measure K) A = 0
            · rw [hμ0, zero_add] at hr
              obtain ⟨K₂, hK₂A, hK₂c, hK₂r⟩ := ν.regular.innerRegular hA r hr
              exact ⟨K₂, hK₂A, hK₂c, by rw [add_apply]; exact hK₂r.trans_le le_add_self⟩
            · by_cases hν0 : (ν : Measure K) A = 0
              · rw [hν0, add_zero] at hr
                obtain ⟨K₁, hK₁A, hK₁c, hK₁r⟩ := μ.regular.innerRegular hA r hr
                exact ⟨K₁, hK₁A, hK₁c, by rw [add_apply]; exact hK₁r.trans_le le_self_add⟩
              · have hμfin : (μ : Measure K) A ≠ ⊤ := measure_ne_top _ _
                have hνfin : (ν : Measure K) A ≠ ⊤ := measure_ne_top _ _
                have hrfin : r < ⊤ := hr.trans_le le_top
                have hrt :
                    r.toNNReal < ((μ : Measure K) A).toNNReal + ((ν : Measure K) A).toNNReal := by
                  rw [← ENNReal.toNNReal_add hμfin hνfin]
                  exact (ENNReal.toNNReal_lt_toNNReal hrfin.ne
                    (ENNReal.add_ne_top.mpr ⟨hμfin, hνfin⟩)).mpr hr
                have hμpos : (0 : ℝ≥0) < ((μ : Measure K) A).toNNReal :=
                  ENNReal.toNNReal_pos hμ0 hμfin
                have hνpos : (0 : ℝ≥0) < ((ν : Measure K) A).toNNReal :=
                  ENNReal.toNNReal_pos hν0 hνfin
                obtain ⟨a, ha0, ha⟩ := exists_between hμpos
                obtain ⟨b, hb0, hb⟩ := exists_between hνpos
                have hdiff : (0 : ℝ≥0) <
                    ((μ : Measure K) A).toNNReal + ((ν : Measure K) A).toNNReal - r.toNNReal :=
                  tsub_pos_iff_lt.mpr hrt
                let δ := min (((μ : Measure K) A).toNNReal - a)
                  (min (((ν : Measure K) A).toNNReal - b)
                    ((((μ : Measure K) A).toNNReal +
                      ((ν : Measure K) A).toNNReal - r.toNNReal) / 2))
                let r₁ : ℝ≥0 := ((μ : Measure K) A).toNNReal - δ / 2
                let r₂ : ℝ≥0 := ((ν : Measure K) A).toNNReal - δ / 2
                have hδpos : (0 : ℝ≥0) < δ :=
                  lt_min (tsub_pos_iff_lt.mpr ha) (lt_min (tsub_pos_iff_lt.mpr hb) (half_pos hdiff))
                have hr₁lt : ENNReal.ofNNReal r₁ < (μ : Measure K) A := by
                  rw [← ENNReal.coe_toNNReal hμfin, ENNReal.coe_lt_coe]
                  exact tsub_lt_self hμpos (half_pos hδpos)
                have hr₂lt : ENNReal.ofNNReal r₂ < (ν : Measure K) A := by
                  rw [← ENNReal.coe_toNNReal hνfin, ENNReal.coe_lt_coe]
                  exact tsub_lt_self hνpos (half_pos hδpos)
                obtain ⟨K₁, hK₁A, hK₁c, hK₁r⟩ := μ.regular.innerRegular hA _ hr₁lt
                obtain ⟨K₂, hK₂A, hK₂c, hK₂r⟩ := ν.regular.innerRegular hA _ hr₂lt
                refine ⟨K₁ ∪ K₂, Set.union_subset hK₁A hK₂A, hK₁c.union hK₂c, ?_⟩
                have hr_le_sum : r < ENNReal.ofNNReal r₁ + ENNReal.ofNNReal r₂ := by
                  rw [← ENNReal.coe_toNNReal hrfin.ne, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
                  have hδ_le_diff : δ ≤
                      (((μ : Measure K) A).toNNReal +
                        ((ν : Measure K) A).toNNReal - r.toNNReal) / 2 :=
                    (min_le_right _ _).trans (min_le_right _ _)
                  have hδ_le_μ : δ ≤ ((μ : Measure K) A).toNNReal :=
                    (min_le_left _ _).trans tsub_le_self
                  have hδ_le_ν : δ ≤ ((ν : Measure K) A).toNNReal :=
                    ((min_le_right _ _).trans (min_le_left _ _)).trans tsub_le_self
                  have h1 : (r.toNNReal : ℝ) <
                      (((μ : Measure K) A).toNNReal : ℝ) +
                        (((ν : Measure K) A).toNNReal : ℝ) - (δ : ℝ) := by
                    have hle : ((δ : ℝ≥0) : ℝ) ≤
                        ((((μ : Measure K) A).toNNReal +
                          ((ν : Measure K) A).toNNReal - r.toNNReal) / 2 : ℝ≥0) :=
                      by exact_mod_cast hδ_le_diff
                    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_sub hrt.le, NNReal.coe_add]
                      at hle
                    linarith [(show (0 : ℝ) < (δ : ℝ) from hδpos)]
                  have hr₁_coe : (r₁ : ℝ) = (((μ : Measure K) A).toNNReal : ℝ) - (δ : ℝ) / 2 :=
                    NNReal.coe_sub ((half_le_self_iff.mpr zero_le).trans hδ_le_μ)
                  have hr₂_coe : (r₂ : ℝ) = (((ν : Measure K) A).toNNReal : ℝ) - (δ : ℝ) / 2 :=
                    NNReal.coe_sub ((half_le_self_iff.mpr zero_le).trans hδ_le_ν)
                  exact_mod_cast (show (r.toNNReal : ℝ) < (r₁ : ℝ) + (r₂ : ℝ) by linarith)
                rw [add_apply]
                exact hr_le_sum.trans (ENNReal.add_lt_add
                  (hK₁r.trans_le (measure_mono Set.subset_union_left))
                  (hK₂r.trans_le (measure_mono Set.subset_union_right))) } }

@[simp]
theorem coe_add (μ ν : ConeMeasure K) :
    ((μ + ν : ConeMeasure K) : Measure K) = (μ : Measure K) + (ν : Measure K) :=
  rfl

/-- Scalar multiplication by `ℝ≥0` on `ConeMeasure K`. -/
instance instSMulNNReal : SMul ℝ≥0 (ConeMeasure K) where
  smul c μ := ⟨c • (μ : Measure K)⟩

@[simp]
theorem coe_smul (c : ℝ≥0) (μ : ConeMeasure K) :
    ((c • μ : ConeMeasure K) : Measure K) = c • (μ : Measure K) :=
  rfl

/-- Additive commutative monoid structure on `ConeMeasure K`. -/
instance instAddCommMonoid : AddCommMonoid (ConeMeasure K) where
  add_assoc _ _ _ := ConeMeasure.ext (add_assoc _ _ _)
  zero_add _ := ConeMeasure.ext (zero_add _)
  add_zero _ := ConeMeasure.ext (add_zero _)
  add_comm _ _ := ConeMeasure.ext (add_comm _ _)
  nsmul := nsmulRec

/-- `ℝ≥0`-semimodule structure on `ConeMeasure K`. -/
instance instModuleNNReal : Module ℝ≥0 (ConeMeasure K) where
  one_smul _ := ConeMeasure.ext (one_smul ℝ≥0 _)
  mul_smul _ _ _ := ConeMeasure.ext (mul_smul _ _ _)
  smul_zero _ := ConeMeasure.ext (smul_zero _)
  smul_add _ _ _ := ConeMeasure.ext (smul_add _ _ _)
  add_smul _ _ _ := ConeMeasure.ext (add_smul _ _ _)
  zero_smul _ := ConeMeasure.ext (zero_smul ℝ≥0 _)

@[simp]
theorem coe_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → ConeMeasure K) :
    ((∑ i ∈ s, μ i : ConeMeasure K) : Measure K) = ∑ i ∈ s, (μ i : Measure K) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The total mass $\mu(K) \in \mathbb{R}$ of a regular finite Borel measure. -/
def mass (μ : ConeMeasure K) : ℝ :=
  (μ : Measure K).real Set.univ

/-- Definitional unfolding of `ConeMeasure.mass`. -/
theorem mass_def (μ : ConeMeasure K) : μ.mass = (μ : Measure K).real Set.univ :=
  rfl

/-- Total mass is nonnegative. -/
theorem mass_nonneg (μ : ConeMeasure K) : 0 ≤ μ.mass :=
  measureReal_nonneg

@[simp]
theorem mass_zero : (0 : ConeMeasure K).mass = 0 := by
  simp [mass]

@[simp]
theorem mass_add (μ ν : ConeMeasure K) : (μ + ν).mass = μ.mass + ν.mass := by
  simp [mass, measureReal_add_apply]

@[simp]
theorem mass_smul (c : ℝ≥0) (μ : ConeMeasure K) : (c • μ).mass = (c : ℝ) * μ.mass := by
  simp [mass, measureReal_nnreal_smul_apply]

@[simp]
theorem mass_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → ConeMeasure K) :
    (∑ i ∈ s, μ i).mass = ∑ i ∈ s, (μ i).mass := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- A regular finite measure has zero total mass if and only if it is zero. -/
theorem mass_eq_zero_iff (μ : ConeMeasure K) : μ.mass = 0 ↔ μ = 0 := by
  rw [mass, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero, ConeMeasure.ext_iff]
  rfl

/-! ### Part 2: Jewett's Cone Topology -/

/-- Jewett's cone topology on `ConeMeasure K`, induced by the total mass $\mu \mapsto \mu(K)$ and
the family of compactly supported continuous test integrals
$\mu \mapsto \int_K f \, d\mu$ ($f \in C_c(K, \mathbb{R})$). -/
instance instTopologicalSpace : TopologicalSpace (ConeMeasure K) :=
  TopologicalSpace.induced
    (fun μ : ConeMeasure K ↦ (μ.mass, fun f : C_c(K, ℝ) ↦ ∫ x, f x ∂(μ : Measure K)))
    inferInstance

/-- The defining map from `ConeMeasure K` into $\mathbb{R} \times \mathbb{R}^{C_c(K, \mathbb{R})}$
is topologically inducing. -/
theorem isInducing_mass_integral :
    IsInducing
      (fun μ : ConeMeasure K ↦ (μ.mass, fun f : C_c(K, ℝ) ↦ ∫ x, f x ∂(μ : Measure K))) :=
  ⟨rfl⟩

/-- Characterization of convergence in Jewett's cone topology: $\mu_i \to \mu$ if and only if
$\mu_i(K) \to \mu(K)$ and $\int_K f \, d\mu_i \to \int_K f \, d\mu$ for all
$f \in C_c(K, \mathbb{R})$. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {μs : ι → ConeMeasure K} {μ : ConeMeasure K} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) ∧
        ∀ f : C_c(K, ℝ),
          Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure K)) l
            (𝓝 (∫ x, f x ∂(μ : Measure K))) := by
  rw [isInducing_mass_integral.tendsto_nhds_iff, Prod.tendsto_iff, tendsto_pi_nhds]
  rfl

/-- Total mass is continuous in Jewett's cone topology. -/
@[fun_prop]
theorem continuous_mass : Continuous (ConeMeasure.mass : ConeMeasure K → ℝ) :=
  continuous_fst.comp isInducing_mass_integral.continuous

/-- Integration against any $f \in C_c(K, \mathbb{R})$ is continuous in Jewett's cone topology. -/
@[fun_prop]
theorem continuous_integral_compactlySupported (f : C_c(K, ℝ)) :
    Continuous (fun μ : ConeMeasure K ↦ ∫ x, f x ∂(μ : Measure K)) :=
  (continuous_apply f).comp (continuous_snd.comp isInducing_mass_integral.continuous)

/-- On a locally compact Hausdorff Borel space $K$, the mass-and-test-integral map is a
topological embedding. -/
theorem isEmbedding_mass_integral [LocallyCompactSpace K] [T2Space K] [BorelSpace K] :
    IsEmbedding
      (fun μ : ConeMeasure K ↦ (μ.mass, fun f : C_c(K, ℝ) ↦ ∫ x, f x ∂(μ : Measure K))) where
  toIsInducing := isInducing_mass_integral
  injective μ ν h := by
    have hint : ∀ f : C_c(K, ℝ),
        ∫ x, f x ∂(μ : Measure K) = ∫ x, f x ∂(ν : Measure K) :=
      fun f ↦ congrFun (congrArg Prod.snd h) f
    exact ConeMeasure.ext (Measure.ext_of_integral_eq_on_compactlySupported hint)

/-- Jewett's cone topology is Hausdorff whenever $K$ is locally compact Hausdorff with its Borel
$\sigma$-algebra. -/
instance instT2Space [LocallyCompactSpace K] [T2Space K] [BorelSpace K] :
    T2Space (ConeMeasure K) :=
  isEmbedding_mass_integral.t2Space

/-- Addition of regular finite Borel measures is continuous in Jewett's cone topology. -/
instance instContinuousAdd [OpensMeasurableSpace K] : ContinuousAdd (ConeMeasure K) where
  continuous_add := by
    rw [isInducing_mass_integral.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun f ↦ ?_)
    · have hmass : (fun p : ConeMeasure K × ConeMeasure K ↦ (p.1 + p.2).mass) =
          fun p ↦ p.1.mass + p.2.mass := funext fun p ↦ mass_add p.1 p.2
      rw [hmass]
      exact (continuous_mass.comp continuous_fst).add (continuous_mass.comp continuous_snd)
    · have hint : (fun p : ConeMeasure K × ConeMeasure K ↦
            ∫ x, f x ∂((p.1 + p.2 : ConeMeasure K) : Measure K)) =
          fun p ↦ (∫ x, f x ∂(p.1 : Measure K)) + ∫ x, f x ∂(p.2 : Measure K) :=
        funext fun p ↦ integral_add_measure f.integrable f.integrable
      rw [hint]
      exact ((continuous_integral_compactlySupported f).comp continuous_fst).add
        ((continuous_integral_compactlySupported f).comp continuous_snd)

/-- Scalar multiplication by $\mathbb{R}_{\ge 0}$ is continuous in Jewett's cone topology. -/
instance instContinuousSMul : ContinuousSMul ℝ≥0 (ConeMeasure K) where
  continuous_smul := by
    rw [isInducing_mass_integral.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun f ↦ ?_)
    · have hmass : (fun p : ℝ≥0 × ConeMeasure K ↦ (p.1 • p.2).mass) =
          fun p ↦ (p.1 : ℝ) * p.2.mass := funext fun p ↦ mass_smul p.1 p.2
      rw [hmass]
      exact (NNReal.continuous_coe.comp continuous_fst).mul (continuous_mass.comp continuous_snd)
    · have hint : (fun p : ℝ≥0 × ConeMeasure K ↦
            ∫ x, f x ∂((p.1 • p.2 : ConeMeasure K) : Measure K)) =
          fun p ↦ (p.1 : ℝ) * ∫ x, f x ∂(p.2 : Measure K) :=
        funext fun p ↦ by
          rw [coe_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
      rw [hint]
      exact (NNReal.continuous_coe.comp continuous_fst).mul
        ((continuous_integral_compactlySupported f).comp continuous_snd)

/-! ### Part 3: Canonical Embedding into `VectorMeasure.regularSubmodule K ℂ` -/

section RegularSubmodule

variable [BorelSpace K] [R1Space K]

/-- Canonical embedding of a regular finite Borel measure into the normed space
`MeasureTheory.VectorMeasure.regularSubmodule K ℂ` of complex scalar measures of regular
variation. -/
def toRegularSubmodule (μ : ConeMeasure K) : VectorMeasure.regularSubmodule K ℂ :=
  ⟨VectorMeasure.scalarMeasureOfReal (μ : Measure K).toSignedMeasure, by
    rw [VectorMeasure.mem_regularSubmodule, VectorMeasure.variation_scalarMeasureOfReal,
      Measure.variation_toSignedMeasure]
    exact μ.regular⟩

/-- Coercion of `toRegularSubmodule μ` to `VectorMeasure K ℂ`. -/
theorem toRegularSubmodule_coe (μ : ConeMeasure K) :
    ((μ.toRegularSubmodule : VectorMeasure.regularSubmodule K ℂ) : VectorMeasure K ℂ) =
      VectorMeasure.scalarMeasureOfReal (μ : Measure K).toSignedMeasure :=
  rfl

/-- Total-variation norm of `toRegularSubmodule μ` equals the total mass `μ.mass`. -/
@[simp]
theorem norm_toRegularSubmodule (μ : ConeMeasure K) : ‖μ.toRegularSubmodule‖ = μ.mass := by
  simp [VectorMeasure.regularSubmodule.norm_def, toRegularSubmodule, mass]

@[simp]
theorem toRegularSubmodule_zero :
    (0 : ConeMeasure K).toRegularSubmodule = 0 := by
  ext s
  simp [toRegularSubmodule]

/-- `ConeMeasure.toRegularSubmodule` preserves addition. -/
@[simp]
theorem toRegularSubmodule_add (μ ν : ConeMeasure K) :
    (μ + ν).toRegularSubmodule = μ.toRegularSubmodule + ν.toRegularSubmodule := by
  ext s
  simp [toRegularSubmodule, Measure.toSignedMeasure_add]

/-- `ConeMeasure.toRegularSubmodule` is homogeneous under $\mathbb{R}_{\ge 0}$-scalar
multiplication. -/
@[simp]
theorem toRegularSubmodule_smul (c : ℝ≥0) (μ : ConeMeasure K) :
    (c • μ).toRegularSubmodule = (c : ℂ) • μ.toRegularSubmodule := by
  ext s
  simp [toRegularSubmodule, Measure.toSignedMeasure_smul, NNReal.smul_def, Complex.real_smul]

/-- The canonical embedding `ConeMeasure K → VectorMeasure.regularSubmodule K ℂ` is injective. -/
theorem toRegularSubmodule_injective :
    Function.Injective
      (toRegularSubmodule : ConeMeasure K → VectorMeasure.regularSubmodule K ℂ) := by
  intro μ ν h
  have hvec : VectorMeasure.scalarMeasureOfReal (μ : Measure K).toSignedMeasure =
      (VectorMeasure.scalarMeasureOfReal (ν : Measure K).toSignedMeasure : VectorMeasure K ℂ) :=
    congrArg Subtype.val h
  have hsigned : (μ : Measure K).toSignedMeasure = (ν : Measure K).toSignedMeasure := by
    have hre := congrArg (VectorMeasure.scalarMeasureRealPart (𝕜 := ℂ)) hvec
    simpa using hre
  exact ConeMeasure.ext (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hsigned)

end RegularSubmodule

/-! ### Part 4: Dirac Measures, Probability Measures, and Jewett's Density Theorem -/

section DiracAndDensity

variable [T2Space K] [BorelSpace K]

/-- The Dirac point mass $\delta_x$ as a regular finite Borel measure on a Hausdorff Borel
space $K$. -/
def dirac (x : K) : ConeMeasure K where
  toMeasure := Measure.dirac x

@[simp]
theorem coe_dirac (x : K) : (dirac x : Measure K) = Measure.dirac x :=
  rfl

@[simp]
theorem mass_dirac (x : K) : (dirac x).mass = 1 := by
  simp [mass]

@[simp]
theorem toRegularSubmodule_dirac (x : K) :
    (dirac x).toRegularSubmodule = VectorMeasure.regularSubmodule.dirac x := by
  ext s
  by_cases hs : MeasurableSet s
  · by_cases hx : x ∈ s
    · simp [toRegularSubmodule, Measure.toSignedMeasure_apply_measurable hs,
        hx, VectorMeasure.dirac_apply_of_mem hs hx]
    · simp [toRegularSubmodule, Measure.toSignedMeasure_apply_measurable hs,
        hx, VectorMeasure.dirac_apply_of_notMem hx]
  · simp [toRegularSubmodule, hs, VectorMeasure.dirac]

/-- The Dirac embedding $x \mapsto \delta_x$ from $K$ into `ConeMeasure K` is continuous for
Jewett's cone topology. -/
@[fun_prop]
theorem continuous_dirac : Continuous (dirac : K → ConeMeasure K) := by
  rw [isInducing_mass_integral.continuous_iff]
  refine Continuous.prodMk ?_ (continuous_pi fun f ↦ ?_)
  · have hmass : (fun x : K ↦ (dirac x).mass) = fun _ ↦ (1 : ℝ) := funext mass_dirac
    rw [hmass]
    exact continuous_const
  · have hint : (fun x : K ↦ ∫ y, f y ∂(dirac x : Measure K)) = fun x ↦ f x :=
      funext fun x ↦ by simp [integral_dirac]
    rw [hint]
    exact f.continuous

end DiracAndDensity

/-- The set $\mathcal{P}(K)$ of regular Borel probability measures on $K$. -/
def probSet : Set (ConeMeasure K) :=
  {μ | μ.mass = 1}

@[simp]
theorem mem_probSet {μ : ConeMeasure K} : μ ∈ probSet ↔ μ.mass = 1 :=
  Iff.rfl

/-- The probability slice $\mathcal{P}(K)$ is closed in Jewett's cone topology. -/
theorem isClosed_probSet : IsClosed (probSet : Set (ConeMeasure K)) :=
  isClosed_eq continuous_mass continuous_const

/-- Every Dirac measure belongs to $\mathcal{P}(K)$. -/
theorem dirac_mem_probSet [T2Space K] [BorelSpace K] (x : K) : dirac x ∈ probSet :=
  mass_dirac x

/-- Every element of $\mathcal{P}(K)$ has an underlying probability measure. -/
theorem isProbabilityMeasure_of_mem_probSet {μ : ConeMeasure K} (hμ : μ ∈ probSet) :
    IsProbabilityMeasure (μ : Measure K) where
  measure_univ := by
    have h1 : (μ : Measure K).real Set.univ = 1 := hμ
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
    exact h1

/-- The cone $M_F^+(K)$ of finite $\mathbb{R}_{\ge 0}$-linear combinations of Dirac measures on
$K$. -/
def finiteSupportSet [T2Space K] [BorelSpace K] : Set (ConeMeasure K) :=
  {μ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (x : Fin n → K), μ = ∑ i : Fin n, c i • dirac (x i)}

/-- Every Dirac measure belongs to $M_F^+(K)$. -/
theorem dirac_mem_finiteSupportSet [T2Space K] [BorelSpace K] (x : K) :
    dirac x ∈ finiteSupportSet :=
  ⟨1, fun _ ↦ 1, fun _ ↦ x, by simp⟩

private lemma isLocallyFiniteMeasure_finsetSum {ι : Type*}
    (s : Finset ι) (ρ : ι → Measure K) [∀ i, IsLocallyFiniteMeasure (ρ i)] :
    IsLocallyFiniteMeasure (∑ i ∈ s, ρ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U₁, hU₁x, hU₁lt⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := ρ i) x
    have := ih
    obtain ⟨U₂, hU₂x, hU₂lt⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := ∑ j ∈ s, ρ j) x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁x hU₂x, ?_⟩
    rw [add_apply]
    exact ENNReal.add_lt_add
      ((measure_mono Set.inter_subset_left).trans_lt hU₁lt)
      ((measure_mono Set.inter_subset_right).trans_lt hU₂lt)

private lemma integral_finsetSum_measure [OpensMeasurableSpace K] {ι : Type*}
    (s : Finset ι) (ρ : ι → Measure K) [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (g : C_c(K, ℝ)) :
    ∫ x, g x ∂(∑ i ∈ s, ρ i) = ∑ i ∈ s, ∫ x, g x ∂(ρ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have := isLocallyFiniteMeasure_finsetSum s ρ
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure g.integrable g.integrable, ih]

omit [TopologicalSpace K] in
private lemma integrable_finsetSum_fun {ι : Type*} (s : Finset ι) (f : ι → K → ℝ)
    (ν : Measure K) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hsum]
    exact hi_int.add hs_int

omit [TopologicalSpace K] in
private lemma integral_finsetSum_fun {ι : Type*} (s : Finset ι) (f : ι → K → ℝ)
    (ν : Measure K) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := integrable_finsetSum_fun s f ν fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi, integral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Approximation of a regular finite measure $\mu$ on a locally compact Hausdorff Borel space
by a finite nonnegative combination of Dirac measures in a prescribed basic cone-topology
neighborhood. -/
private theorem exists_finiteSupport_approx [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    (μ : ConeMeasure K) {m : ℕ} (f : Fin m → C_c(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ (finiteSupportSet : Set (ConeMeasure K)),
      |ν.mass - μ.mass| < ε ∧
        ∀ k : Fin m, |∫ x, f k x ∂(ν : Measure K) - ∫ x, f k x ∂(μ : Measure K)| < ε := by
  classical
  have hbound : ∀ k : Fin m, ∃ B : ℝ, 0 < B ∧ ∀ x : K, |f k x| ≤ B := fun k ↦ by
    obtain ⟨B₀, hB₀⟩ := (f k).hasCompactSupport.exists_bound_of_continuous (f k).continuous
    refine ⟨max B₀ 1, by positivity, fun x ↦ ?_⟩
    exact (Real.norm_eq_abs _ ▸ hB₀ x).trans (le_max_left _ _)
  choose B hB_pos hB_le using hbound
  let Bmax : ℝ := ∑ k : Fin m, B k
  have hBmax_nonneg : 0 ≤ Bmax := Finset.sum_nonneg fun k _ ↦ (hB_pos k).le
  have hBk_le_Bmax : ∀ k : Fin m, B k ≤ Bmax := fun k ↦
    Finset.single_le_sum (fun j _ ↦ (hB_pos j).le) (Finset.mem_univ k)
  let C₀ : Set K := ⋃ k : Fin m, tsupport (f k)
  have hC₀_comp : IsCompact C₀ := isCompact_iUnion fun k ↦ (f k).hasCompactSupport
  let η : ℝ := ε / (4 * (2 * Bmax + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hC₁_ex : ∃ C₁ : Set K, IsCompact C₁ ∧ (μ : Measure K).real C₁ᶜ < η := by
    by_cases huniv : (μ : Measure K) Set.univ = 0
    · exact ⟨∅, isCompact_empty, by simpa [Measure.real, huniv] using hη⟩
    · have hsub_lt : (μ : Measure K) Set.univ - ENNReal.ofReal (η / 2) <
          (μ : Measure K) Set.univ :=
        ENNReal.sub_lt_self (measure_ne_top (μ : Measure K) _) huniv
          (ENNReal.ofReal_pos.2 (half_pos hη)).ne'
      obtain ⟨C₁, -, hC₁_comp, hC₁_gt⟩ := isOpen_univ.exists_lt_isCompact hsub_lt
      refine ⟨C₁, hC₁_comp, ?_⟩
      have hcompl : (μ : Measure K) C₁ᶜ = (μ : Measure K) Set.univ - (μ : Measure K) C₁ := by
        rw [← measure_compl hC₁_comp.measurableSet (measure_ne_top (μ : Measure K) _)]
      have hle : (μ : Measure K) C₁ᶜ ≤ ENNReal.ofReal (η / 2) := by
        rw [hcompl]
        exact tsub_le_iff_tsub_le.mp hC₁_gt.le
      calc (μ : Measure K).real C₁ᶜ
          ≤ (ENNReal.ofReal (η / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = η / 2 := ENNReal.toReal_ofReal (half_pos hη).le
        _ < η := half_lt_self hη
  obtain ⟨C₁, hC₁_comp, hC₁_compl⟩ := hC₁_ex
  let C : Set K := C₀ ∪ C₁
  have hC_comp : IsCompact C := hC₀_comp.union hC₁_comp
  have hC_compl_lt : (μ : Measure K).real Cᶜ < η :=
    (measureReal_mono (compl_subset_compl.2 subset_union_right)).trans_lt hC₁_compl
  have hfk_zero_of_notMem_C : ∀ (k : Fin m) {x : K}, x ∉ C → f k x = 0 := fun k x hxC ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hsupp
    exact hxC (Or.inl (mem_iUnion.2 ⟨k, hsupp⟩))
  let M : ℝ := μ.mass + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos μ.mass_nonneg zero_lt_one
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let U : K → Set K := fun y ↦ ⋂ k : Fin m, {x : K | |f k x - f k y| < δ}
  have hU_open : ∀ y : K, IsOpen (U y) := fun y ↦
    isOpen_iInter_of_finite fun k ↦
      isOpen_lt ((f k).continuous.sub continuous_const).abs continuous_const
  have hy_mem_U : ∀ y : K, y ∈ U y := fun y ↦ mem_iInter.2 fun k ↦ by simpa using hδ
  obtain ⟨t, htC, ht_fin, hC_sub_t⟩ := hC_comp.elim_finite_subcover_image
    (fun y _ ↦ hU_open y) (fun x hxC ↦ mem_biUnion hxC (hy_mem_U x))
  let ft : Finset K := ht_fin.toFinset
  let n : ℕ := ft.card
  let y : Fin n → K := fun i ↦ (ft.equivFin.symm i).1
  have hy_mem_C : ∀ i : Fin n, y i ∈ C := fun i ↦
    htC (ht_fin.mem_toFinset.mp (ft.equivFin.symm i).2)
  have hC_cover : C ⊆ ⋃ i : Fin n, U (y i) := by
    intro x hxC
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hC_sub_t hxC)
    refine mem_iUnion.2 ⟨ft.equivFin ⟨z, ht_fin.mem_toFinset.mpr hzt⟩, ?_⟩
    simpa [y] using hxz
  obtain ⟨φ, hφ_supp, hφ_sum, hφ_range, hφ_comp⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i : Fin n ↦ hU_open (y i)) hC_comp hC_cover
  let S : C(K, ℝ) := ∑ i : Fin n, φ i
  let W₀ : Set K := {x : K | S x < 2}
  have hW₀_open : IsOpen W₀ := isOpen_lt S.continuous continuous_const
  have hCW₀ : C ⊆ W₀ := fun x hxC ↦ by
    change S x < 2
    have hS1 : S x = 1 := by
      have hsumx : (∑ i : Fin n, (φ i : K → ℝ)) x = 1 := hφ_sum hxC
      simpa [S, ContinuousMap.coe_sum] using hsumx
    rw [hS1]
    norm_num
  obtain ⟨χ, hχ_one, hχ_comp, hχ_supp, hχ_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp hW₀_open hCW₀
  let ψ : Fin n → C_c(K, ℝ) := fun i ↦ ⟨χ * φ i, (hφ_comp i).mul_left⟩
  have hψ_nonneg : ∀ (i : Fin n) (x : K), 0 ≤ ψ i x := fun i x ↦
    mul_nonneg (hχ_range x).1 (hφ_range i x).1
  have hψ_sum_C : ∀ x ∈ C, ∑ i : Fin n, ψ i x = 1 := by
    intro x hxC
    have hsum : ∑ i : Fin n, ψ i x = χ x * ∑ i : Fin n, φ i x := by
      simp only [ψ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.mul_apply,
        Finset.mul_sum]
    have hχx : χ x = 1 := hχ_one hxC
    have hφx : ∑ i : Fin n, φ i x = 1 := by
      have hsumx : (∑ i : Fin n, (φ i : K → ℝ)) x = 1 := hφ_sum hxC
      simpa using hsumx
    rw [hsum, hχx, hφx, mul_one]
  have hψ_sum_le_two : ∀ x : K, ∑ i : Fin n, ψ i x ≤ 2 := by
    intro x
    have hsum : ∑ i : Fin n, ψ i x = χ x * S x := by
      simp only [ψ, S, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.mul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
    rw [hsum]
    by_cases hxW : x ∈ W₀
    · have hS_nonneg : 0 ≤ S x := by
        simp only [S, ContinuousMap.coe_sum, Finset.sum_apply]
        exact Finset.sum_nonneg fun i _ ↦ (hφ_range i x).1
      calc χ x * S x ≤ 1 * 2 :=
            mul_le_mul (hχ_range x).2 hxW.le hS_nonneg zero_le_one
        _ = 2 := one_mul 2
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ hxW (hχ_supp hs)
      simp [hχ0]
  have hψ_mem_U : ∀ (i : Fin n) (x : K), ψ i x ≠ 0 → x ∈ U (y i) := by
    intro i x hne
    have hφ_ne : φ i x ≠ 0 := by
      intro h0
      exact hne (by simp [ψ, h0])
    exact hφ_supp i (subset_tsupport (φ i) hφ_ne)
  let c : Fin n → ℝ≥0 := fun i ↦
    ⟨∫ x, ψ i x ∂(μ : Measure K), integral_nonneg fun x ↦ hψ_nonneg i x⟩
  let ν : ConeMeasure K := ∑ i : Fin n, c i • dirac (y i)
  refine ⟨ν, ⟨n, c, y, rfl⟩, ?_, fun k ↦ ?_⟩
  · have hν_mass : ν.mass = ∫ x, (∑ i : Fin n, ψ i x) ∂(μ : Measure K) := by
      calc ν.mass = ∑ i : Fin n, (c i : ℝ) := by simp [ν]
        _ = ∑ i : Fin n, ∫ x, ψ i x ∂(μ : Measure K) := rfl
        _ = ∫ x, (∑ i : Fin n, ψ i x) ∂(μ : Measure K) :=
            (integral_finsetSum_fun Finset.univ (fun i x ↦ ψ i x) (μ : Measure K)
              fun i _ ↦ (ψ i).integrable).symm
    have hμ_mass : μ.mass = ∫ _ : K, (1 : ℝ) ∂(μ : Measure K) := by simp [mass]
    let gMass : K → ℝ := fun x ↦ (∑ i : Fin n, ψ i x) - 1
    have hgMass_int : Integrable gMass (μ : Measure K) :=
      (integrable_finsetSum_fun Finset.univ (fun i x ↦ ψ i x) (μ : Measure K)
        fun i _ ↦ (ψ i).integrable).sub (integrable_const 1)
    have hdiff : ν.mass - μ.mass = ∫ x, gMass x ∂(μ : Measure K) := by
      rw [hν_mass, hμ_mass,
        ← integral_sub (integrable_finsetSum_fun Finset.univ (fun i x ↦ ψ i x) (μ : Measure K)
          fun i _ ↦ (ψ i).integrable) (integrable_const 1)]
    rw [hdiff, ← integral_add_compl hC_comp.measurableSet hgMass_int]
    have hC_zero : ∫ x in C, gMass x ∂(μ : Measure K) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hxC ↦ sub_eq_zero.2 (hψ_sum_C x hxC)
    rw [hC_zero, zero_add]
    have hCc_bound : ‖∫ x in Cᶜ, gMass x ∂(μ : Measure K)‖ ≤ 1 * (μ : Measure K).real Cᶜ := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top (μ : Measure K) _) fun x _ ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      have h0 : 0 ≤ ∑ i : Fin n, ψ i x := Finset.sum_nonneg fun i _ ↦ hψ_nonneg i x
      have h2 : ∑ i : Fin n, ψ i x ≤ 2 := hψ_sum_le_two x
      exact ⟨by linarith, by linarith⟩
    have hη_le : η ≤ ε := by
      have hden : (1 : ℝ) ≤ 4 * (2 * Bmax + 1) := by linarith
      exact div_le_self hε.le hden
    rw [Real.norm_eq_abs, one_mul] at hCc_bound
    exact hCc_bound.trans_lt (hC_compl_lt.trans_le hη_le)
  · have hν_int : ∫ x, f k x ∂(ν : Measure K) =
        ∫ x, (∑ i : Fin n, ψ i x * f k (y i)) ∂(μ : Measure K) := by
      have hcoe : (ν : Measure K) = ∑ i : Fin n, c i • Measure.dirac (y i) := by
        simp [ν]
      rw [hcoe, integral_finsetSum_measure _ _ (f k)]
      have hterm : ∀ i : Fin n,
          ∫ x, f k x ∂(c i • Measure.dirac (y i)) =
            ∫ x, ψ i x * f k (y i) ∂(μ : Measure K) := fun i ↦ by
        rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
          integral_mul_const]
        rfl
      simp_rw [hterm]
      exact (integral_finsetSum_fun Finset.univ (fun i x ↦ ψ i x * f k (y i)) (μ : Measure K)
        fun i _ ↦ (ψ i).integrable.mul_const _).symm
    let gTest : K → ℝ := fun x ↦ (∑ i : Fin n, ψ i x * f k (y i)) - f k x
    have hgTest_int : Integrable gTest (μ : Measure K) :=
      (integrable_finsetSum_fun Finset.univ (fun i x ↦ ψ i x * f k (y i)) (μ : Measure K)
        fun i _ ↦ (ψ i).integrable.mul_const _).sub (f k).integrable
    rw [hν_int, ← integral_sub (integrable_finsetSum_fun Finset.univ
      (fun i x ↦ ψ i x * f k (y i)) (μ : Measure K) fun i _ ↦ (ψ i).integrable.mul_const _)
      (f k).integrable, ← integral_add_compl hC_comp.measurableSet hgTest_int]
    have hC_int : ‖∫ x in C, gTest x ∂(μ : Measure K)‖ ≤ δ * (μ : Measure K).real C := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top (μ : Measure K) _) fun x hxC ↦ ?_
      rw [Real.norm_eq_abs]
      have hrewrite : gTest x = ∑ i : Fin n, ψ i x * (f k (y i) - f k x) := by
        have h1 : f k x = (∑ i : Fin n, ψ i x) * f k x := by rw [hψ_sum_C x hxC, one_mul]
        calc gTest x = (∑ i : Fin n, ψ i x * f k (y i)) - (∑ i : Fin n, ψ i x) * f k x := by
              dsimp [gTest]; rw [← h1]
          _ = ∑ i : Fin n, ψ i x * (f k (y i) - f k x) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      rw [hrewrite]
      calc |∑ i : Fin n, ψ i x * (f k (y i) - f k x)|
          ≤ ∑ i : Fin n, |ψ i x * (f k (y i) - f k x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ψ i x * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hψ_nonneg i x)]
            by_cases hψ0 : ψ i x = 0
            · simp [hψ0]
            · have hxU : x ∈ U (y i) := hψ_mem_U i x hψ0
              have hosc : |f k x - f k (y i)| < δ := mem_iInter.1 hxU k
              rw [abs_sub_comm] at hosc
              exact mul_le_mul_of_nonneg_left hosc.le (hψ_nonneg i x)
        _ = (∑ i : Fin n, ψ i x) * δ := (Finset.sum_mul _ _ _).symm
        _ = δ := by rw [hψ_sum_C x hxC, one_mul]
    have hCc_int :
        ‖∫ x in Cᶜ, gTest x ∂(μ : Measure K)‖ ≤ (2 * Bmax) * (μ : Measure K).real Cᶜ := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top (μ : Measure K) _) fun x hxCc ↦ ?_
      rw [Real.norm_eq_abs]
      have hfk0 : f k x = 0 := hfk_zero_of_notMem_C k hxCc
      have hrewrite : gTest x = ∑ i : Fin n, ψ i x * f k (y i) := by
        simp [gTest, hfk0]
      rw [hrewrite]
      calc |∑ i : Fin n, ψ i x * f k (y i)|
          ≤ ∑ i : Fin n, |ψ i x * f k (y i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ψ i x * Bmax := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hψ_nonneg i x)]
            exact mul_le_mul_of_nonneg_left ((hB_le k (y i)).trans (hBk_le_Bmax k))
              (hψ_nonneg i x)
        _ = (∑ i : Fin n, ψ i x) * Bmax := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * Bmax := mul_le_mul_of_nonneg_right (hψ_sum_le_two x) hBmax_nonneg
    have hterm1 : |∫ x in C, gTest x ∂(μ : Measure K)| < ε / 2 := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in C, gTest x ∂(μ : Measure K)‖
          ≤ δ * (μ : Measure K).real C := hC_int
        _ ≤ δ * μ.mass :=
            mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ C)) hδ.le
        _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one μ.mass) hδ
        _ = ε / 2 := by
            dsimp [δ]
            field_simp [hM.ne']
    have hterm2 : |∫ x in Cᶜ, gTest x ∂(μ : Measure K)| < ε / 2 := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Cᶜ, gTest x ∂(μ : Measure K)‖
          ≤ (2 * Bmax) * (μ : Measure K).real Cᶜ := hCc_int
        _ ≤ (2 * Bmax) * η :=
            mul_le_mul_of_nonneg_left hC_compl_lt.le (by positivity)
        _ < (2 * Bmax + 1) * η :=
            mul_lt_mul_of_pos_right (lt_add_one _) hη
        _ = ε / 4 := by
            dsimp [η]
            have hpos : (0 : ℝ) < 2 * Bmax + 1 := by positivity
            field_simp [hpos.ne']
        _ < ε / 2 := by linarith
    calc |∫ x in C, gTest x ∂(μ : Measure K) + ∫ x in Cᶜ, gTest x ∂(μ : Measure K)|
        ≤ |∫ x in C, gTest x ∂(μ : Measure K)| + |∫ x in Cᶜ, gTest x ∂(μ : Measure K)| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε

/-- **Jewett's density theorem:** on a locally compact Hausdorff Borel space $K$, the cone
$M_F^+(K)$ of finite $\mathbb{R}_{\ge 0}$-linear combinations of Dirac measures is dense in
`ConeMeasure K` with respect to Jewett's cone topology. -/
theorem dense_finiteSupportSet [LocallyCompactSpace K] [T2Space K] [BorelSpace K] :
    Dense (finiteSupportSet : Set (ConeMeasure K)) := by
  classical
  rw [dense_iff_inter_open]
  intro W hW_open ⟨μ, hμW⟩
  obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hW_open
  obtain ⟨u, v, hu_open, hv_open, hμ_mass_u, hμ_int_v, huv_sub⟩ :=
    isOpen_prod_iff.mp hO_open _ _ hμW
  obtain ⟨ε₀, hε₀, hball_u⟩ := Metric.isOpen_iff.mp hu_open μ.mass hμ_mass_u
  obtain ⟨I, w, hw, hIw_sub⟩ := isOpen_pi_iff.mp hv_open
    (fun f : C_c(K, ℝ) ↦ ∫ x, f x ∂(μ : Measure K)) hμ_int_v
  by_cases hI : I.Nonempty
  · choose ε₁ hε₁ hball_v using fun f (hf : f ∈ I) ↦
      Metric.isOpen_iff.mp (hw f hf).1 (∫ x, f x ∂(μ : Measure K)) (hw f hf).2
    let ε : ℝ := min ε₀ (I.inf' hI fun f ↦ if hf : f ∈ I then ε₁ f hf else 1)
    have hε : 0 < ε := lt_min hε₀ ((Finset.lt_inf'_iff hI).2 fun f hf ↦ by
      simpa [dite_eq_left hf] using hε₁ f hf)
    let f : Fin I.card → C_c(K, ℝ) := fun k ↦ (I.equivFin.symm k).1
    obtain ⟨ν, hν_mem, hν_mass, hν_int⟩ := exists_finiteSupport_approx μ f hε
    refine ⟨ν, huv_sub ⟨hball_u ?_, hIw_sub fun g hg ↦ hball_v g hg ?_⟩, hν_mem⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact hν_mass.trans_le (min_le_left _ _)
    · rw [Metric.mem_ball, Real.dist_eq]
      let k : Fin I.card := I.equivFin ⟨g, hg⟩
      have hfk : f k = g := by simp [f, k]
      have hk_bound := hν_int k
      rw [hfk] at hk_bound
      have hmin : ε ≤ ε₁ g hg := (min_le_right _ _).trans <|
        (Finset.inf'_le (fun g' ↦ if hf : g' ∈ I then ε₁ g' hf else 1) hg).trans_eq
          (dite_eq_left hg)
      exact hk_bound.trans_le hmin
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    obtain ⟨ν, hν_mem, hν_mass, -⟩ :=
      exists_finiteSupport_approx μ (Fin.elim0 : Fin 0 → C_c(K, ℝ)) hε₀
    refine ⟨ν, huv_sub ⟨hball_u ?_, hIw_sub fun g hg ↦ by simp [hI] at hg⟩, hν_mem⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hν_mass

/-! ### Part 5: Dunkl's Theorem on Compact Hausdorff Spaces -/

section Compact

variable [CompactSpace K]

/-- On a compact space $K$, integration against any $f \in C(K, \mathbb{R})$ is continuous in
Jewett's cone topology. -/
@[fun_prop]
theorem continuous_integral_continuousMap (f : C(K, ℝ)) :
    Continuous (fun μ : ConeMeasure K ↦ ∫ x, f x ∂(μ : Measure K)) := by
  simpa using
    continuous_integral_compactlySupported (CompactlySupportedContinuousMap.continuousMapEquiv f)

/-- **Dunkl's equivalence on a compact space:** convergence in Jewett's cone topology is
equivalent to weak* convergence of integrals against all $f \in C(K, \mathbb{R})$. -/
theorem tendsto_iff_forall_continuousMap_tendsto
    {ι : Type*} {l : Filter ι} {μs : ι → ConeMeasure K} {μ : ConeMeasure K} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C(K, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure K)) l
        (𝓝 (∫ x, f x ∂(μ : Measure K))) := by
  rw [tendsto_iff]
  refine ⟨fun ⟨_, hint⟩ f ↦ ?_, fun h ↦ ⟨?_, fun g ↦ ?_⟩⟩
  · simpa using hint (CompactlySupportedContinuousMap.continuousMapEquiv f)
  · simpa [mass] using h 1
  · simpa using h g.toContinuousMap

/-- **Complex weak* equivalence on a compact space:** convergence in Jewett's cone topology is
equivalent to weak* convergence of integrals against all $f \in C(K, \mathbb{C})$. -/
theorem tendsto_iff_forall_continuousMap_complex_tendsto [OpensMeasurableSpace K]
    {ι : Type*} {l : Filter ι} {μs : ι → ConeMeasure K} {μ : ConeMeasure K} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C(K, ℂ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure K)) l
        (𝓝 (∫ x, f x ∂(μ : Measure K))) := by
  rw [tendsto_iff_forall_continuousMap_tendsto]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · let fre : C(K, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
    let fim : C(K, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
    have hre : Tendsto (fun i ↦ ((∫ x, fre x ∂(μs i : Measure K) : ℝ) : ℂ)) l
        (𝓝 ((∫ x, fre x ∂(μ : Measure K) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (h fre)
    have him : Tendsto (fun i ↦ Complex.I * ((∫ x, fim x ∂(μs i : Measure K) : ℝ) : ℂ)) l
        (𝓝 (Complex.I * ((∫ x, fim x ∂(μ : Measure K) : ℝ) : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto.comp (h fim)
    have hcomb := hre.add him
    have heq : ∀ ν : ConeMeasure K,
        (∫ x, f x ∂(ν : Measure K)) =
          ((∫ x, fre x ∂(ν : Measure K) : ℝ) : ℂ) +
            Complex.I * ((∫ x, fim x ∂(ν : Measure K) : ℝ) : ℂ) := by
      intro ν
      have hfint : Integrable f (ν : Measure K) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hre_int : (∫ x, f x ∂(ν : Measure K)).re = ∫ x, fre x ∂(ν : Measure K) :=
        (Complex.reCLM.integral_comp_comm hfint).symm
      have him_int : (∫ x, f x ∂(ν : Measure K)).im = ∫ x, fim x ∂(ν : Measure K) :=
        (Complex.imCLM.integral_comp_comm hfint).symm
      apply Complex.ext <;> simp [hre_int, him_int]
    simpa [← heq] using hcomb
  · let fc : C(K, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hre := Complex.continuous_re.continuousAt.tendsto.comp (h fc)
    have hfc_eq : ∀ ν : ConeMeasure K,
        (∫ x, fc x ∂(ν : Measure K)).re = ∫ x, f x ∂(ν : Measure K) := by
      intro ν
      have hfcint : Integrable fc (ν : Measure K) :=
        fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fc)
      exact (Complex.reCLM.integral_comp_comm hfcint).symm
    simpa [Function.comp_def, hfc_eq] using hre

/-- **Dunkl's compactness theorem:** on a compact Hausdorff Borel space $K$, the sublevel set
$\{\mu \in \mathrm{ConeMeasure}(K) \mid \mu(K) \le C\}$ of regular finite Borel measures of
mass at most $C$ is compact in Jewett's cone topology. -/
theorem isCompact_mass_le [T2Space K] [BorelSpace K] (C : ℝ) :
    IsCompact {μ : ConeMeasure K | μ.mass ≤ C} := by
  by_cases hC : C < 0
  · have hemp : {μ : ConeMeasure K | μ.mass ≤ C} = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ hμ ↦ not_le_of_gt hC (μ.mass_nonneg.trans hμ)
    rw [hemp]
    exact isCompact_empty
  push Not at hC
  let S : Set (ConeMeasure K) := {μ | μ.mass ≤ C}
  let P := ∀ f : C(K, ℝ), Set.Icc (-C * ‖f‖) (C * ‖f‖)
  have hmem : ∀ (μ : ↥S) (f : C(K, ℝ)),
      ∫ x, f x ∂(μ.1 : Measure K) ∈ Set.Icc (-C * ‖f‖) (C * ‖f‖) := by
    intro μ f
    rw [Set.mem_Icc, neg_mul, ← abs_le, ← Real.norm_eq_abs]
    calc ‖∫ x, f x ∂(μ.1 : Measure K)‖
        ≤ ‖f‖ * (μ.1 : Measure K).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
      _ = μ.1.mass * ‖f‖ := by rw [mass_def, mul_comm]
      _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right μ.2 (norm_nonneg f)
  let ι : ↥S → P := fun μ f ↦ ⟨∫ x, f x ∂(μ.1 : Measure K), hmem μ f⟩
  let J : ConeMeasure K → (C(K, ℝ) → ℝ) := fun μ f ↦ ∫ x, f x ∂(μ : Measure K)
  have hJ_cont : Continuous J := continuous_pi continuous_integral_continuousMap
  let π : (C(K, ℝ) → ℝ) → ℝ × (C_c(K, ℝ) → ℝ) :=
    fun L ↦ (L 1, fun g : C_c(K, ℝ) ↦ L g.toContinuousMap)
  have hπ_cont : Continuous π :=
    (continuous_apply 1).prodMk (continuous_pi fun g ↦ continuous_apply g.toContinuousMap)
  have hπJ : π ∘ J =
      fun μ : ConeMeasure K ↦ (μ.mass, fun g : C_c(K, ℝ) ↦ ∫ x, g x ∂(μ : Measure K)) := by
    funext μ
    simp [π, J, mass]
  have hJ_ind : IsInducing J :=
    IsInducing.of_comp hJ_cont hπ_cont (by rw [hπJ]; exact isInducing_mass_integral)
  let ψ : P → (C(K, ℝ) → ℝ) := Pi.map fun _ (y : Set.Icc _ _) ↦ (y : ℝ)
  have hψ_ind : IsInducing ψ := IsInducing.piMap fun _ ↦ IsInducing.subtypeVal
  have hψι : ψ ∘ ι = J ∘ Subtype.val := rfl
  have hι_ind : IsInducing ι :=
    hψ_ind.of_comp_iff.mp (by rw [hψι]; exact hJ_ind.comp IsInducing.subtypeVal)
  have hι_emb : IsEmbedding ι := ⟨hι_ind, hι_ind.injective⟩
  have hclosed : IsClosed (Set.range ι) := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun L hL ↦ ?_) subset_closure
    let Lfun : C(K, ℝ) → ℝ := fun f ↦ (L f : ℝ)
    have hvanish : ∀ (F : P → ℝ), Continuous F → (∀ μ : ↥S, F (ι μ) = 0) → F L = 0 := by
      intro F hF_cont hF_range
      have hsub : Set.range ι ⊆ {M : P | F M = 0} := by
        rintro _ ⟨μ, rfl⟩
        exact hF_range μ
      exact (isClosed_eq hF_cont continuous_const).closure_subset_iff.mpr hsub hL
    have hL_add : ∀ f g : C(K, ℝ), Lfun (f + g) = Lfun f + Lfun g := by
      intro f g
      have h0 := hvanish (fun M : P ↦ (M (f + g) : ℝ) - ((M f : ℝ) + (M g : ℝ)))
        ((continuous_subtype_val.comp (continuous_apply (f + g))).sub
          ((continuous_subtype_val.comp (continuous_apply f)).add
            (continuous_subtype_val.comp (continuous_apply g))))
        (fun μ ↦ by
          have hf : Integrable f (μ.1 : Measure K) :=
            f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
          have hg : Integrable g (μ.1 : Measure K) :=
            g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
          dsimp [ι]
          rw [integral_add hf hg]
          ring)
      exact sub_eq_zero.mp h0
    have hL_smul : ∀ (r : ℝ) (f : C(K, ℝ)), Lfun (r • f) = r * Lfun f := by
      intro r f
      have h0 := hvanish (fun M : P ↦ (M (r • f) : ℝ) - r * (M f : ℝ))
        ((continuous_subtype_val.comp (continuous_apply (r • f))).sub
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply f))))
        (fun μ ↦ by simp [ι, integral_const_mul])
      exact sub_eq_zero.mp h0
    have hL_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ Lfun f := by
      intro f hf
      have hsub : Set.range ι ⊆ {M : P | 0 ≤ (M f : ℝ)} := by
        rintro _ ⟨μ, rfl⟩
        exact integral_nonneg fun x ↦ hf x
      exact (isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_apply f))).closure_subset_iff.mpr hsub hL
    let Llin : C(K, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := Lfun
        map_add' := hL_add
        map_smul' := fun r f ↦ by simp [hL_smul r f] }
    have hL1_nonneg : 0 ≤ Llin 1 := hL_pos 1 (fun _ ↦ zero_le_one)
    have hL1_le_C : Llin 1 ≤ C := by
      have h1 : (L 1 : ℝ) ≤ C * ‖(1 : C(K, ℝ))‖ := (L 1).2.2
      have hnorm1 : ‖(1 : C(K, ℝ))‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
      exact h1.trans (mul_le_of_le_one_right hC hnorm1)
    by_cases hL1 : Llin 1 = 0
    · refine ⟨⟨0, by simp [S, hC]⟩, ?_⟩
      funext f
      ext
      have habs : ∀ x : K, |f x| ≤ ‖f‖ := fun x ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      have hpos1 : 0 ≤ Llin (‖f‖ • (1 : C(K, ℝ)) - f) :=
        hL_pos _ fun x ↦ by
          change (0 : ℝ) ≤ (‖f‖ • (1 : C(K, ℝ)) - f) x
          simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
            smul_eq_mul, mul_one, sub_nonneg]
          exact (abs_le.mp (habs x)).2
      have hpos2 : 0 ≤ Llin (‖f‖ • (1 : C(K, ℝ)) + f) :=
        hL_pos _ fun x ↦ by
          change (0 : ℝ) ≤ (‖f‖ • (1 : C(K, ℝ)) + f) x
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
            smul_eq_mul, mul_one]
          linarith [(abs_le.mp (habs x)).1]
      rw [map_sub, map_smul, smul_eq_mul, hL1, mul_zero, zero_sub, Right.nonneg_neg_iff] at hpos1
      rw [map_add, map_smul, smul_eq_mul, hL1, mul_zero, zero_add] at hpos2
      have hLf0 : Llin f = 0 := le_antisymm hpos1 hpos2
      simpa [ι, Llin, Lfun] using hLf0.symm
    · have hL1_pos : 0 < Llin 1 := lt_of_le_of_ne hL1_nonneg (Ne.symm hL1)
      obtain ⟨ν, hν_prob, hν_reg, hν_int⟩ :=
        LinearMap.exists_isProbabilityMeasure_integral_eq_div Llin hL1_pos hL_pos
      let c : ℝ≥0 := ⟨Llin 1, hL1_nonneg⟩
      let μ : ConeMeasure K := c • ⟨ν⟩
      have hμ_mass : μ.mass = Llin 1 := by
        rw [mass_def, coe_smul, coe_mk, measureReal_nnreal_smul_apply, measureReal_def,
          measure_univ, ENNReal.toReal_one, mul_one]
        rfl
      refine ⟨⟨μ, hμ_mass.le.trans hL1_le_C⟩, ?_⟩
      funext f
      ext
      change ∫ x, f x ∂(μ : Measure K) = Llin f
      rw [coe_smul, integral_smul_nnreal_measure, coe_mk, hν_int f, NNReal.smul_def, smul_eq_mul]
      exact mul_div_cancel₀ (Llin f) hL1
  have hcomp_range : IsCompact (Set.range ι) := hclosed.isCompact
  have hcomp_sub : CompactSpace ↥S :=
    isCompact_univ_iff.mp
      (hι_emb.isCompact_iff.mpr (by rw [Set.image_univ]; exact hcomp_range))
  exact isCompact_iff_compactSpace.mpr hcomp_sub

/-- On a compact Hausdorff Borel space $K$, the space $\mathcal{P}(K)$ of regular Borel
probability measures is compact in Jewett's cone topology. -/
theorem isCompact_probSet [T2Space K] [BorelSpace K] :
    IsCompact (probSet : Set (ConeMeasure K)) :=
  (isCompact_mass_le 1).of_isClosed_subset isClosed_probSet fun _ hμ ↦ hμ.le

/-- On a compact Hausdorff Borel space $K$, `ConeMeasure K` is locally compact in Jewett's cone
topology. -/
instance instLocallyCompactSpace [T2Space K] [BorelSpace K] :
    LocallyCompactSpace (ConeMeasure K) := by
  have hreg : RegularSpace (ConeMeasure K) := isInducing_mass_integral.regularSpace
  refine ⟨fun μ n hn ↦ ?_⟩
  obtain ⟨F, ⟨hF_mem, hF_closed⟩, hF_sub⟩ := closed_nhds_basis μ |>.mem_iff.mp hn
  have hlt_mem : {ν : ConeMeasure K | ν.mass < μ.mass + 1} ∈ 𝓝 μ :=
    (isOpen_lt continuous_mass continuous_const).mem_nhds (lt_add_one μ.mass)
  refine ⟨F ∩ {ν : ConeMeasure K | ν.mass ≤ μ.mass + 1},
    Filter.inter_mem hF_mem (Filter.mem_of_superset hlt_mem fun _ (h : _ < _) ↦ h.le),
    inter_subset_left.trans hF_sub,
    (isCompact_mass_le (μ.mass + 1)).inter_left hF_closed⟩

end Compact

/-! ### Part 6: Positive and Negative Witnesses on `PUnit` -/

section Witnesses

/-- Positive witness: `ConeMeasure PUnit` is nontrivial since $\delta_{\star} \neq 0$ has mass $1$
and lies in both $\mathcal{P}(\mathrm{PUnit})$ and $M_F^+(\mathrm{PUnit})$. -/
theorem dirac_punit_ne_zero : (dirac PUnit.unit : ConeMeasure PUnit.{1}) ≠ 0 := by
  intro h
  have hmass := congrArg ConeMeasure.mass h
  simp at hmass

/-- Negative witness: even though `PUnit` is compact Hausdorff, the full cone
`ConeMeasure PUnit` is not compact because total mass is unbounded above. -/
theorem not_compactSpace_punit : ¬ CompactSpace (ConeMeasure PUnit.{1}) := by
  intro hcomp
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_mass (K := PUnit.{1}))).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let μn : ConeMeasure PUnit.{1} := (n : ℝ≥0) • dirac PUnit.unit
  have hle : μn.mass ≤ C := hC ⟨μn, rfl⟩
  have hmass : μn.mass = (n : ℝ) := by simp [μn]
  linarith

end Witnesses

end ConeMeasure

end ConeMeasure

end MeasureTheory
