module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.HomDensity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.OfMatrixGrid
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.CutNormLimit
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Approximation
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Average
import TauCeti.Data.Finset.Basic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Probability-Graphon Kernels, Boolean Möbius Inversion, and Consistency

This module develops the probability-graphon representation of consistent multigraphons, Boolean
Möbius inversion between subset-distribution kernels and subset-intersection multigraphons, and
closedness of the consistent multigraphon locus in `MultigraphonSpaceI S`. Finite multiplex
sampling and Bernoulli rounding concentration are developed in
`PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Sampling`, and the multigraphon second
sampling lemma, separation by edge-colored homomorphism densities, and random multiplex convergence
in probability are developed in
`PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Separation`.

## Main declarations

1. **Probability-graphon kernels**:
   - `PaperLib.DenseGraphLimits.MultiplexKernel`: `@[ext]` structure bundling a symmetric
     measurable probability distribution `K x y : Finset S → ℝ` over subsets `B ⊆ S` at each pair
     `(x, y) ∈ Ω × Ω`.
   - `PaperLib.DenseGraphLimits.MultiplexKernel.toMultigraphon`: upward zeta transform
     `(K.toMultigraphon A) x y = ∑ B with A.1 ⊆ B, K x y B`, with
     `PaperLib.DenseGraphLimits.MultiplexKernel.comap`,
     `PaperLib.DenseGraphLimits.MultiplexKernel.const`,
     `PaperLib.DenseGraphLimits.MultiplexKernel.ofFiniteMultiplex`
     (`PaperLib.DenseGraphLimits.MultiplexKernel.ofFiniteMultiplex_toMultigraphon`), and
     standard-Borel reduction `PaperLib.DenseGraphLimits.MultiplexKernel.exists_comap_natBool`.
2. **Boolean Möbius inversion and cut-norm equivalence**:
   - `PaperLib.DenseGraphLimits.multigraphonInclusionExclusion`: Boolean Möbius inverse recovering
     `K x y B` from `K.toMultigraphon`
     (`PaperLib.DenseGraphLimits.multigraphonInclusionExclusion_toMultigraphon`), partition of unity
     (`PaperLib.DenseGraphLimits.sum_multigraphonInclusionExclusion_eq_one`), upward recovery
     (`PaperLib.DenseGraphLimits.sum_superset_multigraphonInclusionExclusion`), and two-sided
     cut-norm equivalence up to `2 ^ |S|` between subset-distribution kernels and multigraphons
     (`PaperLib.DenseGraphLimits.cutNorm_toMultigraphon_sub_le_sum_cutNorm_sliceGraphon`,
     `PaperLib.DenseGraphLimits.cutNorm_sliceGraphon_sub_le_sum_cutNorm_toMultigraphon`).
3. **Consistent multigraphons and closedness**:
   - `PaperLib.DenseGraphLimits.Multigraphon.IsConsistent`: multigraphons at joint cut distance
     zero from a `MultiplexKernel`, with
     `PaperLib.DenseGraphLimits.Multigraphon.isConsistent_iff`,
     `PaperLib.DenseGraphLimits.isConsistent_finiteMultiplexMultigraphon`,
     `PaperLib.DenseGraphLimits.exists_multiplexKernel_toMultigraphon_ae_eq`, closedness in
     `MultigraphonSpaceI S`
     (`PaperLib.DenseGraphLimits.isClosed_setOf_isConsistent_multigraphonSpaceI`), and
     positive/negative witnesses on `Fin 2`
     (`PaperLib.DenseGraphLimits.exists_isConsistent_multigraphon`,
     `PaperLib.DenseGraphLimits.exists_not_isConsistent_multigraphon`).

## References

- R. Abraham, J.-F. Delmas, and J. Weibel, *Probability-graphons: Limits of large dense weighted
  graphs*, Innovations in Graph Theory 2 (2025), 25–117, `doi:10.5802/igt.7`.
- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012),
  `doi:10.1090/coll/060`.
- C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós, and K. Vesztergombi, *Convergent sequences of
  dense graphs I* (Adv. Math. 219, 2008, `doi:10.1016/j.aim.2008.07.008`) & *II* (Ann. Math.
  176, 2012, `doi:10.4007/annals.2012.176.1.2`).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasureTheory ProbabilityTheory Set
open SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Probability-graphon kernels and Boolean Möbius inversion -/

section MultiplexKernel

/-- A **multiplex probability kernel** (or probability-graphon over $2^S$, Abraham--Delmas--Weibel
2023) on a probability space `(Ω, μ)` assigns to every pair `(x, y) ∈ Ω × Ω` a probability mass
function `B ↦ K x y B` on `Finset S`, symmetric in `(x, y)` and jointly measurable for every
`B : Finset S`. -/
@[ext]
structure MultiplexKernel (S : Type*) [Fintype S] (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Pointwise probability mass assigned to the exact active layer subset `B ⊆ S` at `(x, y)`. -/
  toFun : Ω → Ω → Finset S → ℝ
  symm' : ∀ x y B, toFun x y B = toFun y x B
  measurable' : ∀ B, Measurable (Function.uncurry fun x y ↦ toFun x y B)
  nonneg' : ∀ x y B, 0 ≤ toFun x y B
  sum_eq_one' : ∀ x y, ∑ B : Finset S, toFun x y B = 1

namespace MultiplexKernel

variable {S : Type*} [Fintype S]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

instance instFunLike : FunLike (MultiplexKernel S Ω μ) Ω (Ω → Finset S → ℝ) where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

@[simp]
theorem coe_mk (f : Ω → Ω → Finset S → ℝ) (hs hm hn h1) :
    ⇑(MultiplexKernel.mk (μ := μ) f hs hm hn h1) = f := by
  rfl

theorem ext_apply {K₁ K₂ : MultiplexKernel S Ω μ} (h : ∀ x y B, K₁ x y B = K₂ x y B) :
    K₁ = K₂ :=
  MultiplexKernel.ext (funext fun x ↦ funext fun y ↦ funext fun B ↦ h x y B)

theorem symm (K : MultiplexKernel S Ω μ) (x y : Ω) (B : Finset S) :
    K x y B = K y x B :=
  K.symm' x y B

theorem measurable_uncurry (K : MultiplexKernel S Ω μ) (B : Finset S) :
    Measurable (Function.uncurry fun x y ↦ K x y B) :=
  K.measurable' B

theorem nonneg (K : MultiplexKernel S Ω μ) (x y : Ω) (B : Finset S) :
    0 ≤ K x y B :=
  K.nonneg' x y B

@[simp]
theorem sum_eq_one (K : MultiplexKernel S Ω μ) (x y : Ω) :
    ∑ B : Finset S, K x y B = 1 :=
  K.sum_eq_one' x y

theorem le_one (K : MultiplexKernel S Ω μ) (x y : Ω) (B : Finset S) :
    K x y B ≤ 1 := by
  have h := Finset.single_le_sum (f := fun C : Finset S ↦ K x y C)
    (fun C _ ↦ K.nonneg x y C) (Finset.mem_univ B)
  rwa [K.sum_eq_one] at h

/-- Each subset-mass slice `K · · B` viewed as a `[0, 1]`-valued graphon on `(Ω, μ)`. -/
def sliceGraphon (K : MultiplexKernel S Ω μ) (B : Finset S) : Graphon Ω μ where
  toSymmKernel :=
    { toFun := fun x y ↦ K x y B
      symm' := fun x y ↦ K.symm x y B
      meas' := K.measurable_uncurry B
      bdd' := ⟨1, fun x y ↦ by
        rw [abs_of_nonneg (K.nonneg x y B)]; exact K.le_one x y B⟩ }
  mem01' x y := ⟨K.nonneg x y B, K.le_one x y B⟩

@[simp]
theorem sliceGraphon_apply (K : MultiplexKernel S Ω μ) (B : Finset S) (x y : Ω) :
    K.sliceGraphon B x y = K x y B := by
  rfl

/-- The **induced multigraphon** of a `MultiplexKernel` `K`: at each nonempty `A ⊆ S`, its
`A`-layer is the upward tail sum `∑_{B ⊇ A} K(x, y)(B)`. -/
def toMultigraphon (K : MultiplexKernel S Ω μ) : Multigraphon S Ω μ where
  layer A :=
    { toSymmKernel :=
        { toFun := by
            classical
            exact fun x y ↦ ∑ B : Finset S with A.1 ⊆ B, K x y B
          symm' := fun x y ↦ by
            classical
            exact Finset.sum_congr rfl fun B _ ↦ K.symm x y B
          meas' := by
            classical
            have heq : (Function.uncurry fun x y : Ω ↦ ∑ B : Finset S with A.1 ⊆ B, K x y B) =
                fun p : Ω × Ω ↦ ∑ B : Finset S with A.1 ⊆ B, K p.1 p.2 B := by
              funext ⟨x, y⟩; rfl
            rw [heq]
            exact Finset.measurable_sum _ fun B _ ↦ K.measurable_uncurry B
          bdd' := ⟨1, fun x y ↦ by
            classical
            have h0 : 0 ≤ ∑ B : Finset S with A.1 ⊆ B, K x y B :=
              Finset.sum_nonneg fun B _ ↦ K.nonneg x y B
            have h1 : (∑ B : Finset S with A.1 ⊆ B, K x y B) ≤ 1 := by
              calc
                (∑ B : Finset S with A.1 ⊆ B, K x y B) ≤ ∑ B : Finset S, K x y B :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun B _ _ ↦ K.nonneg x y B
                _ = 1 := K.sum_eq_one x y
            rw [abs_of_nonneg h0]; exact h1⟩ }
      mem01' := fun x y ↦ by
        classical
        refine ⟨Finset.sum_nonneg fun B _ ↦ K.nonneg x y B, ?_⟩
        calc
          (∑ B : Finset S with A.1 ⊆ B, K x y B) ≤ ∑ B : Finset S, K x y B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun B _ _ ↦ K.nonneg x y B
          _ = 1 := K.sum_eq_one x y }

theorem toMultigraphon_apply [DecidableEq S] (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) (x y : Ω) :
    K.toMultigraphon A x y = ∑ B : Finset S with A.1 ⊆ B, K x y B := by
  change (K.toMultigraphon.layer A).toSymmKernel.toFun x y = _
  dsimp only [toMultigraphon]
  convert rfl

/-- Pullback of a `MultiplexKernel` along a measurable map `f : Ω' → Ω`. -/
def comap (K : MultiplexKernel S Ω μ) (f : Ω' → Ω) (hf : Measurable f)
    (ν : Measure Ω') [IsProbabilityMeasure ν] : MultiplexKernel S Ω' ν where
  toFun x y B := K (f x) (f y) B
  symm' x y B := K.symm (f x) (f y) B
  measurable' B := (K.measurable_uncurry B).comp (hf.prodMap hf)
  nonneg' x y B := K.nonneg (f x) (f y) B
  sum_eq_one' x y := K.sum_eq_one (f x) (f y)

@[simp]
theorem comap_apply (K : MultiplexKernel S Ω μ) (f : Ω' → Ω) (hf : Measurable f)
    (ν : Measure Ω') [IsProbabilityMeasure ν] (x y : Ω') (B : Finset S) :
    K.comap f hf ν x y B = K (f x) (f y) B := by
  rfl

@[simp]
theorem comap_toMultigraphon (K : MultiplexKernel S Ω μ) (f : Ω' → Ω) (hf : Measurable f)
    (ν : Measure Ω') [IsProbabilityMeasure ν] :
    (K.comap f hf ν).toMultigraphon = K.toMultigraphon.comap f hf ν := by
  classical
  refine Multigraphon.ext_apply fun A x y ↦ ?_
  rw [toMultigraphon_apply, Multigraphon.comap_apply, Graphon.comap_apply, toMultigraphon_apply]
  rfl

/-- Constant `MultiplexKernel` associated to a probability distribution `p : Finset S → ℝ` on
subsets of `S`. -/
def const (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Finset S → ℝ)
    (hp0 : ∀ B, 0 ≤ p B) (hp1 : ∑ B : Finset S, p B = 1) : MultiplexKernel S Ω ν where
  toFun _ _ B := p B
  symm' _ _ _ := rfl
  measurable' _ := measurable_const
  nonneg' _ _ B := hp0 B
  sum_eq_one' _ _ := hp1

@[simp]
theorem const_apply (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Finset S → ℝ)
    (hp0 : ∀ B, 0 ≤ p B) (hp1 : ∑ B : Finset S, p B = 1) (x y : Ω) (B : Finset S) :
    const ν p hp0 hp1 x y B = p B := by
  rfl

/-- Empirical `MultiplexKernel` on `(I, volume)` of a finite multiplex `G`:
at `(x, y) ∈ I × I`, puts mass `1` on the exact set of active layers between `cellIdx n x` and
`cellIdx n y` (empty when `n = 0` or on diagonal cells). -/
def ofFiniteMultiplex {n : ℕ} (G : S → SimpleGraph (Fin n)) :
    MultiplexKernel S I (volume : Measure I) where
  toFun x y B := by
    classical
    exact if B = Finset.univ.filter (fun s ↦
      ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
        (TauCeti.unitInterval.cellIdx n y)) then 1 else 0
  symm' x y B := by
    classical
    have hset : Finset.univ.filter (fun s ↦
          ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
            (TauCeti.unitInterval.cellIdx n y)) =
        Finset.univ.filter (fun s ↦
          ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n y)
            (TauCeti.unitInterval.cellIdx n x)) := by
      ext s; simp [SimpleGraph.adj_comm]
    rw [hset]
  measurable' B := by
    classical
    have hmeas_s : ∀ s : S, MeasurableSet {p : I × I |
        ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n p.1)
          (TauCeti.unitInterval.cellIdx n p.2)} := fun s ↦ by
      have hg := (finiteGraphGraphon (G s)).measurable
      have heq : {p : I × I |
          ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n p.1)
            (TauCeti.unitInterval.cellIdx n p.2)} =
          (Function.uncurry (finiteGraphGraphon (G s))) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
        ext ⟨x, y⟩
        change ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
            (TauCeti.unitInterval.cellIdx n y) ↔
          (1 / 2 : ℝ) < finiteGraphGraphon (G s) x y
        rw [finiteGraphGraphon_apply]
        split_ifs with h
        · exact ⟨fun _ ↦ by norm_num, fun _ ↦ h⟩
        · exact ⟨fun hh ↦ absurd hh h, fun hlt ↦ by norm_num at hlt⟩
      rw [heq]
      exact hg measurableSet_Ioi
    have hset : {p : I × I | B = Finset.univ.filter (fun s ↦
        ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n p.1)
          (TauCeti.unitInterval.cellIdx n p.2))} =
        (⋂ s ∈ B, {p : I × I | ((G s).map Fin.valEmbedding).Adj
          (TauCeti.unitInterval.cellIdx n p.1) (TauCeti.unitInterval.cellIdx n p.2)}) ∩
        (⋂ s ∈ Finset.univ \ B, {p : I × I | ((G s).map Fin.valEmbedding).Adj
          (TauCeti.unitInterval.cellIdx n p.1) (TauCeti.unitInterval.cellIdx n p.2)}ᶜ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Set.mem_compl_iff]
      change (B = Finset.univ.filter _) ↔ _
      constructor
      · intro hB
        refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · rw [hB] at hs; exact (Finset.mem_filter.1 hs).2
        · intro hadj; apply hs; rw [hB]; exact Finset.mem_filter.2 ⟨Finset.mem_univ s, hadj⟩
      · rintro ⟨h1, h2⟩
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hs ↦ h1 s hs, fun hadj ↦ by_contra fun hns ↦ h2 s hns hadj⟩
    have hmeasB : MeasurableSet {p : I × I | B = Finset.univ.filter (fun s ↦
        ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n p.1)
          (TauCeti.unitInterval.cellIdx n p.2))} := by
      rw [hset]
      exact (Finset.measurableSet_biInter B fun s _ ↦ hmeas_s s).inter
        (Finset.measurableSet_biInter _ fun s _ ↦ (hmeas_s s).compl)
    have hfun : (Function.uncurry fun x y : I ↦
        if B = Finset.univ.filter (fun s ↦
          ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
            (TauCeti.unitInterval.cellIdx n y)) then (1 : ℝ) else 0) =
        {p : I × I | B = Finset.univ.filter (fun s ↦
          ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n p.1)
            (TauCeti.unitInterval.cellIdx n p.2))}.indicator 1 := by
      ext ⟨x, y⟩
      simp [Set.indicator_apply]
    rw [hfun]
    exact measurable_const.indicator hmeasB
  nonneg' x y B := by classical split_ifs <;> norm_num
  sum_eq_one' x y := by
    classical
    simp [Finset.sum_ite_eq']

/-- The `MultiplexKernel` of a finite multiplex induces `finiteMultiplexMultigraphon G`. -/
@[simp]
theorem ofFiniteMultiplex_toMultigraphon {n : ℕ} (G : S → SimpleGraph (Fin n)) :
    (ofFiniteMultiplex G).toMultigraphon = finiteMultiplexMultigraphon G := by
  classical
  refine Multigraphon.ext_apply fun A x y ↦ ?_
  rw [toMultigraphon_apply, finiteMultiplexMultigraphon_apply, finiteGraphGraphon_apply]
  dsimp only [ofFiniteMultiplex]
  let B₀ : Finset S := Finset.univ.filter fun s ↦
    ((G s).map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
      (TauCeti.unitInterval.cellIdx n y)
  change (∑ B : Finset S with A.1 ⊆ B, if B = B₀ then (1 : ℝ) else 0) = _
  rw [Finset.sum_ite_eq' (Finset.univ.filter (A.1 ⊆ ·)) B₀ (fun _ ↦ (1 : ℝ))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : A.1 ⊆ B₀ ↔
      ((multiplexInter G A.1).map Fin.valEmbedding).Adj
        (TauCeti.unitInterval.cellIdx n x) (TauCeti.unitInterval.cellIdx n y) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have hB0 : B₀ = ∅ := by
        ext s; simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, SimpleGraph.map_adj]
        rintro ⟨i, _, _⟩; exact Fin.elim0 i
      rw [hB0, Finset.subset_empty]
      refine ⟨fun h ↦ absurd h A.2.ne_empty, fun hadj ↦ ?_⟩
      rw [SimpleGraph.map_adj] at hadj
      rcases hadj with ⟨i, _, _⟩; exact Fin.elim0 i
    · let ix : Fin n := ⟨TauCeti.unitInterval.cellIdx n x, TauCeti.unitInterval.cellIdx_lt hn x⟩
      let iy : Fin n := ⟨TauCeti.unitInterval.cellIdx n y, TauCeti.unitInterval.cellIdx_lt hn y⟩
      have hmap : ∀ H : SimpleGraph (Fin n),
          (H.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx n x)
            (TauCeti.unitInterval.cellIdx n y) ↔ H.Adj ix iy := fun H ↦ by
        simpa only [Fin.valEmbedding_apply, ix, iy] using
          (SimpleGraph.map_adj_apply (G := H) (f := Fin.valEmbedding) (a := ix) (b := iy))
      rw [hmap]
      simp only [multiplexInter_adj]
      obtain ⟨s₀, hs₀⟩ := A.2
      constructor
      · intro hsub
        have hs₀B : s₀ ∈ B₀ := hsub hs₀
        have hadj₀ : (G s₀).Adj ix iy := (hmap (G s₀)).1 (Finset.mem_filter.1 hs₀B).2
        refine ⟨(G s₀).ne_of_adj hadj₀, fun s hs ↦ ?_⟩
        exact (hmap (G s)).1 (Finset.mem_filter.1 (hsub hs)).2
      · rintro ⟨_, hall⟩ s hs
        exact Finset.mem_filter.2 ⟨Finset.mem_univ s, (hmap (G s)).2 (hall s hs)⟩
  exact if_congr hiff rfl rfl

end MultiplexKernel

/-! #### Boolean Möbius inversion and Footnote 4 cut-norm equivalence -/

variable {S : Type*} [Fintype S]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

/-- **Boolean inclusion--exclusion functional** recovering the exact-subset mass at `B ⊆ S` from
the upward-tail layers of a multigraphon `W`:
\[
  \mathrm{IE}(W, B)(x, y) := \sum_{A \subseteq S \setminus B} (-1)^{|A|} W^{B \cup A}(x, y),
\]
with the convention $W^\emptyset(x, y) = 1$. -/
def multigraphonInclusionExclusion (W : Multigraphon S Ω μ) (B : Finset S) (x y : Ω) : ℝ := by
  classical
  exact ∑ A ∈ (Finset.univ \ B).powerset,
    (-1 : ℝ) ^ A.card * (if h : (B ∪ A).Nonempty then W ⟨B ∪ A, h⟩ x y else 1)

theorem multigraphonInclusionExclusion_def [DecidableEq S] (W : Multigraphon S Ω μ)
    (B : Finset S) (x y : Ω) :
    multigraphonInclusionExclusion W B x y =
      ∑ A ∈ (Finset.univ \ B).powerset,
        (-1 : ℝ) ^ A.card * (if h : (B ∪ A).Nonempty then W ⟨B ∪ A, h⟩ x y else 1) := by
  dsimp only [multigraphonInclusionExclusion]
  convert rfl

theorem multigraphonInclusionExclusion_symm (W : Multigraphon S Ω μ) (B : Finset S) (x y : Ω) :
    multigraphonInclusionExclusion W B x y = multigraphonInclusionExclusion W B y x := by
  classical
  rw [multigraphonInclusionExclusion_def, multigraphonInclusionExclusion_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  split_ifs with h
  · rw [(W ⟨B ∪ A, h⟩).symm]
  · rfl

theorem measurable_multigraphonInclusionExclusion (W : Multigraphon S Ω μ) (B : Finset S) :
    Measurable (Function.uncurry fun x y ↦ multigraphonInclusionExclusion W B x y) := by
  classical
  have heq : (Function.uncurry fun x y ↦ multigraphonInclusionExclusion W B x y) =
      fun p : Ω × Ω ↦ ∑ A ∈ (Finset.univ \ B).powerset,
        (-1 : ℝ) ^ A.card * (if h : (B ∪ A).Nonempty then W ⟨B ∪ A, h⟩ p.1 p.2 else 1) := by
    funext ⟨x, y⟩; exact multigraphonInclusionExclusion_def W B x y
  rw [heq]
  refine Finset.measurable_sum _ fun A _ ↦ measurable_const.mul ?_
  split_ifs with h
  · exact (W ⟨B ∪ A, h⟩).measurable
  · exact measurable_const

theorem abs_multigraphonInclusionExclusion_le (W : Multigraphon S Ω μ) (B : Finset S) (x y : Ω) :
    |multigraphonInclusionExclusion W B x y| ≤ 2 ^ Fintype.card S := by
  classical
  rw [multigraphonInclusionExclusion_def]
  calc
    |∑ A ∈ (Finset.univ \ B).powerset,
        (-1 : ℝ) ^ A.card * (if h : (B ∪ A).Nonempty then W ⟨B ∪ A, h⟩ x y else 1)|
      ≤ ∑ A ∈ (Finset.univ \ B).powerset,
          |(-1 : ℝ) ^ A.card * (if h : (B ∪ A).Nonempty then W ⟨B ∪ A, h⟩ x y else 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ (Finset.univ \ B).powerset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        rw [abs_mul, abs_neg_one_pow, one_mul]
        split_ifs with h
        · rw [abs_of_nonneg ((W ⟨B ∪ A, h⟩).nonneg x y)]
          exact (W ⟨B ∪ A, h⟩).le_one x y
        · norm_num
    _ = ((Finset.univ \ B).powerset.card : ℝ) := by simp
    _ ≤ ((Finset.univ : Finset S).powerset.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.powerset_mono.2 (Finset.subset_univ _))
    _ = 2 ^ Fintype.card S := by
        rw [Finset.card_powerset, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]

/-- **Upward Boolean Möbius identity for any multigraphon**: summing
`multigraphonInclusionExclusion W B x y` over all `B ⊇ A₀` recovers `W A₀ x y` for nonempty `A₀`
and `1` for `A₀ = ∅`. -/
theorem sum_superset_multigraphonInclusionExclusion [DecidableEq S]
    (W : Multigraphon S Ω μ) (A₀ : Finset S) (x y : Ω) :
    (∑ B : Finset S with A₀ ⊆ B, multigraphonInclusionExclusion W B x y) =
      if h : A₀.Nonempty then W ⟨A₀, h⟩ x y else 1 := by
  let g : Finset S → ℝ := fun C ↦ if h : C.Nonempty then W ⟨C, h⟩ x y else 1
  have hrew : ∀ B : Finset S, multigraphonInclusionExclusion W B x y =
      ∑ C ∈ Finset.Icc B Finset.univ, (-1 : ℝ) ^ (C.card - B.card) * g C := fun B ↦ by
    rw [multigraphonInclusionExclusion_def,
      Finset.Icc_eq_image_powerset (Finset.subset_univ B)]
    have hdisj : ∀ A ∈ (Finset.univ \ B).powerset, Disjoint B A := fun A hA ↦
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hA)
    rw [Finset.sum_image fun u hu v hv huv ↦ by
      rw [← Finset.union_sdiff_cancel_left (hdisj u hu), huv,
        Finset.union_sdiff_cancel_left (hdisj v hv)]]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.card_union_of_disjoint (hdisj A hA), Nat.add_sub_cancel_left]
  simp_rw [hrew]
  have hfilter : Finset.univ.filter (A₀ ⊆ ·) = Finset.Icc A₀ Finset.univ := by
    ext B; simp
  rw [hfilter]
  have hswap : (∑ B ∈ Finset.Icc A₀ Finset.univ,
      ∑ C ∈ Finset.Icc B Finset.univ, (-1 : ℝ) ^ (C.card - B.card) * g C) =
      ∑ C ∈ Finset.Icc A₀ Finset.univ,
        (∑ B ∈ Finset.Icc A₀ C, (-1 : ℝ) ^ (C.card - B.card)) * g C := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨B, C⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.subset_univ, and_true] at hp ⊢
      exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩
    · rintro ⟨B₁, C₁⟩ _ ⟨B₂, C₂⟩ _ h
      injection h with hC hB; subst hC hB; rfl
    · rintro ⟨C, B⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      simp only [Finset.mem_Icc, Finset.subset_univ, and_true] at hp
      refine ⟨⟨B, C⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      simp only [Finset.mem_Icc, Finset.subset_univ, and_true]
      exact ⟨hp.2.1, hp.2.2⟩
    · intro _ _; rfl
  rw [hswap]
  simp_rw [Finset.sum_Icc_neg_one_pow_card_sub_card_right, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_Icc, Finset.Subset.rfl, Finset.subset_univ, and_self, ite_true]
  rfl

/-- **Partition of unity for `multigraphonInclusionExclusion`**: for every multigraphon `W`,
the alternating inclusion--exclusion weights over all `B : Finset S` sum to `1` pointwise. -/
@[simp]
theorem sum_multigraphonInclusionExclusion_eq_one (W : Multigraphon S Ω μ) (x y : Ω) :
    ∑ B : Finset S, multigraphonInclusionExclusion W B x y = 1 := by
  classical
  have h := sum_superset_multigraphonInclusionExclusion W ∅ x y
  simpa using h

/-- **Exact Boolean Möbius inversion on `MultiplexKernel`**: applying
`multigraphonInclusionExclusion` to `K.toMultigraphon` recovers `K` pointwise everywhere. -/
@[simp]
theorem multigraphonInclusionExclusion_toMultigraphon (K : MultiplexKernel S Ω μ)
    (B : Finset S) (x y : Ω) :
    multigraphonInclusionExclusion K.toMultigraphon B x y = K x y B := by
  classical
  rw [multigraphonInclusionExclusion_def]
  have hterm : ∀ A ∈ (Finset.univ \ B).powerset,
      (if h : (B ∪ A).Nonempty then K.toMultigraphon ⟨B ∪ A, h⟩ x y else 1) =
        ∑ C : Finset S with B ∪ A ⊆ C, K x y C := fun A _ ↦ by
    split_ifs with h
    · exact K.toMultigraphon_apply ⟨B ∪ A, h⟩ x y
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, K.sum_eq_one x y]
  rw [Finset.sum_congr rfl fun A hA ↦ by rw [hterm A hA]]
  have hdisj : ∀ A ∈ (Finset.univ \ B).powerset, Disjoint B A := fun A hA ↦
    Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hA)
  have hrew : (∑ A ∈ (Finset.univ \ B).powerset,
      (-1 : ℝ) ^ A.card * ∑ C : Finset S with B ∪ A ⊆ C, K x y C) =
      ∑ D ∈ Finset.Icc B Finset.univ,
        (-1 : ℝ) ^ (D.card - B.card) * ∑ C ∈ Finset.Icc D Finset.univ, K x y C := by
    rw [Finset.Icc_eq_image_powerset (Finset.subset_univ B),
      Finset.sum_image fun u hu v hv huv ↦ by
        rw [← Finset.union_sdiff_cancel_left (hdisj u hu), huv,
          Finset.union_sdiff_cancel_left (hdisj v hv)]]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.card_union_of_disjoint (hdisj A hA), Nat.add_sub_cancel_left]
    congr 1; congr 1; ext C; simp
  rw [hrew]
  have hswap : (∑ D ∈ Finset.Icc B Finset.univ,
      (-1 : ℝ) ^ (D.card - B.card) * ∑ C ∈ Finset.Icc D Finset.univ, K x y C) =
      ∑ C ∈ Finset.Icc B Finset.univ,
        (∑ D ∈ Finset.Icc B C, (-1 : ℝ) ^ (D.card - B.card)) * K x y C := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨D, C⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.subset_univ, and_true] at hp ⊢
      exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩
    · rintro ⟨D₁, C₁⟩ _ ⟨D₂, C₂⟩ _ h
      injection h with hC hD; subst hC hD; rfl
    · rintro ⟨C, D⟩ hq
      rw [Finset.mem_coe, Finset.mem_sigma] at hq
      simp only [Finset.mem_Icc, Finset.subset_univ, and_true] at hq
      refine ⟨⟨D, C⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      simp only [Finset.mem_Icc, Finset.subset_univ, and_true]
      exact ⟨hq.2.1, hq.2.2⟩
    · intro _ _; rfl
  rw [hswap]
  simp_rw [Finset.sum_Icc_neg_one_pow_card_sub_card_left,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_Icc, Finset.Subset.rfl,
    Finset.subset_univ, and_self, ite_true]

/-- **Two-sided cut-norm comparison between `MultiplexKernel`s and their induced multigraphons**
(Footnote 4 of Abraham--Delmas--Weibel 2023 / Ganguly--Spiliopoulos--Sussman 2025):
for each layer `A` vs subset `B`, both directions are controlled up to `2 ^ |S|` in cut norm. -/
theorem cutNorm_toMultigraphon_sub_le_sum_cutNorm_sliceGraphon
    (K₁ K₂ : MultiplexKernel S Ω μ) (A : {A : Finset S // A.Nonempty}) :
    cutNorm μ ((K₁.toMultigraphon A).toSymmKernel - (K₂.toMultigraphon A).toSymmKernel) ≤
      ∑ B : Finset S,
        cutNorm μ ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) := by
  classical
  refine cutNorm_le μ fun S₁ _ T₁ _ ↦ ?_
  have hrect :
      ((K₁.toMultigraphon A).toSymmKernel - (K₂.toMultigraphon A).toSymmKernel).rectIntegral
        μ S₁ T₁ = ∑ B : Finset S with A.1 ⊆ B,
        ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel).rectIntegral
          μ S₁ T₁ := by
    rw [SymmKernel.rectIntegral_def]
    have hpt : ∀ z : Ω × Ω,
        ((K₁.toMultigraphon A).toSymmKernel - (K₂.toMultigraphon A).toSymmKernel) z.1 z.2 =
          ∑ B : Finset S with A.1 ⊆ B,
            ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) z.1 z.2 := by
      intro z
      simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
        MultiplexKernel.toMultigraphon_apply, MultiplexKernel.sliceGraphon_apply,
        ← Finset.sum_sub_distrib]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun B _ ↦
      ((K₁.sliceGraphon B).toSymmKernel -
        (K₂.sliceGraphon B).toSymmKernel).integrable_uncurry.integrableOn]
    refine Finset.sum_congr rfl fun B _ ↦ (SymmKernel.rectIntegral_def _ _ _ _).symm
  rw [hrect]
  calc
    |∑ B : Finset S with A.1 ⊆ B,
        ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel).rectIntegral
          μ S₁ T₁|
      ≤ ∑ B : Finset S with A.1 ⊆ B,
          |((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel).rectIntegral
            μ S₁ T₁| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ B : Finset S with A.1 ⊆ B,
          cutNorm μ ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) :=
        Finset.sum_le_sum fun B _ ↦ abs_rectIntegral_le_cutNorm μ _ S₁ T₁
    _ ≤ ∑ B : Finset S,
          cutNorm μ ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ cutNorm_nonneg μ _

theorem cutNorm_sliceGraphon_sub_le_sum_cutNorm_toMultigraphon
    (K₁ K₂ : MultiplexKernel S Ω μ) (B : Finset S) :
    cutNorm μ ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) ≤
      ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ ((K₁.toMultigraphon A).toSymmKernel - (K₂.toMultigraphon A).toSymmKernel) := by
  classical
  refine cutNorm_le μ fun S₁ _ T₁ _ ↦ ?_
  have hpt : ∀ z : Ω × Ω,
      ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel) z.1 z.2 =
        ∑ A ∈ (Finset.univ \ B).powerset,
          (-1 : ℝ) ^ A.card *
            (if h : (B ∪ A).Nonempty then
              ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
                (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel) z.1 z.2
            else 0) := by
    intro z
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      MultiplexKernel.sliceGraphon_apply,
      ← multigraphonInclusionExclusion_toMultigraphon K₁ B z.1 z.2,
      ← multigraphonInclusionExclusion_toMultigraphon K₂ B z.1 z.2,
      multigraphonInclusionExclusion_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs with h <;> ring
  have hrect : ((K₁.sliceGraphon B).toSymmKernel - (K₂.sliceGraphon B).toSymmKernel).rectIntegral
      μ S₁ T₁ =
      ∑ A ∈ (Finset.univ \ B).powerset, (-1 : ℝ) ^ A.card *
        (if h : (B ∪ A).Nonempty then
          ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
            (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel).rectIntegral μ S₁ T₁
        else 0) := by
    rw [SymmKernel.rectIntegral_def]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun A _ ↦ by
      split_ifs with h
      · exact (((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
          (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel).integrable_uncurry.const_mul _).integrableOn
      · simp]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs with h
    · rw [integral_const_mul, ← SymmKernel.rectIntegral_def]
    · simp
  rw [hrect]
  calc
    |∑ A ∈ (Finset.univ \ B).powerset, (-1 : ℝ) ^ A.card *
        (if h : (B ∪ A).Nonempty then
          ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
            (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel).rectIntegral μ S₁ T₁
        else 0)|
      ≤ ∑ A ∈ (Finset.univ \ B).powerset,
          |(-1 : ℝ) ^ A.card *
            (if h : (B ∪ A).Nonempty then
              ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
                (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel).rectIntegral μ S₁ T₁
            else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ (Finset.univ \ B).powerset,
          (if h : (B ∪ A).Nonempty then
            cutNorm μ ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
              (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel)
          else 0) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        rw [abs_mul, abs_neg_one_pow, one_mul]
        split_ifs with h
        · exact abs_rectIntegral_le_cutNorm μ _ S₁ T₁
        · simp
    _ ≤ ∑ C : {A : Finset S // A.Nonempty},
          cutNorm μ ((K₁.toMultigraphon C).toSymmKernel - (K₂.toMultigraphon C).toSymmKernel) := by
        have hdisj : ∀ A ∈ (Finset.univ \ B).powerset, Disjoint B A := fun A hA ↦
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hA)
        let S_ne : Finset (Finset S) :=
          ((Finset.univ \ B).powerset).filter fun A ↦ (B ∪ A).Nonempty
        have h1 : (∑ A ∈ (Finset.univ \ B).powerset,
            if h : (B ∪ A).Nonempty then
              cutNorm μ ((K₁.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel -
                (K₂.toMultigraphon ⟨B ∪ A, h⟩).toSymmKernel)
            else 0) =
          ∑ x ∈ S_ne.attach,
            cutNorm μ ((K₁.toMultigraphon ⟨B ∪ x.1, (Finset.mem_filter.1 x.2).2⟩).toSymmKernel -
              (K₂.toMultigraphon ⟨B ∪ x.1, (Finset.mem_filter.1 x.2).2⟩).toSymmKernel) := by
          rw [← Finset.sum_filter_of_ne (p := fun A ↦ (B ∪ A).Nonempty)]
          · rw [← Finset.sum_attach (s := S_ne)]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact dite_eq_left (Finset.mem_filter.1 x.2).2
          · intro A _ hne
            by_cases h : (B ∪ A).Nonempty
            · exact h
            · simp [h] at hne
        rw [h1]
        let emb : {A // A ∈ S_ne} → {A : Finset S // A.Nonempty} :=
          fun x ↦ ⟨B ∪ x.1, (Finset.mem_filter.1 x.2).2⟩
        have hinj : Function.Injective emb := by
          intro x y hxy
          apply Subtype.ext
          have hu : B ∪ x.1 = B ∪ y.1 := Subtype.ext_iff.1 hxy
          have hx := (Finset.mem_filter.1 x.2).1
          have hy := (Finset.mem_filter.1 y.2).1
          rw [← Finset.union_sdiff_cancel_left (hdisj x.1 hx), hu,
            Finset.union_sdiff_cancel_left (hdisj y.1 hy)]
        let f : {A : Finset S // A.Nonempty} → ℝ :=
          fun C ↦ cutNorm μ ((K₁.toMultigraphon C).toSymmKernel -
            (K₂.toMultigraphon C).toSymmKernel)
        have himg : (∑ x ∈ S_ne.attach, f (emb x)) = ∑ C ∈ S_ne.attach.image emb, f C :=
          (Finset.sum_image (f := f) (g := emb) fun x _ y _ hxy ↦ hinj hxy).symm
        exact himg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ cutNorm_nonneg μ _)

/-! #### Consistent multigraphons and closedness in `MultigraphonSpaceI S` -/

/-- Every `MultiplexKernel` on an arbitrary probability space `(Ω, μ)` is the pullback of a
`MultiplexKernel` on `(ℕ → Bool, μ.map q)` along a measurable map `q : Ω → ℕ → Bool`. -/
theorem MultiplexKernel.exists_comap_natBool (K : MultiplexKernel S Ω μ) :
    ∃ (q : Ω → ℕ → Bool) (hq : Measurable q)
      (L : MultiplexKernel S (ℕ → Bool) (μ.map q)),
      L.comap q hq μ = K := by
  let f : Ω × Ω → (Finset S → ℝ) := fun p B ↦ K p.1 p.2 B
  have hf : Measurable f := Measurable.of_eval fun B ↦ K.measurable_uncurry B
  obtain ⟨q, g, hq, hg, hfg⟩ := hf.exists_eq_measurable_comp_prodMap_self
  have hgq : ∀ (B : Finset S) (x y : Ω), g (q x, q y) B = K x y B :=
    fun B x y ↦ congrFun (congrFun hfg (x, y)).symm B
  classical
  let gSymm : (ℕ → Bool) → (ℕ → Bool) → Finset S → ℝ :=
    fun a b B ↦ max 0 ((g (a, b) B + g (b, a) B) / 2)
  let s : (ℕ → Bool) → (ℕ → Bool) → ℝ := fun a b ↦ ∑ B : Finset S, gSymm a b B
  let Lfun : (ℕ → Bool) → (ℕ → Bool) → Finset S → ℝ := fun a b B ↦
    if s a b = 0 then (if B = ∅ then 1 else 0) else gSymm a b B / s a b
  have hgSymm_meas : ∀ B, Measurable (Function.uncurry fun a b ↦ gSymm a b B) := fun B ↦ by
    have h1 : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) ↦ g p B :=
      (measurable_pi_apply B).comp hg
    have h2 : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) ↦ g p.swap B :=
      h1.comp measurable_swap
    exact measurable_const.max ((h1.add h2).div_const 2)
  have hs_meas : Measurable (Function.uncurry s) := by
    have heq : Function.uncurry s = fun p ↦ ∑ B : Finset S, gSymm p.1 p.2 B := by
      funext ⟨a, b⟩; rfl
    rw [heq]
    exact Finset.measurable_sum _ fun B _ ↦ hgSymm_meas B
  let L : MultiplexKernel S (ℕ → Bool) (μ.map q) :=
    { toFun := Lfun
      symm' := fun a b B ↦ by
        have hgs : ∀ C, gSymm a b C = gSymm b a C := fun C ↦ by dsimp only [gSymm]; ring_nf
        have hss : s a b = s b a := Finset.sum_congr rfl fun C _ ↦ hgs C
        dsimp only [Lfun]
        rw [hss, hgs]
      measurable' := fun B ↦ by
        have hcond : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | s p.1 p.2 = 0} :=
          hs_meas (measurableSet_singleton 0)
        exact Measurable.piecewise hcond measurable_const ((hgSymm_meas B).div hs_meas)
      nonneg' := fun a b B ↦ by
        dsimp only [Lfun]
        split_ifs with hs0 hB
        · norm_num
        · norm_num
        · exact div_nonneg (le_max_left _ _)
            (Finset.sum_nonneg fun C _ ↦ le_max_left _ _)
      sum_eq_one' := fun a b ↦ by
        dsimp only [Lfun]
        split_ifs with hs0
        · simp
        · rw [← Finset.sum_div]
          exact div_self hs0 }
  refine ⟨q, hq, L, MultiplexKernel.ext_apply fun x y B ↦ ?_⟩
  rw [MultiplexKernel.comap_apply]
  change Lfun (q x) (q y) B = K x y B
  have hgs_eq : ∀ C, gSymm (q x) (q y) C = K x y C := fun C ↦ by
    dsimp only [gSymm]
    rw [hgq, hgq, K.symm y x C, show (K x y C + K x y C) / 2 = K x y C by ring,
      max_eq_right (K.nonneg x y C)]
  have hs_eq : s (q x) (q y) = 1 := by
    dsimp only [s]
    simp_rw [hgs_eq]
    exact K.sum_eq_one x y
  dsimp only [Lfun]
  rw [hs_eq, ite_eq_right (one_ne_zero : (1 : ℝ) ≠ 0), hgs_eq, div_one]

/-- A multigraphon `W` on `(Ω, μ)` is **consistent** (arises from a probability-graphon over
`2 ^ S`) if it lies at joint cut distance zero from `K.toMultigraphon` for some unit-interval
`MultiplexKernel` `K`. -/
def Multigraphon.IsConsistent (W : Multigraphon S Ω μ) : Prop :=
  ∃ K : MultiplexKernel S I (volume : Measure I), multigraphonCutDist W K.toMultigraphon = 0

theorem Multigraphon.isConsistent_iff (W : Multigraphon S Ω μ) :
    W.IsConsistent ↔
      ∃ K : MultiplexKernel S I (volume : Measure I), multigraphonCutDist W K.toMultigraphon = 0 :=
  Iff.rfl

/-- Every `MultiplexKernel` on any probability space `(Ω, μ)` induces a consistent multigraphon. -/
theorem MultiplexKernel.isConsistent_toMultigraphon (K : MultiplexKernel S Ω μ) :
    K.toMultigraphon.IsConsistent := by
  obtain ⟨q, hq, L, hLK⟩ := K.exists_comap_natBool
  have hmp_q : MeasurePreserving q μ (μ.map q) := ⟨hq, rfl⟩
  let f := (Measure.exists_measurePreserving_from_unitInterval (μ.map q)).choose
  have hmp_f : MeasurePreserving f volume (μ.map q) :=
    (Measure.exists_measurePreserving_from_unitInterval (μ.map q)).choose_spec
  refine ⟨L.comap f hmp_f.measurable volume, ?_⟩
  rw [← hLK, MultiplexKernel.comap_toMultigraphon, MultiplexKernel.comap_toMultigraphon,
    multigraphonCutDist_comap_comap_eq_zero L.toMultigraphon hmp_q hmp_f]

/-- Every finite multiplex embeds as a consistent multigraphon. -/
theorem isConsistent_finiteMultiplexMultigraphon {n : ℕ} (G : S → SimpleGraph (Fin n)) :
    (finiteMultiplexMultigraphon G).IsConsistent := by
  rw [← MultiplexKernel.ofFiniteMultiplex_toMultigraphon G]
  exact (MultiplexKernel.ofFiniteMultiplex G).isConsistent_toMultigraphon

/-- Consistency is invariant under joint cut distance zero across arbitrary carriers. -/
theorem Multigraphon.IsConsistent.of_multigraphonCutDist_eq_zero
    {U : Multigraphon S Ω μ} {W : Multigraphon S Ω' μ'}
    (hU : U.IsConsistent) (hUW : multigraphonCutDist U W = 0) : W.IsConsistent := by
  obtain ⟨K, hK⟩ := hU
  refine ⟨K, le_antisymm ?_ (multigraphonCutDist_nonneg _ _)⟩
  calc
    multigraphonCutDist W K.toMultigraphon
        ≤ multigraphonCutDist W U + multigraphonCutDist U K.toMultigraphon :=
          multigraphonCutDist_triangle _ _ _
    _ = 0 := by rw [multigraphonCutDist_comm W U, hUW, hK, add_zero]

/-- Reconstructing a `MultiplexKernel` on `(Ω, μ)` from a multigraphon `U` whose Boolean
inclusion--exclusion functionals are `(μ.prod μ)`-almost everywhere nonnegative. -/
theorem exists_multiplexKernel_toMultigraphon_ae_eq (U : Multigraphon S Ω μ)
    (hnonneg : ∀ B : Finset S, ∀ᵐ z ∂(μ.prod μ), 0 ≤ multigraphonInclusionExclusion U B z.1 z.2) :
    ∃ K : MultiplexKernel S Ω μ,
      ∀ A, ∀ᵐ z ∂(μ.prod μ), K.toMultigraphon A z.1 z.2 = U A z.1 z.2 := by
  classical
  have hall : ∀ᵐ z ∂(μ.prod μ), ∀ B : Finset S, 0 ≤ multigraphonInclusionExclusion U B z.1 z.2 :=
    eventually_all.2 hnonneg
  let g : Ω → Ω → Finset S → ℝ := fun x y B ↦ max 0 (multigraphonInclusionExclusion U B x y)
  let s : Ω → Ω → ℝ := fun x y ↦ ∑ B : Finset S, g x y B
  let Kfun : Ω → Ω → Finset S → ℝ := fun x y B ↦
    if s x y = 0 then (if B = ∅ then 1 else 0) else g x y B / s x y
  have hg_meas : ∀ B, Measurable (Function.uncurry fun x y ↦ g x y B) := fun B ↦
    measurable_const.max (measurable_multigraphonInclusionExclusion U B)
  have hs_meas : Measurable (Function.uncurry s) := by
    have heq : Function.uncurry s = fun z ↦ ∑ B : Finset S, g z.1 z.2 B := by
      funext ⟨x, y⟩; rfl
    rw [heq]
    exact Finset.measurable_sum _ fun B _ ↦ hg_meas B
  let K : MultiplexKernel S Ω μ :=
    { toFun := Kfun
      symm' := fun x y B ↦ by
        have hgs : ∀ C, g x y C = g y x C := fun C ↦ by
          dsimp only [g]; rw [multigraphonInclusionExclusion_symm]
        have hss : s x y = s y x := Finset.sum_congr rfl fun C _ ↦ hgs C
        dsimp only [Kfun]; rw [hss, hgs]
      measurable' := fun B ↦ by
        have hcond : MeasurableSet {z : Ω × Ω | s z.1 z.2 = 0} :=
          hs_meas (measurableSet_singleton 0)
        exact Measurable.piecewise hcond measurable_const ((hg_meas B).div hs_meas)
      nonneg' := fun x y B ↦ by
        dsimp only [Kfun]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      sum_eq_one' := fun x y ↦ by
        dsimp only [Kfun]
        split_ifs with hs0
        · simp
        · rw [← Finset.sum_div]; exact div_self hs0 }
  refine ⟨K, fun A ↦ hall.mono fun z hz ↦ ?_⟩
  rw [K.toMultigraphon_apply]
  have hg_eq : ∀ B, g z.1 z.2 B = multigraphonInclusionExclusion U B z.1 z.2 := fun B ↦
    max_eq_right (hz B)
  have hs_eq : s z.1 z.2 = 1 := by
    dsimp only [s]; simp_rw [hg_eq]; exact sum_multigraphonInclusionExclusion_eq_one U z.1 z.2
  have hK_eq : ∀ B, K z.1 z.2 B = multigraphonInclusionExclusion U B z.1 z.2 := fun B ↦ by
    change Kfun z.1 z.2 B = _
    dsimp only [Kfun]
    rw [hs_eq, ite_eq_right (one_ne_zero : (1 : ℝ) ≠ 0), hg_eq, div_one]
  simp_rw [hK_eq]
  simpa [A.2] using sum_superset_multigraphonInclusionExclusion U A.1 z.1 z.2

/-- **Closedness of the consistent multigraphon locus in `MultigraphonSpaceI S`.** -/
theorem isClosed_setOf_isConsistent_multigraphonSpaceI :
    IsClosed {x : MultigraphonSpaceI S | ∃ W : Multigraphon S I (volume : Measure I),
      x = SeparationQuotient.mk W ∧ W.IsConsistent} := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro xs x hxs hx
  have hxs' : ∀ n, ∃ K : MultiplexKernel S I (volume : Measure I),
      xs n = SeparationQuotient.mk K.toMultigraphon := by
    intro n
    obtain ⟨Wn, hWn_eq, Kn, hKn⟩ := hxs n
    rw [hWn_eq]
    exact ⟨Kn, (multigraphonSpace_mk_eq_mk_iff Wn Kn.toMultigraphon).2 hKn⟩
  choose K hK using hxs'
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  have hdist_tendsto : Tendsto (fun n ↦ multigraphonCutDist (K n).toMultigraphon W)
      atTop (𝓝 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.1 hx
    refine h1.congr fun n ↦ ?_
    rw [hK n, dist_multigraphonSpace_mk_mk]
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, multigraphonCutDist (K (φ j)).toMultigraphon W < (1 / 4) * (1 / 2 : ℝ) ^ j := by
    have hex : ∀ j : ℕ, ∃ N, ∀ m ≥ N,
        multigraphonCutDist (K m).toMultigraphon W < (1 / 4) * (1 / 2 : ℝ) ^ j := fun j ↦
      (Metric.tendsto_atTop.1 hdist_tendsto ((1 / 4) * (1 / 2 : ℝ) ^ j) (by positivity)).imp
        fun N hN m hm ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (multigraphonCutDist_nonneg _ _)] using hN m hm
    choose N hN using hex
    let φ : ℕ → ℕ := Nat.rec (N 0) fun j prev ↦ max (prev + 1) (N (j + 1))
    have hstrict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (le_max_left _ _)
    refine ⟨φ, hstrict, fun j ↦ ?_⟩
    cases j with
    | zero => exact hN 0 (φ 0) le_rfl
    | succ j => exact hN (j + 1) (φ (j + 1)) (le_max_right _ _)
  obtain ⟨φ, hφ, hφ_lt⟩ := hsub
  have hconsec : ∀ j, multigraphonCutDist (K (φ j)).toMultigraphon
      (K (φ (j + 1))).toMultigraphon < (1 / 2 : ℝ) ^ j := fun j ↦ by
    have h1 := hφ_lt j
    have h2 := hφ_lt (j + 1)
    have htri := multigraphonCutDist_triangle (K (φ j)).toMultigraphon W
      (K (φ (j + 1))).toMultigraphon
    rw [multigraphonCutDist_comm W (K (φ (j + 1))).toMultigraphon] at htri
    have hpow : (1 / 4 : ℝ) * (1 / 2) ^ (j + 1) = (1 / 8) * (1 / 2) ^ j := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    linarith
  obtain ⟨P, _, hP, hPlt⟩ := exists_isProbabilityMeasure_sum_cutNorm_comap_sub_lt
    (fun j ↦ (K (φ j)).toMultigraphon) hconsec
  let KL : ℕ → MultiplexKernel S (ℕ → I) P :=
    fun j ↦ (K (φ j)).comap (fun z ↦ z j) (measurable_pi_apply j) P
  let V : ℕ → Multigraphon S (ℕ → I) P := fun j ↦ (KL j).toMultigraphon
  have hV_eq : ∀ j, V j =
      ((K (φ j)).toMultigraphon).comap (fun z ↦ z j) (measurable_pi_apply j) P :=
    fun j ↦ MultiplexKernel.comap_toMultigraphon _ _ _ P
  have hcauchy : ∀ (A : {A : Finset S // A.Nonempty}), ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      cutNorm P ((V m A).toSymmKernel - (V n A).toSymmKernel) < ε := by
    intro A ε hε
    have hVlt : ∀ j, cutNorm P ((V j A).toSymmKernel - (V (j + 1) A).toSymmKernel) <
        (1 / 2) ^ j := fun j ↦ by
      have hsingle := Finset.single_le_sum
        (f := fun B : {A : Finset S // A.Nonempty} ↦
          cutNorm P (((K (φ j)).toMultigraphon B).toSymmKernel.comap (fun z ↦ z j)
              (measurable_pi_apply j) P -
            ((K (φ (j + 1))).toMultigraphon B).toSymmKernel.comap (fun z ↦ z (j + 1))
              (measurable_pi_apply (j + 1)) P))
        (fun _ _ ↦ cutNorm_nonneg P _) (Finset.mem_univ A)
      have hle : cutNorm P ((V j A).toSymmKernel - (V (j + 1) A).toSymmKernel) ≤
          ∑ B : {A : Finset S // A.Nonempty},
            cutNorm P (((K (φ j)).toMultigraphon B).toSymmKernel.comap (fun z ↦ z j)
                (measurable_pi_apply j) P -
              ((K (φ (j + 1))).toMultigraphon B).toSymmKernel.comap (fun z ↦ z (j + 1))
                (measurable_pi_apply (j + 1)) P) := by
        simpa only [hV_eq, Multigraphon.comap_apply, Graphon.toSymmKernel_comap] using hsingle
      exact hle.trans_lt (hPlt j)
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hstep_le : ∀ r, cutNorm P ((V N A).toSymmKernel - (V (N + r) A).toSymmKernel) ≤
        2 * (1 / 2) ^ N - 2 * (1 / 2) ^ (N + r) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hs := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub P
          (V N A).toSymmKernel (V (N + r) A).toSymmKernel (V (N + r + 1) A).toSymmKernel
        have hl := hVlt (N + r)
        have hp : (1 / 2 : ℝ) ^ (N + r + 1) = (1 / 2) ^ (N + r) / 2 := by rw [pow_succ]; ring
        rw [← add_assoc, hp]; linarith
    have hk := hstep_le k
    have hl := hstep_le l
    have hk0 : (0 : ℝ) ≤ 2 * (1 / 2) ^ (N + k) := by positivity
    have hl0 : (0 : ℝ) ≤ 2 * (1 / 2) ^ (N + l) := by positivity
    have htri := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub P
      (V (N + k) A).toSymmKernel (V N A).toSymmKernel (V (N + l) A).toSymmKernel
    rw [cutNorm_sub_rev P (V (N + k) A).toSymmKernel (V N A).toSymmKernel] at htri
    linarith
  choose U_layer hU_layer using fun A ↦
    exists_graphon_tendsto_cutNorm_of_cauchy_cutNorm (fun j ↦ V j A) (hcauchy A)
  let U : Multigraphon S (ℕ → I) P := ⟨U_layer⟩
  have hWU : multigraphonCutDist W U = 0 := by
    have hsum0 : Tendsto (fun j ↦ multigraphonCutDist W (K (φ j)).toMultigraphon +
        ∑ A : {A : Finset S // A.Nonempty},
          cutNorm P ((V j A).toSymmKernel - (U A).toSymmKernel)) atTop (𝓝 0) := by
      rw [← add_zero (0 : ℝ)]
      refine Tendsto.add ?_ ?_
      · have hcomm : (fun j ↦ multigraphonCutDist W (K (φ j)).toMultigraphon) =
            fun j ↦ multigraphonCutDist (K (φ j)).toMultigraphon W := by
          funext j; exact multigraphonCutDist_comm W (K (φ j)).toMultigraphon
        rw [hcomm]
        exact hdist_tendsto.comp hφ.tendsto_atTop
      · have h0 : Tendsto (fun j ↦ ∑ A : {A : Finset S // A.Nonempty},
            cutNorm P ((V j A).toSymmKernel - (U_layer A).toSymmKernel)) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum Finset.univ fun A _ ↦ hU_layer A
        simpa only [U, Multigraphon.coe_mk] using h0
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum0 fun j ↦ ?_)
      (multigraphonCutDist_nonneg _ _)
    have hKV : multigraphonCutDist (K (φ j)).toMultigraphon (V j) = 0 := by
      rw [hV_eq, multigraphonCutDist_comap_right _ _ (hP j), multigraphonCutDist_self]
    calc
      multigraphonCutDist W U
          ≤ multigraphonCutDist W (K (φ j)).toMultigraphon +
              multigraphonCutDist (K (φ j)).toMultigraphon U := multigraphonCutDist_triangle _ _ _
      _ ≤ multigraphonCutDist W (K (φ j)).toMultigraphon +
            (multigraphonCutDist (K (φ j)).toMultigraphon (V j) +
              multigraphonCutDist (V j) U) :=
          add_le_add le_rfl (multigraphonCutDist_triangle _ _ _)
      _ ≤ multigraphonCutDist W (K (φ j)).toMultigraphon +
            ∑ A : {A : Finset S // A.Nonempty},
              cutNorm P ((V j A).toSymmKernel - (U A).toSymmKernel) := by
          rw [hKV, zero_add]
          exact add_le_add le_rfl (multigraphonCutDist_le_sum_cutNorm_sub _ _)
  -- Show `multigraphonInclusionExclusion U B` is `P.prod P`-a.e. nonnegative via block averages!
  have hIE_nonneg : ∀ B : Finset S, ∀ᵐ z ∂(P.prod P),
      0 ≤ multigraphonInclusionExclusion U B z.1 z.2 := by
    intro B
    let U_step : ℕ → Multigraphon S (ℕ → I) P :=
      fun m ↦ ⟨fun A ↦ countableStepGraphonAvg (U A) m⟩
    have hstep_nonneg : ∀ (m : ℕ) (z : (ℕ → I) × (ℕ → I)),
        P ((Finpartition.countablePartition (ℕ → I) m).indexedPartition.index z.1 :
          Set (ℕ → I)) ≠ 0 →
        P ((Finpartition.countablePartition (ℕ → I) m).indexedPartition.index z.2 :
          Set (ℕ → I)) ≠ 0 →
        0 ≤ multigraphonInclusionExclusion (U_step m) B z.1 z.2 := by
      intro m z hp0 hq0
      let Pm := Finpartition.countablePartition (ℕ → I) m
      have hPm : ∀ p ∈ Pm.parts, MeasurableSet p :=
        fun _ hp ↦ Finpartition.measurableSet_of_mem_countablePartition (ℕ → I) m hp
      let p := Pm.indexedPartition.index z.1
      let q := Pm.indexedPartition.index z.2
      have hzp : z.1 ∈ (p : Set (ℕ → I)) := Pm.indexedPartition.mem_index z.1
      have hzq : z.2 ∈ (q : Set (ℕ → I)) := Pm.indexedPartition.mem_index z.2
      have hp_pos : 0 < P.real (p : Set (ℕ → I)) :=
        ENNReal.toReal_pos hp0 (measure_ne_top P _)
      have hq_pos : 0 < P.real (q : Set (ℕ → I)) :=
        ENNReal.toReal_pos hq0 (measure_ne_top P _)
      have hrect_pos : 0 < P.real (p : Set (ℕ → I)) * P.real (q : Set (ℕ → I)) :=
        mul_pos hp_pos hq_pos
      have hV_rect : ∀ j : ℕ, 0 ≤ ∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
          multigraphonInclusionExclusion (V j) B w.1 w.2 ∂(P.prod P) := fun j ↦
        setIntegral_nonneg (hPm p.1 p.2 |>.prod (hPm q.1 q.2)) fun w _ ↦ by
          rw [multigraphonInclusionExclusion_toMultigraphon]
          exact (KL j).nonneg w.1 w.2 B
      have hconv_rect : Tendsto (fun j ↦ ∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
          multigraphonInclusionExclusion (V j) B w.1 w.2 ∂(P.prod P)) atTop
          (𝓝 (∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
            multigraphonInclusionExclusion U B w.1 w.2 ∂(P.prod P))) := by
        have hexpand : ∀ M : Multigraphon S (ℕ → I) P,
            (∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
              multigraphonInclusionExclusion M B w.1 w.2 ∂(P.prod P)) =
            ∑ A ∈ (Finset.univ \ B).powerset, (-1 : ℝ) ^ A.card *
              (if h : (B ∪ A).Nonempty then
                (M ⟨B ∪ A, h⟩).toSymmKernel.rectIntegral P (p : Set (ℕ → I)) (q : Set (ℕ → I))
              else P.real (p : Set (ℕ → I)) * P.real (q : Set (ℕ → I))) := fun M ↦ by
          simp_rw [multigraphonInclusionExclusion_def]
          rw [integral_finsetSum _ fun A _ ↦ by
            split_ifs with h
            · exact ((M ⟨B ∪ A, h⟩).toSymmKernel.integrable_uncurry.const_mul _).integrableOn
            · exact integrableOn_const (measure_ne_top _ _)]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [integral_const_mul]
          congr 1
          split_ifs with h
          · exact (SymmKernel.rectIntegral_def _ _ _ _).symm
          · simp [measureReal_prod_prod]
        simp_rw [hexpand]
        refine tendsto_finsetSum _ fun A _ ↦ Tendsto.const_mul _ ?_
        split_ifs with h
        · rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hU_layer ⟨B ∪ A, h⟩)
          rw [Real.norm_eq_abs, ← SymmKernel.rectIntegral_sub]
          exact abs_rectIntegral_le_cutNorm P _ _ _
        · exact tendsto_const_nhds
      have hU_rect_nonneg : 0 ≤ ∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
          multigraphonInclusionExclusion U B w.1 w.2 ∂(P.prod P) :=
        ge_of_tendsto hconv_rect (Eventually.of_forall hV_rect)
      have hstep_eq : multigraphonInclusionExclusion (U_step m) B z.1 z.2 =
          (P.real (p : Set (ℕ → I)) * P.real (q : Set (ℕ → I)))⁻¹ *
            ∫ w in (p : Set (ℕ → I)) ×ˢ (q : Set (ℕ → I)),
              multigraphonInclusionExclusion U B w.1 w.2 ∂(P.prod P) := by
        simp_rw [multigraphonInclusionExclusion_def]
        rw [integral_finsetSum _ fun A _ ↦ by
          split_ifs with h
          · exact ((U ⟨B ∪ A, h⟩).toSymmKernel.integrable_uncurry.const_mul _).integrableOn
          · exact integrableOn_const (measure_ne_top _ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm (P.real _ * P.real _)⁻¹, mul_assoc]
        congr 1
        split_ifs with h
        · change countableStepGraphonAvg (U ⟨B ∪ A, h⟩) m z.1 z.2 = _
          rw [countableStepGraphonAvg_apply, stepGraphonAvg_apply Pm hPm _ hzp hzq,
            setAverage_eq, measureReal_prod_prod, smul_eq_mul]
        · rw [setIntegral_const, measureReal_prod_prod, smul_eq_mul, mul_one,
            inv_mul_cancel₀ hrect_pos.ne']
      rw [hstep_eq]
      exact mul_nonneg (inv_nonneg.2 hrect_pos.le) hU_rect_nonneg
    have hae_step : ∀ m : ℕ, ∀ᵐ z ∂(P.prod P),
        0 ≤ multigraphonInclusionExclusion (U_step m) B z.1 z.2 := by
      intro m
      let Pm := Finpartition.countablePartition (ℕ → I) m
      let nullParts : Set (ℕ → I) := ⋃ p ∈ Pm.parts.filter (fun p ↦ P p = 0), (p : Set (ℕ → I))
      have hnull : P nullParts = 0 :=
        (measure_biUnion_null_iff (Pm.parts.filter fun p ↦ P p = 0).countable_toSet).2
          fun p hp ↦ (Finset.mem_filter.1 hp).2
      have hprod_null : (P.prod P)
          (nullParts ×ˢ Set.univ ∪ Set.univ ×ˢ nullParts) = 0 := by
        refine measure_union_null ?_ ?_
        · rw [Measure.prod_prod, hnull, zero_mul]
        · rw [Measure.prod_prod, hnull, mul_zero]
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hprod_null
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
      have hp0 : P (Pm.indexedPartition.index z.1 : Set (ℕ → I)) ≠ 0 := by
        intro h0
        apply hnot.1
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨(Pm.indexedPartition.index z.1).2, h0⟩)
          (Pm.indexedPartition.mem_index z.1)
      have hq0 : P (Pm.indexedPartition.index z.2 : Set (ℕ → I)) ≠ 0 := by
        intro h0
        apply hnot.2
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨(Pm.indexedPartition.index z.2).2, h0⟩)
          (Pm.indexedPartition.mem_index z.2)
      exact hz (hstep_nonneg m z hp0 hq0)
    -- `multigraphonInclusionExclusion (U_step m) B → multigraphonInclusionExclusion U B` in `L¹`!
    have hL1 : Tendsto (fun m ↦ eLpNorm
        ((fun z : (ℕ → I) × (ℕ → I) ↦ multigraphonInclusionExclusion (U_step m) B z.1 z.2) -
          fun z : (ℕ → I) × (ℕ → I) ↦ multigraphonInclusionExclusion U B z.1 z.2)
        1 (P.prod P)) atTop (𝓝 0) := by
      have hterm_L1 : ∀ A ∈ (Finset.univ \ B).powerset,
          Tendsto (fun m ↦ eLpNorm
            (fun z : (ℕ → I) × (ℕ → I) ↦ (-1 : ℝ) ^ A.card *
              ((if h : (B ∪ A).Nonempty then U_step m ⟨B ∪ A, h⟩ z.1 z.2 else 1) -
                (if h : (B ∪ A).Nonempty then U ⟨B ∪ A, h⟩ z.1 z.2 else 1)))
            1 (P.prod P)) atTop (𝓝 0) := by
        intro A _
        split_ifs with h
        · have h1 := tendsto_eLpNorm_countableStepGraphonAvg (U ⟨B ∪ A, h⟩)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
            (fun _ ↦ bot_le) fun m ↦ ?_
          have hconst := eLpNorm_const_smul ((-1 : ℝ) ^ A.card)
            ((fun z : (ℕ → I) × (ℕ → I) ↦ countableStepGraphonAvg (U ⟨B ∪ A, h⟩) m z.1 z.2) -
              fun z : (ℕ → I) × (ℕ → I) ↦ U ⟨B ∪ A, h⟩ z.1 z.2) (P.prod P) (p := 1)
          have hnorm1 : ‖(-1 : ℝ) ^ A.card‖ₑ = 1 := by simp
          have hfn : (fun z : (ℕ → I) × (ℕ → I) ↦ (-1 : ℝ) ^ A.card *
              (U_step m ⟨B ∪ A, h⟩ z.1 z.2 - U ⟨B ∪ A, h⟩ z.1 z.2)) =
              ((-1 : ℝ) ^ A.card) • ((fun z : (ℕ → I) × (ℕ → I) ↦
                countableStepGraphonAvg (U ⟨B ∪ A, h⟩) m z.1 z.2) -
                fun z : (ℕ → I) × (ℕ → I) ↦ U ⟨B ∪ A, h⟩ z.1 z.2) := by
            funext z; rfl
          rw [hfn, hconst, hnorm1, one_mul]
        · simp
      -- Triangle inequality for `eLpNorm` over finite sum `(Finset.univ \ B).powerset`
      have hsum_zero : Tendsto (fun m ↦ ∑ A ∈ (Finset.univ \ B).powerset, eLpNorm
          (fun z : (ℕ → I) × (ℕ → I) ↦ (-1 : ℝ) ^ A.card *
            ((if h : (B ∪ A).Nonempty then U_step m ⟨B ∪ A, h⟩ z.1 z.2 else 1) -
              (if h : (B ∪ A).Nonempty then U ⟨B ∪ A, h⟩ z.1 z.2 else 1)))
          1 (P.prod P)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ \ B).powerset hterm_L1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
        (fun _ ↦ bot_le) fun m ↦ ?_
      have hfn_eq : ((fun z : (ℕ → I) × (ℕ → I) ↦
            multigraphonInclusionExclusion (U_step m) B z.1 z.2) -
          fun z ↦ multigraphonInclusionExclusion U B z.1 z.2) =
          ∑ A ∈ (Finset.univ \ B).powerset, fun z : (ℕ → I) × (ℕ → I) ↦ (-1 : ℝ) ^ A.card *
            ((if h : (B ∪ A).Nonempty then U_step m ⟨B ∪ A, h⟩ z.1 z.2 else 1) -
              (if h : (B ∪ A).Nonempty then U ⟨B ∪ A, h⟩ z.1 z.2 else 1)) := by
        funext z
        simp only [Pi.sub_apply, Finset.sum_apply, multigraphonInclusionExclusion_def,
          ← Finset.sum_sub_distrib, mul_sub]
      rw [hfn_eq]
      exact eLpNorm_sum_le le_rfl
    have htm : TendstoInMeasure (P.prod P)
        (fun m (z : (ℕ → I) × (ℕ → I)) ↦ multigraphonInclusionExclusion (U_step m) B z.1 z.2)
        atTop (fun z ↦ multigraphonInclusionExclusion U B z.1 z.2) :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1
    obtain ⟨ψ, _hψ, hae_lim⟩ := htm.exists_seq_tendsto_ae
    have hae_all : ∀ᵐ z ∂(P.prod P), ∀ k,
        0 ≤ multigraphonInclusionExclusion (U_step (ψ k)) B z.1 z.2 :=
      ae_all_iff.2 fun k ↦ hae_step (ψ k)
    filter_upwards [hae_lim, hae_all] with z hz_lim hz_nonneg
    exact ge_of_tendsto hz_lim (Eventually.of_forall hz_nonneg)
  obtain ⟨KU, hKU_ae⟩ := exists_multiplexKernel_toMultigraphon_ae_eq U hIE_nonneg
  have hU_KU : multigraphonCutDist U KU.toMultigraphon = 0 := by
    rw [multigraphonCutDist_congr_ae_right hKU_ae]
    exact multigraphonCutDist_self U
  have hU_cons : U.IsConsistent :=
    KU.isConsistent_toMultigraphon.of_multigraphonCutDist_eq_zero
      (by rw [multigraphonCutDist_comm]; exact hU_KU)
  exact ⟨W, rfl, hU_cons.of_multigraphonCutDist_eq_zero
    (by rw [multigraphonCutDist_comm]; exact hWU)⟩

/-- Nontrivial positive witness: there exists a consistent unit-interval multigraphon on `Fin 2`. -/
theorem exists_isConsistent_multigraphon :
    ∃ W : Multigraphon (Fin 2) I (volume : Measure I), W.IsConsistent :=
  ⟨finiteMultiplexMultigraphon (n := 2) (fun _ ↦ ⊤),
    isConsistent_finiteMultiplexMultigraphon _⟩

/-- **Nontrivial negative witness**: not every `[0, 1]^{𝒫⁺(S)}`-valued multigraphon is consistent!
On `S = Fin 2`, the constant multigraphon with `W {0} = 0`, `W {1} = 0`, and `W {0, 1} = 1`
violates monotonicity `W {0, 1} ≤ W {0}` (and Boolean inclusion--exclusion nonnegativity) and
therefore lies at positive joint cut distance from every `MultiplexKernel`. -/
theorem exists_not_isConsistent_multigraphon :
    ∃ W : Multigraphon (Fin 2) I (volume : Measure I), ¬ W.IsConsistent := by
  let A0 : {A : Finset (Fin 2) // A.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
  let A01 : {A : Finset (Fin 2) // A.Nonempty} := ⟨{0, 1}, by simp⟩
  let W : Multigraphon (Fin 2) I (volume : Measure I) :=
    Multigraphon.const volume fun A ↦
      if A = A01 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩
  refine ⟨W, ?_⟩
  rintro ⟨K, hK⟩
  -- Compare single-edge homomorphism densities on `⊤ : SimpleGraph (Fin 2)` for `A0` and `A01`
  let H : SimpleGraph (Fin 2) := ⊤
  have h1 := abs_multiplexHomDensity_sub_le_multigraphonCutDist H (fun _ ↦ A0) W K.toMultigraphon
  have h2 := abs_multiplexHomDensity_sub_le_multigraphonCutDist H (fun _ ↦ A01) W K.toMultigraphon
  rw [hK, mul_zero, abs_nonpos_iff, sub_eq_zero] at h1 h2
  have hWA0 : multiplexHomDensity H (fun _ ↦ A0) W = 0 := by
    have hedge : H.edgeFinset = {s(0, 1)} := by decide
    have hne : A0 ≠ A01 := by
      intro h
      have hmem : (1 : Fin 2) ∈ A01.1 := by simp [A01]
      rw [← h] at hmem; simp [A0] at hmem
    rw [multiplexHomDensity_const, hedge, Finset.prod_singleton]
    simp [hne]
  have hWA01 : multiplexHomDensity H (fun _ ↦ A01) W = 1 := by
    have hedge : H.edgeFinset = {s(0, 1)} := by decide
    rw [multiplexHomDensity_const, hedge, Finset.prod_singleton]
    simp
  -- Yet in `K.toMultigraphon`, `A0.1 ⊆ A01.1` implies `K.toMultigraphon A01 ≤ K.toMultigraphon A0`!
  have hle : multiplexHomDensity H (fun _ ↦ A01) K.toMultigraphon ≤
      multiplexHomDensity H (fun _ ↦ A0) K.toMultigraphon := by
    rw [multiplexHomDensity_def, multiplexHomDensity_def]
    refine integral_mono (integrable_prod_edgeFactor _ _) (integrable_prod_edgeFactor _ _)
      fun x ↦ Finset.prod_le_prod₀ (fun e _ ↦ edgeFactor_nonneg (K.toMultigraphon A01) x e)
        fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeFactor_mk, edgeFactor_mk, K.toMultigraphon_apply, K.toMultigraphon_apply]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB ↦ ?_) fun B _ _ ↦ K.nonneg _ _ B
      rw [Finset.mem_filter] at hB ⊢
      refine ⟨Finset.mem_univ B, fun s hs ↦ hB.2 ?_⟩
      have hs0 : s = 0 := Finset.mem_singleton.1 hs
      subst hs0; simp [A01]
  linarith

end MultiplexKernel

end PaperLib.DenseGraphLimits
