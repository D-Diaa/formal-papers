module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.MeasureTheory.OptimalTransport.Adapted.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Adapted 2-Wasserstein Distance, Centering Decomposition, and Separation

Extended-valued adapted 2-Wasserstein distance `AW_2` on discrete-time filtered processes and
path laws in `MeasureTheory`, metric and finiteness theory, Hilbert centering decomposition, and a
concrete two-step strict separation witness `W_2 < AW_2`.
-/

@[expose] public section
noncomputable section

open ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory
universe u v w

/-! ### Path squared extended distance and adapted 2-Wasserstein distance -/

section PathSqEDist
variable {N : ℕ} {E : Type u} [PseudoEMetricSpace E]

/-- Squared `ℓ²` extended path distance `∑ t : Fin N, edist (x t) (y t) ^ 2` on `Fin N → E`. -/
def pathSqEDist (x y : Fin N → E) : ℝ≥0∞ := ∑ t : Fin N, edist (x t) (y t) ^ 2

lemma pathSqEDist_def (x y : Fin N → E) :
    pathSqEDist x y = ∑ t : Fin N, edist (x t) (y t) ^ 2 := rfl

@[simp] lemma pathSqEDist_self (x : Fin N → E) : pathSqEDist x x = 0 := by simp [pathSqEDist]

lemma pathSqEDist_comm (x y : Fin N → E) : pathSqEDist x y = pathSqEDist y x := by
  simp only [pathSqEDist, edist_comm]

lemma edist_toLp_eq_pathSqEDist (x y : Fin N → E) :
    edist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = pathSqEDist x y ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.rpow_two, pathSqEDist] using PiLp.edist_eq_sum
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma pathSqEDist_eq_edist_toLp_sq (x y : Fin N → E) :
    pathSqEDist x y = edist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 := by
  rw [edist_toLp_eq_pathSqEDist, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
end PathSqEDist

section AdaptedWasserstein
variable {N : ℕ} {E : Type u} [PseudoEMetricSpace E] [MeasurableSpace E]

lemma measurable_pathSqEDist (hd : Measurable fun p : E × E ↦ edist p.1 p.2) :
    Measurable fun z : (Fin N → E) × (Fin N → E) ↦ pathSqEDist z.1 z.2 :=
  Finset.measurable_sum _ fun t _ ↦
    (hd.comp ((((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)) :
        Measurable fun z : (Fin N → E) × (Fin N → E) ↦ (z.1 t, z.2 t))).pow_const 2

private lemma measurable_edist_toLp (hd : Measurable fun p : E × E ↦ edist p.1 p.2) :
    Measurable fun z : (Fin N → E) × (Fin N → E) ↦
      edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2) := by
  rw [show (fun z : (Fin N → E) × (Fin N → E) ↦ edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)) =
      fun z ↦ (pathSqEDist z.1 z.2) ^ (1 / 2 : ℝ) from by
        ext ⟨x, y⟩; exact edist_toLp_eq_pathSqEDist x y]
  exact ENNReal.continuous_rpow_const.measurable.comp (measurable_pathSqEDist hd)

private lemma measurable_edist_piLp (hd : Measurable fun p : E × E ↦ edist p.1 p.2) :
    Measurable fun z : (PiLp 2 fun _ : Fin N ↦ E) × (PiLp 2 fun _ : Fin N ↦ E) ↦ edist z.1 z.2 := by
  rw [show (fun z : (PiLp 2 fun _ : Fin N ↦ E) × (PiLp 2 fun _ : Fin N ↦ E) ↦ edist z.1 z.2) =
      (fun z ↦ edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)) ∘
        Prod.map (WithLp.ofLp (p := 2)) (WithLp.ofLp (p := 2)) from by ext ⟨x, y⟩; simp]
  exact (measurable_edist_toLp hd).comp
    ((WithLp.measurable_ofLp 2 _).prodMap (WithLp.measurable_ofLp 2 _))

lemma eLpNorm_edist_toLp_eq (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (π : Measure ((Fin N → E) × (Fin N → E))) :
    eLpNorm (fun z : (Fin N → E) × (Fin N → E) ↦ edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2))
      2 π = (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_edist_toLp hd).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two, pathSqEDist_eq_edist_toLp_sq]

private lemma wassersteinEDist_le_of_isCoupling_pathSqEDist
    (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    {π : Measure ((Fin N → E) × (Fin N → E))} {μ ν : Measure (Fin N → E)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) ≤
      (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ) := by
  have ht : Measurable (WithLp.toLp 2 : (Fin N → E) → PiLp 2 fun _ : Fin N ↦ E) :=
    WithLp.measurable_toLp 2 _
  refine (TauCeti.wassersteinEDist_le (isCoupling_map_prodMap hπ ht ht) 2).trans_eq ?_
  rw [eLpNorm_map_measure (measurable_edist_piLp hd).aestronglyMeasurable
    (ht.prodMap ht).aemeasurable]
  exact eLpNorm_edist_toLp_eq hd π

private lemma iInf_rpow_half_sq {ι : Sort*} {p : ι → Prop} (f : ∀ i, p i → ℝ≥0∞) :
    (⨅ (i : ι) (hi : p i), f i hi ^ (1 / 2 : ℝ)) ^ 2 = ⨅ (i : ι) (hi : p i), f i hi := by
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  refine le_antisymm (le_iInf₂ fun i hi ↦ (pow_le_pow_left' (iInf₂_le i hi) 2).trans_eq (hsq _)) ?_
  rw [← hsq (⨅ (i : ι) (hi : p i), f i hi)]
  exact pow_le_pow_left'
    (le_iInf₂ fun i hi ↦ ENNReal.rpow_le_rpow (iInf₂_le i hi) (by positivity)) 2

/-- Extended-valued **adapted 2-Wasserstein distance** `AW_2(μ, ν) ∈ [0, ∞]` on `Fin N → E`,
avoiding the junk value `ENNReal.toReal ⊤ = 0`. -/
def adaptedWasserstein2EDist (μ ν : Measure (Fin N → E)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((Fin N → E) × (Fin N → E))) (_ : IsBicausalCoupling π μ ν),
    (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ)

/-- Real-valued adapted 2-Wasserstein distance; pair with `adaptedWasserstein2EDist_ne_top` to
guard against `ENNReal.toReal ⊤ = 0`. -/
def adaptedWasserstein2Dist (μ ν : Measure (Fin N → E)) : ℝ := (adaptedWasserstein2EDist μ ν).toReal

/-- Extended-valued adapted 2-Wasserstein distance between general `FilteredProcess` objects. -/
def adaptedWasserstein2EDistProcess (X : FilteredProcess.{u, v} N E)
    (Y : FilteredProcess.{u, w} N E) : ℝ≥0∞ :=
  ⨅ (π : Measure (X.Ω × Y.Ω)) (_ : IsBicausalCouplingProcess X Y π),
    (∫⁻ z, pathSqEDist (X.pathMap z.1) (Y.pathMap z.2) ∂π) ^ (1 / 2 : ℝ)

/-- Real-valued adapted 2-Wasserstein distance between general `FilteredProcess` objects. -/
def adaptedWasserstein2DistProcess (X : FilteredProcess.{u, v} N E)
    (Y : FilteredProcess.{u, w} N E) : ℝ := (adaptedWasserstein2EDistProcess X Y).toReal

lemma adaptedWasserstein2EDist_def (μ ν : Measure (Fin N → E)) : adaptedWasserstein2EDist μ ν =
    ⨅ (π : Measure ((Fin N → E) × (Fin N → E))) (_ : IsBicausalCoupling π μ ν),
      (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ) := rfl

lemma adaptedWasserstein2Dist_def (μ ν : Measure (Fin N → E)) :
    adaptedWasserstein2Dist μ ν = (adaptedWasserstein2EDist μ ν).toReal := rfl

lemma adaptedWasserstein2Dist_nonneg (μ ν : Measure (Fin N → E)) :
    0 ≤ adaptedWasserstein2Dist μ ν := ENNReal.toReal_nonneg

lemma adaptedWasserstein2EDist_le_of_isBicausal {π : Measure ((Fin N → E) × (Fin N → E))}
    {μ ν : Measure (Fin N → E)} (hπ : IsBicausalCoupling π μ ν) :
    adaptedWasserstein2EDist μ ν ≤ (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ) := iInf₂_le π hπ

lemma le_adaptedWasserstein2EDist {μ ν : Measure (Fin N → E)} {a : ℝ≥0∞}
    (h : ∀ π, IsBicausalCoupling π μ ν → a ≤ (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ)) :
    a ≤ adaptedWasserstein2EDist μ ν := le_iInf₂ h

lemma adaptedWasserstein2EDist_lt_iff {μ ν : Measure (Fin N → E)} {a : ℝ≥0∞} :
    adaptedWasserstein2EDist μ ν < a ↔
      ∃ π, IsBicausalCoupling π μ ν ∧ (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ) < a := by
  simp only [adaptedWasserstein2EDist, iInf_lt_iff, exists_prop]

@[simp] lemma adaptedWasserstein2EDist_self (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (μ : Measure (Fin N → E)) [IsFiniteMeasure μ] : adaptedWasserstein2EDist μ μ = 0 := by
  refine le_antisymm ((adaptedWasserstein2EDist_le_of_isBicausal
    (IsBicausalCoupling.diagonal μ)).trans_eq ?_) bot_le
  have hdiag : Measurable (fun x : Fin N → E ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [← μ.measurePreserving_diagonal.map_eq, lintegral_map (measurable_pathSqEDist hd) hdiag]; simp

lemma adaptedWasserstein2EDistProcess_canonicalOfMeasure (μ ν : Measure (Fin N → E))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    adaptedWasserstein2EDistProcess (FilteredProcess.canonicalOfMeasure μ)
      (FilteredProcess.canonicalOfMeasure ν) = adaptedWasserstein2EDist μ ν := by
  change (⨅ (π : Measure ((Fin N → E) × (Fin N → E)))
      (_ : IsBicausalCouplingProcess (FilteredProcess.canonicalOfMeasure μ)
        (FilteredProcess.canonicalOfMeasure ν) π),
      (∫⁻ z, pathSqEDist z.1 z.2 ∂π) ^ (1 / 2 : ℝ)) = _
  exact iInf_congr fun π ↦ by simp only [isBicausalCouplingProcess_canonicalOfMeasure_iff]

lemma adaptedWasserstein2EDist_pathLaw_le_process (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    {X : FilteredProcess.{u, v} N E} {Y : FilteredProcess.{u, w} N E}
    (hX : ∀ t, X.filt t = X.naturalFiltration t) (hY : ∀ t, Y.filt t = Y.naturalFiltration t) :
    adaptedWasserstein2EDist X.pathLaw Y.pathLaw ≤ adaptedWasserstein2EDistProcess X Y :=
  le_iInf₂ fun π hπ ↦ (adaptedWasserstein2EDist_le_of_isBicausal
      (hπ.map_pathMap hX hY)).trans_eq <| by
    rw [lintegral_map (measurable_pathSqEDist hd)
      (X.measurable_pathMap.prodMap Y.measurable_pathMap)]; rfl

lemma adaptedWasserstein2EDist_comm (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (μ ν : Measure (Fin N → E)) : adaptedWasserstein2EDist μ ν = adaptedWasserstein2EDist ν μ := by
  have hle (a b : Measure (Fin N → E)) :
      adaptedWasserstein2EDist a b ≤ adaptedWasserstein2EDist b a :=
    le_iInf₂ fun π hπ ↦ (adaptedWasserstein2EDist_le_of_isBicausal hπ.symm).trans_eq <| by
      rw [lintegral_map (measurable_pathSqEDist hd) measurable_swap]
      congr 1; exact lintegral_congr fun ⟨x, y⟩ ↦ pathSqEDist_comm y x
  exact le_antisymm (hle μ ν) (hle ν μ)

private lemma adaptedWasserstein2EDistProcess_comm_le
    (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (A : FilteredProcess.{u, v} N E) (B : FilteredProcess.{u, w} N E) :
    adaptedWasserstein2EDistProcess A B ≤ adaptedWasserstein2EDistProcess B A :=
  le_iInf₂ fun π hπ ↦ (iInf₂_le (π.map Prod.swap) hπ.symm).trans_eq <| by
    have hm : Measurable fun z : A.Ω × B.Ω ↦ pathSqEDist (A.pathMap z.1) (B.pathMap z.2) :=
      (measurable_pathSqEDist hd).comp (A.measurable_pathMap.prodMap B.measurable_pathMap)
    rw [lintegral_map hm measurable_swap]
    congr 1; exact lintegral_congr fun ⟨x, y⟩ ↦ pathSqEDist_comm _ _

lemma adaptedWasserstein2EDistProcess_comm (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (X : FilteredProcess.{u, v} N E) (Y : FilteredProcess.{u, w} N E) :
    adaptedWasserstein2EDistProcess X Y = adaptedWasserstein2EDistProcess Y X :=
  le_antisymm (adaptedWasserstein2EDistProcess_comm_le hd X Y)
    (adaptedWasserstein2EDistProcess_comm_le hd Y X)

lemma adaptedWasserstein2EDistProcess_self (hd : Measurable fun p : E × E ↦ edist p.1 p.2)
    (X : FilteredProcess.{u, v} N E) : adaptedWasserstein2EDistProcess X X = 0 := by
  refine le_antisymm ((iInf₂_le _ (IsBicausalCouplingProcess.diagonal X)).trans_eq ?_) bot_le
  have hdiag : Measurable (fun ω : X.Ω ↦ (ω, ω)) := measurable_id.prodMk measurable_id
  have hm : Measurable fun z : X.Ω × X.Ω ↦ pathSqEDist (X.pathMap z.1) (X.pathMap z.2) :=
    (measurable_pathSqEDist hd).comp (X.measurable_pathMap.prodMap X.measurable_pathMap)
  rw [← X.law.measurePreserving_diagonal.map_eq, lintegral_map hm hdiag]; simp

/-- **Classical Wasserstein lower bound**: on `PiLp 2 (fun _ : Fin N ↦ E)`, `W_2 ≤ AW_2`. -/
theorem wassersteinEDist_le_adaptedWasserstein2EDist
    (hd : Measurable fun p : E × E ↦ edist p.1 p.2) (μ ν : Measure (Fin N → E)) :
    TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) ≤
      adaptedWasserstein2EDist μ ν :=
  le_iInf₂ fun _ hπ ↦ wassersteinEDist_le_of_isCoupling_pathSqEDist hd hπ.isCoupling

end AdaptedWasserstein

section NeTop
variable {N : ℕ} {E : Type u} [PseudoMetricSpace E] [MeasurableSpace E]

/-- **Finiteness guard**: on a pseudometric space `E`, if all coordinate marginals of probability
measures `μ, ν` have finite second moment, then `adaptedWasserstein2EDist μ ν ≠ ⊤`. -/
theorem adaptedWasserstein2EDist_ne_top [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ ν : Measure (Fin N → E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (μ.map fun x ↦ x t))
    (hν : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ν.map fun x ↦ x t)) :
    adaptedWasserstein2EDist μ ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
    (adaptedWasserstein2EDist_le_of_isBicausal (IsBicausalCoupling.prod μ ν))
  rcases isEmpty_or_nonempty E with _ | hne
  · cases N with
    | zero => simp [pathSqEDist]
    | succ => exact absurd (measure_univ (μ := μ)) (by rw [Measure.eq_zero_of_isEmpty μ]; simp)
  · obtain ⟨x₀⟩ := hne
    rw [show (∫⁻ z, pathSqEDist z.1 z.2 ∂(μ.prod ν)) =
        ∑ t : Fin N, ∫⁻ z, edist (z.1 t) (z.2 t) ^ 2 ∂(μ.prod ν) from
      lintegral_finsetSum _ fun t _ ↦
        (measurable_edist.comp ((((measurable_pi_apply t).comp measurable_fst).prodMk
          ((measurable_pi_apply t).comp measurable_snd)) :
          Measurable fun z : (Fin N → E) × (Fin N → E) ↦ (z.1 t, z.2 t))).pow_const 2]
    refine (ENNReal.sum_lt_top.2 fun t _ ↦ ?_).ne
    have hfin (ρ : Measure (Fin N → E)) [IsProbabilityMeasure ρ]
        (hρ : TauCeti.HasFiniteMoment 2 (ρ.map fun x ↦ x t)) : ∫⁻ x, edist (x t) x₀ ^ 2 ∂ρ < ∞ := by
      let _ := Measure.isFiniteMeasure_map ρ (fun x : Fin N → E ↦ x t)
      have h1 := ((TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 2) (by norm_num)
        (by norm_num) x₀ (ρ.map fun x : Fin N → E ↦ x t)).1 hρ).lt_top
      rw [lintegral_map (show Measurable fun y : E ↦ edist x₀ y ^ (2 : ℝ≥0∞).toReal from
        ENNReal.continuous_rpow_const.measurable.comp measurable_edist_right)
        (measurable_pi_apply t)] at h1
      simpa [ENNReal.rpow_two, edist_comm] using h1
    have hpt (a b : E) : edist a b ^ 2 ≤ 4 * edist a x₀ ^ 2 + 4 * edist b x₀ ^ 2 := by
      have h1 : edist a b ≤ edist a x₀ + edist b x₀ := edist_comm b x₀ ▸ edist_triangle a x₀ b
      rcases le_total (edist a x₀) (edist b x₀) with h | h
      · exact (pow_le_pow_left' (h1.trans (add_le_add_left h _)) 2).trans <| by
          rw [show (edist b x₀ + edist b x₀) ^ 2 = 4 * edist b x₀ ^ 2 by ring]; exact le_add_self
      · exact (pow_le_pow_left' (h1.trans (add_le_add_right h _)) 2).trans <| by
          rw [show (edist a x₀ + edist a x₀) ^ 2 = 4 * edist a x₀ ^ 2 by ring]; exact le_self_add
    have hm1 : Measurable fun x : Fin N → E ↦ edist (x t) x₀ ^ 2 :=
      (measurable_edist_left.pow_const 2).comp (measurable_pi_apply t)
    refine (lintegral_mono fun z : (Fin N → E) × (Fin N → E) ↦ hpt (z.1 t) (z.2 t)).trans_lt ?_
    have hsum : ∫⁻ z, (4 * edist (z.1 t) x₀ ^ 2 + 4 * edist (z.2 t) x₀ ^ 2) ∂(μ.prod ν) =
        4 * (∫⁻ z, edist (z.1 t) x₀ ^ 2 ∂(μ.prod ν)) +
          4 * (∫⁻ z, edist (z.2 t) x₀ ^ 2 ∂(μ.prod ν)) := by
      have hm_fst : Measurable fun z : (Fin N → E) × (Fin N → E) ↦ edist (z.1 t) x₀ ^ 2 :=
        hm1.comp measurable_fst
      have hm_snd : Measurable fun z : (Fin N → E) × (Fin N → E) ↦ edist (z.2 t) x₀ ^ 2 :=
        hm1.comp measurable_snd
      rw [lintegral_add_left (hm_fst.const_mul 4), lintegral_const_mul 4 hm_fst,
        lintegral_const_mul 4 hm_snd]
    have hfst : ∫⁻ z, edist (z.1 t) x₀ ^ 2 ∂(μ.prod ν) = ∫⁻ x, edist (x t) x₀ ^ 2 ∂μ := by
      rw [← lintegral_map (f := fun x : Fin N → E ↦ edist (x t) x₀ ^ 2) hm1 measurable_fst,
        ← Measure.fst, Measure.fst_prod]
    have hsnd : ∫⁻ z, edist (z.2 t) x₀ ^ 2 ∂(μ.prod ν) = ∫⁻ y, edist (y t) x₀ ^ 2 ∂ν := by
      rw [← lintegral_map (f := fun y : Fin N → E ↦ edist (y t) x₀ ^ 2) hm1 measurable_snd,
        ← Measure.snd, Measure.snd_prod]
    rw [hsum, hfst, hsnd]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hfin μ (hμ t)),
      ENNReal.mul_lt_top (by norm_num) (hfin ν (hν t))⟩
end NeTop

section AdaptedWasserstein
variable {N : ℕ} {E : Type u} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- **Triangle inequality for `AW_2`**: on a standard Borel space `E` with measurable `edist`,
`adaptedWasserstein2EDist` satisfies the triangle inequality via bicausal gluing. -/
theorem adaptedWasserstein2EDist_triangle [StandardBorelSpace E]
    (hd : Measurable fun p : E × E ↦ edist p.1 p.2) (μ ν ρ : Measure (Fin N → E)) :
    adaptedWasserstein2EDist μ ρ ≤
      adaptedWasserstein2EDist μ ν + adaptedWasserstein2EDist ν ρ := by
  by_cases hμν : adaptedWasserstein2EDist μ ν = ⊤
  · simp [hμν]
  by_cases hνρ : adaptedWasserstein2EDist ν ρ = ⊤
  · simp [hνρ]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)
  obtain ⟨π, hπ, hπ_lt⟩ := adaptedWasserstein2EDist_lt_iff.1 (ENNReal.lt_add_right hμν hε2.ne')
  obtain ⟨σ, hσ, hσ_lt⟩ := adaptedWasserstein2EDist_lt_iff.1 (ENNReal.lt_add_right hνρ hε2.ne')
  obtain ⟨γ, hγπ, hγσ, hτ⟩ := hπ.exists_glue hσ
  have hc := measurable_edist_toLp (N := N) hd
  let d : (Fin N → E) × (Fin N → E) → ℝ≥0∞ := fun z ↦ edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)
  calc adaptedWasserstein2EDist μ ρ
      ≤ eLpNorm d 2 (γ.map (Prod.map id Prod.snd)) :=
        (adaptedWasserstein2EDist_le_of_isBicausal hτ).trans_eq (eLpNorm_edist_toLp_eq hd _).symm
    _ ≤ eLpNorm d 2 π + eLpNorm d 2 σ :=
        eLpNorm_map_prodMap_id_snd_le (p := 2) (by norm_num) hγπ hγσ hc hc hc
          fun x y z ↦ edist_triangle (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    _ ≤ (adaptedWasserstein2EDist μ ν + (ε : ℝ≥0∞) / 2) +
        (adaptedWasserstein2EDist ν ρ + (ε : ℝ≥0∞) / 2) := by
        rw [eLpNorm_edist_toLp_eq hd, eLpNorm_edist_toLp_eq hd]; exact add_le_add hπ_lt.le hσ_lt.le
    _ = adaptedWasserstein2EDist μ ν + adaptedWasserstein2EDist ν ρ + ε := by
        rw [add_assoc, ← add_assoc ((ε : ℝ≥0∞) / 2), add_comm ((ε : ℝ≥0∞) / 2), add_assoc,
          add_assoc, ENNReal.add_halves, ← add_assoc]

/-- **Definiteness / separation of measures**: on a Polish space `E`, two finite measures on
`Fin N → E` at zero `AW_2` distance are equal. -/
theorem eq_of_adaptedWasserstein2EDist_eq_zero [PolishSpace E] [BorelSpace E]
    (μ ν : Measure (Fin N → E)) [IsFiniteMeasure μ] (h : adaptedWasserstein2EDist μ ν = 0) :
    μ = ν := by
  let _ : PolishSpace (PiLp 2 fun _ : Fin N ↦ E) :=
    (PiLp.homeomorph 2 fun _ : Fin N ↦ E).isClosedEmbedding.polishSpace
  let _ := Measure.isFiniteMeasure_map μ (WithLp.toLp 2)
  have hW : TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) = 0 :=
    le_antisymm ((wassersteinEDist_le_adaptedWasserstein2EDist measurable_edist μ ν).trans_eq h)
      bot_le
  have hof := congrArg (Measure.map (WithLp.ofLp (p := 2)))
    (TauCeti.eq_of_wassersteinEDist_eq_zero (by norm_num) _ _ hW)
  rw [Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _),
    Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)] at hof
  simpa [show ((WithLp.ofLp (p := 2)) ∘ (WithLp.toLp 2)) = (id : (Fin N → E) → _) from rfl]
    using hof

theorem adaptedWasserstein2EDist_eq_zero_iff [PolishSpace E] [BorelSpace E]
    (μ ν : Measure (Fin N → E)) [IsFiniteMeasure μ] :
    adaptedWasserstein2EDist μ ν = 0 ↔ μ = ν :=
  ⟨eq_of_adaptedWasserstein2EDist_eq_zero μ ν,
    fun h ↦ h ▸ adaptedWasserstein2EDist_self measurable_edist μ⟩
end AdaptedWasserstein

/-! ### Deterministic shifts and centering (Remark 2.6) -/

section Centering
variable {N : ℕ}

lemma pathSqEDist_add_right {F : Type u} [SeminormedAddCommGroup F] (x y a : Fin N → F) :
    pathSqEDist (x + a) (y + a) = pathSqEDist x y := by simp [pathSqEDist, edist_add_right]

/-- Translation invariance of `AW_2` under adding the same deterministic trajectory `a`. -/
theorem adaptedWasserstein2EDist_map_add_right {F : Type u} [SeminormedAddCommGroup F]
    [MeasurableSpace F] [MeasurableAdd₂ F] (hd : Measurable fun p : F × F ↦ edist p.1 p.2)
    (μ ν : Measure (Fin N → F)) (a : Fin N → F) :
    adaptedWasserstein2EDist (μ.map (fun x ↦ x + a)) (ν.map (fun y ↦ y + a)) =
      adaptedWasserstein2EDist μ ν := by
  have hle (c : Fin N → F) (μ' ν' : Measure (Fin N → F)) :
      adaptedWasserstein2EDist (μ'.map (fun x ↦ x + c)) (ν'.map (fun y ↦ y + c)) ≤
        adaptedWasserstein2EDist μ' ν' := by
    have hmc : Measurable (fun x : Fin N → F ↦ x + c) := measurable_id.add_const c
    refine le_iInf₂ fun π hπ ↦ (adaptedWasserstein2EDist_le_of_isBicausal
      ((isBicausalCoupling_map_add_right_iff c c).2 hπ)).trans_eq ?_
    rw [lintegral_map (measurable_pathSqEDist hd) (hmc.prodMap hmc)]
    congr 1; exact lintegral_congr fun ⟨x, y⟩ ↦ pathSqEDist_add_right x y c
  refine le_antisymm (hle a μ ν) ?_
  have hback := hle (-a) (μ.map (fun x ↦ x + a)) (ν.map (fun y ↦ y + a))
  rwa [map_add_neg_add μ a, map_add_neg_add ν a] at hback

section HilbertCentering
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma lintegral_pathSqEDist_shift {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} [IsProbabilityMeasure π] {f : α → Fin N → H} {g : β → Fin N → H}
    (hf : Measurable f) (hg : Measurable g)
    (hfm : ∀ t, MemLp (fun x ↦ f x t) 2 π.fst) (hgm : ∀ t, MemLp (fun y ↦ g y t) 2 π.snd)
    (hf0 : ∀ t, ∫ x, f x t ∂π.fst = 0) (hg0 : ∀ t, ∫ y, g y t ∂π.snd = 0) (a b : Fin N → H) :
    ∫⁻ z, pathSqEDist (f z.1 + a) (g z.2 + b) ∂π =
      ENNReal.ofReal (∑ t : Fin N, ‖a t - b t‖ ^ 2) + ∫⁻ z, pathSqEDist (f z.1) (g z.2) ∂π := by
  have h1 (t : Fin N) := (hfm t).comp_of_map measurable_fst.aemeasurable
  have h2 (t : Fin N) := (hgm t).comp_of_map measurable_snd.aemeasurable
  have hsub (t : Fin N) : Integrable (fun z : α × β ↦ f z.1 t - g z.2 t) π :=
    ((h1 t).sub (h2 t)).integrable (by norm_num)
  have hint (t : Fin N) (c d : Fin N → H) :
      Integrable (fun z : α × β ↦ ‖(f z.1 t + c t) - (g z.2 t + d t)‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm ((((measurable_pi_apply t).comp
      (hf.comp measurable_fst)).add_const _).sub (((measurable_pi_apply t).comp
      (hg.comp measurable_snd)).add_const _)).aestronglyMeasurable).1 <|
      ((h1 t).add (memLp_const _)).sub ((h2 t).add (memLp_const _))
  have hcross (t : Fin N) : ∫ z : α × β, inner ℝ (a t - b t) (f z.1 t - g z.2 t) ∂π = 0 := by
    have hmf : Measurable fun x : α ↦ f x t := (measurable_pi_apply t).comp hf
    have hmg : Measurable fun y : β ↦ g y t := (measurable_pi_apply t).comp hg
    have hfst : ∫ z : α × β, f z.1 t ∂π = ∫ x, f x t ∂π.fst :=
      (integral_map (μ := π) measurable_fst.aemeasurable hmf.aestronglyMeasurable).symm
    have hsnd : ∫ z : α × β, g z.2 t ∂π = ∫ y, g y t ∂π.snd :=
      (integral_map (μ := π) measurable_snd.aemeasurable hmg.aestronglyMeasurable).symm
    rw [show (fun z : α × β ↦ inner ℝ (a t - b t) (f z.1 t - g z.2 t)) =
        fun z ↦ innerSL ℝ (a t - b t) (f z.1 t - g z.2 t) from rfl,
      ContinuousLinearMap.integral_comp_comm _ (hsub t),
      integral_sub (f := fun z : α × β ↦ f z.1 t) (g := fun z : α × β ↦ g z.2 t)
        ((h1 t).integrable (by norm_num)) ((h2 t).integrable (by norm_num)),
      hfst, hsnd, hf0 t, hg0 t, sub_self, map_zero]
  have hsum (c d : Fin N → H) : ∫⁻ z, pathSqEDist (f z.1 + c) (g z.2 + d) ∂π =
      ENNReal.ofReal (∑ t : Fin N, ∫ z, ‖(f z.1 t + c t) - (g z.2 t + d t)‖ ^ 2 ∂π) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    simp only [pathSqEDist, Pi.add_apply]
    have hmf_ed (t : Fin N) :
        Measurable fun z : α × β ↦ edist (f z.1 t + c t) (g z.2 t + d t) ^ 2 :=
      (measurable_edist.comp ((((measurable_pi_apply t).comp (hf.comp measurable_fst)).add_const
        (c t)).prodMk (((measurable_pi_apply t).comp (hg.comp measurable_snd)).add_const (d t)) :
        Measurable fun z : α × β ↦ (f z.1 t + c t, g z.2 t + d t))).pow_const 2
    rw [lintegral_finsetSum (f := fun t (z : α × β) ↦ edist (f z.1 t + c t) (g z.2 t + d t) ^ 2)
      _ fun t _ ↦ hmf_ed t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint t c d) (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hsum a b, show ∫⁻ z, pathSqEDist (f z.1) (g z.2) ∂π =
      ENNReal.ofReal (∑ t : Fin N, ∫ z, ‖f z.1 t - g z.2 t‖ ^ 2 ∂π) by
        simpa only [add_zero, Pi.zero_apply] using hsum 0 0,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun t _ ↦ ?_)
  have hic : Integrable (fun z : α × β ↦ 2 * inner ℝ (a t - b t) (f z.1 t - g z.2 t)) π :=
    ((innerSL ℝ (a t - b t)).integrable_comp (hsub t)).const_mul 2
  have h0t : Integrable (fun z : α × β ↦ ‖f z.1 t - g z.2 t‖ ^ 2) π := by
    simpa only [add_zero, Pi.zero_apply] using hint t 0 0
  have hexp : ∫ z, ‖(f z.1 t + a t) - (g z.2 t + b t)‖ ^ 2 ∂π =
      (∫ z, (‖f z.1 t - g z.2 t‖ ^ 2 + 2 * inner ℝ (a t - b t) (f z.1 t - g z.2 t)) ∂π) +
        ∫ _ : α × β, ‖a t - b t‖ ^ 2 ∂π := by
    rw [← integral_add (f := fun z : α × β ↦
          ‖f z.1 t - g z.2 t‖ ^ 2 + 2 * inner ℝ (a t - b t) (f z.1 t - g z.2 t))
        (h0t.add hic) (integrable_const _)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [show (f z.1 t + a t) - (g z.2 t + b t) = (f z.1 t - g z.2 t) + (a t - b t) by abel,
        norm_add_sq_real, real_inner_comm])
  rw [hexp, integral_add h0t hic, integral_const_mul, integral_const, hcross t]; simp [add_comm]

/-- **Orthogonal shift decomposition (extended form, Remark 2.6)**: for centered probability laws
with finite coordinate second moments on a separable real Hilbert space `H`,
`AW_2(μ + a, ν + b)² = ∑ ‖a t - b t‖² + AW_2(μ, ν)²`. -/
theorem adaptedWasserstein2EDist_map_add_sq (μ ν : Measure (Fin N → H))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (μ.map fun x ↦ x t))
    (hνm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ν.map fun y ↦ y t))
    (hμ0 : ∀ t : Fin N, ∫ x, x t ∂μ = 0) (hν0 : ∀ t : Fin N, ∫ y, y t ∂ν = 0) (a b : Fin N → H) :
    adaptedWasserstein2EDist (μ.map (fun x ↦ x + a)) (ν.map (fun y ↦ y + b)) ^ 2 =
      ENNReal.ofReal (∑ t : Fin N, ‖a t - b t‖ ^ 2) + adaptedWasserstein2EDist μ ν ^ 2 := by
  have hma : Measurable (fun x : Fin N → H ↦ x + a) := measurable_id.add_const a
  have hmb : Measurable (fun y : Fin N → H ↦ y + b) := measurable_id.add_const b
  have hcost (π : Measure ((Fin N → H) × (Fin N → H))) (hπ : IsBicausalCoupling π μ ν) :
      ∫⁻ z, pathSqEDist z.1 z.2 ∂(π.map (Prod.map (· + a) (· + b))) =
        ENNReal.ofReal (∑ t : Fin N, ‖a t - b t‖ ^ 2) + ∫⁻ z, pathSqEDist z.1 z.2 ∂π := by
    let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
    rw [lintegral_map (measurable_pathSqEDist measurable_edist) (hma.prodMap hmb)]
    refine lintegral_pathSqEDist_shift (π := π) (f := id) (g := id) measurable_id measurable_id
      (fun t ↦ by
        rw [hπ.isCoupling.fst_eq]
        exact TauCeti.memLp_of_hasFiniteMoment_map (measurable_pi_apply t).aemeasurable (hμm t))
      (fun t ↦ by
        rw [hπ.isCoupling.snd_eq]
        exact TauCeti.memLp_of_hasFiniteMoment_map (measurable_pi_apply t).aemeasurable (hνm t))
      (fun t ↦ by rw [hπ.isCoupling.fst_eq]; exact hμ0 t)
      (fun t ↦ by rw [hπ.isCoupling.snd_eq]; exact hν0 t) a b
  rw [adaptedWasserstein2EDist_def, adaptedWasserstein2EDist_def, iInf_rpow_half_sq,
    iInf_rpow_half_sq, ENNReal.add_iInf]
  refine le_antisymm (le_iInf fun π ↦ by
      rw [ENNReal.add_iInf]
      exact le_iInf fun hπ ↦ (hcost π hπ) ▸ iInf₂_le (π.map (Prod.map (· + a) (· + b)))
        ((isBicausalCoupling_map_add_right_iff a b).2 hπ)) (le_iInf₂ fun σ hσ ↦ ?_)
  let π := σ.map (Prod.map (· + -a) (· + -b))
  have hπ : IsBicausalCoupling π μ ν := by
    have hb := (isBicausalCoupling_map_add_right_iff (-a) (-b)).2 hσ
    rwa [map_add_neg_add μ a, map_add_neg_add ν b] at hb
  have hσeq : π.map (Prod.map (· + a) (· + b)) = σ := by
    simpa [neg_neg] using map_add_prod_neg σ (-a) (-b)
  refine (iInf_le _ π).trans ?_
  rw [ENNReal.add_iInf]; exact (iInf_le _ hπ).trans_eq (by rw [← hcost π hπ, hσeq])

/-- Real-valued orthogonal shift decomposition (Remark 2.6). -/
theorem adaptedWasserstein2Dist_map_add_sq (μ ν : Measure (Fin N → H))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (μ.map fun x ↦ x t))
    (hνm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ν.map fun y ↦ y t))
    (hμ0 : ∀ t : Fin N, ∫ x, x t ∂μ = 0) (hν0 : ∀ t : Fin N, ∫ y, y t ∂ν = 0) (a b : Fin N → H) :
    adaptedWasserstein2Dist (μ.map (fun x ↦ x + a)) (ν.map (fun y ↦ y + b)) ^ 2 =
      ∑ t : Fin N, ‖a t - b t‖ ^ 2 + adaptedWasserstein2Dist μ ν ^ 2 := by
  have hsq := congrArg ENNReal.toReal
    (adaptedWasserstein2EDist_map_add_sq μ ν hμm hνm hμ0 hν0 a b)
  rwa [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (adaptedWasserstein2EDist_ne_top μ ν hμm hνm)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ENNReal.toReal_pow] at hsq

/-- **General centering decomposition (Remark 2.6)**: subtracting coordinate means splits
`AW_2(μ, ν)²` into `∑ ‖mμ t - mν t‖²` plus the squared distance between centered laws. -/
theorem adaptedWasserstein2Dist_sq_eq_mean_add_centered (μ ν : Measure (Fin N → H))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (μ.map fun x ↦ x t))
    (hνm : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ν.map fun y ↦ y t)) :
    let mμ : Fin N → H := fun t ↦ ∫ x, x t ∂μ
    let mν : Fin N → H := fun t ↦ ∫ y, y t ∂ν
    adaptedWasserstein2Dist μ ν ^ 2 =
      ∑ t : Fin N, ‖mμ t - mν t‖ ^ 2 +
        adaptedWasserstein2Dist (μ.map fun x ↦ x + -mμ) (ν.map fun y ↦ y + -mν) ^ 2 := by
  intro mμ mν
  have hsm (ρ : Measure (Fin N → H)) [IsProbabilityMeasure ρ]
      (hρ : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ρ.map fun x ↦ x t)) (c : Fin N → H)
      (t : Fin N) : TauCeti.HasFiniteMoment 2 ((ρ.map fun x ↦ x + c).map fun x ↦ x t) := by
    have hmc : Measurable (fun x : Fin N → H ↦ x + c) := measurable_id.add_const c
    let _ := Measure.isFiniteMeasure_map ρ (fun x : Fin N → H ↦ x + c)
    let _ := Measure.isFiniteMeasure_map (ρ.map fun x ↦ x + c) (fun x : Fin N → H ↦ x t)
    have hmem : MemLp (fun x : Fin N → H ↦ x t + c t) 2 ρ :=
      (TauCeti.memLp_of_hasFiniteMoment_map (measurable_pi_apply t).aemeasurable (hρ t)).add
        (memLp_const (c t))
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmem.aestronglyMeasurable] at hlt
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 2) (by norm_num)
      (by norm_num) (0 : H) ((ρ.map fun x ↦ x + c).map fun x ↦ x t)).2 ?_
    rw [Measure.map_map (measurable_pi_apply t) hmc,
      lintegral_map (show Measurable fun y : H ↦ edist (0 : H) y ^ (2 : ℝ≥0∞).toReal from
        ENNReal.continuous_rpow_const.measurable.comp measurable_edist_right)
        ((measurable_pi_apply t).comp hmc)]
    have hlt' : (∫⁻ x : Fin N → H, ‖x t + c t‖ₑ ^ (2 : ℝ) ∂ρ) ^ (1 / (2 : ℝ)) < ∞ := by
      simpa using hlt
    have hfin := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt'
    refine (lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hfin).ne
    simp only [Function.comp_def, eDist_eq_eNorm_sub, ENNReal.toReal_ofNat, zero_sub]
    rw [show -((fun z : Fin N → H ↦ z t) (x + c)) = -(x t + c t) from rfl, eNorm_neg]
  have hsz (ρ : Measure (Fin N → H)) [IsProbabilityMeasure ρ]
      (hρ : ∀ t : Fin N, TauCeti.HasFiniteMoment 2 (ρ.map fun x ↦ x t)) (t : Fin N) :
      ∫ x, x t ∂(ρ.map fun x ↦ x + -(fun s ↦ ∫ z, z s ∂ρ)) = 0 := by
    have hmc : Measurable (fun x : Fin N → H ↦ x + -(fun s ↦ ∫ z, z s ∂ρ)) :=
      measurable_id.add_const _
    have hi := (TauCeti.memLp_of_hasFiniteMoment_map (measurable_pi_apply t).aemeasurable
      (hρ t)).integrable (by norm_num)
    rw [integral_map hmc.aemeasurable (measurable_pi_apply t).aestronglyMeasurable]
    simp only [Pi.add_apply, Pi.neg_apply]; rw [integral_add hi (integrable_const _)]; simp
  have hmcμ : Measurable (fun x : Fin N → H ↦ x + -mμ) := measurable_id.add_const _
  have hmcν : Measurable (fun y : Fin N → H ↦ y + -mν) := measurable_id.add_const _
  let _ : IsProbabilityMeasure (μ.map fun x ↦ x + -mμ) :=
    ⟨by rw [Measure.map_apply hmcμ .univ, preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (ν.map fun y ↦ y + -mν) :=
    ⟨by rw [Measure.map_apply hmcν .univ, preimage_univ, measure_univ]⟩
  have h := adaptedWasserstein2Dist_map_add_sq (μ.map fun x ↦ x + -mμ) (ν.map fun y ↦ y + -mν)
    (hsm μ hμm (-mμ)) (hsm ν hνm (-mν)) (hsz μ hμm) (hsz ν hνm) mμ mν
  have hμb : (μ.map fun x ↦ x + -mμ).map (fun x ↦ x + mμ) = μ := by
    simpa [neg_neg] using map_add_neg_add μ (-mμ)
  have hνb : (ν.map fun y ↦ y + -mν).map (fun y ↦ y + mν) = ν := by
    simpa [neg_neg] using map_add_neg_add ν (-mν)
  rwa [hμb, hνb] at h

/-- Process-level orthogonal shift decomposition for centered `FilteredProcess` objects. -/
theorem adaptedWasserstein2DistProcess_shift_sq
    (X : FilteredProcess.{u, v} N H) (Y : FilteredProcess.{u, w} N H)
    (hXm : ∀ t : Fin N, MemLp (X.val t) 2 X.law) (hYm : ∀ t : Fin N, MemLp (Y.val t) 2 Y.law)
    (hX0 : ∀ t : Fin N, ∫ ω, X.val t ω ∂X.law = 0) (hY0 : ∀ t : Fin N, ∫ ω, Y.val t ω ∂Y.law = 0)
    (a b : Fin N → H) :
    adaptedWasserstein2DistProcess (X.shift a) (Y.shift b) ^ 2 =
      ∑ t : Fin N, ‖a t - b t‖ ^ 2 + adaptedWasserstein2DistProcess X Y ^ 2 := by
  have hed : adaptedWasserstein2EDistProcess (X.shift a) (Y.shift b) ^ 2 =
      ENNReal.ofReal (∑ t : Fin N, ‖a t - b t‖ ^ 2) + adaptedWasserstein2EDistProcess X Y ^ 2 := by
    rw [adaptedWasserstein2EDistProcess, adaptedWasserstein2EDistProcess,
      iInf_rpow_half_sq, iInf_rpow_half_sq, ENNReal.add_iInf]
    refine iInf_congr fun π : Measure (X.Ω × Y.Ω) ↦ ?_
    rw [show IsBicausalCouplingProcess (X.shift a) (Y.shift b) π ↔ IsBicausalCouplingProcess X Y π
        from isBicausalCouplingProcess_shift_iff X Y a b π, ENNReal.add_iInf]
    refine iInf_congr fun hπ ↦ ?_
    let _ : IsProbabilityMeasure π := hπ.1.isProbabilityMeasure
    exact lintegral_pathSqEDist_shift (π := π) X.measurable_pathMap Y.measurable_pathMap
      (fun t ↦ by rw [hπ.isCoupling.fst_eq]; exact hXm t)
      (fun t ↦ by rw [hπ.isCoupling.snd_eq]; exact hYm t)
      (fun t ↦ by rw [hπ.isCoupling.fst_eq]; exact hX0 t)
      (fun t ↦ by rw [hπ.isCoupling.snd_eq]; exact hY0 t) a b
  have hfin : adaptedWasserstein2EDistProcess X Y ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
      (iInf₂_le _ (IsBicausalCouplingProcess.prod X Y))
    rw [show ∫⁻ z, pathSqEDist (X.pathMap z.1) (Y.pathMap z.2) ∂(X.law.prod Y.law) =
        ∑ t : Fin N, ∫⁻ z, edist (X.val t z.1) (Y.val t z.2) ^ 2 ∂(X.law.prod Y.law) from
      lintegral_finsetSum _ fun t _ ↦
        (measurable_edist.comp ((((X.measurable_val t).comp measurable_fst).prodMk
          ((Y.measurable_val t).comp measurable_snd)) :
          Measurable fun z : X.Ω × Y.Ω ↦ (X.val t z.1, Y.val t z.2))).pow_const 2]
    refine (ENNReal.sum_lt_top.2 fun t _ ↦ ?_).ne
    have hXY : MemLp (fun z : X.Ω × Y.Ω ↦ X.val t z.1 - Y.val t z.2) 2 (X.law.prod Y.law) :=
      ((Measure.fst_prod (μ := X.law) (ν := Y.law) ▸ hXm t).comp_of_map
        measurable_fst.aemeasurable).sub
      ((Measure.snd_prod (μ := X.law) (ν := Y.law) ▸ hYm t).comp_of_map
        measurable_snd.aemeasurable)
    have hlt := hXY.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hXY.aestronglyMeasurable] at hlt
    have hlt' : (∫⁻ z : X.Ω × Y.Ω, edist (X.val t z.1) (Y.val t z.2) ^ (2 : ℝ)
        ∂(X.law.prod Y.law)) ^ (1 / (2 : ℝ)) < ∞ := by
      simpa only [ENNReal.toReal_ofNat, eDist_eq_eNorm_sub] using hlt
    simpa [ENNReal.rpow_two] using
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt'
  have hreal := congrArg ENNReal.toReal hed
  rwa [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ENNReal.toReal_pow] at hreal
end HilbertCentering
end Centering

/-! ### Non-vacuity and sharpness witness (`N = 2`, `E = ℝ`) -/

section TwoStepWitness

/-- Two-step split law `μ_ε = (1/2) δ_{![ε, 1]} + (1/2) δ_{![-ε, -1]}` on `Fin 2 → ℝ`. -/
def twoStepSplitMeasure (ε : ℝ) : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ![ε, 1] + (1 / 2 : ℝ≥0∞) • Measure.dirac ![-ε, -1]

/-- Two-step delayed-information law `ν = (1/2) δ_{![0, 1]} + (1/2) δ_{![0, -1]}` on `Fin 2 → ℝ`. -/
def twoStepDelayedMeasure : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ![0, 1] + (1 / 2 : ℝ≥0∞) • Measure.dirac ![0, -1]

/-- Anticipatory coupling pairing `(![ε, 1], ![0, 1])` and `(![-ε, -1], ![0, -1])` with weights
`1/2`. -/
def twoStepAnticipatoryCoupling (ε : ℝ) : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (![ε, 1], ![0, 1]) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (![-ε, -1], ![0, -1])

private lemma half_add_half : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by rw [← one_div, ENNReal.add_halves]

instance instIsProbabilityMeasure_twoStepSplit (ε : ℝ) :
    IsProbabilityMeasure (twoStepSplitMeasure ε) := ⟨by simp [twoStepSplitMeasure, half_add_half]⟩

instance instIsProbabilityMeasure_twoStepDelayed :
    IsProbabilityMeasure twoStepDelayedMeasure := ⟨by simp [twoStepDelayedMeasure, half_add_half]⟩

instance instIsProbabilityMeasure_twoStepAnticipatory (ε : ℝ) :
    IsProbabilityMeasure (twoStepAnticipatoryCoupling ε) :=
  ⟨by simp [twoStepAnticipatoryCoupling, half_add_half]⟩

lemma isCoupling_twoStepAnticipatoryCoupling (ε : ℝ) :
    TauCeti.IsCoupling (twoStepAnticipatoryCoupling ε) (twoStepSplitMeasure ε)
      twoStepDelayedMeasure :=
  ⟨by rw [Measure.fst, twoStepAnticipatoryCoupling, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]; rfl,
   by rw [Measure.snd, twoStepAnticipatoryCoupling, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]; rfl⟩

private lemma coordFiltration_zero_trivial_twoStep {π : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hν : π.snd = twoStepDelayedMeasure) {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet[coordFiltration 2 ℝ 0] S) :
    π (Prod.snd ⁻¹' S) = 0 ∨ π (Prod.snd ⁻¹' S) = 1 := by
  have h0 : coordFiltration 2 ℝ 0 = MeasurableSpace.comap (fun x : Fin 2 → ℝ ↦ x 0)
      (inferInstance : MeasurableSpace ℝ) := by
    rw [coordFiltration_eq_iSup]
    exact le_antisymm (iSup₂_le fun s hs ↦ by
      have : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs); subst this; exact le_rfl)
      (le_iSup₂_of_le 0 le_rfl le_rfl)
  rw [h0] at hS; obtain ⟨T, hT, rfl⟩ := hS
  rw [show π (Prod.snd ⁻¹' ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' T)) =
      twoStepDelayedMeasure ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' T) from by
    rw [← hν, Measure.snd, Measure.map_apply measurable_snd (measurable_pi_apply 0 hT)]]
  by_cases h0T : (0 : ℝ) ∈ T
  · right; simp [twoStepDelayedMeasure, h0T, half_add_half]
  · left; simp [twoStepDelayedMeasure, h0T]

/-- Positive causality witness: `twoStepAnticipatoryCoupling ε` IS causal from
`twoStepSplitMeasure ε` to `twoStepDelayedMeasure` (for every `ε : ℝ`). -/
theorem isCausalCoupling_twoStepAnticipatoryCoupling (ε : ℝ) :
    IsCausalCoupling (twoStepAnticipatoryCoupling ε) (twoStepSplitMeasure ε)
      twoStepDelayedMeasure := by
  refine ⟨isCoupling_twoStepAnticipatoryCoupling ε, inferInstance, fun t _ ⟨S, hS, hEq⟩ ↦ ?_⟩
  subst hEq; fin_cases t
  · change (twoStepAnticipatoryCoupling ε)[_ | MeasurableSpace.pi.comap Prod.fst] =ᵐ[_]
      (twoStepAnticipatoryCoupling ε)[_ | (coordFiltration 2 ℝ 0).comap Prod.fst]
    rcases coordFiltration_zero_trivial_twoStep
      (isCoupling_twoStepAnticipatoryCoupling ε).snd_eq hS with h0 | h1
    · have hae : ((Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) =ᵐ[twoStepAnticipatoryCoupling ε]
          (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) := by
        filter_upwards [compl_mem_ae_iff.2 h0] with z hz; simp [Set.indicator_of_notMem hz]
      have h0eq : (twoStepAnticipatoryCoupling ε)[(0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) |
            MeasurableSpace.pi.comap Prod.fst] =
          (twoStepAnticipatoryCoupling ε)[(0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) |
            (coordFiltration 2 ℝ 0).comap Prod.fst] := by rw [condExp_zero, condExp_zero]
      exact (condExp_congr_ae hae).trans <|
        (Filter.EventuallyEq.of_eq h0eq).trans (condExp_congr_ae hae.symm)
    · have hae : ((Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) =ᵐ[twoStepAnticipatoryCoupling ε]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [mem_ae_iff.2 ((prob_compl_eq_zero_iff
          (measurable_snd (coordFiltration_le 0 _ hS))).2 h1)] with z hz
        simp [Set.indicator_of_mem hz]
      have h1eq : (twoStepAnticipatoryCoupling ε)[fun _ ↦ (1 : ℝ) |
            MeasurableSpace.pi.comap Prod.fst] =
          (twoStepAnticipatoryCoupling ε)[fun _ ↦ (1 : ℝ) |
            (coordFiltration 2 ℝ 0).comap Prod.fst] := by
        rw [condExp_const measurable_fst.comap_le, condExp_const (coordFiltration_comap_fst_le 0)]
      exact (condExp_congr_ae hae).trans <|
        (Filter.EventuallyEq.of_eq h1eq).trans (condExp_congr_ae hae.symm)
  · have hlast : MeasurableSpace.comap (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → _)
        MeasurableSpace.pi = MeasurableSpace.comap Prod.fst (coordFiltration 2 ℝ 1) := by
      simpa using congrArg (MeasurableSpace.comap Prod.fst) (coordFiltration_last (N := 1)).symm
    change (twoStepAnticipatoryCoupling ε)[_ | MeasurableSpace.pi.comap Prod.fst] =ᵐ[_]
      (twoStepAnticipatoryCoupling ε)[_ | (coordFiltration 2 ℝ 1).comap Prod.fst]
    exact Filter.EventuallyEq.of_eq (by rw [hlast])

/-- **Uniqueness under reverse causality**: for `ε ≠ 0`, any coupling `π` of `μ_ε` and `ν` whose
swap `π.map Prod.swap` is causal MUST equal the independent product `μ_ε.prod ν`. -/
theorem eq_prod_of_swap_isCausal_twoStep {ε : ℝ} (hε : ε ≠ 0)
    {π : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hσ : IsCausalCoupling (π.map Prod.swap) twoStepDelayedMeasure (twoStepSplitMeasure ε)) :
    π = (twoStepSplitMeasure ε).prod twoStepDelayedMeasure := by
  classical
  have hπc := TauCeti.isCoupling_map_swap_iff.1 hσ.isCoupling
  let σ := π.map Prod.swap
  let _ := hπc.isProbabilityMeasure; let _ := hσ.isCoupling.isProbabilityMeasure
  have hne : -ε ≠ ε := fun h ↦ hε (by linarith)
  have htriv : ∀ s, MeasurableSet[(coordFiltration 2 ℝ 0).comap
      (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ)] s → σ s = 0 ∨ σ s = 1 := by
    rintro _ ⟨U, hU, rfl⟩
    rw [show σ (Prod.fst ⁻¹' U) = π (Prod.snd ⁻¹' U) from
      Measure.map_apply measurable_swap (measurable_fst (coordFiltration_le 0 _ hU))]
    exact coordFiltration_zero_trivial_twoStep hπc.snd_eq hU
  refine Measure.ext_prod fun {U V} hU hV ↦ ?_
  let T : Set ℝ := (if ![ε, 1] ∈ U then {ε} else ∅) ∪ (if ![-ε, -1] ∈ U then {-ε} else ∅)
  let U' : Set (Fin 2 → ℝ) := (fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' T
  have hU' : MeasurableSet[coordFiltration 2 ℝ 0] U' := measurable_eval_coordFiltration le_rfl <|
    (by split_ifs <;> simp : MeasurableSet _).union (by split_ifs <;> simp)
  have hU'm : MeasurableSet U' := coordFiltration_le 0 _ hU'
  have hmp : ![ε, 1] ∈ U ↔ ![ε, 1] ∈ U' := by simp [U', T, hne.symm]
  have hmn : ![-ε, -1] ∈ U ↔ ![-ε, -1] ∈ U' := by simp [U', T, hne]
  have hae_μ : U.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[twoStepSplitMeasure ε]
      U'.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (by simp [twoStepSplitMeasure] :
      twoStepSplitMeasure ε ({![ε, 1], ![-ε, -1]} : Set (Fin 2 → ℝ))ᶜ = 0)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro rfl; exact hx (by by_cases h : ![ε, 1] ∈ U <;> simp [h, hmp.1, mt hmp.2])
    · rintro rfl; exact hx (by by_cases h : ![-ε, -1] ∈ U <;> simp [h, hmn.1, mt hmn.2])
  have hae_σ : (Prod.snd ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[σ]
      (Prod.snd ⁻¹' U').indicator (fun _ ↦ (1 : ℝ)) := by
    rw [← hσ.isCoupling.snd_eq, Measure.snd] at hae_μ
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun
      (measurable_const.indicator hU) (measurable_const.indicator hU'm))).1 hae_μ
  have hμ_eq : twoStepSplitMeasure ε U' = twoStepSplitMeasure ε U := by
    have hr := integral_congr_ae hae_μ
    rw [integral_indicator hU, integral_indicator hU'm, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, Measure.real_def, Measure.real_def] at hr
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hr.symm
  have hboth := (hσ.causal 0 (Prod.snd ⁻¹' U') ⟨U', hU', rfl⟩).trans
    (TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one
      (coordFiltration_comap_fst_le 0) htriv ((Prod.snd ⁻¹' U').indicator fun _ ↦ (1 : ℝ)))
  have hreal : (σ (V ×ˢ U)).toReal =
      (twoStepDelayedMeasure V * twoStepSplitMeasure ε U).toReal := by
    have h1 : (σ (V ×ˢ U)).toReal = (σ (V ×ˢ U')).toReal := by
      rw [← setIntegral_indicator_snd σ hU, ← setIntegral_indicator_snd σ hU'm]
      exact setIntegral_congr_ae (measurable_fst hV) (hae_σ.mono fun _ hω _ ↦ hω)
    rw [h1, ← setIntegral_indicator_snd σ hU'm, ← setIntegral_condExp measurable_fst.comap_le
        ((integrable_const (1 : ℝ)).indicator (measurable_snd hU'm)) ⟨V, hV, rfl⟩,
      setIntegral_congr_ae (measurable_fst hV) (hboth.mono fun _ hω _ ↦ hω),
      show ∫ z, (Prod.snd ⁻¹' U').indicator (fun _ ↦ (1 : ℝ)) z ∂σ =
          (twoStepSplitMeasure ε U).toReal from by
        rw [integral_indicator (measurable_snd hU'm), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, ← hμ_eq, ← hσ.isCoupling.snd_eq, Measure.snd,
          Measure.map_apply measurable_snd hU'm],
      setIntegral_const, smul_eq_mul, Measure.real_def,
      show σ (Prod.fst ⁻¹' V) = twoStepDelayedMeasure V from by
        rw [← hσ.isCoupling.fst_eq, Measure.fst, Measure.map_apply measurable_fst hV],
      ENNReal.toReal_mul]
  have hσ_eq := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 hreal
  rw [Measure.prod_prod, mul_comm, ← hσ_eq, show σ = π.map Prod.swap from rfl,
    Measure.map_apply measurable_swap (hV.prod hU)]
  congr 1; ext ⟨x, y⟩; simp

/-- **Uniqueness of bicausal couplings**: for `ε ≠ 0`, the ONLY bicausal coupling of
`twoStepSplitMeasure ε` and `twoStepDelayedMeasure` is the independent product `μ_ε × ν`. -/
theorem eq_prod_of_isBicausalCoupling_twoStep {ε : ℝ} (hε : ε ≠ 0)
    {π : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hπ : IsBicausalCoupling π (twoStepSplitMeasure ε) twoStepDelayedMeasure) :
    π = (twoStepSplitMeasure ε).prod twoStepDelayedMeasure :=
  eq_prod_of_swap_isCausal_twoStep hε hπ.2

/-- Asymmetry / non-causality witness: for `ε ≠ 0`, `(twoStepAnticipatoryCoupling ε).map Prod.swap`
is NOT causal from `twoStepDelayedMeasure` to `twoStepSplitMeasure ε`. -/
theorem not_isCausalCoupling_twoStepAnticipatoryCoupling_swap {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsCausalCoupling ((twoStepAnticipatoryCoupling ε).map Prod.swap)
        twoStepDelayedMeasure (twoStepSplitMeasure ε) := by
  intro hσ
  have heq := congrArg
    (fun m : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ m ({(![ε, 1], ![0, 1])} : Set _))
    (eq_prod_of_swap_isCausal_twoStep hε hσ)
  have hne : (![ε, (1 : ℝ)] : Fin 2 → ℝ) ≠ ![-ε, -1] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have hneY : (![0, (1 : ℝ)] : Fin 2 → ℝ) ≠ ![0, -1] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  rw [show ({(![ε, 1], ![0, 1])} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) = {![ε, 1]} ×ˢ {![0, 1]} by
      ext ⟨a, b⟩; simp [Prod.ext_iff], Measure.prod_prod] at heq
  simp only [twoStepAnticipatoryCoupling, twoStepSplitMeasure, twoStepDelayedMeasure,
    add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ ((measurableSet_singleton _).prod
      (measurableSet_singleton _)),
    Measure.dirac_apply' _ (measurableSet_singleton _), one_div, Set.indicator,
    mem_prod, mem_singleton_iff, Pi.one_apply] at heq
  simp only [true_and, ite_true, hne.symm, hneY.symm, false_and, ite_false,
    mul_zero, add_zero, mul_one] at heq
  have hr := congrArg ENNReal.toReal heq; norm_num at hr

/-- Strict separation of causality and bicausality for `ε ≠ 0`. -/
theorem not_isBicausalCoupling_twoStepAnticipatoryCoupling {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsBicausalCoupling (twoStepAnticipatoryCoupling ε) (twoStepSplitMeasure ε)
        twoStepDelayedMeasure :=
  fun h ↦ not_isCausalCoupling_twoStepAnticipatoryCoupling_swap hε h.2

private lemma pathSqEDist_twoStep (a b c d : ℝ) :
    pathSqEDist (![a, b] : Fin 2 → ℝ) ![c, d] = ENNReal.ofReal ((a - c) ^ 2 + (b - d) ^ 2) := by
  simp only [pathSqEDist, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs, sq_abs, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- Upper bound `W_2(μ_ε, ν) ≤ |ε|` witnessed by `twoStepAnticipatoryCoupling ε`. -/
theorem wassersteinEDist_twoStep_le (ε : ℝ) :
    TauCeti.wassersteinEDist 2 ((twoStepSplitMeasure ε).map (WithLp.toLp 2))
      (twoStepDelayedMeasure.map (WithLp.toLp 2)) ≤ ENNReal.ofReal |ε| := by
  refine (wassersteinEDist_le_of_isCoupling_pathSqEDist measurable_edist
    (isCoupling_twoStepAnticipatoryCoupling ε)).trans_eq ?_
  simp only [twoStepAnticipatoryCoupling, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_pathSqEDist measurable_edist), smul_eq_mul, pathSqEDist_twoStep]
  rw [show (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ε - 0) ^ 2 + (1 - 1) ^ 2) +
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((-ε - 0) ^ 2 + (-1 - -1) ^ 2) = ENNReal.ofReal (ε ^ 2) by
      simp only [sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, neg_sq, ← add_mul, ENNReal.add_halves, one_mul],
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ε) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- Exact evaluation `AW_2(μ_ε, ν) = √(ε² + 2)` for every `ε ≠ 0`. -/
theorem adaptedWasserstein2EDist_twoStep_eq {ε : ℝ} (hε : ε ≠ 0) :
    adaptedWasserstein2EDist (twoStepSplitMeasure ε) twoStepDelayedMeasure =
      ENNReal.ofReal (Real.sqrt (ε ^ 2 + 2)) := by
  have hval : (∫⁻ z, pathSqEDist z.1 z.2 ∂((twoStepSplitMeasure ε).prod twoStepDelayedMeasure)) ^
      (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (ε ^ 2 + 2)) := by
    rw [lintegral_prod _ (measurable_pathSqEDist measurable_edist).aemeasurable]
    simp only [twoStepSplitMeasure, twoStepDelayedMeasure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, pathSqEDist_twoStep]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num
    rw [show (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ε - 0) ^ 2 + (1 - 1) ^ 2) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ε - 0) ^ 2 + (1 - -1) ^ 2)) +
        (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((-ε - 0) ^ 2 + (-1 - 1) ^ 2) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((-ε - 0) ^ 2 + (-1 - -1) ^ 2)) =
        ENNReal.ofReal (ε ^ 2 + 2) by
        rw [hhalf]; simp only [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  exact le_antisymm
    ((adaptedWasserstein2EDist_le_of_isBicausal (IsBicausalCoupling.prod _ _)).trans_eq hval)
    (le_adaptedWasserstein2EDist fun π hπ ↦ by
      rw [eq_prod_of_isBicausalCoupling_twoStep hε hπ, hval])

theorem adaptedWasserstein2Dist_twoStep_eq {ε : ℝ} (hε : ε ≠ 0) :
    adaptedWasserstein2Dist (twoStepSplitMeasure ε) twoStepDelayedMeasure =
      Real.sqrt (ε ^ 2 + 2) := by
  rw [adaptedWasserstein2Dist_def, adaptedWasserstein2EDist_twoStep_eq hε,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **Strict separation `W_2 < AW_2`**: for every `ε ≠ 0`, `W_2(μ_ε, ν) ≤ |ε| < √(ε² + 2) =
AW_2(μ_ε, ν)`. -/
theorem wassersteinEDist_lt_adaptedWasserstein2EDist_twoStep {ε : ℝ} (hε : ε ≠ 0) :
    TauCeti.wassersteinEDist 2 ((twoStepSplitMeasure ε).map (WithLp.toLp 2))
      (twoStepDelayedMeasure.map (WithLp.toLp 2)) <
      adaptedWasserstein2EDist (twoStepSplitMeasure ε) twoStepDelayedMeasure := by
  rw [adaptedWasserstein2EDist_twoStep_eq hε]
  exact (wassersteinEDist_twoStep_le ε).trans_lt <|
    (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by positivity))).2 <| by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

end TwoStepWitness

end MeasureTheory
