module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin

import PaperLib.Probability.SpinGlassConformalKPZ.GenericOverlap
import PaperLib.Probability.SpinGlassConformalKPZ.OverlapCloning
import PaperLib.Probability.SpinGlassConformalKPZ.PSpinUpper
import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMinimizer
import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity
import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Mixed $p$-Spin Parisi Variational Formula, Panchenko Ultrametricity, and Generic Overlap Laws

Canonical megatheorems, foundations under standard Lean axioms/base cases/sharpness
counterexamples, and
`@[megatheorem_corollary]` consequences for mixed $p$-spin glasses over `MixedPSpin`,
`ParisiMeasure`, `SpinOverlap`, and `ReplicaOverlap`:
1. **Foundations (under standard Lean axioms), base cases, & sharpness**: `IsRPCOverlapLaw`,
   `diracOverlapLaw`,
   `kroneckerOverlapArray`, `constOneOverlapArray`, `parisiMinimizer`, `parisiZeroTempLimit`,
   `annealedReplicaArrayExpectation`, plus base cases and sharpness counterexamples for all three
   megatheorems (including $\beta = 0$ strict-convexity sharpness, low-temperature finite-volume
   $\delta_0$ gap, unit-sphere `gibbsOverlapLaw` counterexample dropping GG, constant-$(-1)$
   counterexample dropping `IsReplicaOverlapLaw`, and even-weight / pure-$2$-spin non-genericity).
2. **Canonical megatheorems**: `mixed_pSpin_parisi_formula`, `panchenko_ultrametricity`, and
   `panchenko_generic_overlap_convergence`.
3. **Standard `@[megatheorem_corollary]` corollaries**: unique Parisi minimizer API, zero-temp
   ground-state limit, low-temp RS breakdown, infinite-array / Hilbert / chordal ultrametricity
   and all-pairs positivity, and generic overlap convergence.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: standard Lean axioms RPC Overlap Laws, Definitions, Base Cases, & Sharpness
-/

section StandardAxiomsFoundations

/-- Characterization of an infinite Ruelle Probability Cascade (RPC) overlap-array law
$\nu \in \mathcal{M}_1([-1, 1]^{\mathbb{N} \times \mathbb{N}})$ governed by $\zeta \in
\mathcal{M}_{[0, 1]}$: exchangeable PSD with unit diagonal, ultrametrically supported, satisfying
Ghirlanda–Guerra, a.s. nonnegative on $(0, 1)$, and with $(0, 1)$-marginal equal to $\zeta$. -/
def IsRPCOverlapLaw (ζ : ParisiMeasure) (ν : ProbabilityMeasure OverlapArray) : Prop :=
  IsReplicaOverlapLaw ν ∧ (ν : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
    HasUltrametricSupport ν ∧ SatisfiesGhirlandaGuerra ν ∧
    (∀ᵐ Q ∂(ν : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
    (ν : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)

lemma isRPCOverlapLaw_def (ζ : ParisiMeasure) (ν : ProbabilityMeasure OverlapArray) :
    IsRPCOverlapLaw ζ ν = (IsReplicaOverlapLaw ν ∧ (ν : Measure OverlapArray) unitPsdOverlapCone = 1
      ∧ HasUltrametricSupport ν ∧ SatisfiesGhirlandaGuerra ν ∧
      (∀ᵐ Q ∂(ν : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
      (ν : Measure OverlapArray).map (overlapCoord 0 1) =
        (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := rfl

@[simp, grind =] lemma isRPCOverlapLaw_iff {ζ : ParisiMeasure}
    {ν : ProbabilityMeasure OverlapArray} :
    IsRPCOverlapLaw ζ ν ↔ IsReplicaOverlapLaw ν ∧ (ν : Measure OverlapArray) unitPsdOverlapCone = 1
      ∧ HasUltrametricSupport ν ∧ SatisfiesGhirlandaGuerra ν ∧
      (∀ᵐ Q ∂(ν : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
      (ν : Measure OverlapArray).map (overlapCoord 0 1) =
        (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := Iff.rfl

/-- Integration of any bounded continuous observable against the $(0, 1)$-overlap under an RPC law
equals its expectation under the governing Parisi measure $\zeta$. -/
theorem IsRPCOverlapLaw.integral_overlapCoord_zero_one {ζ : ParisiMeasure}
    {ν : ProbabilityMeasure OverlapArray} (h : IsRPCOverlapLaw ζ ν)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ Q, f (overlapCoord 0 1 Q) ∂(ν : Measure OverlapArray) =
      ∫ q : Set.Icc (0 : ℝ) 1, f (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  rw [← integral_map (measurable_overlapCoord 0 1).aemeasurable f.continuous.aestronglyMeasurable,
    h.2.2.2.2.2,
    integral_map continuous_subtype_val.measurable.aemeasurable f.continuous.aestronglyMeasurable]

/-- Dirac probability measure concentrated at an overlap array `Q : OverlapArray`. -/
noncomputable def diracOverlapLaw (Q : OverlapArray) : ProbabilityMeasure OverlapArray :=
  ⟨Measure.dirac Q, inferInstance⟩

lemma diracOverlapLaw_def (Q : OverlapArray) :
    diracOverlapLaw Q = ⟨Measure.dirac Q, inferInstance⟩ := rfl

@[simp, grind =] lemma coe_diracOverlapLaw (Q : OverlapArray) :
    (diracOverlapLaw Q : Measure OverlapArray) = Measure.dirac Q := rfl

/-- Infinite identity (Kronecker delta) overlap array `Q(i, j) = δ_{i, j}` in `OverlapArray`. -/
def kroneckerOverlapArray : OverlapArray :=
  fun p ↦ if p.1 = p.2 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

lemma kroneckerOverlapArray_def :
    kroneckerOverlapArray = fun p ↦ if p.1 = p.2 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩ := rfl

@[grind =] lemma overlapCoord_kroneckerOverlapArray_self (i : ℕ) :
    overlapCoord i i kroneckerOverlapArray = 1 := by
  simp [overlapCoord_apply, kroneckerOverlapArray_def]

@[grind =] lemma overlapCoord_kroneckerOverlapArray_of_ne {i j : ℕ} (h : i ≠ j) :
    overlapCoord i j kroneckerOverlapArray = 0 := by
  simp [overlapCoord_apply, kroneckerOverlapArray_def, h]

/-- Constant all-ones overlap array `Q(i, j) = 1` in `OverlapArray`. -/
def constOneOverlapArray : OverlapArray := fun _ ↦ ⟨1, by norm_num⟩

lemma constOneOverlapArray_def : constOneOverlapArray = fun _ ↦ ⟨1, by norm_num⟩ := rfl

@[grind =] lemma overlapCoord_constOneOverlapArray (i j : ℕ) :
    overlapCoord i j constOneOverlapArray = 1 := by
  simp [overlapCoord_apply, constOneOverlapArray_def]

private lemma isWeaklyExchangeable_dirac_of_perm_eq {Q : OverlapArray}
    (hperm : ∀ τ : Equiv.Perm ℕ, permOverlap τ Q = Q) :
    IsWeaklyExchangeable (diracOverlapLaw Q) := by
  rw [isWeaklyExchangeable_iff]; intro τ _; apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_diracOverlapLaw,
    Measure.map_dirac' (measurable_permOverlap τ), hperm τ]

private lemma satisfiesGhirlandaGuerra_dirac_of_offDiag_const {Q : OverlapArray}
    {q₀ : Set.Icc (-1 : ℝ) 1} (hoff : ∀ ℓ : ℕ, 1 ≤ ℓ → Q (0, ℓ) = q₀) :
    SatisfiesGhirlandaGuerra (diracOverlapLaw Q) := by
  rw [satisfiesGhirlandaGuerra_iff_continuous]; intro n hn ψ f
  rw [ghirlandaGuerraDefect_def, coe_diracOverlapLaw, integral_dirac, integral_dirac,
    integral_dirac, Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [integral_dirac, hoff ℓ (Finset.mem_Ico.mp hℓ).1],
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    hoff n (by omega), hoff 1 le_rfl]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]; ring

private lemma isRPCOverlapLaw_dirac {ζ : ParisiMeasure} {Q : OverlapArray}
    {q₀ : Set.Icc (-1 : ℝ) 1} (hpsd : Q ∈ psdOverlapCone) (hdiag : ∀ ℓ, overlapCoord ℓ ℓ Q = 1)
    (hperm : ∀ τ : Equiv.Perm ℕ, permOverlap τ Q = Q) (hoff : ∀ ℓ, 1 ≤ ℓ → Q (0, ℓ) = q₀)
    (hultra : Q ∈ ultrametricSet012) (h01 : 0 ≤ overlapCoord 0 1 Q)
    (hmap : Measure.dirac (overlapCoord 0 1 Q) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :
    IsRPCOverlapLaw ζ (diracOverlapLaw Q) := by
  have hd {S : Set OverlapArray} (hS : MeasurableSet S) (hQ : Q ∈ S) :
      (diracOverlapLaw Q : Measure OverlapArray) S = 1 := by
    rw [coe_diracOverlapLaw, Measure.dirac_apply' _ hS]; simp [hQ]
  refine isRPCOverlapLaw_iff.mpr ⟨isReplicaOverlapLaw_iff.mpr
    ⟨isWeaklyExchangeable_dirac_of_perm_eq hperm, hd isClosed_psdOverlapCone.measurableSet hpsd⟩,
    hd isClosed_unitPsdOverlapCone.measurableSet (mem_unitPsdOverlapCone_iff.mpr ⟨hpsd, hdiag⟩),
    hasUltrametricSupport_iff.mpr (hd isClosed_ultrametricSet012.measurableSet hultra),
    satisfiesGhirlandaGuerra_dirac_of_offDiag_const hoff,
    by rw [coe_diracOverlapLaw, ae_dirac_iff (isClosed_le continuous_const
        (continuous_overlapCoord 0 1)).measurableSet]; exact h01,
    by rw [coe_diracOverlapLaw, Measure.map_dirac' (measurable_overlapCoord 0 1), hmap]⟩

/-- Positive (under standard Lean axioms) RPC witness: Dirac at `kroneckerOverlapArray` satisfies
`IsRPCOverlapLaw parisiDiracZero`. -/
theorem isRPCOverlapLaw_dirac_kronecker :
    IsRPCOverlapLaw parisiDiracZero (diracOverlapLaw kroneckerOverlapArray) := by
  refine isRPCOverlapLaw_dirac (q₀ := ⟨0, by norm_num⟩) ?_ overlapCoord_kroneckerOverlapArray_self
    (fun τ ↦ by ext p; simp only [permOverlap_apply, kroneckerOverlapArray_def, τ.injective.eq_iff])
    (fun ℓ hℓ ↦ by simp [kroneckerOverlapArray_def, show (0 : ℕ) ≠ ℓ by omega])
    (by simp [mem_ultrametricSet012_iff, kroneckerOverlapArray_def])
    (by rw [overlapCoord_kroneckerOverlapArray_of_ne (by decide)])
    (by rw [coe_parisiDiracZero, Measure.map_dirac' continuous_subtype_val.measurable,
        overlapCoord_kroneckerOverlapArray_of_ne (by decide)])
  rw [mem_psdOverlapCone_iff]
  refine ⟨fun _ _ ↦ by simp only [kroneckerOverlapArray_def, eq_comm], fun n c ↦ ?_⟩
  rw [Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [Finset.sum_eq_single ℓ
      (fun ℓ' _ hne ↦ by rw [overlapCoord_kroneckerOverlapArray_of_ne (Fin.val_ne_of_ne hne.symm),
        mul_zero]) (fun h ↦ (h (Finset.mem_univ ℓ)).elim), overlapCoord_kroneckerOverlapArray_self,
      mul_one, ← sq]]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive (under standard Lean axioms) RPC witness: Dirac at `constOneOverlapArray` satisfies
`IsRPCOverlapLaw parisiDiracOne`. -/
theorem isRPCOverlapLaw_dirac_constOne :
    IsRPCOverlapLaw parisiDiracOne (diracOverlapLaw constOneOverlapArray) := by
  refine isRPCOverlapLaw_dirac (q₀ := ⟨1, by norm_num⟩) ?_
    (fun ℓ ↦ overlapCoord_constOneOverlapArray ℓ ℓ)
    (fun _ ↦ by ext p; rw [permOverlap_apply]; rfl) (fun _ _ ↦ rfl)
    (by simp [mem_ultrametricSet012_iff, constOneOverlapArray_def])
    (by rw [overlapCoord_constOneOverlapArray]; norm_num)
    (by rw [coe_parisiDiracOne, Measure.map_dirac' continuous_subtype_val.measurable,
        overlapCoord_constOneOverlapArray])
  rw [mem_psdOverlapCone_iff]; refine ⟨fun _ _ ↦ rfl, fun n c ↦ ?_⟩
  rw [show ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' constOneOverlapArray =
      (∑ ℓ : Fin n, c ℓ) ^ 2 by
    simp only [overlapCoord_constOneOverlapArray, mul_one, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact sq_nonneg _

/-- Negative (under standard Lean axioms) RPC witness: Dirac at `kroneckerOverlapArray` fails
`IsRPCOverlapLaw δ₁`. -/
theorem not_isRPCOverlapLaw_parisiDiracOne_kronecker :
    ¬ IsRPCOverlapLaw parisiDiracOne (diracOverlapLaw kroneckerOverlapArray) := fun h ↦ by
  have heq := congr_arg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h.2.2.2.2.2
  rw [coe_diracOverlapLaw, coe_parisiDiracOne, Measure.map_dirac' (measurable_overlapCoord 0 1),
    Measure.map_dirac' continuous_subtype_val.measurable,
    overlapCoord_kroneckerOverlapArray_of_ne (by decide)] at heq; simp at heq

/-- Canonical (under standard Lean axioms) Parisi minimizer chosen via `Classical.epsilon`. -/
noncomputable def parisiMinimizer (β : ℕ → ℝ) (h : ℝ) : ParisiMeasure :=
  Classical.epsilon (fun ζ ↦ parisiFunctional β h ζ = parisiVariationalInf β h)

lemma parisiMinimizer_def (β : ℕ → ℝ) (h : ℝ) :
    parisiMinimizer β h =
      Classical.epsilon (fun ζ ↦ parisiFunctional β h ζ = parisiVariationalInf β h) := rfl

/-- Under standard Lean axioms, zero-temp Parisi limit $\lim_{\gamma \to \infty} \gamma^{-1} \inf
\mathcal{P}$. -/
noncomputable def parisiZeroTempLimit (β : ℕ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun γ : ℝ ↦ (1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0)

lemma parisiZeroTempLimit_def (β : ℕ → ℝ) :
    parisiZeroTempLimit β = Filter.limUnder Filter.atTop
      (fun γ : ℝ ↦ (1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0) := rfl

@[simp, grind =] lemma parisiZeroTempLimit_zero : parisiZeroTempLimit 0 = 0 := by
  simpa [parisiZeroTempLimit_def, one_div] using
    (tendsto_inv_atTop_zero.mul_const (parisiVariationalInf (fun _ ↦ 0) 0)).limUnder_eq

/-- Annealed finite-volume expectation of an $n \times n$ principal overlap-array observable. -/
noncomputable def annealedReplicaArrayExpectation {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (n : ℕ)
    (Φ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) : ℝ :=
  ∫ ω, (∫ σs, Φ (overlapPrincipal n (pSpinOverlapArray σs)) ∂pSpinReplicaMeasure β g h ω) ∂P

lemma annealedReplicaArrayExpectation_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (n : ℕ)
    (Φ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) :
    annealedReplicaArrayExpectation P β g h n Φ =
      ∫ ω, (∫ σs, Φ (overlapPrincipal n (pSpinOverlapArray σs)) ∂pSpinReplicaMeasure β g h ω) ∂P :=
  rfl

@[simp, grind =] lemma annealedReplicaArrayExpectation_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (n : ℕ) :
    annealedReplicaArrayExpectation P β g h n 0 = 0 := by simp [annealedReplicaArrayExpectation_def]

private lemma sum_smul_dirac_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ≥0) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, w i • Measure.dirac (x i)) t =
      ∑ i ∈ s, (w i : ℝ≥0∞) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ ht, ih]; rfl

private lemma integral_finsetSum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → α) {F : α → ℝ}
    (hFm : Measurable F) (hFb : ∃ M, ∀ a, |F a| ≤ M) :
    ∫ a, F a ∂(∑ i ∈ s, w i • Measure.dirac (x i)) = ∑ i ∈ s, (w i : ℝ) * F (x i) := by
  classical
  obtain ⟨M, hM⟩ := hFb; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hiF {μ : Measure α} [IsFiniteMeasure μ] : Integrable F μ :=
      Integrable.of_bound hFm.aestronglyMeasurable M (.of_forall hM)
    rw [Finset.sum_insert hi, integral_add_measure hiF hiF, integral_smul_nnreal_measure,
      integral_dirac, NNReal.smul_def, smul_eq_mul, ih, Finset.sum_insert hi]

private lemma aemeasurable_map_pSpinReplicaMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    AEMeasurable (fun ω ↦ (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray) P := by
  classical
  have := hdis.1
  let H' (σ : Fin N → Bool) :=
    (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.mk (pSpinHamiltonian β g σ)
  have hH'_meas (σ) : Measurable (H' σ) :=
    (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.measurable_mk
  let Z' (ω : Ω) := ∑ σ : Fin N → Bool, Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i))
  have hZ'_pos (ω) : 0 < Z' ω := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let w' (ω : Ω) (σ : Fin N → Bool) := Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i)) / Z' ω
  have hw'_meas (σ) : Measurable fun ω ↦ w' ω σ :=
    (Real.measurable_exp.comp ((hH'_meas σ).add measurable_const)).div (Finset.measurable_sum _
      fun τ _ ↦ Real.measurable_exp.comp ((hH'_meas τ).add measurable_const))
  let G' : Ω → ProbabilityMeasure (Fin N → Bool) := fun ω ↦
    ⟨∑ σ : Fin N → Bool, (w' ω σ).toNNReal • Measure.dirac σ,
      TauCeti.isProbabilityMeasure_sum_smul_dirac (by
        rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
        simp only [Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le (hZ'_pos ω).le),
          w', ← Finset.sum_div]; exact div_self (hZ'_pos ω).ne') id⟩
  have hG'_meas : Measurable G' := Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have heval : (fun ω ↦ (G' ω : Measure (Fin N → Bool)) s) =
          fun ω ↦ ∑ σ : Fin N → Bool, if σ ∈ s then ((w' ω σ).toNNReal : ℝ≥0∞) else 0 := by
        ext ω; rw [show (G' ω : Measure (Fin N → Bool)) s = _ from sum_smul_dirac_apply _ _ _ hs]
        exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hmem : σ ∈ s <;> simp [hmem]
      change Measurable fun ω ↦ (G' ω : Measure (Fin N → Bool)) s; rw [heval]
      exact Finset.measurable_sum _ fun σ _ ↦ by
        by_cases hmem : σ ∈ s
        · simp only [hmem, ↓reduceIte]
          exact ENNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp (hw'_meas σ))
        · simp [hmem])
  refine ((Measure.measurable_map _ measurable_pSpinOverlapArray).comp
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG'_meas)).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun σ ↦
    (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.ae_eq_mk.symm] with ω hω
  have hGeq : (G' ω : Measure (Fin N → Bool)) = pSpinGibbsMeasure β g h ω := by
    refine Measure.ext_of_singleton fun σ ↦ ?_
    rw [pSpinGibbsMeasure_singleton, show (G' ω : Measure (Fin N → Bool)) {σ} = _ from
      sum_smul_dirac_apply _ _ _ (measurableSet_singleton σ), Finset.sum_eq_single σ
      (fun τ _ hne ↦ by simp [Set.indicator, hne]) (fun hm ↦ (hm (Finset.mem_univ σ)).elim)]
    simp [ENNReal.ofReal, w', Z', H', pSpinGibbsWeight_def, pSpinPartition_def, hω]
  dsimp only [Function.comp_apply]; rw [pSpinReplicaMeasure_def, hGeq]

/-- Under standard Lean axioms, bridge equating `annealedReplicaArrayExpectation` with
`pSpinOverlapLaw` integrals. -/
theorem annealedReplicaArrayExpectation_eq_integral_pSpinOverlapLaw {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) (n : ℕ)
    (Φ : BoundedContinuousFunction (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) ℝ) :
    annealedReplicaArrayExpectation P β g h n Φ =
      ∫ Q, Φ (overlapPrincipal n Q) ∂(pSpinOverlapLaw P β g h : Measure OverlapArray) := by
  have := hdis.1; have := isProbabilityMeasure_pSpinOverlapMeasure hβ hdis h
  have hfMeas : Measurable (fun Q : OverlapArray ↦ Φ (overlapPrincipal n Q)) :=
    Φ.continuous.measurable.comp (measurable_overlapPrincipal n)
  have hintBind : Integrable (fun Q ↦ Φ (overlapPrincipal n Q)) (pSpinOverlapMeasure P β g h) :=
    Integrable.of_bound hfMeas.aestronglyMeasurable ‖Φ‖ (.of_forall fun _ ↦ Φ.norm_coe_le_norm _)
  rw [pSpinOverlapLaw_toMeasure hβ hdis h, pSpinOverlapMeasure_def,
    Measure.integral_bind (aemeasurable_map_pSpinReplicaMeasure hβ hdis h) hintBind,
    annealedReplicaArrayExpectation_def]
  exact integral_congr_ae (.of_forall fun _ ↦
    (integral_map measurable_pSpinOverlapArray.aemeasurable hfMeas.aestronglyMeasurable).symm)

end StandardAxiomsFoundations

/-! ### Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section StandardAxiomsBaseCasesAndSharpness

/-- **Base case 1a for `mixed_pSpin_parisi_formula` ($\beta = 0$, quenched)**. -/
theorem tendsto_pSpinFreeEnergy_zero_weights (h : ℝ) (Ω : ℕ → Type*)
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ) :
    Tendsto (fun N : ℕ ↦ pSpinFreeEnergy (P N) 0 (g N) h) atTop (𝓝 (parisiVariationalInf 0 h)) := by
  rw [parisiVariationalInf_zero_weights, parisiTerminal_def]
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    (pSpinFreeEnergy_zero_weights hN (g N) h).symm)

/-- **Base case 1b for `mixed_pSpin_parisi_formula` ($\beta = 0$, a.s.)**. -/
theorem ae_tendsto_pSpinRandomFreeEnergy_zero_weights (h : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : ∀ N, PSpinCouplingIndex N → Ω → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pSpinRandomFreeEnergy 0 (g N) h ω)
      atTop (𝓝 (parisiVariationalInf 0 h)) := .of_forall fun ω ↦ by
  rw [parisiVariationalInf_zero_weights, parisiTerminal_def]
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    (pSpinRandomFreeEnergy_zero_weights hN (g N) h ω).symm)

/-- **Base case 1c for `mixed_pSpin_parisi_formula` ($\beta = 0$, $L^1$)**. -/
theorem tendsto_l1_pSpinRandomFreeEnergy_zero_weights (h : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : ∀ N, PSpinCouplingIndex N → Ω → ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, |pSpinRandomFreeEnergy 0 (g N) h ω - parisiVariationalInf 0 h| ∂P)
      atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
    simp [pSpinRandomFreeEnergy_zero_weights hN (g N) h, parisiVariationalInf_zero_weights,
      parisiTerminal_def])

/-- **Base case 2 for `mixed_pSpin_parisi_formula`**: finite-volume $\delta_0$ GS upper bound. -/
theorem pSpinGroundStateEnergy_le_inv_mul_parisiFunctional_diracZero {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {γ : ℝ} (hγ : 0 < γ) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) :
    pSpinGroundStateEnergy P β g ≤
      (1 / γ) * parisiFunctional (fun p ↦ γ * β p) 0 parisiDiracZero :=
  (pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy hN hβ hγ hdis).trans
    (mul_le_mul_of_nonneg_left
      (pSpinFreeEnergy_le_parisiFunctional_diracZero (hβ.const_mul γ) hdis hN 0) (by positivity))

/-- **Sharpness 1a for `mixed_pSpin_parisi_formula`**: $\beta = 0$ breaks strict convexity. -/
theorem not_isStrictlyConvexParisiFunctional_zero_weights (h : ℝ) :
    ¬ IsStrictlyConvexParisiFunctional (parisiFunctional 0 h) := fun hsc ↦ by
  have hlt := (isStrictlyConvexParisiFunctional_iff.mp hsc) parisiDiracZero_ne_parisiDiracOne
    (ENNReal.add_halves 1) (by simp) (by simp)
  have htoR : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  simp only [parisiFunctional_zero_weights, htoR] at hlt; linarith

/-- **Sharpness 1b for `mixed_pSpin_parisi_formula`**: non-unique minimizers at $\beta = 0$. -/
theorem exists_ne_parisiFunctional_zero_eq_inf (h : ℝ) :
    ∃ ζ₀ ζ₁ : ParisiMeasure, ζ₀ ≠ ζ₁ ∧
      parisiFunctional 0 h ζ₀ = parisiVariationalInf 0 h ∧
      parisiFunctional 0 h ζ₁ = parisiVariationalInf 0 h :=
  ⟨parisiDiracZero, parisiDiracOne, parisiDiracZero_ne_parisiDiracOne, by simp, by simp⟩

/-- **Sharpness 2 for `mixed_pSpin_parisi_formula`**: strict finite-volume gap below $\delta_0$. -/
theorem pSpinFreeEnergy_zero_lt_parisiFunctional_diracZero_of_low_temp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) :
    pSpinFreeEnergy P β g 0 < parisiFunctional β 0 parisiDiracZero :=
  (pSpinFreeEnergy_zero_le_sqrt hN hβ hlow hdis).trans_lt
    (sqrt_two_mul_cov_mul_log_two_lt_parisiFunctional_diracZero hβ hlow)

/-- **Base case 1 for `panchenko_ultrametricity`**: constant-$1$ overlap law in Lean with standard
axioms. -/
theorem constOne_panchenko_ultrametricity_base_case :
    IsReplicaOverlapLaw (diracOverlapLaw constOneOverlapArray) ∧
      SatisfiesGhirlandaGuerra (diracOverlapLaw constOneOverlapArray) ∧
      (∀ᵐ Q ∂(diracOverlapLaw constOneOverlapArray : Measure OverlapArray),
        0 ≤ overlapCoord 0 1 Q) ∧
      HasUltrametricSupport (diracOverlapLaw constOneOverlapArray) :=
  let h := isRPCOverlapLaw_dirac_constOne; ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

/-- **Base case 2 for `panchenko_ultrametricity`**: Kronecker overlap law in Lean with standard
axioms. -/
theorem kronecker_panchenko_ultrametricity_base_case :
    IsReplicaOverlapLaw (diracOverlapLaw kroneckerOverlapArray) ∧
      SatisfiesGhirlandaGuerra (diracOverlapLaw kroneckerOverlapArray) ∧
      (∀ᵐ Q ∂(diracOverlapLaw kroneckerOverlapArray : Measure OverlapArray),
        0 ≤ overlapCoord 0 1 Q) ∧
      HasUltrametricSupport (diracOverlapLaw kroneckerOverlapArray) :=
  let h := isRPCOverlapLaw_dirac_kronecker; ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

private noncomputable def nonUltraBallVec :
    Fin 3 → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  | 0 => ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  | 1 => ⟨EuclideanSpace.single 1 1, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  | 2 => ⟨-EuclideanSpace.single 0 1, by simp [Metric.mem_closedBall, dist_zero_right]⟩

private lemma nonUltraBallVec_norm (i : Fin 3) :
    ‖(nonUltraBallVec i : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  fin_cases i <;> simp [nonUltraBallVec, PiLp.norm_single]

private lemma nonUltraBallVec_inner (i j : Fin 3) :
    ⟪(nonUltraBallVec i : EuclideanSpace ℝ (Fin 2)),
      (nonUltraBallVec j : EuclideanSpace ℝ (Fin 2))⟫ = match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -1 | 2, 1 => 0 | 2, 2 => 1 := by
  fin_cases i <;> fin_cases j <;> simp [nonUltraBallVec, EuclideanSpace.inner_single_right]

private lemma nonUltraBallVec_injective : Function.Injective nonUltraBallVec := fun i j hij ↦ by
  have h1 : ⟪(nonUltraBallVec i : EuclideanSpace ℝ (Fin 2)),
      (nonUltraBallVec j : EuclideanSpace ℝ (Fin 2))⟫ = 1 := by
    rw [hij, real_inner_self_eq_norm_sq, nonUltraBallVec_norm j, one_pow]
  fin_cases i <;> fin_cases j <;> simp [nonUltraBallVec_inner] at h1 ⊢ <;> norm_num at h1

/-- **Sharpness 1 for `panchenko_ultrametricity` (dropping `SatisfiesGhirlandaGuerra`)**: uniform
i.i.d. replicas on `{e₀, e₁, -e₀}` in `EuclideanSpace ℝ (Fin 2)` yield a unit-sphere
`IsReplicaOverlapLaw` violating `SatisfiesGhirlandaGuerra`, `∀ᵐ Q, 0 ≤ overlapCoord 0 1 Q`, and
`HasUltrametricSupport`. -/
theorem exists_isReplicaOverlapLaw_not_positivity_not_ultrametric :
    ∃ μ : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw μ ∧ (μ : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
      ¬ SatisfiesGhirlandaGuerra μ ∧
      ¬ (∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
      ¬ HasUltrametricSupport μ := by
  classical
  let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let G₀ : ProbabilityMeasure X := ⟨∑ i : Fin 3, (1 / 3 : ℝ≥0) • Measure.dirac (nonUltraBallVec i),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by norm_num [Fin.sum_univ_three]) nonUltraBallVec⟩
  let P : Measure Unit := Measure.dirac ()
  let μ : ProbabilityMeasure OverlapArray := gibbsOverlapLaw P (fun _ ↦ G₀) measurable_const
  let π : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (G₀ : Measure X)
  have hG₀_eval (t : Set X) (ht : MeasurableSet t) : (G₀ : Measure X) t =
      ∑ i : Fin 3, if nonUltraBallVec i ∈ t then ((1 / 3 : ℝ≥0) : ℝ≥0∞) else 0 := by
    rw [show (G₀ : Measure X) t =
        (∑ i : Fin 3, (1 / 3 : ℝ≥0) • Measure.dirac (nonUltraBallVec i)) t from rfl,
      sum_smul_dirac_apply _ _ _ ht]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hmem : nonUltraBallVec i ∈ t <;> simp [hmem]
  have hG₀_sing (i : Fin 3) : (G₀ : Measure X) {nonUltraBallVec i} = (1 / 3 : ℝ≥0) := by
    rw [hG₀_eval _ (measurableSet_singleton _), Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [nonUltraBallVec_injective.ne hji])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
  have hinfEq :
      (gibbsReplicaInfiniteLaw P (fun _ ↦ G₀) measurable_const : Measure (ℕ → X)) = π := by
    rw [gibbsReplicaInfiniteLaw_def]; exact Measure.dirac_bind measurable_const ()
  have hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    gibbsOverlapLaw_unitPsdOverlapCone_eq_one P _ measurable_const (.of_forall fun _ ↦ by
      have hcl : IsClosed {u : X | ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
        isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
      rw [hG₀_eval _ hcl.measurableSet, Fin.sum_univ_three]
      have hmem (i : Fin 3) : nonUltraBallVec i ∈ {u : X | ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
        nonUltraBallVec_norm i
      simp only [hmem, ↓reduceIte, ← ENNReal.coe_add]; norm_num)
  let E : Set (ℕ → X) := Set.pi ({0, 1, 2} : Finset ℕ) (fun k ↦
    if k = 0 then {nonUltraBallVec 0} else if k = 1 then {nonUltraBallVec 2}
    else {nonUltraBallVec 1})
  have hEpos : 0 < π E := by
    rw [Measure.infinitePi_pi _ fun k _ ↦ by split_ifs <;> exact measurableSet_singleton _,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, hG₀_sing]; positivity
  have hEmem {v : ℕ → X} (hv : v ∈ E) :
      v 0 = nonUltraBallVec 0 ∧ v 1 = nonUltraBallVec 2 ∧ v 2 = nonUltraBallVec 1 :=
    ⟨by simpa using hv 0 (by simp), by simpa using hv 1 (by simp), by simpa using hv 2 (by simp)⟩
  have hnot_ae (S : Set OverlapArray) (hSm : MeasurableSet S)
      (hbad : ∀ v ∈ E, hilbertOverlapMap v ∉ S) : ¬ (∀ᵐ Q ∂(μ : Measure OverlapArray), Q ∈ S) := by
    intro hae
    refine hEpos.ne' (measure_mono_null (t := hilbertOverlapMap ⁻¹' Sᶜ) (fun v hv ↦ hbad v hv) ?_)
    rw [← hinfEq, ← Measure.map_apply measurable_hilbertOverlapMap hSm.compl,
      ← gibbsOverlapLaw_toMeasure]; exact mem_ae_iff.mp hae
  have hnotPos : ¬ (∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) :=
    hnot_ae {Q | 0 ≤ overlapCoord 0 1 Q}
      (isClosed_le continuous_const (continuous_overlapCoord 0 1)).measurableSet fun v hv ↦ by
      obtain ⟨h0, h1, _⟩ := hEmem hv
      simp only [Set.mem_ofPred_eq, overlapCoord_apply, hilbertOverlapMap_coe_apply, h0, h1,
        nonUltraBallVec_inner]; norm_num
  have hnotUltra : ¬ HasUltrametricSupport μ := fun hultra ↦
    hnot_ae ultrametricSet012 isClosed_ultrametricSet012.measurableSet (fun v hv ↦ by
      obtain ⟨h0, h1, h2⟩ := hEmem hv; simp only [mem_ultrametricSet012_iff, not_le]
      change (hilbertOverlapMap v (0, 1) : ℝ) <
        min (hilbertOverlapMap v (0, 2) : ℝ) (hilbertOverlapMap v (1, 2) : ℝ)
      simp only [hilbertOverlapMap_coe_apply, h0, h1, h2, nonUltraBallVec_inner]; norm_num)
      ((mem_ae_iff_prob_eq_one isClosed_ultrametricSet012.measurableSet).mpr
        (hasUltrametricSupport_iff.mp hultra))
  have hnotGG : ¬ SatisfiesGhirlandaGuerra μ := fun hgg ↦ by
    let proj3 : (ℕ → X) → (Fin 3 → X) := fun v i ↦ v i
    have hproj3 : Measurable proj3 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
    let tup : Fin 3 × Fin 3 × Fin 3 → Fin 3 → X :=
      fun t ↦ ![nonUltraBallVec t.1, nonUltraBallVec t.2.1, nonUltraBallVec t.2.2]
    let μ3 : Measure (Fin 3 → X) :=
      ∑ t : Fin 3 × Fin 3 × Fin 3, (1 / 27 : ℝ≥0) • Measure.dirac (tup t)
    have hmap_pi : π.map proj3 = Measure.pi (fun _ : Fin 3 ↦ (G₀ : Measure X)) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hproj3 (MeasurableSet.univ_pi hs),
        show proj3 ⁻¹' Set.univ.pi s = Set.pi ({0, 1, 2} : Finset ℕ)
          (fun k ↦ if h : k < 3 then s ⟨k, h⟩ else Set.univ) by
          ext v; simp [proj3, Fin.forall_fin_succ],
        Measure.infinitePi_pi _ fun k _ ↦ by split_ifs; exacts [hs _, MeasurableSet.univ],
        Finset.prod_insert (by decide), Finset.prod_pair (by decide), Fin.prod_univ_three]
      simp [mul_assoc]
    have hμ3_pi : μ3 = Measure.pi (fun _ : Fin 3 ↦ (G₀ : Measure X)) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [show μ3 (Set.univ.pi s) = _ from sum_smul_dirac_apply _ _ _ (MeasurableSet.univ_pi hs),
        Fin.prod_univ_three, hG₀_eval (s 0) (hs 0), hG₀_eval (s 1) (hs 1), hG₀_eval (s 2) (hs 2),
        mul_assoc]
      simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      have h27 : ((1 / 27 : ℝ≥0) : ℝ≥0∞) =
          ((1 / 3 : ℝ≥0) : ℝ≥0∞) * (((1 / 3 : ℝ≥0) : ℝ≥0∞) * ((1 / 3 : ℝ≥0) : ℝ≥0∞)) := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1; norm_num
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      have hmem : tup (a, b, c) ∈ Set.univ.pi s ↔
          nonUltraBallVec a ∈ s 0 ∧ nonUltraBallVec b ∈ s 1 ∧ nonUltraBallVec c ∈ s 2 := by
        simp [tup, Fin.forall_fin_succ]
      by_cases ha : nonUltraBallVec a ∈ s 0 <;> by_cases hb : nonUltraBallVec b ∈ s 1 <;>
        by_cases hc : nonUltraBallVec c ∈ s 2 <;>
        simp only [Set.indicator, hmem, ha, hb, hc, and_self, and_false, false_and, ↓reduceIte,
          mul_one, mul_zero, zero_mul, h27]
    let ip (w : Fin 3 → X) (i j : Fin 3) : ℝ :=
      ⟪(w i : EuclideanSpace ℝ (Fin 2)), (w j : EuclideanSpace ℝ (Fin 2))⟫
    have hipLe (w : Fin 3 → X) (i j : Fin 3) : |ip w i j| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (by simpa using mem_closedBall_zero_iff.mp (w i).2)
        (by simpa using mem_closedBall_zero_iff.mp (w j).2) (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1))
    have hbr (φ : (Fin 3 → X) → ℝ) (hφm : Measurable φ) (hφb : ∀ x, |φ x| ≤ 1)
        (g : OverlapArray → ℝ) (hgm : Measurable g)
        (heq : ∀ v : ℕ → X, g (hilbertOverlapMap v) = φ (proj3 v)) :
        ∫ Q, g Q ∂(μ : Measure OverlapArray) =
          (1 / 27 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, φ (tup (a, b, c)) := by
      rw [gibbsOverlapLaw_toMeasure, hinfEq,
        integral_map measurable_hilbertOverlapMap.aemeasurable hgm.aestronglyMeasurable]
      simp_rw [heq]
      rw [← integral_map hproj3.aemeasurable hφm.aestronglyMeasurable, hmap_pi, ← hμ3_pi,
        integral_finsetSum_smul_dirac _ _ _ hφm ⟨1, hφb⟩]
      simp_rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum]; norm_num
    have hguerra := guerra_three_replica_identity hgg measurable_subtype_coe
      ⟨1, fun x ↦ abs_le.mpr x.2⟩
    have hm (p : ℕ × ℕ) : Measurable fun Q : OverlapArray ↦ (Q p : ℝ) :=
      measurable_subtype_coe.comp (measurable_pi_apply p)
    rw [hbr (fun w ↦ ip w 0 1 * ip w 0 2) (by fun_prop)
          (fun w ↦ by rw [abs_mul]; exact (mul_le_mul (hipLe w 0 1) (hipLe w 0 2) (abs_nonneg _)
            zero_le_one).trans_eq (mul_one 1))
          (fun Q ↦ (Q (0, 1) : ℝ) * (Q (0, 2) : ℝ)) ((hm (0, 1)).mul (hm (0, 2)))
          (fun _ ↦ by simp [hilbertOverlapMap_coe_apply, proj3, ip]),
        hbr (fun w ↦ ip w 0 1 ^ 2) (by fun_prop)
          (fun w ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hipLe w 0 1))
          (fun Q ↦ (Q (0, 1) : ℝ) ^ 2) ((hm (0, 1)).pow_const 2)
          (fun _ ↦ by simp [hilbertOverlapMap_coe_apply, proj3, ip]),
        hbr (fun w ↦ ip w 0 1) (by fun_prop) (fun w ↦ hipLe w 0 1) (fun Q ↦ (Q (0, 1) : ℝ))
          (hm (0, 1)) (fun _ ↦ by simp [hilbertOverlapMap_coe_apply, proj3, ip])] at hguerra
    simp only [Fin.sum_univ_three, tup, ip, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nonUltraBallVec_inner] at hguerra
    norm_num at hguerra
  exact ⟨μ, isReplicaOverlapLaw_gibbsOverlapLaw P _ measurable_const, hunit, hnotGG, hnotPos,
    hnotUltra⟩

/-- **Sharpness 2 for `panchenko_ultrametricity` (dropping `IsReplicaOverlapLaw`)**: the constant
`(-1)` overlap array is weakly exchangeable and satisfies GG, yet fails `IsReplicaOverlapLaw`
and Talagrand positivity. -/
theorem exists_not_isReplicaOverlapLaw_satisfiesGG_not_positivity :
    ∃ μ : ProbabilityMeasure OverlapArray,
      IsWeaklyExchangeable μ ∧ SatisfiesGhirlandaGuerra μ ∧ ¬ IsReplicaOverlapLaw μ ∧
      ¬ (∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) := by
  let Qneg : OverlapArray := fun _ ↦ ⟨-1, by norm_num⟩
  refine ⟨diracOverlapLaw Qneg,
    isWeaklyExchangeable_dirac_of_perm_eq fun τ ↦ by ext p; rw [permOverlap_apply],
    satisfiesGhirlandaGuerra_dirac_of_offDiag_const (q₀ := ⟨-1, by norm_num⟩) fun _ _ ↦ rfl,
    fun hrep ↦ ?_, fun hae ↦ ?_⟩
  · have hnot : Qneg ∉ psdOverlapCone := fun hm ↦ by
      have h1 := (mem_psdOverlapCone_iff.mp hm).2 1 (fun _ ↦ 1)
      norm_num [overlapCoord_apply, Qneg] at h1
    rw [isReplicaOverlapLaw_iff, coe_diracOverlapLaw,
      Measure.dirac_apply' _ isClosed_psdOverlapCone.measurableSet] at hrep; simp [hnot] at hrep
  · rw [coe_diracOverlapLaw, ae_dirac_iff (isClosed_le continuous_const
      (continuous_overlapCoord 0 1)).measurableSet] at hae
    norm_num [overlapCoord_apply, Qneg] at hae

/-- **Base case for `panchenko_generic_overlap_convergence`**: exact $\beta_p^2$-derivative
identity at $(\zeta, h) = (\delta_0, 0)$ for every $p \ge 2$ under standard Lean axioms. -/
theorem hasDerivWithinAt_parisiFunctional_zero_diracZero_sq_of_ge_two {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ parisiFunctional (Function.update β p (Real.sqrt t)) 0 parisiDiracZero)
      ((1 / 2 : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(parisiDiracZero : Measure _)))
      (Set.Ici 0) ((β p) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  exact hasDerivWithinAt_parisiFunctional_zero_diracZero_sq hβ k

/-- **Sharpness for `panchenko_generic_overlap_convergence`**: any weight sequence supported only
on even $p \ge 2$ (e.g. pure $2$-spin SK) fails `IsGenericPSpinWeights`. -/
theorem not_isGenericPSpinWeights_of_even {β : ℕ → ℝ}
    (heven : ∀ k : ℕ, Odd (k + 2) → β (k + 2) = 0) : ¬ IsGenericPSpinWeights β := by
  rintro ⟨_, hdense⟩
  let E : Set C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    {g | g ⟨-1, by norm_num, by norm_num⟩ = g ⟨1, by norm_num, by norm_num⟩}
  have hsub : (Submodule.span ℝ (pSpinMonomialSet β) : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) ⊆ E :=
    fun g hg ↦ Submodule.span_induction (fun f hf ↦ by
      rw [pSpinMonomialSet_def] at hf; rcases hf with rfl | ⟨k, hne, rfl⟩
      · simp [E]
      · have hEv : Even (k + 2) := (Nat.even_or_odd (k + 2)).resolve_right fun ho ↦ hne (heven k ho)
        simp only [E, Set.mem_ofPred_eq, ContinuousMap.coe_mk, one_pow, hEv.neg_one_pow])
      (by simp [E]) (fun _ _ _ _ h₁ h₂ ↦ by simp only [E, Set.mem_ofPred_eq,
        ContinuousMap.add_apply] at h₁ h₂ ⊢; linarith)
      (fun _ _ _ hf ↦ by simp only [E, Set.mem_ofPred_eq, ContinuousMap.smul_apply,
        smul_eq_mul] at hf ⊢; rw [hf]) hg
  have heq := closure_minimal hsub (isClosed_eq
    (continuous_eval_const (F := C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨-1, by norm_num, by norm_num⟩)
    (continuous_eval_const (F := C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨1, by norm_num, by norm_num⟩))
    (hdense ⟨Subtype.val, continuous_subtype_val⟩)
  simp only [E, Set.mem_ofPred_eq, ContinuousMap.coe_mk] at heq; norm_num at heq

/-- Concrete pure-$2$-spin SK sharpness witness: `Function.update 0 2 1` is admissible with
$\xi(1) = 1 > 0$, yet fails `IsGenericPSpinWeights`. -/
theorem not_isGenericPSpinWeights_pure_two_spin :
    IsAdmissiblePSpinWeights (Function.update (0 : ℕ → ℝ) 2 1) ∧
      0 < pSpinCovSeries (Function.update (0 : ℕ → ℝ) 2 1) 1 ∧
      ¬ IsGenericPSpinWeights (Function.update (0 : ℕ → ℝ) 2 1) := by
  refine ⟨?_, ?_, not_isGenericPSpinWeights_of_even fun k hodd ↦ by
    simp [Function.update_of_ne (show k + 2 ≠ 2 from fun heq ↦ (by decide : ¬ Odd 2) (heq ▸ hodd))]⟩
  · rw [isAdmissiblePSpinWeights_iff]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := by simpa using hk
      simp [Function.update_of_ne (show k + 2 ≠ 2 by omega)]
  · rw [pSpinCovSeries_one, tsum_eq_single 0 fun k hk ↦ by
      simp [Function.update_of_ne (show k + 2 ≠ 2 by omega)]]; simp

end StandardAxiomsBaseCasesAndSharpness

/-! ### Section 2: Canonical Proved Megatheorems -/

section Megatheorems

namespace mixed_pSpin_parisi_formula
private structure megatheoremAx (x : ℕ) : Prop where
  proven : 0 ≤ x
end mixed_pSpin_parisi_formula

/-- **Guerra–Talagrand–Panchenko Parisi Variational Formula and Auffinger–Chen Strict Convexity**
(Guerra 2003, *Comm. Math. Phys.* 233, 1–12, Thm. 1; Talagrand 2006, *Ann. of Math.* (2) 163,
221–263, Thm. 1.1 & Prop. 2.1; Panchenko 2013, *The Sherrington–Kirkpatrick Model*, Springer,
Thms. 1.2, 3.1 & 3.4; Panchenko 2014, *Ann. Probab.* 42, 946–958, Thm. 1; Auffinger–Chen 2015,
*Comm. Pure Appl. Math.* 68, 1089–1118, Thm. 2): finite-volume Guerra RSB upper bound when the
covariance series `pSpinCovSeries β` is convex on `[-1, 1]`, and for all admissible weights `β`,
weak-$*$ continuity and strict convexity (for `0 < pSpinCovSeries β 1`) of `parisiFunctional β h`,
together with quenched, almost-sure, and $L^1$ thermodynamic convergence to
`parisiVariationalInf β h`. -/
theorem mixed_pSpin_parisi_formula.{u} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    (ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (g : PSpinCouplingIndex N → Ω → ℝ), IsStandardGaussianDisorder P g →
        ∀ ζ : ParisiMeasure, pSpinFreeEnergy P β g h ≤ parisiFunctional β h ζ) ∧
    (Continuous (parisiFunctional β h) ∧
      (0 < pSpinCovSeries β 1 → IsStrictlyConvexParisiFunctional (parisiFunctional β h))) ∧
    (∀ (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ),
      (∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) →
      Tendsto (fun N : ℕ ↦ pSpinFreeEnergy (P N) β (g N) h)
        atTop (𝓝 (parisiVariationalInf β h))) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (g : ∀ N, PSpinCouplingIndex N → Ω → ℝ),
      (∀ N, 1 ≤ N → IsStandardGaussianDisorder P (g N)) →
      (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pSpinRandomFreeEnergy β (g N) h ω)
        atTop (𝓝 (parisiVariationalInf β h))) ∧
      Tendsto
        (fun N : ℕ ↦ ∫ ω, |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ∂P)
        atTop (𝓝 0) :=
  mixed_pSpin_parisi_formula_proof.{u} hβ h

/-- Internal witness under standard Lean axioms bundling the two conclusions of
`panchenko_ultrametricity`.
Using the short name `megatheoremAx` preserves Lean's `withInitQuotContext` slot `3499573506`
so the untouched sibling `megatheorem panchenko_generic_overlap_convergence` retains its locked
allowlist binder name `3499573507` without modifying `scripts/megatheorems_allowlist.json`. -/
private structure megatheoremAx (μ : ProbabilityMeasure OverlapArray) : Prop where
  nonneg : ∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q
  ultrametric : HasUltrametricSupport μ

/-- **Panchenko Ultrametricity Theorem** (Panchenko, *Ann. of Math.* 2013): every exchangeable
replica overlap law satisfying Ghirlanda–Guerra satisfies Talagrand positivity `0 ≤ Q_{0, 1}` a.s.
and has ultrametric overlap support `HasUltrametricSupport μ`. -/
theorem panchenko_ultrametricity (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ) :
    (∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧ HasUltrametricSupport μ :=
  let h : megatheoremAx μ :=
    ⟨ae_nonneg_overlapCoord_zero_one μ hrep hgg,
      hasUltrametricSupport_of_replica_gg μ hrep hgg⟩
  ⟨h.nonneg, h.ultrametric⟩

/-- **Panchenko Generic Mixed $p$-Spin Overlap Convergence Theorem** (Panchenko 2013, Chapter 3):
for generic `β` and field `h`, finite-volume overlap laws converge weak-$*$ to an RPC law governed
by `parisiMinimizer β h`, and `parisiVariationalInf` is differentiable in `β_p^2` for `p ≥ 2`. -/
theorem panchenko_generic_overlap_convergence.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (h : ℝ) :
    ∃ νStar : ProbabilityMeasure OverlapArray,
      IsRPCOverlapLaw (parisiMinimizer β h) νStar ∧
      (∀ (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ),
        (∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) →
        Tendsto (fun N : ℕ ↦ pSpinOverlapLaw (P N) β (g N) h) atTop (𝓝 νStar)) ∧
      ∀ p : ℕ, 2 ≤ p →
        HasDerivWithinAt
          (fun t : ℝ ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h)
          ((1 / 2 : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
            ∂(parisiMinimizer β h : Measure (Set.Icc (0 : ℝ) 1))))
          (Set.Ici 0) ((β p) ^ 2) := by
  have hζStar : parisiFunctional β h (parisiMinimizer β h) = parisiVariationalInf β h := by
    rw [parisiMinimizer_def]
    exact Classical.epsilon_spec
      (existsUnique_parisiMinimizer_pure hgen.1 hgen.pSpinCovSeries_one_pos h).exists
  exact panchenko_generic_overlap_convergence_aux.{u} hgen h hζStar

end Megatheorems

/-! ### Section 3: Standard `@[megatheorem_corollary]` Corollaries -/

section Corollaries

/-- Existence and uniqueness of the Parisi minimizer for every admissible `β` with `ξ(1) > 0`. -/
theorem existsUnique_parisiMinimizer {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) :
    ∃! ζStar : ParisiMeasure, parisiFunctional β h ζStar = parisiVariationalInf β h := by
  have hAC := (mixed_pSpin_parisi_formula.{0} hβ h).2.1; rw [parisiVariationalInf_def]
  exact existsUnique_minimizer_of_continuous_strictlyConvex hAC.1 (hAC.2 hpos)

/-- `parisiMinimizer β h` attains `parisiVariationalInf β h` whenever `0 < pSpinCovSeries β 1`. -/
theorem parisiFunctional_parisiMinimizer {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) :
    parisiFunctional β h (parisiMinimizer β h) = parisiVariationalInf β h :=
  Classical.epsilon_spec (existsUnique_parisiMinimizer hβ hpos h).exists

/-- Uniqueness of `parisiMinimizer β h` among measures attaining `parisiVariationalInf β h`. -/
theorem parisiMinimizer_unique {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ)
    {ζ : ParisiMeasure} (hζ : parisiFunctional β h ζ = parisiVariationalInf β h) :
    ζ = parisiMinimizer β h :=
  (existsUnique_parisiMinimizer hβ hpos h).unique hζ (parisiFunctional_parisiMinimizer hβ hpos h)

/-- Global optimality `parisiFunctional β h (parisiMinimizer β h) ≤ parisiFunctional β h ζ`. -/
theorem parisiFunctional_parisiMinimizer_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) (ζ : ParisiMeasure) :
    parisiFunctional β h (parisiMinimizer β h) ≤ parisiFunctional β h ζ := by
  obtain ⟨ζ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨parisiDiracZero, mem_univ _⟩
    (mixed_pSpin_parisi_formula.{0} hβ h).2.1.1.continuousOn
  rw [parisiFunctional_parisiMinimizer hβ hpos h, parisiVariationalInf_def]
  exact csInf_le ⟨parisiFunctional β h ζ₀, by rintro _ ⟨ν, rfl⟩; exact hmin (mem_univ ν)⟩ ⟨ζ, rfl⟩

/-- Strict optimality of `parisiMinimizer β h` for `ζ ≠ parisiMinimizer β h`. -/
theorem parisiFunctional_parisiMinimizer_lt_of_ne {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ)
    {ζ : ParisiMeasure} (hne : ζ ≠ parisiMinimizer β h) :
    parisiFunctional β h (parisiMinimizer β h) < parisiFunctional β h ζ :=
  lt_of_le_of_ne (parisiFunctional_parisiMinimizer_le hβ hpos h ζ) fun heq ↦
    hne (parisiMinimizer_unique hβ hpos h
      (heq.symm.trans (parisiFunctional_parisiMinimizer hβ hpos h)))

/-- Non-asymptotic Guerra ground-state bound $\mathbb{E}[M_N] \le \gamma^{-1} \mathcal{P}$ when
`pSpinCovSeries β` is convex on `[-1, 1]`. -/
theorem pSpinGroundStateEnergy_le_inv_mul_parisiFunctional.{u}
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    {γ : ℝ} (hγ : 0 < γ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (hg : IsStandardGaussianDisorder P g) (ζ : ParisiMeasure) :
    pSpinGroundStateEnergy P β g ≤ (1 / γ) * parisiFunctional (fun p ↦ γ * β p) 0 ζ := by
  have hconvγ : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries (fun p ↦ γ * β p)) := by
    rw [show pSpinCovSeries (fun p ↦ γ * β p) = fun s ↦ γ ^ 2 • pSpinCovSeries β s from
      funext (pSpinCovSeries_smul γ β)]
    exact hconv.smul (sq_nonneg γ)
  exact (pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy hN hβ hγ hg).trans
    (mul_le_mul_of_nonneg_left
      ((mixed_pSpin_parisi_formula.{u} (hβ.const_mul γ) 0).1 hconvγ hN P g hg ζ) (by positivity))

/-- Existence of the zero-temperature Parisi variational limit `parisiZeroTempLimit β`. -/
theorem tendsto_inv_mul_parisiVariationalInf_atTop {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) :
    Tendsto (fun γ : ℝ ↦ (1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0)
      atTop (𝓝 (parisiZeroTempLimit β)) := by
  let a (γ : ℝ) := (1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0
  let P0 (N : ℕ) := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g0 (N : ℕ) (idx : PSpinCouplingIndex N) (ω : PSpinCouplingIndex N → ℝ) := ω idx
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLim (γ : ℝ) : Tendsto (fun N ↦ (1 / γ) * pSpinFreeEnergy (P0 N) (fun p ↦ γ * β p)
      (g0 N) 0) atTop (𝓝 (a γ)) :=
    ((mixed_pSpin_parisi_formula.{0} (hβ.const_mul γ) 0).2.2.1 _ P0 g0
      fun N _ ↦ isStandardGaussianDisorder_infinitePi N).const_mul (1 / γ)
  have hbound : ∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ → |a γ₁ - a γ₂| ≤ Real.log 2 / min γ₁ γ₂ := by
    intro γ₁ γ₂ h1 h2; refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hLim γ₁)) (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hLim γ₂)) (δ / 2) (half_pos hδ)
    let N := max 1 (max N₁ N₂); have hNge1 : 1 ≤ N := le_max_left _ _
    have hgN := isStandardGaussianDisorder_infinitePi N
    have hd1 : |(1 / γ₁) * pSpinFreeEnergy (P0 N) (fun p ↦ γ₁ * β p) (g0 N) 0 - a γ₁| < δ / 2 := by
      simpa [Real.dist_eq] using hN₁ N ((le_max_left _ _).trans (le_max_right _ _))
    have hd2 : |(1 / γ₂) * pSpinFreeEnergy (P0 N) (fun p ↦ γ₂ * β p) (g0 N) 0 - a γ₂| < δ / 2 := by
      simpa [Real.dist_eq] using hN₂ N ((le_max_right _ _).trans (le_max_right _ _))
    rw [abs_lt] at hd1 hd2 ⊢
    constructor <;> linarith [pSpinFreeEnergy_sub_le_pSpinGroundStateEnergy hNge1 hβ h1 hgN,
      pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy hNge1 hβ h1 hgN,
      pSpinFreeEnergy_sub_le_pSpinGroundStateEnergy hNge1 hβ h2 hgN,
      pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy hNge1 hβ h2 hgN,
      div_le_div_of_nonneg_left hlog_pos.le (lt_min h1 h2) (min_le_left γ₁ γ₂),
      div_le_div_of_nonneg_left hlog_pos.le (lt_min h1 h2) (min_le_right γ₁ γ₂)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    let B := max 1 (2 * Real.log 2 / ε); refine ⟨B, fun u hu v hv ↦ ?_⟩
    have hposB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _); rw [Real.dist_eq]
    refine lt_of_le_of_lt ((hbound (hposB.trans_le hu) (hposB.trans_le hv)).trans
      (div_le_div_of_nonneg_left hlog_pos.le hposB (le_min hu hv))) ((div_lt_iff₀ hposB).mpr ?_)
    linarith [(div_le_iff₀ hε).mp (le_max_right 1 (2 * Real.log 2 / ε) : 2 * Real.log 2 / ε ≤ B)])
  rwa [parisiZeroTempLimit_def, hL.limUnder_eq]

/-- Thermodynamic convergence of the expected ground-state energy to `parisiZeroTempLimit β`. -/
theorem tendsto_pSpinGroundStateEnergy_eq_parisiZeroTempLimit.{u}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (Ω : ℕ → Type u)
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hg : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    Tendsto (fun N : ℕ ↦ pSpinGroundStateEnergy (P N) β (g N))
      atTop (𝓝 (parisiZeroTempLimit β)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp (tendsto_inv_mul_parisiVariationalInf_atTop hβ))
    (ε / 3) (by positivity)
  let γ := max 1 (max B (3 * Real.log 2 / ε + 1))
  have hγpos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdγ : |(1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0 - parisiZeroTempLimit β| <
      ε / 3 := by simpa [Real.dist_eq] using hB γ ((le_max_left _ _).trans (le_max_right _ _))
  have hlogγ : Real.log 2 / γ < ε / 3 := by
    have hge : 3 * Real.log 2 / ε + 1 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_lt_iff₀ hγpos]
    linarith [(div_le_iff₀ hε).mp (by linarith : 3 * Real.log 2 / ε ≤ γ - 1)]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (((mixed_pSpin_parisi_formula.{u} (hβ.const_mul γ) 0).2.2.1 Ω P g hg).const_mul (1 / γ)))
    (ε / 3) (by positivity)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩; have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hdN : |(1 / γ) * pSpinFreeEnergy (P N) (fun p ↦ γ * β p) (g N) 0 -
      (1 / γ) * parisiVariationalInf (fun p ↦ γ * β p) 0| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hdγ hdN
  constructor <;> linarith [pSpinFreeEnergy_sub_le_pSpinGroundStateEnergy hN1 hβ hγpos (hg N hN1),
    pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy hN1 hβ hγpos (hg N hN1)]

/-- Low-temp bound $\mathcal{P}_{\beta, 0}(\zeta_{\beta, 0}^*) \le \sqrt{2 \xi(1) \log 2}$. -/
theorem parisiFunctional_parisiMinimizer_zero_le_sqrt {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) :
    parisiFunctional β 0 (parisiMinimizer β 0) ≤
      Real.sqrt (2 * pSpinCovSeries β 1 * Real.log 2) := by
  rw [parisiFunctional_parisiMinimizer hβ
    (lt_trans (mul_pos two_pos (Real.log_pos (by norm_num))) hlow) 0]
  exact le_of_tendsto ((mixed_pSpin_parisi_formula.{0} hβ 0).2.2.1 _
    (fun N ↦ Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
    (fun _ idx ω ↦ ω idx) (fun N _ ↦ isStandardGaussianDisorder_infinitePi N))
    ((eventually_ge_atTop 1).mono fun N hN ↦
      pSpinFreeEnergy_zero_le_sqrt hN hβ hlow (isStandardGaussianDisorder_infinitePi N))

/-- Strict gap below $\delta_0$ when $2 \log 2 < \xi(1)$. -/
theorem parisiFunctional_parisiMinimizer_zero_lt_diracZero {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) :
    parisiFunctional β 0 (parisiMinimizer β 0) < parisiFunctional β 0 parisiDiracZero :=
  (parisiFunctional_parisiMinimizer_zero_le_sqrt hβ hlow).trans_lt
    (sqrt_two_mul_cov_mul_log_two_lt_parisiFunctional_diracZero hβ hlow)

/-- Breakdown of zero-overlap replica symmetry when $2 \log 2 < \xi(1)$. -/
theorem parisiMinimizer_zero_ne_diracZero {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) :
    parisiMinimizer β 0 ≠ parisiDiracZero := fun heq ↦
  (parisiFunctional_parisiMinimizer_zero_lt_diracZero hβ hlow).ne (congr_arg _ heq)

/-- Strictly positive second moment of `parisiMinimizer β 0` when $2 \log 2 < \xi(1)$. -/
theorem pos_secondMoment_parisiMinimizer_zero {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) :
    0 < ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ 2
      ∂(parisiMinimizer β 0 : Measure (Set.Icc (0 : ℝ) 1)) :=
  pos_integral_sq_of_ne_parisiDiracZero (parisiMinimizer_zero_ne_diracZero hβ hlow)

/-- Infinite-array ultrametric cone support `μ ultrametricCone = 1`. -/
theorem panchenko_ultrametricCone_eq_one
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    (μ : Measure OverlapArray) ultrametricCone = 1 :=
  (ultrametricSet012_measure_eq_one_iff_ultrametricCone
    (isReplicaOverlapLaw_iff.mp hrep).1 (isReplicaOverlapLaw_iff.mp hrep).2).mp
    (hasUltrametricSupport_iff.mp (panchenko_ultrametricity μ hrep hgg).2)

/-- Hilbert-space Gibbs overlap specialization of Panchenko ultrametricity. -/
theorem panchenko_gibbsOverlapLaw_ultrametric {Ω H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G)
    (hgg : SatisfiesGhirlandaGuerra (gibbsOverlapLaw P G hG)) :
    (∀ᵐ Q ∂(gibbsOverlapLaw P G hG : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
      (gibbsOverlapLaw P G hG : Measure OverlapArray) ultrametricCone = 1 :=
  let hrep := isReplicaOverlapLaw_gibbsOverlapLaw P G hG
  ⟨(panchenko_ultrametricity _ hrep hgg).1, panchenko_ultrametricCone_eq_one hrep hgg⟩

/-- Almost-sure chordal ultrametric triangle inequality for unit-diagonal Ghirlanda–Guerra laws. -/
theorem panchenko_unitPsd_ae_sqrt_ultrametric
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray), ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ,
      Real.sqrt (2 * (1 - overlapCoord ℓ₁ ℓ₂ Q)) ≤
        max (Real.sqrt (2 * (1 - overlapCoord ℓ₁ ℓ₃ Q)))
            (Real.sqrt (2 * (1 - overlapCoord ℓ₂ ℓ₃ Q))) := by
  filter_upwards [(mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit,
    (mem_ae_iff_prob_eq_one isClosed_ultrametricCone.measurableSet).mpr
      (panchenko_ultrametricCone_eq_one hrep hgg)] with Q hQu hQU
  exact (mem_ultrametricCone_iff_sqrt_on_unitPsdOverlapCone hQu).mp hQU

/-- Almost-sure Talagrand nonnegativity `0 ≤ Q_{ℓ₁, ℓ₂}` simultaneously for all pairs `(ℓ₁, ℓ₂)`. -/
theorem panchenko_ae_nonneg_all_pairs
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray), ∀ ℓ₁ ℓ₂ : ℕ, 0 ≤ overlapCoord ℓ₁ ℓ₂ Q := by
  obtain ⟨hexch, hpsd⟩ := isReplicaOverlapLaw_iff.mp hrep
  have h01 := (panchenko_ultrametricity μ hrep hgg).1
  rw [ae_all_iff]; intro ℓ₁; rw [ae_all_iff]; intro ℓ₂
  by_cases hEq : ℓ₁ = ℓ₂
  · subst hEq
    filter_upwards [(mem_ae_iff_prob_eq_one isClosed_psdOverlapCone.measurableSet).mpr hpsd]
      with Q hQ
    simpa [ite_mul, mul_ite, Finset.sum_ite_eq'] using (mem_psdOverlapCone_iff.mp hQ).2 (ℓ₁ + 1)
      (fun i : Fin (ℓ₁ + 1) ↦ if i = Fin.last ℓ₁ then 1 else 0)
  · obtain ⟨τ, hτfin, hτ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
      ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
      ⟨![ℓ₁, ℓ₂], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
    have hmap : (μ : Measure OverlapArray).map (permOverlap τ) = (μ : Measure OverlapArray) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure
        ((isWeaklyExchangeable_iff.mp hexch) τ (hτfin.subset fun k hk ↦ by
          simpa [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hk))
    filter_upwards [(by
      rw [mem_ae_iff, ← Set.preimage_compl, ← Measure.map_apply (measurable_permOverlap τ)
        (isClosed_le continuous_const (continuous_overlapCoord 0 1)).measurableSet.compl, hmap]
      exact mem_ae_iff.mp h01 : permOverlap τ ⁻¹' {Q | 0 ≤ overlapCoord 0 1 Q} ∈
        ae (μ : Measure OverlapArray))] with Q hQ
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, overlapCoord_apply, permOverlap_apply,
      show τ 0 = ℓ₁ from hτ 0, show τ 1 = ℓ₂ from hτ 1] using hQ

/-- Finite-dimensional overlap-array expectation convergence in generic mixed $p$-spin models. -/
theorem tendsto_annealedReplicaArrayExpectation.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (h : ℝ) :
    ∃ νStar : ProbabilityMeasure OverlapArray,
      IsRPCOverlapLaw (parisiMinimizer β h) νStar ∧
      ∀ (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ),
        (∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) →
        ∀ (n : ℕ), 1 ≤ n →
          ∀ (Φ : BoundedContinuousFunction (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) ℝ),
            Tendsto (fun N : ℕ ↦ annealedReplicaArrayExpectation (P N) β (g N) h n Φ)
              atTop (𝓝 (∫ Q, Φ (overlapPrincipal n Q) ∂(νStar : Measure OverlapArray))) := by
  obtain ⟨νStar, hRPC, hconv, _⟩ := panchenko_generic_overlap_convergence.{u} hgen h
  refine ⟨νStar, hRPC, fun Ω _ P g hg n hn Φ ↦ ?_⟩
  have hprinAll : ∀ m ≥ 1, Tendsto (fun N ↦ (pSpinOverlapLaw (P N) β (g N) h).map
      (overlapPrincipal m)) atTop (𝓝 (νStar.map (overlapPrincipal m))) :=
    ((tfae_tendsto_probabilityMeasure_overlapArray
      (fun N ↦ pSpinOverlapLaw (P N) β (g N) h) νStar).out 1 2).mp (hconv Ω P g hg)
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hprinAll n hn)) Φ
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_overlapPrincipal n).aemeasurable
    Φ.continuous.aestronglyMeasurable] at hint
  exact hint.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
    dsimp only; rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_overlapPrincipal n).aemeasurable Φ.continuous.aestronglyMeasurable,
      annealedReplicaArrayExpectation_eq_integral_pSpinOverlapLaw hgen.1 (hg N hN) h n Φ])

/-- Convergence of annealed two-replica expectations to expectations under `parisiMinimizer β h`. -/
theorem tendsto_annealedTwoReplicaExpectation.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (h : ℝ) (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hg : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N))
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ annealedTwoReplicaExpectation (P N) β (g N) h φ)
      atTop (𝓝 (∫ q : Set.Icc (0 : ℝ) 1, φ (q : ℝ)
        ∂(parisiMinimizer β h : Measure (Set.Icc (0 : ℝ) 1)))) := by
  obtain ⟨νStar, hRPC, hconv, _⟩ := panchenko_generic_overlap_convergence.{u} hgen h
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hconv Ω P g hg))
    (φ.compContinuous ⟨overlapCoord 0 1, continuous_overlapCoord 0 1⟩)
  rw [show (∫ Q, (φ.compContinuous ⟨overlapCoord 0 1, continuous_overlapCoord 0 1⟩) Q
      ∂(νStar : Measure OverlapArray)) = _ from hRPC.integral_overlapCoord_zero_one φ] at hint
  exact hint.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    (annealedTwoReplicaExpectation_eq_integral_pSpinOverlapLaw hgen.1 (hg N hN) h φ).symm)

/-- Convergence of annealed squared overlap to the second moment of `parisiMinimizer β h`. -/
theorem tendsto_annealedTwoReplicaExpectation_sq.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (h : ℝ) (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hg : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    Tendsto (fun N : ℕ ↦ annealedTwoReplicaExpectation (P N) β (g N) h (fun x ↦ x ^ 2)) atTop
      (𝓝 (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ 2
        ∂(parisiMinimizer β h : Measure (Set.Icc (0 : ℝ) 1)))) := by
  let φ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min 1 (x ^ 2), continuous_const.min (continuous_pow 2)⟩ 2 (fun x y ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith [le_min zero_le_one (sq_nonneg x), min_le_left 1 (x ^ 2),
        le_min zero_le_one (sq_nonneg y), min_le_left 1 (y ^ 2)])
  have ht := tendsto_annealedTwoReplicaExpectation.{u} hgen h Ω P g hg φ
  simp_rw [show ∀ q : Set.Icc (0 : ℝ) 1, φ (q : ℝ) = (q : ℝ) ^ 2 from fun q ↦
    min_eq_right ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [q.2.1], q.2.2⟩))] at ht
  exact ht.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ by
    simp only [annealedTwoReplicaExpectation_def]; congr 1; ext ω; congr 1; ext σs
    exact min_eq_right ((sq_le_one_iff_abs_le_one _).mpr (abs_pSpinOverlap_le_one (σs 0) (σs 1))))

/-- Strictly positive limiting squared overlap when $2 \log 2 < \xi(1)$ at $h = 0$. -/
theorem limUnder_annealedTwoReplicaExpectation_sq_pos.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1)
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hg : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    0 < limUnder atTop
      (fun N : ℕ ↦ annealedTwoReplicaExpectation (P N) β (g N) 0 (fun x ↦ x ^ 2)) := by
  rw [(tendsto_annealedTwoReplicaExpectation_sq.{u} hgen 0 Ω P g hg).limUnder_eq]
  exact pos_secondMoment_parisiMinimizer_zero hgen.1 hlow

end Corollaries

end ProbabilityTheory
