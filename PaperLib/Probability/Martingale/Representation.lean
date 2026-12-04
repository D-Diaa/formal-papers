module

public import PaperLib.Probability.Martingale.StableSubspace
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import PaperLib.Probability.FiltrationEnlargement.Decoupling
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Measure.ZeroOne

/-!
# Equivalent Martingale Measures and the Predictable Representation Property

General Layer 3 theory of $P$-trivial initial $\sigma$-algebras, centered $L^2$ terminal payoff
spaces, equivalent martingale measures, the predictable representation property (PRP),
Kunita--Watanabe orthogonal decomposition, four-way `List.TFAE` completeness characterization,
indicator representation and Jacod--Harrison--Pliska uniqueness of equivalent measures,
strong-orthogonality vanishing under PRP, filtration-wise measure-agreement transfer,
finite-family and three-block orthogonal martingale decompositions under PRP, and `[Nontrivial]`
probability-space witnesses.

## Main declarations

* `MeasureTheory.IsInitialSigmaTrivial`,
  `MeasureTheory.IsInitialSigmaTrivial.ae_eq_const`,
  `MeasureTheory.IsInitialSigmaTrivial.ae_eq_integral`,
  `MeasureTheory.IsInitialSigmaTrivial.condExp_ae_eq_integral`,
  `MeasureTheory.IsInitialSigmaTrivial.of_absolutelyContinuous`,
  `MeasureTheory.isInitialSigmaTrivial_bot`,
  `MeasureTheory.centeredL2Set`,
  `MeasureTheory.terminalStochasticIntegralSet`,
  `MeasureTheory.terminalStochasticIntegralToLp`,
  `MeasureTheory.terminalStochasticIntegralSubmodule`.
* `MeasureTheory.equivMartingaleMeasures`,
  `MeasureTheory.HasPredictableRepresentation`,
  `MeasureTheory.HasPredictableRepresentation.exists_centered_martingale_ae_eq`,
  `MeasureTheory.HasPredictableRepresentation.exists_martingale_ae_eq_const_add`,
  `MeasureTheory.HasPredictableRepresentation.exists_martingale_ae_eq_init_add`,
  `MeasureTheory.HasPredictableRepresentation.ae_eq_zero_of_stronglyOrthogonal`,
  `MeasureTheory.HasPredictableRepresentation.centeredL2Set_subset_terminalStochasticIntegralSet`,
  `MeasureTheory.hasPredictableRepresentation_iff_centeredL2Set_subset`,
  `MeasureTheory.HasPredictableRepresentation.centeredL2Set_eq`,
  `MeasureTheory.HasPredictableRepresentation.exists_indicator_repr`,
  `MeasureTheory.HasPredictableRepresentation.measure_eq_on_terminal_of_integral_zero`.
* `MeasureTheory.HasKunitaWatanabeDecomposition`,
  `MeasureTheory.hasKunitaWatanabeDecomposition_of_isClosed`,
  `MeasureTheory.HasKunitaWatanabeDecomposition.ae_eq_unique`,
  `MeasureTheory.martingaleL2NormSq_eq_add_of_kunitaWatanabe`,
  `MeasureTheory.tfae_hasPredictableRepresentation`.
* `MeasureTheory.IsL2Martingale.of_measure_eq_on_filtration`,
  `MeasureTheory.IsCenteredL2Martingale.of_measure_eq_on_filtration`,
  `MeasureTheory.IsStronglyOrthogonalMartingales.of_measure_eq_on_filtration`,
  `MeasureTheory.IsVectorStochasticIntegral.of_measure_eq_on_filtration`,
  `MeasureTheory.HasPredictableRepresentation.of_measure_eq_on_filtration`,
  `MeasureTheory.HasPredictableRepresentation.congr_driver_ae`.
* `MeasureTheory.exists_triple_martingale_decomp`,
  `MeasureTheory.unique_triple_martingale_decomp`,
  `MeasureTheory.exists_family_martingale_decomp`,
  `MeasureTheory.unique_family_martingale_decomp`.
* `MeasureTheory.exists_hasPredictableRepresentation_bool`,
  `MeasureTheory.exists_not_hasPredictableRepresentation_finTwo`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory Matrix InnerProductSpace

namespace MeasureTheory

/-! ### Trivial initial $\sigma$-algebra and centered $L^2$ terminal space -/

section InitialSigmaAndTerminalSets

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A sub-$\sigma$-algebra `m₀` is `P`-trivial if every `m₀`-measurable set has `P`-measure `0`
or full `P`-measure (complement of measure `0`). -/
def IsInitialSigmaTrivial (m₀ : MeasurableSpace Ω) (P : @Measure Ω mΩ) : Prop :=
  ∀ A, MeasurableSet[m₀] A → P A = 0 ∨ P Aᶜ = 0

@[simp, grind =]
theorem isInitialSigmaTrivial_iff {m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ} :
    IsInitialSigmaTrivial m₀ P ↔
      ∀ A, MeasurableSet[m₀] A → P A = 0 ∨ P Aᶜ = 0 := Iff.rfl

/-- The bottom $\sigma$-algebra `⊥` is trivial under every measure `P`. -/
theorem isInitialSigmaTrivial_bot (P : @Measure Ω mΩ) : IsInitialSigmaTrivial ⊥ P := by
  intro A hA
  rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
  · exact Or.inl measure_empty
  · exact Or.inr (by simp)

/-- Triviality of `m₀` transfers along absolute continuity `Q ≪ P`. -/
theorem IsInitialSigmaTrivial.of_absolutelyContinuous {m₀ : MeasurableSpace Ω}
    {P Q : @Measure Ω mΩ} (hP : IsInitialSigmaTrivial m₀ P) (hQP : Q ≪ P) :
    IsInitialSigmaTrivial m₀ Q :=
  fun A hA ↦ (hP A hA).imp (fun h0 ↦ hQP h0) (fun h0 ↦ hQP h0)

/-- Triviality of `m₀` transfers across measures agreeing on `m₀`. -/
theorem IsInitialSigmaTrivial.of_measure_eq {m₀ : MeasurableSpace Ω} {P Q : @Measure Ω mΩ}
    (hP : IsInitialSigmaTrivial m₀ P) (heq : ∀ A, MeasurableSet[m₀] A → Q A = P A) :
    IsInitialSigmaTrivial m₀ Q := fun A hA ↦ by
  rw [heq A hA, heq Aᶜ hA.compl]; exact hP A hA

/-- On a probability space, every `m₀`-strongly measurable real function with `m₀ ≤ mΩ` and
`IsInitialSigmaTrivial m₀ P` is `P`-almost everywhere equal to a constant. -/
theorem IsInitialSigmaTrivial.ae_eq_const {m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [@IsProbabilityMeasure Ω mΩ P] (hm₀ : m₀ ≤ mΩ) (h0 : IsInitialSigmaTrivial m₀ P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f) : ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c := by
  let P₀ : @Measure Ω m₀ := P.trim hm₀
  have hP₀_univ : P₀ Set.univ = 1 := by
    change P.trim hm₀ Set.univ = 1
    rw [trim_measurableSet_eq hm₀ (@MeasurableSet.univ Ω m₀), measure_univ]
  have hP₀_zo : @IsZeroOneMeasure Ω m₀ P₀ :=
    ⟨fun s hs ↦ by
      rcases h0 s hs with hzero | hcompl
      · exact Or.inl (by change P.trim hm₀ s = 0; rwa [trim_measurableSet_eq hm₀ hs])
      · refine Or.inr ?_
        change P.trim hm₀ s = 1; rw [trim_measurableSet_eq hm₀ hs]
        have hsum : P s + P sᶜ = 1 := by
          rw [measure_add_measure_compl (hm₀ s hs), measure_univ]
        rw [hcompl, add_zero] at hsum; exact hsum⟩
  have hP₀_ne : NeZero P₀ := ⟨fun h ↦ by rw [h] at hP₀_univ; simp at hP₀_univ⟩
  obtain ⟨c, hc⟩ := @TauCeti.MeasureTheory.IsZeroOneMeasure.exists_ae_eq_const Ω ℝ m₀ _ _
    P₀ hP₀_ne hP₀_zo f (hf.measurable.aemeasurable (μ := P₀))
  exact ⟨c, ae_eq_of_ae_eq_trim (hm := hm₀) hc⟩

/-- On a probability space, an `m₀`-strongly measurable function with `m₀ ≤ mΩ` and
`IsInitialSigmaTrivial m₀ P` agrees `P`-a.e. with its expectation `∫ ω, f ω ∂P`. -/
theorem IsInitialSigmaTrivial.ae_eq_integral {m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [@IsProbabilityMeasure Ω mΩ P] (hm₀ : m₀ ≤ mΩ) (h0 : IsInitialSigmaTrivial m₀ P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f) : f =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  obtain ⟨c, hc⟩ := h0.ae_eq_const hm₀ hf
  have hint : ∫ ω, f ω ∂P = c := by
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  rw [hint]; exact hc

/-- On a probability space with `P`-trivial `m₀ ≤ mΩ`, `P[f | m₀]` is `P`-a.e. equal to
`∫ ω, f ω ∂P`. -/
theorem IsInitialSigmaTrivial.condExp_ae_eq_integral {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [@IsProbabilityMeasure Ω mΩ P] (hm₀ : m₀ ≤ mΩ)
    (h0 : IsInitialSigmaTrivial m₀ P) (f : Ω → ℝ) :
    P[f | m₀] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  have hconst := h0.ae_eq_integral hm₀ (stronglyMeasurable_condExp (m := m₀) (μ := P) (f := f))
  rwa [integral_condExp hm₀] at hconst

/-- The set of `m`-strongly measurable, square-integrable, zero-mean real random variables. -/
def centeredL2Set (m : MeasurableSpace Ω) (P : @Measure Ω mΩ) : Set (Ω → ℝ) :=
  {H | StronglyMeasurable[m] H ∧ MemLp H 2 P ∧ ∫ ω, H ω ∂P = 0}

@[simp, grind =]
theorem mem_centeredL2Set_iff {m : MeasurableSpace Ω} {P : @Measure Ω mΩ} {H : Ω → ℝ} :
    H ∈ centeredL2Set m P ↔
      StronglyMeasurable[m] H ∧ MemLp H 2 P ∧ ∫ ω, H ω ∂P = 0 := Iff.rfl

section TerminalSets

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- The set of terminal random variables attainable `P`-a.e. as `J h T` for some `h : L`. -/
def terminalStochasticIntegralSet (P : Measure Ω) (T : ℝ)
    (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) : Set (Ω → ℝ) :=
  {H | ∃ h : L, J h T =ᵐ[P] H}

@[simp, grind =]
theorem mem_terminalStochasticIntegralSet_iff {P : Measure Ω} {T : ℝ}
    {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} {H : Ω → ℝ} :
    H ∈ terminalStochasticIntegralSet P T J ↔ ∃ h : L, J h T =ᵐ[P] H := Iff.rfl

/-- Linear evaluation map sending `h : L` to the `L²(P)` class of `J h T`. -/
def terminalStochasticIntegralToLp (P : Measure Ω) (T : ℝ) (J : L →ₗ[ℝ] (ℝ → Ω → ℝ))
    (hL2 : ∀ h : L, MemLp (J h T) 2 P) : L →ₗ[ℝ] Lp ℝ 2 P where
  toFun h := (hL2 h).toLp (J h T)
  map_add' h k := by
    ext1
    filter_upwards [(hL2 (h + k)).coeFn_toLp, Lp.coeFn_add ((hL2 h).toLp _) ((hL2 k).toLp _),
      (hL2 h).coeFn_toLp, (hL2 k).coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, Pi.add_apply]; rfl
  map_smul' c h := by
    ext1
    filter_upwards [(hL2 (c • h)).coeFn_toLp, Lp.coeFn_smul c ((hL2 h).toLp _),
      (hL2 h).coeFn_toLp] with ω h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, Pi.smul_apply]; rfl

@[simp, grind =]
theorem terminalStochasticIntegralToLp_apply (P : Measure Ω) (T : ℝ)
    (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) (hL2 : ∀ h : L, MemLp (J h T) 2 P) (h : L) :
    terminalStochasticIntegralToLp P T J hL2 h = (hL2 h).toLp (J h T) := rfl

/-- The `ℝ`-submodule of `Lp ℝ 2 P` formed by terminal stochastic integrals `J h T`. -/
def terminalStochasticIntegralSubmodule (P : Measure Ω) (T : ℝ) (J : L →ₗ[ℝ] (ℝ → Ω → ℝ))
    (hL2 : ∀ h : L, MemLp (J h T) 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  LinearMap.range (terminalStochasticIntegralToLp P T J hL2)

@[simp, grind =]
theorem mem_terminalStochasticIntegralSubmodule_iff {P : Measure Ω} {T : ℝ}
    {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} {hL2 : ∀ h : L, MemLp (J h T) 2 P} {f : Lp ℝ 2 P} :
    f ∈ terminalStochasticIntegralSubmodule P T J hL2 ↔ ∃ h : L, (hL2 h).toLp (J h T) = f :=
  LinearMap.mem_range

end TerminalSets

end InitialSigmaAndTerminalSets

/-! ### Equivalent martingale measures and the predictable representation property -/

section EquivMartingaleMeasuresAndPRP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The set of equivalent martingale measures for `S` relative to `(ℱ, P)`: probability measures
mutually absolutely continuous with `P` under which every `S i` is an `ℱ`-martingale. -/
def equivMartingaleMeasures {I ι : Type*} [Preorder I] (ℱ : Filtration I mΩ) (P : Measure Ω)
    (S : ι → I → Ω → ℝ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ i, Martingale (S i) ℱ Q}

@[simp, grind =]
theorem mem_equivMartingaleMeasures_iff {I ι : Type*} [Preorder I] {ℱ : Filtration I mΩ}
    {P Q : Measure Ω} {S : ι → I → Ω → ℝ} :
    Q ∈ equivMartingaleMeasures ℱ P S ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ i, Martingale (S i) ℱ Q := Iff.rfl

/-- Intrinsic **Predictable Representation Property (PRP)** for a vector stochastic integral `J`
against `S` on `[t₀, T]`: `J` is a vector stochastic integral for `(S, ν, C, toProc)`, `ℱ t₀`
is `P`-trivial, and every `ℱ T`-measurable `H ∈ L²(P)` satisfies `H - ∫ H dP =ᵐ[P] J h T`. -/
def HasPredictableRepresentation {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℝ L]
    (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (t₀ T : ℝ)
    (S : ι → ℝ → Ω → ℝ) (ν : Ω → Measure ℝ) (C : ℝ → Ω → Matrix ι ι ℝ)
    (toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)) (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) : Prop :=
  IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J ∧
  IsInitialSigmaTrivial (ℱ t₀) P ∧
  ∀ H : Ω → ℝ, StronglyMeasurable[ℱ T] H → MemLp H 2 P →
    ∃ h : L, (fun ω ↦ H ω - ∫ x, H x ∂P) =ᵐ[P] J h T

@[simp, grind =]
theorem hasPredictableRepresentation_iff {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℝ L]
    {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
    {S : ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
    {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} :
    HasPredictableRepresentation ℱ P t₀ T S ν C toProc J ↔
      IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J ∧
      IsInitialSigmaTrivial (ℱ t₀) P ∧
      ∀ H : Ω → ℝ, StronglyMeasurable[ℱ T] H → MemLp H 2 P →
        ∃ h : L, (fun ω ↦ H ω - ∫ x, H x ∂P) =ᵐ[P] J h T := Iff.rfl

section PRPConsequences

variable {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℝ L]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
  {S : ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
  {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- Extract the underlying `IsVectorStochasticIntegral` property from PRP. -/
theorem HasPredictableRepresentation.isVectorStochasticIntegral
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) :
    IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J := hPRP.1

/-- Extract `IsInitialSigmaTrivial (ℱ t₀) P` from PRP. -/
theorem HasPredictableRepresentation.isInitialSigmaTrivial
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) :
    IsInitialSigmaTrivial (ℱ t₀) P := hPRP.2.1

/-- Under PRP, every centered `L²` martingale `M` starting at `t₀` is represented `P`-a.e. on
`[t₀, T]` as `J h` for some `h : L`. -/
theorem HasPredictableRepresentation.exists_centered_martingale_ae_eq [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) (ht₀ : t₀ ≤ T)
    {M : ℝ → Ω → ℝ} (hM : IsCenteredL2Martingale ℱ P t₀ M) :
    ∃ h : L, ∀ t ∈ Set.Icc t₀ T, M t =ᵐ[P] J h t := by
  obtain ⟨h, hh⟩ := hPRP.2.2 (M T) (hM.1.1.stronglyMeasurable T) (hM.1.2 T)
  have hmean : ∫ x, M T x ∂P = 0 := hM.integral_eq_zero ht₀
  have hT : M T =ᵐ[P] J h T := by
    filter_upwards [hh] with ω hω
    simpa only [hmean, sub_zero] using hω
  refine ⟨h, fun t ht ↦ ?_⟩
  exact (hM.1.1.condExp_ae_eq ht.2).symm.trans
    ((condExp_congr_ae hT).trans ((hPRP.1.1 h).1.1.condExp_ae_eq ht.2))

/-- Under PRP, every `L²` martingale `M` is represented `P`-a.e. on `[t₀, T]` as its initial
expectation `∫ x, M t₀ x ∂P` plus `J h`. -/
theorem HasPredictableRepresentation.exists_martingale_ae_eq_const_add [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) (ht₀ : t₀ ≤ T)
    {M : ℝ → Ω → ℝ} (hM : IsL2Martingale ℱ P M) :
    ∃ h : L, ∀ t ∈ Set.Icc t₀ T,
      M t =ᵐ[P] fun ω ↦ (∫ x, M t₀ x ∂P) + J h t ω := by
  let c : ℝ := ∫ x, M t₀ x ∂P
  have hM0_ae : M t₀ =ᵐ[P] fun _ ↦ c :=
    hPRP.2.1.ae_eq_integral (ℱ.le t₀) (hM.1.stronglyMeasurable t₀)
  have hcent : IsCenteredL2Martingale ℱ P t₀ (fun t ω ↦ M t ω - c) := by
    refine ⟨hM.sub (isL2Martingale_const ℱ P c), ?_⟩
    filter_upwards [hM0_ae] with ω hω; simp [hω]
  obtain ⟨h, hh⟩ := hPRP.exists_centered_martingale_ae_eq ht₀ hcent
  refine ⟨h, fun t ht ↦ ?_⟩
  filter_upwards [hh t ht] with ω hω; linarith

/-- Under PRP, every `L²` martingale `M` agrees `P`-a.e. on `[t₀, T]` with `M t₀ + J h`. -/
theorem HasPredictableRepresentation.exists_martingale_ae_eq_init_add [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) (ht₀ : t₀ ≤ T)
    {M : ℝ → Ω → ℝ} (hM : IsL2Martingale ℱ P M) :
    ∃ h : L, ∀ t ∈ Set.Icc t₀ T, M t =ᵐ[P] fun ω ↦ M t₀ ω + J h t ω := by
  obtain ⟨h, hh⟩ := hPRP.exists_martingale_ae_eq_const_add ht₀ hM
  have hM0_ae : M t₀ =ᵐ[P] fun _ ↦ ∫ x, M t₀ x ∂P :=
    hPRP.2.1.ae_eq_integral (ℱ.le t₀) (hM.1.stronglyMeasurable t₀)
  refine ⟨h, fun t ht ↦ ?_⟩
  filter_upwards [hh t ht, hM0_ae] with ω hω h0; rw [hω, h0]

/-- **Strong-orthogonality vanishing under PRP**: if `J` has PRP with respect to `S` on `[t₀, T]`
(`t₀ ≤ T`) and a centered `L²` martingale `V` is strongly orthogonal to every driver component
`S i`, then `V t =ᵐ[P] 0` for all `t ∈ [t₀, T]`. -/
theorem HasPredictableRepresentation.ae_eq_zero_of_stronglyOrthogonal [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) (ht₀ : t₀ ≤ T)
    {V : ℝ → Ω → ℝ} (hV : IsCenteredL2Martingale ℱ P t₀ V)
    (horth : ∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ (S i) V) :
    ∀ t ∈ Set.Icc t₀ T, V t =ᵐ[P] 0 := by
  obtain ⟨h, hh⟩ := hPRP.exists_centered_martingale_ae_eq ht₀ hV
  have hJV : IsStronglyOrthogonalMartingales ℱ P t₀ (J h) V :=
    hPRP.1.stronglyOrthogonal_of_forall_component hV.1 horth h
  have hinner0 : martingaleL2Inner P T (J h) V = 0 :=
    hJV.martingaleL2Inner_eq_zero ((hPRP.1.1 h).2.mono fun _ hω ↦ by simp [hω]) ht₀
  have hnorm0 : martingaleL2NormSq P T V = 0 := by
    rw [← martingaleL2Inner_self, martingaleL2Inner_apply]
    have hcongr :
        ∫ ω, inner ℝ (V T ω) (V T ω) ∂P = ∫ ω, inner ℝ (J h T ω) (V T ω) ∂P :=
      integral_congr_ae <| (hh T ⟨ht₀, le_rfl⟩).mono fun _ hω ↦ by dsimp only; rw [hω]
    rw [hcongr]; exact hinner0
  intro t ht
  have hzero : martingaleL2NormSq P T (V - 0) = 0 := by simpa only [sub_zero] using hnorm0
  exact hV.1.ae_eq_of_normSq_sub_eq_zero (isL2Martingale_zero ℱ P) hzero ht.2

/-- Under PRP, every centered `L²(ℱ T, P)` random variable lies in
`terminalStochasticIntegralSet`. -/
theorem HasPredictableRepresentation.centeredL2Set_subset_terminalStochasticIntegralSet
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) :
    centeredL2Set (ℱ T) P ⊆ terminalStochasticIntegralSet P T J := by
  rintro H ⟨hH_sm, hH_L2, hH_mean⟩
  obtain ⟨h, hh⟩ := hPRP.2.2 H hH_sm hH_L2
  refine ⟨h, ?_⟩
  filter_upwards [hh] with ω hω
  exact (by simpa only [hH_mean, sub_zero] using hω : H ω = J h T ω).symm

/-- On a probability space, PRP is equivalent to `IsVectorStochasticIntegral`,
`IsInitialSigmaTrivial`, and `centeredL2Set (ℱ T) P ⊆ terminalStochasticIntegralSet P T J`. -/
theorem hasPredictableRepresentation_iff_centeredL2Set_subset [IsProbabilityMeasure P] :
    HasPredictableRepresentation ℱ P t₀ T S ν C toProc J ↔
      IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J ∧
      IsInitialSigmaTrivial (ℱ t₀) P ∧
      centeredL2Set (ℱ T) P ⊆ terminalStochasticIntegralSet P T J := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.centeredL2Set_subset_terminalStochasticIntegralSet⟩, ?_⟩
  rintro ⟨hJ, h0, hsub⟩
  refine ⟨hJ, h0, fun H hH_sm hH_L2 ↦ ?_⟩
  have hcent_mem : (fun ω ↦ H ω - ∫ x, H x ∂P) ∈ centeredL2Set (ℱ T) P := by
    refine ⟨hH_sm.sub stronglyMeasurable_const, hH_L2.sub (memLp_const _), ?_⟩
    rw [integral_sub (hH_L2.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨h, hh⟩ := hsub hcent_mem
  exact ⟨h, hh.symm⟩

/-- Under PRP on a probability space with `t₀ ≤ T`, `centeredL2Set (ℱ T) P` equals the
`ℱ T`-strongly measurable elements of `terminalStochasticIntegralSet P T J`. -/
theorem HasPredictableRepresentation.centeredL2Set_eq [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J) (ht₀ : t₀ ≤ T) :
    centeredL2Set (ℱ T) P =
      terminalStochasticIntegralSet P T J ∩ {H | StronglyMeasurable[ℱ T] H} := by
  ext H; constructor
  · intro hH; exact ⟨hPRP.centeredL2Set_subset_terminalStochasticIntegralSet hH, hH.1⟩
  · rintro ⟨⟨h, hh⟩, hH_sm⟩
    exact ⟨hH_sm, ((hPRP.1.1 h).1.2 T).ae_eq hh,
      (integral_congr_ae hh.symm).trans ((hPRP.1.1 h).integral_eq_zero ht₀)⟩

/-- **Indicator representation under PRP**: on a probability space, every terminal event
`A ∈ ℱ T` has its indicator `A.indicator 1` represented `P`-a.e. as `P.real A + J h T`. -/
theorem HasPredictableRepresentation.exists_indicator_repr [IsProbabilityMeasure P]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J)
    {A : Set Ω} (hA : MeasurableSet[ℱ T] A) :
    ∃ h : L, A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ P.real A + J h T ω := by
  have hsm : StronglyMeasurable[ℱ T] (A.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  have hL2 : MemLp (A.indicator fun _ ↦ (1 : ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator (ℱ.le T A hA).nullMeasurableSet
  obtain ⟨h, hh⟩ := hPRP.2.2 (A.indicator fun _ ↦ (1 : ℝ)) hsm hL2
  have hint : ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂P = P.real A :=
    integral_indicator_one (ℱ.le T A hA)
  refine ⟨h, ?_⟩
  filter_upwards [hh] with ω hω
  rw [hint] at hω; linarith

/-- **Jacod--Harrison--Pliska uniqueness of equivalent martingale measures**: under PRP on a
probability space, any probability measure `Q ≪ P` under which every terminal stochastic integral
`J h T` is `Q`-integrable with `∫ ω, J h T ω ∂Q = 0` must coincide with `P` on `ℱ T`. -/
theorem HasPredictableRepresentation.measure_eq_on_terminal_of_integral_zero
    [IsProbabilityMeasure P] (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hJ_int : ∀ h : L, Integrable (J h T) Q) (hJ_zero : ∀ h : L, ∫ ω, J h T ω ∂Q = 0)
    {A : Set Ω} (hA : MeasurableSet[ℱ T] A) : Q A = P A := by
  obtain ⟨h, hh⟩ := hPRP.exists_indicator_repr hA
  have hhQ : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[Q] fun ω ↦ P.real A + J h T ω := hQP.ae_eq hh
  have hreal : Q.real A = P.real A := by
    rw [← integral_indicator_one (ℱ.le T A hA)]
    change ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂Q = P.real A
    rw [integral_congr_ae hhQ, integral_add (integrable_const _) (hJ_int h), integral_const,
      probReal_univ, one_smul, hJ_zero h, add_zero]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q A) (measure_ne_top P A)).mp hreal

end PRPConsequences

end EquivMartingaleMeasuresAndPRP

/-! ### Kunita--Watanabe orthogonal decomposition and four-way `List.TFAE` for PRP -/

section KunitaWatanabeAndTFAE

variable {Ω L : Type*} {mΩ : MeasurableSpace Ω} [AddCommGroup L] [Module ℝ L]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ} {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- **Kunita--Watanabe orthogonal decomposition property**: every centered `L²` martingale `N`
at `t₀` decomposes on `[t₀, T]` as `N t =ᵐ[P] J h t + M_orth t` where `M_orth` is a centered
`L²` martingale orthogonal in `L²(P)` at `T` to every `J k`. -/
def HasKunitaWatanabeDecomposition (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (t₀ T : ℝ)
    (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) : Prop :=
  ∀ N : ℝ → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ N →
    ∃ (h : L) (M_orth : ℝ → Ω → ℝ),
      IsCenteredL2Martingale ℱ P t₀ M_orth ∧
      (∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] J h t + M_orth t) ∧
      ∀ k : L, martingaleL2Inner P T (J k) M_orth = 0

@[simp, grind =]
theorem hasKunitaWatanabeDecomposition_iff :
    HasKunitaWatanabeDecomposition ℱ P t₀ T J ↔
      ∀ N : ℝ → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ N →
        ∃ (h : L) (M_orth : ℝ → Ω → ℝ),
          IsCenteredL2Martingale ℱ P t₀ M_orth ∧
          (∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] J h t + M_orth t) ∧
          ∀ k : L, martingaleL2Inner P T (J k) M_orth = 0 := Iff.rfl

private lemma martingaleL2Inner_eq_L2_inner {f g : ℝ → Ω → ℝ}
    (hf : MemLp (f T) 2 P) (hg : MemLp (g T) 2 P) :
    martingaleL2Inner P T f g = ⟪hf.toLp (f T), hg.toLp (g T)⟫_ℝ := by
  rw [martingaleL2Inner_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-- **Existence of the Kunita--Watanabe orthogonal decomposition**: if
`terminalStochasticIntegralSubmodule P T J hL2` is closed in `Lp ℝ 2 P`, then every centered `L²`
martingale decomposes as `J h + M_orth` with `M_orth` orthogonal in `L²(P)` at `T` to all `J k`. -/
theorem hasKunitaWatanabeDecomposition_of_isClosed
    (hJ : ∀ h : L, IsCenteredL2Martingale ℱ P t₀ (J h))
    (hclosed : IsClosed
      (terminalStochasticIntegralSubmodule P T J (fun h ↦ (hJ h).1.2 T) : Set (Lp ℝ 2 P))) :
    HasKunitaWatanabeDecomposition ℱ P t₀ T J := by
  let hL2 : ∀ h : L, MemLp (J h T) 2 P := fun h ↦ (hJ h).1.2 T
  let K : Submodule ℝ (Lp ℝ 2 P) := terminalStochasticIntegralSubmodule P T J hL2
  have : CompleteSpace K := hclosed.completeSpace_coe
  intro N hN
  let x : Lp ℝ 2 P := (hN.1.2 T).toLp (N T)
  obtain ⟨h, hh⟩ :=
    (mem_terminalStochasticIntegralSubmodule_iff (hL2 := hL2)).mp (K.starProjection_apply_mem x)
  let M_orth : ℝ → Ω → ℝ := N - J h
  have hM_cent : IsCenteredL2Martingale ℱ P t₀ M_orth := hN.sub (hJ h)
  refine ⟨h, M_orth, hM_cent, fun t _ ↦ .of_forall fun ω ↦ by simp [M_orth], fun k ↦ ?_⟩
  rw [martingaleL2Inner_eq_L2_inner (hL2 k) (hM_cent.1.2 T)]
  have hM_toLp : (hM_cent.1.2 T).toLp (M_orth T) = x - K.starProjection x := by
    rw [← hh]; ext1
    filter_upwards [(hM_cent.1.2 T).coeFn_toLp, Lp.coeFn_sub x ((hL2 h).toLp (J h T)),
      (hN.1.2 T).coeFn_toLp, (hL2 h).coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]; rfl
  rw [hM_toLp, real_inner_comm]
  exact K.starProjection_inner_eq_zero x ((hL2 k).toLp (J k T))
    ((mem_terminalStochasticIntegralSubmodule_iff (hL2 := hL2)).mpr ⟨k, rfl⟩)

/-- **Uniqueness of the Kunita--Watanabe decomposition**: any two orthogonal decompositions
`J h₁ + M₁` and `J h₂ + M₂` of `N` on `[t₀, T]` satisfy `J h₁ t =ᵐ[P] J h₂ t` and
`M₁ t =ᵐ[P] M₂ t` for every `t ∈ [t₀, T]`. -/
theorem HasKunitaWatanabeDecomposition.ae_eq_unique
    (ht₀ : t₀ ≤ T) (hJ : ∀ h : L, IsCenteredL2Martingale ℱ P t₀ (J h))
    {N M₁ M₂ : ℝ → Ω → ℝ} {h₁ h₂ : L} (hM₁ : IsCenteredL2Martingale ℱ P t₀ M₁)
    (hM₂ : IsCenteredL2Martingale ℱ P t₀ M₂)
    (hdec₁ : ∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] J h₁ t + M₁ t)
    (hdec₂ : ∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] J h₂ t + M₂ t)
    (horth₁ : ∀ k : L, martingaleL2Inner P T (J k) M₁ = 0)
    (horth₂ : ∀ k : L, martingaleL2Inner P T (J k) M₂ = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) : J h₁ t =ᵐ[P] J h₂ t ∧ M₁ t =ᵐ[P] M₂ t := by
  have hT_eq : J (h₁ - h₂) T =ᵐ[P] (M₂ - M₁) T := by
    filter_upwards [hdec₁ T ⟨ht₀, le_rfl⟩, hdec₂ T ⟨ht₀, le_rfl⟩] with ω ha hb
    simp only [map_sub, Pi.sub_apply, Pi.add_apply] at ha hb ⊢; linarith
  have hnorm0 : martingaleL2NormSq P T (J (h₁ - h₂)) = 0 := by
    rw [← martingaleL2Inner_self, martingaleL2Inner_apply]
    have hswap : ∫ ω, inner ℝ (J (h₁ - h₂) T ω) (J (h₁ - h₂) T ω) ∂P =
        martingaleL2Inner P T (J (h₁ - h₂)) (M₂ - M₁) := by
      rw [martingaleL2Inner_apply]
      exact integral_congr_ae (hT_eq.mono fun _ hω ↦ by dsimp only; rw [hω])
    rw [hswap, martingaleL2Inner_sub_right ((hJ (h₁ - h₂)).1.2 T) (hM₂.1.2 T) (hM₁.1.2 T),
      horth₂ (h₁ - h₂), horth₁ (h₁ - h₂), sub_self]
  rw [map_sub] at hnorm0
  have hJeq := ((hJ h₁).1).ae_eq_of_normSq_sub_eq_zero ((hJ h₂).1) hnorm0 ht.2
  refine ⟨hJeq, ?_⟩
  filter_upwards [hdec₁ t ht, hdec₂ t ht, hJeq] with ω ha hb hc
  simp only [Pi.add_apply] at ha hb; linarith

/-- **Pythagorean energy identity** for a Kunita--Watanabe decomposition `N = J h + M_orth` at
horizon `T ≥ t₀`. -/
theorem martingaleL2NormSq_eq_add_of_kunitaWatanabe
    (ht₀ : t₀ ≤ T) {N M_orth : ℝ → Ω → ℝ} {h : L}
    (hJh : MemLp (J h T) 2 P) (hM : MemLp (M_orth T) 2 P)
    (hdec : ∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] J h t + M_orth t)
    (horth : martingaleL2Inner P T (J h) M_orth = 0) :
    martingaleL2NormSq P T N =
      martingaleL2NormSq P T (J h) + martingaleL2NormSq P T M_orth := by
  have hcongr : martingaleL2NormSq P T N = martingaleL2NormSq P T (J h + M_orth) := by
    simp only [martingaleL2NormSq_apply]
    exact integral_congr_ae <| (hdec T ⟨ht₀, le_rfl⟩).mono fun _ hω ↦ by
      dsimp only; simp [hω]
  rw [hcongr, martingaleL2NormSq_add hJh hM, horth, mul_zero, add_zero]

/-- **Four-way `List.TFAE` characterization of `HasPredictableRepresentation`**: on a probability
space with `t₀ ≤ T`, `IsVectorStochasticIntegral`, `IsInitialSigmaTrivial`, and closed terminal
submodule in `Lp ℝ 2 P`, the following are equivalent:
1. `HasPredictableRepresentation ℱ P t₀ T S ν C toProc J`;
2. every centered `L²` martingale at `t₀` is represented `P`-a.e. on `[t₀, T]` by `J h`;
3. every centered `L²` martingale orthogonal in `L²(P)` at `T` to all `J k` vanishes `P`-a.e. on
   `[t₀, T]`;
4. every `H ∈ centeredL2Set (ℱ T) P` orthogonal in `L²(P)` to all `J k T` vanishes `P`-a.e. -/
theorem tfae_hasPredictableRepresentation {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {S : ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
    {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)}
    (ht₀ : t₀ ≤ T) (hJ : IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J)
    (h0 : IsInitialSigmaTrivial (ℱ t₀) P)
    (hclosed : IsClosed
      (terminalStochasticIntegralSubmodule P T J (fun h ↦ (hJ.1 h).1.2 T) : Set (Lp ℝ 2 P))) :
    List.TFAE
      [HasPredictableRepresentation ℱ P t₀ T S ν C toProc J,
       ∀ M : ℝ → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ M →
         ∃ h : L, ∀ t ∈ Set.Icc t₀ T, M t =ᵐ[P] J h t,
       ∀ N : ℝ → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ N →
         (∀ k : L, martingaleL2Inner P T (J k) N = 0) →
         ∀ t ∈ Set.Icc t₀ T, N t =ᵐ[P] 0,
       ∀ H : Ω → ℝ, H ∈ centeredL2Set (ℱ T) P →
         (∀ k : L, ∫ ω, J k T ω * H ω ∂P = 0) → H =ᵐ[P] 0] := by
  have hcond : ∀ H ∈ centeredL2Set (ℱ T) P,
      IsCenteredL2Martingale ℱ P t₀ (fun t ↦ P[H | ℱ t]) := fun H hH ↦ by
    refine ⟨⟨martingale_condExp H ℱ P, fun t ↦ hH.2.1.condExp one_le_two⟩, ?_⟩
    refine (h0.condExp_ae_eq_integral (ℱ.le t₀) H).trans ?_
    rw [hH.2.2]; exact EventuallyEq.rfl
  tfae_have 1 → 2 := fun hPRP _ hM ↦ hPRP.exists_centered_martingale_ae_eq ht₀ hM
  tfae_have 2 → 3 := fun h2 N hN horth t ht ↦ by
    obtain ⟨h, hh⟩ := h2 N hN
    have hnorm0 : martingaleL2NormSq P T N = 0 := by
      rw [← martingaleL2Inner_self, martingaleL2Inner_apply]
      have hswap : ∫ ω, inner ℝ (N T ω) (N T ω) ∂P = martingaleL2Inner P T (J h) N := by
        rw [martingaleL2Inner_apply]
        exact integral_congr_ae <| (hh T ⟨ht₀, le_rfl⟩).mono fun _ hω ↦ by
          dsimp only; rw [hω]
      rw [hswap, horth h]
    have hzero : martingaleL2NormSq P T (N - 0) = 0 := by simpa only [sub_zero] using hnorm0
    exact hN.1.ae_eq_of_normSq_sub_eq_zero (isL2Martingale_zero ℱ P) hzero ht.2
  tfae_have 3 → 4 := fun h3 H hH horth ↦ by
    have hceT : P[H | ℱ T] = H :=
      condExp_of_stronglyMeasurable (ℱ.le T) hH.1 (hH.2.1.integrable one_le_two)
    have hvan := h3 (fun t ↦ P[H | ℱ t]) (hcond H hH) (fun k ↦ by
      simpa only [martingaleL2Inner_apply, hceT, RCLike.inner_apply, conj_trivial, mul_comm] using
        horth k) T ⟨ht₀, le_rfl⟩
    rwa [hceT] at hvan
  tfae_have 4 → 1 := fun h4 ↦ by
    rw [hasPredictableRepresentation_iff_centeredL2Set_subset]
    refine ⟨hJ, h0, fun H hH ↦ ?_⟩
    obtain ⟨h, M_orth, hM, hdec, horth⟩ :=
      hasKunitaWatanabeDecomposition_of_isClosed hJ.1 hclosed (fun t ↦ P[H | ℱ t]) (hcond H hH)
    have hMT_mem : M_orth T ∈ centeredL2Set (ℱ T) P :=
      ⟨hM.1.1.stronglyMeasurable T, hM.1.2 T, hM.integral_eq_zero ht₀⟩
    have hMT0 : M_orth T =ᵐ[P] 0 := h4 (M_orth T) hMT_mem fun k ↦ by
      simpa only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth k
    have hceT : P[H | ℱ T] = H :=
      condExp_of_stronglyMeasurable (ℱ.le T) hH.1 (hH.2.1.integrable one_le_two)
    refine ⟨h, ?_⟩
    filter_upwards [hdec T ⟨ht₀, le_rfl⟩, hMT0] with ω h1 h2
    simp only [hceT, Pi.add_apply, Pi.zero_apply] at h1 h2; linarith
  tfae_finish

end KunitaWatanabeAndTFAE

/-! ### Measure-agreement transfer and driver congruence -/

section MeasureAgreementTransfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma trim_eq_of_measure_eq {m : MeasurableSpace Ω} {P Q : @Measure Ω mΩ}
    (hm : m ≤ mΩ) (heq : ∀ A, MeasurableSet[m] A → Q A = P A) : Q.trim hm = P.trim hm :=
  @Measure.ext Ω m _ _ fun A hA ↦ by
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, heq A hA]

private lemma memLp_of_measure_eq {m : MeasurableSpace Ω} {P Q : @Measure Ω mΩ}
    (hm : m ≤ mΩ) (heq : ∀ A, MeasurableSet[m] A → Q A = P A) {E : Type*}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℝ≥0∞} (hf_sm : StronglyMeasurable[m] f)
    (hf : MemLp f p P) : MemLp f p Q := by
  rw [MemLp, ← eLpNorm_trim hm hf_sm, trim_eq_of_measure_eq hm heq, eLpNorm_trim hm hf_sm]
  exact hf

private lemma ae_eq_of_measure_eq {m : MeasurableSpace Ω} {P Q : @Measure Ω mΩ}
    (heq : ∀ A, MeasurableSet[m] A → Q A = P A) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) (h : f =ᵐ[P] g) :
    f =ᵐ[Q] g := by
  have hset : MeasurableSet[m] {ω | f ω ≠ g ω} :=
    (measurableSet_eq_fun hf.measurable hg.measurable).compl
  exact ae_iff.mpr ((heq _ hset).trans (ae_iff.mp h))

private lemma integral_eq_of_measure_eq {m : MeasurableSpace Ω} {P Q : @Measure Ω mΩ}
    (hm : m ≤ mΩ) (heq : ∀ A, MeasurableSet[m] A → Q A = P A) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) : ∫ ω, f ω ∂Q = ∫ ω, f ω ∂P := by
  rw [integral_trim hm hf, trim_eq_of_measure_eq hm heq, ← integral_trim hm hf]

/-- **Transfer of `IsL2Martingale` under filtration-wise measure agreement**: if `Q` agrees with `P`
on every `ℱ t`, then every `(ℱ, P)`-`L²` martingale is an `(ℱ, Q)`-`L²` martingale. -/
theorem IsL2Martingale.of_measure_eq_on_filtration {I E : Type*} [Preorder I]
    {P Q : Measure Ω} {ℱ : Filtration I mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {M : I → Ω → E} (hM : IsL2Martingale ℱ P M)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) : IsL2Martingale ℱ Q M :=
  ⟨hM.1.of_measure_eq_on_filtration heq,
    fun t ↦ memLp_of_measure_eq (ℱ.le t) (heq t) (hM.1.stronglyMeasurable t) (hM.2 t)⟩

/-- **Transfer of `IsCenteredL2Martingale` under filtration-wise measure agreement**. -/
theorem IsCenteredL2Martingale.of_measure_eq_on_filtration {I : Type*} [Preorder I]
    {P Q : Measure Ω} {ℱ : Filtration I mΩ}
    [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {t₀ : I} {M : I → Ω → ℝ} (hM : IsCenteredL2Martingale ℱ P t₀ M)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) : IsCenteredL2Martingale ℱ Q t₀ M :=
  ⟨hM.1.of_measure_eq_on_filtration heq,
    ae_eq_of_measure_eq (heq t₀) (hM.1.1.stronglyMeasurable t₀)
      (stronglyMeasurable_const : StronglyMeasurable[ℱ t₀] (0 : Ω → ℝ)) hM.2⟩

/-- **Transfer of `IsStronglyOrthogonalMartingales` under filtration-wise measure agreement**. -/
theorem IsStronglyOrthogonalMartingales.of_measure_eq_on_filtration {I : Type*} [Preorder I]
    {P Q : Measure Ω} {ℱ : Filtration I mΩ}
    [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {t₀ : I} {M N : I → Ω → ℝ} (hMN : IsStronglyOrthogonalMartingales ℱ P t₀ M N)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) :
    IsStronglyOrthogonalMartingales ℱ Q t₀ M N :=
  ⟨hMN.1.of_measure_eq_on_filtration heq, hMN.2.1.of_measure_eq_on_filtration heq,
    hMN.2.2.of_measure_eq_on_filtration heq⟩

section VectorTransfer

variable {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℝ L]
  {ℱ : Filtration ℝ mΩ} {P Q : Measure Ω} {t₀ T : ℝ}
  {S : ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
  {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- **Transfer of `IsVectorStochasticIntegral` under filtration-wise measure agreement**. -/
theorem IsVectorStochasticIntegral.of_measure_eq_on_filtration
    [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    (hJ : IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J)
    (hS_adp : ∀ i, StronglyAdapted ℱ (S i))
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A)
    (hvec : ∀ h k : L,
      vectorL2Inner Q t₀ T ν C (toProc h) (toProc k) =
        vectorL2Inner P t₀ T ν C (toProc h) (toProc k)) :
    IsVectorStochasticIntegral ℱ Q t₀ T S ν C toProc J := by
  refine ⟨fun h ↦ (hJ.1 h).of_measure_eq_on_filtration heq, hJ.2.1,
    fun h ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨MSeq, hMSeq, hlim⟩ := hJ.2.2.1 h
    refine ⟨MSeq, hMSeq, fun t ↦ ?_⟩
    have hnorm_eq : ∀ k, martingaleL2NormSq Q t (MSeq k - J h) =
        martingaleL2NormSq P t (MSeq k - J h) := fun k ↦ by
      obtain ⟨n, a, b, H, _, hab, hH_sm, _, hEq⟩ := hMSeq k
      have hMk_sm : StronglyMeasurable[ℱ t] (MSeq k t) := by
        rw [hEq, show elementaryVectorStochasticIntegral a b H S t = fun ω ↦
            ∑ m : Fin n, ∑ i : ι, elementaryStepIntegral (a m) (b m) (H m i) (S i) t ω by
          ext ω; simp [elementaryVectorStochasticIntegral_apply]]
        refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun m _ ↦
          Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset ι) fun i _ ↦ ?_
        by_cases hta : t ≤ a m
        · rw [show elementaryStepIntegral (a m) (b m) (H m i) (S i) t = 0 from
            funext fun ω ↦ elementaryStepIntegral_eq_zero_of_le (hab m) hta _ _ ω]
          exact stronglyMeasurable_const
        · exact ((hH_sm m i).mono (ℱ.mono (le_of_not_ge hta))).mul
            (((hS_adp i (min t (b m))).mono (ℱ.mono (min_le_left t (b m)))).sub
              ((hS_adp i (min t (a m))).mono (ℱ.mono (min_le_left t (a m)))))
      have hsq_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖(MSeq k - J h) t ω‖ ^ 2) :=
        ((hMk_sm.sub ((hJ.1 h).1.1.stronglyMeasurable t)).norm).pow 2
      exact integral_eq_of_measure_eq (ℱ.le t) (heq t) hsq_sm
    simpa only [hnorm_eq] using hlim t
  · have hinner_sm : StronglyMeasurable[ℱ T] (fun ω ↦ inner ℝ (J h T ω) (J k T ω)) := by
      have hmul : StronglyMeasurable[ℱ T] (fun ω ↦ J k T ω * J h T ω) :=
        ((hJ.1 k).1.1.stronglyMeasurable T).mul ((hJ.1 h).1.1.stronglyMeasurable T)
      simpa only [RCLike.inner_apply, conj_trivial] using hmul
    rw [martingaleL2Inner_apply, integral_eq_of_measure_eq (ℱ.le T) (heq T) hinner_sm,
      ← martingaleL2Inner_apply, hJ.2.2.2 h k, ← hvec h k]

/-- **Transfer of `HasPredictableRepresentation` under filtration-wise measure agreement**. -/
theorem HasPredictableRepresentation.of_measure_eq_on_filtration
    [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J)
    (hS_adp : ∀ i, StronglyAdapted ℱ (S i))
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A)
    (hvec : ∀ h k : L,
      vectorL2Inner Q t₀ T ν C (toProc h) (toProc k) =
        vectorL2Inner P t₀ T ν C (toProc h) (toProc k)) :
    HasPredictableRepresentation ℱ Q t₀ T S ν C toProc J := by
  refine ⟨hPRP.1.of_measure_eq_on_filtration hS_adp heq hvec,
    hPRP.2.1.of_measure_eq (heq t₀), fun H hH_sm hH_L2Q ↦ ?_⟩
  have heq_symm : ∀ A, MeasurableSet[ℱ T] A → P A = Q A := fun A hA ↦ (heq T A hA).symm
  have hH_L2P : MemLp H 2 P := memLp_of_measure_eq (ℱ.le T) heq_symm hH_sm hH_L2Q
  obtain ⟨h, hh⟩ := hPRP.2.2 H hH_sm hH_L2P
  have hint_eq : ∫ x, H x ∂Q = ∫ x, H x ∂P :=
    integral_eq_of_measure_eq (ℱ.le T) (heq T) hH_sm
  rw [hint_eq]
  exact ⟨h, ae_eq_of_measure_eq (heq T) (hH_sm.sub stronglyMeasurable_const)
    ((hPRP.1.1 h).1.1.stronglyMeasurable T) hh⟩

/-- **Driver congruence for PRP**: if `J` satisfies PRP and `J'` is a vector stochastic integral
whose terminal values cover all `P`-a.e. terminal values of `J`, then `J'` also satisfies PRP. -/
theorem HasPredictableRepresentation.congr_driver_ae {ι' L' : Type*}
    [Fintype ι'] [AddCommGroup L'] [Module ℝ L']
    {S' : ι' → ℝ → Ω → ℝ} {ν' : Ω → Measure ℝ} {C' : ℝ → Ω → Matrix ι' ι' ℝ}
    {toProc' : L' →ₗ[ℝ] (ℝ → Ω → ι' → ℝ)} {J' : L' →ₗ[ℝ] (ℝ → Ω → ℝ)}
    (hPRP : HasPredictableRepresentation ℱ P t₀ T S ν C toProc J)
    (hJ' : IsVectorStochasticIntegral ℱ P t₀ T S' ν' C' toProc' J')
    (hcover : ∀ h : L, ∃ h' : L', J h T =ᵐ[P] J' h' T) :
    HasPredictableRepresentation ℱ P t₀ T S' ν' C' toProc' J' := by
  refine ⟨hJ', hPRP.2.1, fun H hH_sm hH_L2 ↦ ?_⟩
  obtain ⟨h, hh⟩ := hPRP.2.2 H hH_sm hH_L2
  obtain ⟨h', hh'⟩ := hcover h
  exact ⟨h', hh.trans hh'⟩

end VectorTransfer

end MeasureAgreementTransfer

/-! ### Multi-block and three-block orthogonal martingale decompositions under PRP -/

section MultiBlockPRP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section TripleDecomp

variable {ι₁ ι₂ ι₃ L₁ L₂ L₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  [AddCommGroup L₁] [Module ℝ L₁] [AddCommGroup L₂] [Module ℝ L₂]
  [AddCommGroup L₃] [Module ℝ L₃]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
  {S₁ : ι₁ → ℝ → Ω → ℝ} {S₂ : ι₂ → ℝ → Ω → ℝ} {S₃ : ι₃ → ℝ → Ω → ℝ}
  {ν₁ ν₂ ν₃ : Ω → Measure ℝ}
  {C₁ : ℝ → Ω → Matrix ι₁ ι₁ ℝ} {C₂ : ℝ → Ω → Matrix ι₂ ι₂ ℝ}
  {C₃ : ℝ → Ω → Matrix ι₃ ι₃ ℝ}
  {toProc₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ι₁ → ℝ)} {toProc₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ι₂ → ℝ)}
  {toProc₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ι₃ → ℝ)}
  {J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- **Three-block martingale representation existence**: if `J₁, J₂, J₃` are vector stochastic
integrals on `[t₀, T]` (`t₀ ≤ T`), `ℱ t₀` is `P`-trivial, and `tripleLinearMap J₁ J₂ J₃`
represents every centered `L²(ℱ T, P)` variable, then every `L²` martingale `W` decomposes
`P`-a.e. on `[t₀, T]` as `W t₀ + J₁ h₁ + J₂ h₂ + J₃ h₃`. -/
theorem exists_triple_martingale_decomp [IsProbabilityMeasure P] (ht₀ : t₀ ≤ T)
    (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
    (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
    (hJ₃ : IsVectorStochasticIntegral ℱ P t₀ T S₃ ν₃ C₃ toProc₃ J₃)
    (h0 : IsInitialSigmaTrivial (ℱ t₀) P)
    (hrepr : ∀ H : Ω → ℝ, StronglyMeasurable[ℱ T] H → MemLp H 2 P →
      ∃ h : L₁ × L₂ × L₃,
        (fun ω ↦ H ω - ∫ x, H x ∂P) =ᵐ[P] tripleLinearMap J₁ J₂ J₃ h T)
    {W : ℝ → Ω → ℝ} (hW : IsL2Martingale ℱ P W) :
    ∃ (h₁ : L₁) (h₂ : L₂) (h₃ : L₃), ∀ t ∈ Set.Icc t₀ T,
      W t =ᵐ[P] fun ω ↦ W t₀ ω + J₁ h₁ t ω + J₂ h₂ t ω + J₃ h₃ t ω := by
  let c : ℝ := ∫ x, W t₀ x ∂P
  have hW0_ae : W t₀ =ᵐ[P] fun _ ↦ c :=
    h0.ae_eq_integral (ℱ.le t₀) (hW.1.stronglyMeasurable t₀)
  have hmean : ∫ x, W T x ∂P = c := (hW.integral_eq ht₀).symm
  obtain ⟨⟨h₁, h₂, h₃⟩, hh⟩ := hrepr (W T) (hW.1.stronglyMeasurable T) (hW.2 T)
  have hJsum : IsL2Martingale ℱ P (tripleLinearMap J₁ J₂ J₃ (h₁, h₂, h₃)) :=
    ((hJ₁.1 h₁).1.add (hJ₂.1 h₂).1).add (hJ₃.1 h₃).1
  have hWsub : IsL2Martingale ℱ P (fun t ω ↦ W t ω - c) :=
    hW.sub (isL2Martingale_const ℱ P c)
  have hT : (fun ω ↦ W T ω - c) =ᵐ[P] tripleLinearMap J₁ J₂ J₃ (h₁, h₂, h₃) T := by
    simpa only [hmean] using hh
  refine ⟨h₁, h₂, h₃, fun t ht ↦ ?_⟩
  have hsub_t :
      (fun ω ↦ W t ω - c) =ᵐ[P] tripleLinearMap J₁ J₂ J₃ (h₁, h₂, h₃) t :=
    (hWsub.1.condExp_ae_eq ht.2).symm.trans
      ((condExp_congr_ae hT).trans (hJsum.1.condExp_ae_eq ht.2))
  filter_upwards [hsub_t, hW0_ae] with ω hω h0ω
  simp only [tripleLinearMap_apply, Pi.add_apply] at hω; linarith

/-- **Three-block martingale representation uniqueness**: under pairwise mutual strong
orthogonality of `S₁, S₂, S₃`, any two three-block decompositions of `W` agreeing `P`-a.e. at
`T ≥ t₀` have all three blocks agreeing `P`-a.e. at every `t ≤ T`. -/
theorem unique_triple_martingale_decomp [SigmaFiniteFiltration P ℱ] (ht₀ : t₀ ≤ T)
    (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
    (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
    (hJ₃ : IsVectorStochasticIntegral ℱ P t₀ T S₃ ν₃ C₃ toProc₃ J₃)
    (h12 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₂)
    (h13 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₃)
    (h23 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₂ S₃)
    {W : ℝ → Ω → ℝ} {h₁ h₁' : L₁} {h₂ h₂' : L₂} {h₃ h₃' : L₃}
    (hdec : W T =ᵐ[P] fun ω ↦ W t₀ ω + J₁ h₁ T ω + J₂ h₂ T ω + J₃ h₃ T ω)
    (hdec' : W T =ᵐ[P] fun ω ↦ W t₀ ω + J₁ h₁' T ω + J₂ h₂' T ω + J₃ h₃' T ω)
    {t : ℝ} (ht : t ≤ T) :
    J₁ h₁ t =ᵐ[P] J₁ h₁' t ∧ J₂ h₂ t =ᵐ[P] J₂ h₂' t ∧ J₃ h₃ t =ᵐ[P] J₃ h₃' t := by
  have heq :
      (J₁ h₁ + J₂ h₂ + J₃ h₃) T =ᵐ[P] (J₁ h₁' + J₂ h₂' + J₃ h₃') T := by
    filter_upwards [hdec, hdec'] with ω hω hω'
    simp only [Pi.add_apply]; linarith
  exact ae_eq_of_triple_sum_ae_eq ht₀ hJ₁ hJ₂ hJ₃ h12 h13 h23 heq ht

end TripleDecomp

section FamilyDecomp

variable {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
  {L : κ → Type*} [∀ k, AddCommGroup (L k)] [∀ k, Module ℝ (L k)]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
  {S : ∀ k, ι k → ℝ → Ω → ℝ} {ν : κ → Ω → Measure ℝ}
  {C : ∀ k, ℝ → Ω → Matrix (ι k) (ι k) ℝ}
  {toProc : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ι k → ℝ)} {J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- **Finite-family martingale representation existence**: if `(J k)_{k ∈ κ}` is a finite family
of vector stochastic integrals on `[t₀, T]` (`t₀ ≤ T`), `ℱ t₀` is `P`-trivial, and
`familySumLinearMap J` represents every centered `L²(ℱ T, P)` variable, then every `L²`
martingale `W` decomposes `P`-a.e. on `[t₀, T]` as `W t₀ + ∑ k, J k (h k)`. -/
theorem exists_family_martingale_decomp [IsProbabilityMeasure P] (ht₀ : t₀ ≤ T)
    (hJ : ∀ k, IsVectorStochasticIntegral ℱ P t₀ T (S k) (ν k) (C k) (toProc k) (J k))
    (h0 : IsInitialSigmaTrivial (ℱ t₀) P)
    (hrepr : ∀ H : Ω → ℝ, StronglyMeasurable[ℱ T] H → MemLp H 2 P →
      ∃ h : ∀ k, L k, (fun ω ↦ H ω - ∫ x, H x ∂P) =ᵐ[P] familySumLinearMap J h T)
    {W : ℝ → Ω → ℝ} (hW : IsL2Martingale ℱ P W) :
    ∃ h : ∀ k, L k, ∀ t ∈ Set.Icc t₀ T,
      W t =ᵐ[P] fun ω ↦ W t₀ ω + ∑ k : κ, J k (h k) t ω := by
  let c : ℝ := ∫ x, W t₀ x ∂P
  have hW0_ae : W t₀ =ᵐ[P] fun _ ↦ c :=
    h0.ae_eq_integral (ℱ.le t₀) (hW.1.stronglyMeasurable t₀)
  have hmean : ∫ x, W T x ∂P = c := (hW.integral_eq ht₀).symm
  obtain ⟨h, hh⟩ := hrepr (W T) (hW.1.stronglyMeasurable T) (hW.2 T)
  have hJsum : IsL2Martingale ℱ P (familySumLinearMap J h) := by
    rw [familySumLinearMap_apply]; classical
    refine Finset.induction_on (s := (Finset.univ : Finset κ)) (isL2Martingale_zero ℱ P) ?_
    intro a s ha ih; rw [Finset.sum_insert ha]; exact ((hJ a).1 (h a)).1.add ih
  have hWsub : IsL2Martingale ℱ P (fun t ω ↦ W t ω - c) :=
    hW.sub (isL2Martingale_const ℱ P c)
  have hT : (fun ω ↦ W T ω - c) =ᵐ[P] familySumLinearMap J h T := by
    simpa only [hmean] using hh
  refine ⟨h, fun t ht ↦ ?_⟩
  have hsub_t : (fun ω ↦ W t ω - c) =ᵐ[P] familySumLinearMap J h t :=
    (hWsub.1.condExp_ae_eq ht.2).symm.trans
      ((condExp_congr_ae hT).trans (hJsum.1.condExp_ae_eq ht.2))
  filter_upwards [hsub_t, hW0_ae] with ω hω h0ω
  simp only [familySumLinearMap_apply, Finset.sum_apply] at hω; linarith

/-- **Finite-family martingale representation uniqueness**: under pairwise mutual strong
orthogonality of `(S k)_{k ∈ κ}`, any two block decompositions of `W` agreeing `P`-a.e. at
`T ≥ t₀` have every block `J k (h k) t =ᵐ[P] J k (h' k) t` for all `t ≤ T`. -/
theorem unique_family_martingale_decomp [SigmaFiniteFiltration P ℱ] (ht₀ : t₀ ≤ T)
    (hJ : ∀ k, IsVectorStochasticIntegral ℱ P t₀ T (S k) (ν k) (C k) (toProc k) (J k))
    (hS : Pairwise fun k₁ k₂ ↦ AreMutuallyStronglyOrthogonal ℱ P t₀ (S k₁) (S k₂))
    {W : ℝ → Ω → ℝ} {h h' : ∀ k, L k}
    (hdec : W T =ᵐ[P] fun ω ↦ W t₀ ω + ∑ k : κ, J k (h k) T ω)
    (hdec' : W T =ᵐ[P] fun ω ↦ W t₀ ω + ∑ k : κ, J k (h' k) T ω)
    (k : κ) {t : ℝ} (ht : t ≤ T) : J k (h k) t =ᵐ[P] J k (h' k) t := by
  have heq : familySumLinearMap J h T =ᵐ[P] familySumLinearMap J h' T := by
    filter_upwards [hdec, hdec'] with ω hω hω'
    simp only [familySumLinearMap_apply, Finset.sum_apply]; linarith
  exact ae_eq_of_familySum_ae_eq ht₀ hJ hS heq k ht

end FamilyDecomp

end MultiBlockPRP

/-! ### Non-vacuity and non-tautology witnesses on `[Nontrivial]` probability spaces -/

section Witnesses

private noncomputable abbrev reprCoinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private def boolRealFiltration : Filtration ℝ (inferInstance : MeasurableSpace Bool) where
  seq t := if t < 1 then ⊥ else inferInstance
  mono' _ _ hst := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | linarith
  le' _ := by split_ifs; exacts [bot_le, le_rfl]

private def boolRealWalk (t : ℝ) (ω : Bool) : ℝ :=
  if t < 1 then 0 else if ω then 1 else -1

private lemma isCenteredL2Martingale_boolRealWalk :
    IsCenteredL2Martingale boolRealFiltration reprCoinProb 0 boolRealWalk := by
  have hadp : StronglyAdapted boolRealFiltration boolRealWalk := fun t ↦ by
    by_cases ht : t < 1
    · rw [show boolRealFiltration t = ⊥ from ite_eq_left ht,
        show boolRealWalk t = 0 from funext fun ω ↦ by simp [boolRealWalk, ht]]
      exact stronglyMeasurable_const
    · rw [show boolRealFiltration t = (inferInstance : MeasurableSpace Bool) from ite_eq_right ht]
      exact Measurable.of_discrete.stronglyMeasurable
  have hmg : Martingale boolRealWalk boolRealFiltration reprCoinProb := by
    rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
    intro s t hst A hA
    by_cases hs : s < 1
    · rw [show boolRealFiltration s = ⊥ from ite_eq_left hs] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, boolRealWalk, hs, ↓reduceIte, integral_zero]
        by_cases ht : t < 1
        · simp [ht]
        · simp only [ht, ↓reduceIte, ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]
          norm_num
    · have ht : ¬ t < 1 := not_lt.mpr ((le_of_not_gt hs).trans hst)
      simp only [boolRealWalk, hs, ht, ↓reduceIte]
  refine ⟨⟨hmg, fun t ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by dsimp only [boolRealWalk]; split_ifs <;> norm_num)⟩,
    .of_forall fun _ ↦ by simp [boolRealWalk]⟩

private def boolWalkIntegral : ℝ →ₗ[ℝ] (ℝ → Bool → ℝ) where
  toFun c t ω := c * boolRealWalk t ω
  map_add' _ _ := by ext t ω; simp [add_mul]
  map_smul' _ _ := by ext t ω; simp [smul_eq_mul, mul_assoc]

private def boolToProc : ℝ →ₗ[ℝ] (ℝ → Bool → Fin 1 → ℝ) where
  toFun c _ _ _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Non-vacuity witness on `Bool`**: on the fair-coin probability space with 1-step filtration
and walk `M t ω = if t < 1 then 0 else if ω then 1 else -1`, the scalar stochastic integral
satisfies `HasPredictableRepresentation` and `P ∈ equivMartingaleMeasures`. -/
theorem exists_hasPredictableRepresentation_bool :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool))
      (S : Fin 1 → ℝ → Bool → ℝ) (C : ℝ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (toProc : ℝ →ₗ[ℝ] (ℝ → Bool → Fin 1 → ℝ))
      (J : ℝ →ₗ[ℝ] (ℝ → Bool → ℝ)),
      Nontrivial Bool ∧ IsProbabilityMeasure P ∧
      P ∈ equivMartingaleMeasures ℱ P S ∧
      HasPredictableRepresentation ℱ P 0 1 S (fun _ ↦ volume) C toProc J := by
  have hJ : IsVectorStochasticIntegral boolRealFiltration reprCoinProb 0 1
      (fun _ : Fin 1 ↦ boolRealWalk) (fun _ ↦ volume)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) boolToProc boolWalkIntegral := by
    refine ⟨fun c ↦ isCenteredL2Martingale_boolRealWalk.smul c,
      fun c ↦ funext fun _ ↦ by simp [boolWalkIntegral, boolRealWalk], fun c ↦ ?_,
      fun c₁ c₂ ↦ ?_⟩
    · refine IsElementaryVectorIntegral.isApproximableByElementary
        ⟨1, fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ), fun _ _ _ ↦ c, fun _ ↦ le_rfl,
          fun _ ↦ zero_le_one, fun _ _ ↦ stronglyMeasurable_const,
          fun _ _ ↦ ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩
      ext t ω
      simp only [boolWalkIntegral, LinearMap.coe_mk, AddHom.coe_mk,
        elementaryVectorStochasticIntegral_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [show boolRealWalk (min t 0) ω = 0 by
          simp [boolRealWalk, (min_le_right t 0).trans_lt zero_lt_one],
        show boolRealWalk (min t 1) ω = boolRealWalk t ω by
          by_cases ht : t < 1
          · simp [boolRealWalk, ht, (min_le_left t 1).trans_lt ht]
          · simp [boolRealWalk, ht, min_eq_right (le_of_not_gt ht)], sub_zero]
    · simp only [martingaleL2Inner_apply, vectorL2Inner_apply, boolWalkIntegral, boolToProc,
        LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
        covMatrixBilinearForm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, one_mul, Measure.real, ENNReal.toReal_one, smul_eq_mul,
        integral_const, measure_univ, boolRealWalk, lt_self_iff_false, ↓reduceIte,
        ProbabilityTheory.integral_bernoulliMeasure]
      norm_num; ring
  have h0 : IsInitialSigmaTrivial (boolRealFiltration 0) reprCoinProb := by
    rw [show boolRealFiltration 0 = ⊥ from ite_eq_left zero_lt_one]
    exact isInitialSigmaTrivial_bot reprCoinProb
  refine ⟨reprCoinProb, boolRealFiltration, fun _ ↦ boolRealWalk,
    fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), boolToProc, boolWalkIntegral,
    inferInstance, inferInstance,
    ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
      fun _ ↦ isCenteredL2Martingale_boolRealWalk.1.1⟩,
    hJ, h0, fun H _ _ ↦ ?_⟩
  refine ⟨(H true - H false) / 2, .of_forall fun ω ↦ ?_⟩
  simp only [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, boolWalkIntegral,
    LinearMap.coe_mk, AddHom.coe_mk, boolRealWalk, lt_self_iff_false, ↓reduceIte]
  cases ω <;> norm_num <;> ring

private noncomputable abbrev reprTwoCoinP : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ reprCoinProb

private def reprTwoCoinFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t < 1 then ⊥ else inferInstance
  mono' _ _ hst := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | linarith
  le' _ := by split_ifs; exacts [bot_le, le_rfl]

private def reprTwoCoinWalk (i : Fin 2) (t : ℝ) (ω : Fin 2 → Bool) : ℝ :=
  if t < 1 then 0 else if ω i then 1 else -1

private lemma integral_reprTwoCoinP (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂reprTwoCoinP = (1 / 4 : ℝ) *
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  have hcomp := ((measurePreserving_finTwoArrow reprCoinProb).symm.integral_comp' f).symm
  rw [hcomp, integral_prod _ Integrable.of_finite]
  simp only [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]
  have hpair (a b : Bool) : MeasurableEquiv.finTwoArrow.symm (a, b) = ![a, b] := by
    ext j; fin_cases j <;> rfl
  simp only [hpair]; norm_num; ring

private lemma isCenteredL2Martingale_reprTwoCoinWalk (i : Fin 2) :
    IsCenteredL2Martingale reprTwoCoinFiltration reprTwoCoinP 0 (reprTwoCoinWalk i) := by
  have hadp : StronglyAdapted reprTwoCoinFiltration (reprTwoCoinWalk i) := fun t ↦ by
    by_cases ht : t < 1
    · rw [show reprTwoCoinFiltration t = ⊥ from ite_eq_left ht,
        show reprTwoCoinWalk i t = 0 from funext fun ω ↦ by simp [reprTwoCoinWalk, ht]]
      exact stronglyMeasurable_const
    · rw [show reprTwoCoinFiltration t = (inferInstance : MeasurableSpace (Fin 2 → Bool)) from
          ite_eq_right ht]
      exact Measurable.of_discrete.stronglyMeasurable
  have hmg : Martingale (reprTwoCoinWalk i) reprTwoCoinFiltration reprTwoCoinP := by
    rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
    intro s t hst A hA
    by_cases hs : s < 1
    · rw [show reprTwoCoinFiltration s = ⊥ from ite_eq_left hs] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, reprTwoCoinWalk, hs, ↓reduceIte, integral_zero]
        by_cases ht : t < 1
        · simp [ht]
        · rw [integral_reprTwoCoinP]; fin_cases i <;> simp [ht]
    · have ht : ¬ t < 1 := not_lt.mpr ((le_of_not_gt hs).trans hst)
      simp only [reprTwoCoinWalk, hs, ht, ↓reduceIte]
  refine ⟨⟨hmg, fun t ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by dsimp only [reprTwoCoinWalk]; split_ifs <;> norm_num)⟩,
    .of_forall fun _ ↦ by simp [reprTwoCoinWalk]⟩

private def twoCoinScalarIntegral : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → ℝ) where
  toFun c t ω := c * reprTwoCoinWalk 0 t ω
  map_add' _ _ := by ext t ω; simp [add_mul]
  map_smul' _ _ := by ext t ω; simp [smul_eq_mul, mul_assoc]

private def twoCoinScalarToProc : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → Fin 1 → ℝ) where
  toFun c _ _ _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Non-tautology witness on `Fin 2 → Bool`**: on the fair two-coin probability space, the
single-coordinate walk `reprTwoCoinWalk 0` is a genuine vector stochastic integral with trivial
initial $\sigma$-algebra, yet fails `HasPredictableRepresentation` because it cannot represent
`reprTwoCoinWalk 1 1`. -/
theorem exists_not_hasPredictableRepresentation_finTwo :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (S : Fin 1 → ℝ → (Fin 2 → Bool) → ℝ)
      (C : ℝ → (Fin 2 → Bool) → Matrix (Fin 1) (Fin 1) ℝ)
      (toProc : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → Fin 1 → ℝ))
      (J : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → ℝ)),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      IsVectorStochasticIntegral ℱ P 0 1 S (fun _ ↦ volume) C toProc J ∧
      IsInitialSigmaTrivial (ℱ 0) P ∧
      ¬ HasPredictableRepresentation ℱ P 0 1 S (fun _ ↦ volume) C toProc J := by
  have hJ : IsVectorStochasticIntegral reprTwoCoinFiltration reprTwoCoinP 0 1
      (fun _ : Fin 1 ↦ reprTwoCoinWalk 0) (fun _ ↦ volume)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) twoCoinScalarToProc twoCoinScalarIntegral := by
    refine ⟨fun c ↦ (isCenteredL2Martingale_reprTwoCoinWalk 0).smul c,
      fun c ↦ funext fun _ ↦ by simp [twoCoinScalarIntegral, reprTwoCoinWalk], fun c ↦ ?_,
      fun c₁ c₂ ↦ ?_⟩
    · refine IsElementaryVectorIntegral.isApproximableByElementary
        ⟨1, fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ), fun _ _ _ ↦ c, fun _ ↦ le_rfl,
          fun _ ↦ zero_le_one, fun _ _ ↦ stronglyMeasurable_const,
          fun _ _ ↦ ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩
      ext t ω
      simp only [twoCoinScalarIntegral, LinearMap.coe_mk, AddHom.coe_mk,
        elementaryVectorStochasticIntegral_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [show reprTwoCoinWalk 0 (min t 0) ω = 0 by
          simp [reprTwoCoinWalk, (min_le_right t 0).trans_lt zero_lt_one],
        show reprTwoCoinWalk 0 (min t 1) ω = reprTwoCoinWalk 0 t ω by
          by_cases ht : t < 1
          · simp [reprTwoCoinWalk, ht, (min_le_left t 1).trans_lt ht]
          · simp [reprTwoCoinWalk, ht, min_eq_right (le_of_not_gt ht)], sub_zero]
    · simp only [martingaleL2Inner_apply, vectorL2Inner_apply, twoCoinScalarIntegral,
        twoCoinScalarToProc, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
        covMatrixBilinearForm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, one_mul, Measure.real, ENNReal.toReal_one, smul_eq_mul,
        integral_const, measure_univ]
      rw [integral_reprTwoCoinP]; simp [reprTwoCoinWalk, Real.volume_Ioc]; ring
  have h0 : IsInitialSigmaTrivial (reprTwoCoinFiltration 0) reprTwoCoinP := by
    rw [show reprTwoCoinFiltration 0 = ⊥ from ite_eq_left zero_lt_one]
    exact isInitialSigmaTrivial_bot reprTwoCoinP
  refine ⟨reprTwoCoinP, reprTwoCoinFiltration, fun _ ↦ reprTwoCoinWalk 0,
    fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), twoCoinScalarToProc, twoCoinScalarIntegral,
    inferInstance, inferInstance, hJ, h0, fun hPRP ↦ ?_⟩
  have h1 := isCenteredL2Martingale_reprTwoCoinWalk 1
  obtain ⟨c, hc⟩ := hPRP.2.2 (reprTwoCoinWalk 1 1) (h1.1.1.stronglyMeasurable 1) (h1.1.2 1)
  have hmean : ∫ x, reprTwoCoinWalk 1 1 x ∂reprTwoCoinP = 0 := h1.integral_eq_zero zero_le_one
  rw [hmean] at hc
  have hsq0 :
      ∫ ω, (reprTwoCoinWalk 1 1 ω - c * reprTwoCoinWalk 0 1 ω) ^ 2 ∂reprTwoCoinP = 0 := by
    refine integral_eq_zero_of_ae (hc.mono fun ω hω ↦ ?_)
    dsimp only [twoCoinScalarIntegral, LinearMap.coe_mk, AddHom.coe_mk] at hω ⊢
    simp only [sub_zero] at hω; rw [hω, sub_self, zero_pow two_ne_zero]; rfl
  rw [integral_reprTwoCoinP] at hsq0
  simp only [reprTwoCoinWalk, lt_self_iff_false, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true] at hsq0
  nlinarith

end Witnesses

end MeasureTheory
