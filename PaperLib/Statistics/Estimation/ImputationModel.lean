module

public import PaperLib.Probability.Independence.Decoupling.Construction
public import PaperLib.Statistics.Estimation.MissingDataPattern
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.Probability.ConditionalExpectation

/-!
# Out-of-Sample Imputation Models, Conditional Independence, and MOO Optimality

Measure-theoretic formalization of out-of-sample (OOS) imputation models as families of Markov
kernels on partially observed optional-coordinate records, coordinate and subset marginals, product
imputation models, Radon–Nikodym density interfaces, missing-data mechanisms (MCAR, MAR, and
itemwise masking conditional independence), and the MOO optimal model class
$\mathcal{Q}^*_{\mathrm{MOO}}$.

## Main declarations

- `Statistics.ImputationModel`, `Statistics.ImputationModel.marginalKernel`,
  `Statistics.ImputationModel.subsetKernel`, `Statistics.ImputationModel.ofCoordinateKernels`,
  `Statistics.ImputationModel.deterministic`: OOS imputation models represented directly as
  response-indexed kernel families `Finset ι → Kernel ((i : ι) → Option (α i)) (∀ i, α i)`,
  marginalization, independent product construction via
  `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily`, and deterministic kernel embedding.
- `Statistics.ImputationMarginalDensity`, `Statistics.ImputationSubsetDensity`: conditional
  marginal and subset Radon–Nikodym density interfaces tied directly to
  `ImputationModel.marginalKernel` and `ImputationModel.subsetKernel`.
- `Statistics.IsMOOOptimalModel`, `Statistics.productImputationModel`,
  `Statistics.isMOOOptimalModel_productImputationModel`: the MOO target class
  $\mathcal{Q}^*_{\mathrm{MOO}}$ characterized via `ProbabilityTheory.HasCondDistrib` and
  explicit non-emptiness via the product imputation model $q_{\mathrm{PM}}$.
- `Statistics.ItemwiseMaskingCondIndepMissing`, `Statistics.ItemwiseMaskingCondIndepPresent`,
  `Statistics.GlobalMaskingCondIndep`, `Statistics.PairwiseMissingCondIndep`, `Statistics.IsMCAR`,
  `Statistics.IsMAR`, `Statistics.IsMCAR.isMAR`: conditional independence and missingness
  mechanisms (including itemwise leave-one-out conditional independence $X_j \perp R_j \mid
  X_{R \ominus e_j}, R_{-j}$).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statistics

/-! ### Out-of-Sample Imputation Models and Product Construction -/

section ImputationModelDefs

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- An out-of-sample (OOS) imputation model on study space `(i : ι) → α i`, represented directly as
a response-pattern-indexed family of kernels from observed optional records
`(i : ι) → Option (α i)` to complete vectors `(i : ι) → α i`. -/
abbrev ImputationModel (ι : Type*) (α : ι → Type*) [∀ i, MeasurableSpace (α i)] : Type _ :=
  Finset ι → Kernel ((i : ι) → Option (α i)) (∀ i, α i)

namespace ImputationModel

/-- Single-coordinate marginal imputation kernel $q(x_j \mid x_r, r)$ obtained by pushing
forward `q r` onto coordinate `j`. -/
noncomputable def marginalKernel (q : ImputationModel ι α) (r : Finset ι) (j : ι) :
    Kernel ((i : ι) → Option (α i)) (α j) :=
  (q r).map (fun x ↦ x j)

/-- Definitional unfolding of `Statistics.ImputationModel.marginalKernel`. -/
lemma marginalKernel_def (q : ImputationModel ι α) (r : Finset ι) (j : ι) :
    marginalKernel q r j = (q r).map (fun x ↦ x j) := by rfl

lemma marginalKernel_apply (q : ImputationModel ι α) (r : Finset ι) (j : ι)
    (u : (i : ι) → Option (α i)) :
    marginalKernel q r j u = (q r u).map (fun x ↦ x j) := by
  rw [marginalKernel_def, Kernel.map_apply _ (measurable_pi_apply j)]

instance instIsMarkovKernelMarginal (q : ImputationModel ι α) (r : Finset ι) (j : ι)
    [IsMarkovKernel (q r)] : IsMarkovKernel (marginalKernel q r j) := by
  rw [marginalKernel_def]
  exact Kernel.IsMarkovKernel.map (q r) (measurable_pi_apply j)

/-- Subvector marginal imputation kernel $q(x_s \mid x_r, r)$ obtained by restricting
`q r` to coordinates in `s : Finset ι`. -/
noncomputable def subsetKernel (q : ImputationModel ι α) (r s : Finset ι) :
    Kernel ((i : ι) → Option (α i)) ((i : {k : ι // k ∈ s}) → α i.1) :=
  (q r).map (fun x i ↦ x i.1)

/-- Definitional unfolding of `Statistics.ImputationModel.subsetKernel`. -/
lemma subsetKernel_def (q : ImputationModel ι α) (r s : Finset ι) :
    subsetKernel q r s = (q r).map (fun x (i : {k : ι // k ∈ s}) ↦ x i.1) := by rfl

private lemma measurable_restrict_finset (s : Finset ι) :
    Measurable (fun (x : ∀ i, α i) (i : {k : ι // k ∈ s}) ↦ x i.1) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply i.1

@[simp]
lemma subsetKernel_apply (q : ImputationModel ι α) (r s : Finset ι)
    (u : (i : ι) → Option (α i)) :
    subsetKernel q r s u = (q r u).map (fun x (i : {k : ι // k ∈ s}) ↦ x i.1) := by
  rw [subsetKernel_def, Kernel.map_apply _ (measurable_restrict_finset s)]

instance instIsMarkovKernelSubset (q : ImputationModel ι α) (r s : Finset ι)
    [IsMarkovKernel (q r)] : IsMarkovKernel (subsetKernel q r s) := by
  rw [subsetKernel_def]
  exact Kernel.IsMarkovKernel.map (q r) (measurable_restrict_finset s)

/-- Construct an independent-coordinate imputation model from univariate coordinate kernels `η r i`
via `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily`. -/
noncomputable def ofCoordinateKernels
    (η : Finset ι → ∀ i, Kernel ((i : ι) → Option (α i)) (α i))
    [∀ r i, IsMarkovKernel (η r i)] : ImputationModel ι α :=
  fun r ↦ PaperLib.ProbabilityTheory.Kernel.infinitePiFamily (η r)

/-- Definitional unfolding of `Statistics.ImputationModel.ofCoordinateKernels`. -/
lemma ofCoordinateKernels_apply
    (η : Finset ι → ∀ i, Kernel ((i : ι) → Option (α i)) (α i))
    [∀ r i, IsMarkovKernel (η r i)] (r : Finset ι) :
    ofCoordinateKernels η r = PaperLib.ProbabilityTheory.Kernel.infinitePiFamily (η r) := by rfl

instance instIsMarkovKernelOfCoordinateKernels
    (η : Finset ι → ∀ i, Kernel ((i : ι) → Option (α i)) (α i))
    [∀ r i, IsMarkovKernel (η r i)] (r : Finset ι) :
    IsMarkovKernel (ofCoordinateKernels η r) := by
  rw [ofCoordinateKernels_apply]
  exact PaperLib.ProbabilityTheory.Kernel.instIsMarkovKernelInfinitePiFamily (η r)

@[simp]
lemma marginalKernel_ofCoordinateKernels
    (η : Finset ι → ∀ i, Kernel ((i : ι) → Option (α i)) (α i))
    [∀ r i, IsMarkovKernel (η r i)] (r : Finset ι) (j : ι) :
    marginalKernel (ofCoordinateKernels η) r j = η r j := by
  rw [marginalKernel_def, ofCoordinateKernels_apply]
  exact PaperLib.ProbabilityTheory.Kernel.map_infinitePiFamily_eval (η r) j

/-- Deterministic imputation model assigning a point mass at `f r u` for each pattern `r` and
observed record `u`. -/
noncomputable def deterministic
    (f : Finset ι → ((i : ι) → Option (α i)) → (∀ i, α i))
    (hf : ∀ r, Measurable (f r)) : ImputationModel ι α :=
  fun r ↦ Kernel.deterministic (f r) (hf r)

/-- Definitional unfolding of `Statistics.ImputationModel.deterministic`. -/
lemma deterministic_apply
    (f : Finset ι → ((i : ι) → Option (α i)) → (∀ i, α i))
    (hf : ∀ r, Measurable (f r)) (r : Finset ι) :
    deterministic f hf r = Kernel.deterministic (f r) (hf r) := by rfl

instance instIsMarkovKernelDeterministic
    (f : Finset ι → ((i : ι) → Option (α i)) → (∀ i, α i))
    (hf : ∀ r, Measurable (f r)) (r : Finset ι) :
    IsMarkovKernel (deterministic f hf r) := by
  rw [deterministic_apply]
  infer_instance

@[simp]
lemma marginalKernel_deterministic
    (f : Finset ι → ((i : ι) → Option (α i)) → (∀ i, α i))
    (hf : ∀ r, Measurable (f r)) (r : Finset ι) (j : ι)
    (u : (i : ι) → Option (α i)) :
    marginalKernel (deterministic f hf) r j u = Measure.dirac (f r u j) := by
  rw [marginalKernel_apply, deterministic_apply, Kernel.deterministic_apply]
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs,
    Measure.dirac_apply' _ ((measurable_pi_apply j) hs), Measure.dirac_apply' _ hs]
  rfl

end ImputationModel

/-! ### Conditional Marginal and Subset Radon–Nikodym Densities -/

/-- Certified univariate conditional marginal densities for an imputation model `q` relative to
coordinate reference measures `ν : ∀ i, Measure (α i)`. -/
structure ImputationMarginalDensity (q : ImputationModel ι α)
    (ν : ∀ i, Measure (α i)) where
  /-- Density `margPdf r j u z` of the `j`-th missing marginal given `(u, r)`. -/
  margPdf : Finset ι → (j : ι) → ((i : ι) → Option (α i)) → α j → ℝ≥0∞
  /-- Joint measurability of `margPdf r j` on `(u, z)`. -/
  measurable_margPdf : ∀ r j, Measurable (Function.uncurry (margPdf r j))
  /-- Exact Radon–Nikodym link tying `margPdf` to `ImputationModel.marginalKernel q r j`. -/
  hasDensity : ∀ r j, j ∉ r → ∀ u,
    ImputationModel.marginalKernel q r j u = (ν j).withDensity (margPdf r j u)

/-- Certified subset conditional densities for an imputation model `q` relative to product
reference measures built from `ν : ∀ i, Measure (α i)`. -/
structure ImputationSubsetDensity (q : ImputationModel ι α)
    (ν : ∀ i, Measure (α i)) where
  /-- Density `subPdf r s u z` of the subvector on `s` given `(u, r)`. -/
  subPdf : (r s : Finset ι) → ((i : ι) → Option (α i)) →
    ((i : {k : ι // k ∈ s}) → α i.1) → ℝ≥0∞
  /-- Joint measurability of `subPdf r s` on `(u, z)`. -/
  measurable_subPdf : ∀ r s, Measurable (Function.uncurry (subPdf r s))
  /-- Exact Radon–Nikodym link tying `subPdf` to `ImputationModel.subsetKernel q r s`. -/
  hasDensity : ∀ r s, Disjoint r s → ∀ u,
    ImputationModel.subsetKernel q r s u =
      (Measure.pi fun i : {k : ι // k ∈ s} ↦ ν i.1).withDensity (subPdf r s u)

end ImputationModelDefs

/-! ### MOO Optimal Imputation Models and Product Imputation Model -/

section MOOOptimality

variable {Ω ι : Type*} {α : ι → Type*}
  [MeasurableSpace Ω] [DecidableEq ι] [∀ i, MeasurableSpace (α i)]

/-- Predicate asserting that `q` belongs to the MOO optimal imputation class
$\mathcal{Q}^*_{\mathrm{MOO}}$ under joint law `P`: every pattern kernel `q r` is Markov, and for
every pattern `r` and missing coordinate `j ∉ r` with `P (R ⁻¹' {insert j r}) ≠ 0`,
`ImputationModel.marginalKernel q r j` is a regular conditional distribution of `X j` given
`obsProjection r ∘ X` under `P[|R ⁻¹' {insert j r}]`. -/
def IsMOOOptimalModel (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i)
    (q : ImputationModel ι α) : Prop :=
  (∀ r, IsMarkovKernel (q r)) ∧
    ∀ r : Finset ι, ∀ j : ι, j ∉ r → P (R ⁻¹' {insert j r}) ≠ 0 →
      HasCondDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
        (ImputationModel.marginalKernel q r j) (P[|R ⁻¹' {insert j r}])

/-- Definitional unfolding of `Statistics.IsMOOOptimalModel`. -/
lemma isMOOOptimalModel_def (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i)
    (q : ImputationModel ι α) :
    IsMOOOptimalModel P R X q =
      ((∀ r, IsMarkovKernel (q r)) ∧
        ∀ r : Finset ι, ∀ j : ι, j ∉ r → P (R ⁻¹' {insert j r}) ≠ 0 →
          HasCondDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
            (ImputationModel.marginalKernel q r j) (P[|R ⁻¹' {insert j r}])) := by rfl

theorem isMOOOptimalModel_iff_ae_eq_condDistrib
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    {P : Measure Ω} {R : Ω → Finset ι} {X : Ω → ∀ i, α i}
    (hX : Measurable X) (q : ImputationModel ι α) :
    IsMOOOptimalModel P R X q ↔
      (∀ r, IsMarkovKernel (q r)) ∧
        ∀ r : Finset ι, ∀ j : ι, j ∉ r → P (R ⁻¹' {insert j r}) ≠ 0 →
          ImputationModel.marginalKernel q r j =ᵐ[(P[|R ⁻¹' {insert j r}]).map
              (fun ω ↦ obsProjection r (X ω))]
            condDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
              (P[|R ⁻¹' {insert j r}]) := by
  rw [isMOOOptimalModel_def]
  refine and_congr_right fun hMarkov ↦ forall₄_congr fun r j _ _ ↦ ?_
  have hobs_meas : Measurable (fun ω ↦ obsProjection r (X ω)) :=
    (measurable_obsProjection r).comp hX
  have hXj_meas : Measurable (fun ω ↦ X ω j) := (measurable_pi_apply j).comp hX
  have hobs : AEMeasurable (fun ω ↦ obsProjection r (X ω)) (P[|R ⁻¹' {insert j r}]) :=
    hobs_meas.aemeasurable
  have hXj : AEMeasurable (fun ω ↦ X ω j) (P[|R ⁻¹' {insert j r}]) := hXj_meas.aemeasurable
  have : IsMarkovKernel (q r) := hMarkov r
  have hlaw :
      HasCondDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
        (ImputationModel.marginalKernel q r j) (P[|R ⁻¹' {insert j r}]) ↔
        (P[|R ⁻¹' {insert j r}]).map (fun ω ↦ (obsProjection r (X ω), X ω j)) =
          ((P[|R ⁻¹' {insert j r}]).map (fun ω ↦ obsProjection r (X ω))) ⊗ₘ
            ImputationModel.marginalKernel q r j := by
    constructor
    · intro h; exact h.map_eq
    · intro heq
      exact { aemeasurable := (hobs_meas.prodMk hXj_meas).aemeasurable, map_eq := heq }
  rw [hlaw, ← condDistrib_ae_eq_iff_measure_eq_compProd hobs hXj]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- The MOO product imputation model $q_{\mathrm{PM}}$, imputing each coordinate independently from
the conditional distribution of $X_j$ given $(X_r, R = r \oplus e_j)$. -/
noncomputable def productImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    ImputationModel ι α :=
  ImputationModel.ofCoordinateKernels fun r j ↦
    condDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω)) (P[|R ⁻¹' {insert j r}])

/-- Definitional unfolding of `Statistics.productImputationModel`. -/
lemma productImputationModel_def
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    productImputationModel P R X =
      ImputationModel.ofCoordinateKernels fun r j ↦
        condDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
          (P[|R ⁻¹' {insert j r}]) := by rfl

instance instIsMarkovKernelProductImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (r : Finset ι) :
    IsMarkovKernel (productImputationModel P R X r) := by
  rw [productImputationModel_def]
  infer_instance

@[simp]
lemma marginalKernel_productImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset ι) (X : Ω → ∀ i, α i)
    (r : Finset ι) (j : ι) :
    ImputationModel.marginalKernel (productImputationModel P R X) r j =
      condDistrib (fun ω ↦ X ω j) (fun ω ↦ obsProjection r (X ω))
        (P[|R ⁻¹' {insert j r}]) := by
  rw [productImputationModel_def, ImputationModel.marginalKernel_ofCoordinateKernels]

/-- The MOO product imputation model $q_{\mathrm{PM}}$ belongs to $\mathcal{Q}^*_{\mathrm{MOO}}$. -/
theorem isMOOOptimalModel_productImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset ι) {X : Ω → ∀ i, α i}
    (hX : Measurable X) :
    IsMOOOptimalModel P R X (productImputationModel P R X) := by
  rw [isMOOOptimalModel_def]
  refine ⟨fun r ↦ inferInstance, fun r j _ _ ↦ ?_⟩
  rw [marginalKernel_productImputationModel]
  have hobs_meas : Measurable (fun ω ↦ obsProjection r (X ω)) :=
    (measurable_obsProjection r).comp hX
  have hXj_meas : Measurable (fun ω ↦ X ω j) := (measurable_pi_apply j).comp hX
  exact
    { aemeasurable := (hobs_meas.prodMk hXj_meas).aemeasurable
      map_eq := (compProd_map_condDistrib hobs_meas.aemeasurable hXj_meas.aemeasurable).symm }

end MOOOptimality

/-! ### Conditional Independence and Missing-Data Mechanisms -/

section MissingMechanisms

variable {Ω ι : Type*} {α : ι → Type*}
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [DecidableEq ι]
  [∀ i, MeasurableSpace (α i)]

/-- Itemwise conditional independence on missing coordinates: for every pattern `r` and every
missing coordinate `j ∉ r`, $X_j \perp R_j \mid X_r, R_{-j}$ under $P(\cdot \mid R_{-j} = r_{-j})$.
-/
def ItemwiseMaskingCondIndepMissing (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) : Prop :=
  ∀ r : Finset ι, ∀ j : ι, j ∉ r →
    CondIndepFun
      (MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance)
      ((measurable_obsProjection r).comp hX).comap_le
      (fun ω ↦ X ω j)
      (fun ω ↦ decide (j ∈ R ω))
      (P[|(fun ω ↦ (R ω).erase j) ⁻¹' {r}])

/-- Definitional unfolding of `Statistics.ItemwiseMaskingCondIndepMissing`. -/
lemma itemwiseMaskingCondIndepMissing_def (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) :
    ItemwiseMaskingCondIndepMissing P R X hX =
      (∀ r : Finset ι, ∀ j : ι, j ∉ r →
        CondIndepFun
          (MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance)
          ((measurable_obsProjection r).comp hX).comap_le
          (fun ω ↦ X ω j)
          (fun ω ↦ decide (j ∈ R ω))
          (P[|(fun ω ↦ (R ω).erase j) ⁻¹' {r}])) := by rfl

/-- Itemwise conditional independence on observed coordinates: for every pattern `s` and every
observed coordinate `j ∈ s`, $X_j \perp R_j \mid X_{s \ominus e_j}, R_{-j}$ under
$P(\cdot \mid R_{-j} = s_{-j})$. -/
def ItemwiseMaskingCondIndepPresent (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) : Prop :=
  ∀ s : Finset ι, ∀ j : ι, j ∈ s →
    CondIndepFun
      (MeasurableSpace.comap (fun ω ↦ obsProjection (s.erase j) (X ω)) inferInstance)
      ((measurable_obsProjection (s.erase j)).comp hX).comap_le
      (fun ω ↦ X ω j)
      (fun ω ↦ decide (j ∈ R ω))
      (P[|(fun ω ↦ (R ω).erase j) ⁻¹' {s.erase j}])

/-- Definitional unfolding of `Statistics.ItemwiseMaskingCondIndepPresent`. -/
lemma itemwiseMaskingCondIndepPresent_def (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) :
    ItemwiseMaskingCondIndepPresent P R X hX =
      (∀ s : Finset ι, ∀ j : ι, j ∈ s →
        CondIndepFun
          (MeasurableSpace.comap (fun ω ↦ obsProjection (s.erase j) (X ω)) inferInstance)
          ((measurable_obsProjection (s.erase j)).comp hX).comap_le
          (fun ω ↦ X ω j)
          (fun ω ↦ decide (j ∈ R ω))
          (P[|(fun ω ↦ (R ω).erase j) ⁻¹' {s.erase j}])) := by rfl

/-- Global conditional independence formulation $X_j \perp R_j \mid X_{R \ominus e_j}, R_{-j}$
with respect to the leave-one-out masked σ-algebra `obsMaskedSigma R X j`. -/
def GlobalMaskingCondIndep (P : Measure Ω) [IsFiniteMeasure P]
    [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hR : Measurable R) (hX : Measurable X) : Prop :=
  ∀ j : ι,
    CondIndepFun (obsMaskedSigma R X j) (obsMaskedSigma_le hR hX j)
      (fun ω ↦ X ω j) (fun ω ↦ decide (j ∈ R ω)) P

/-- Definitional unfolding of `Statistics.GlobalMaskingCondIndep`. -/
lemma globalMaskingCondIndep_def (P : Measure Ω) [IsFiniteMeasure P]
    [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hR : Measurable R) (hX : Measurable X) :
    GlobalMaskingCondIndep P R X hR hX =
      (∀ j : ι,
        CondIndepFun (obsMaskedSigma R X j) (obsMaskedSigma_le hR hX j)
          (fun ω ↦ X ω j) (fun ω ↦ decide (j ∈ R ω)) P) := by rfl

/-- Pairwise conditional independence among missing variables given observed entries under pattern
`r`, corresponding to $X_j \perp X_k \mid X_r, R = r$. -/
def PairwiseMissingCondIndep (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) : Prop :=
  ∀ r : Finset ι, ∀ j : ι, j ∉ r → ∀ k : ι, k ∉ r → j ≠ k →
    CondIndepFun
      (MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance)
      ((measurable_obsProjection r).comp hX).comap_le
      (fun ω ↦ X ω j) (fun ω ↦ X ω k) (P[|R ⁻¹' {r}])

/-- Definitional unfolding of `Statistics.PairwiseMissingCondIndep`. -/
lemma pairwiseMissingCondIndep_def (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) (hX : Measurable X) :
    PairwiseMissingCondIndep P R X hX =
      (∀ r : Finset ι, ∀ j : ι, j ∉ r → ∀ k : ι, k ∉ r → j ≠ k →
        CondIndepFun
          (MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance)
          ((measurable_obsProjection r).comp hX).comap_le
          (fun ω ↦ X ω j) (fun ω ↦ X ω k) (P[|R ⁻¹' {r}])) := by rfl

end MissingMechanisms

section MCARMAR

variable {Ω ι : Type*} {α : ι → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)]

/-- Missing completely at random (MCAR): the response pattern `R` is independent of the full
study vector `X`. -/
def IsMCAR [MeasurableSpace (Finset ι)] (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) : Prop :=
  IndepFun R X P

/-- Definitional unfolding of `Statistics.IsMCAR`. -/
lemma isMCAR_def [MeasurableSpace (Finset ι)] (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    IsMCAR P R X = IndepFun R X P := by rfl

/-- Missing at random (MAR): for each response pattern `r`, the conditional probability of
$R = r$ given $X$ equals the conditional probability of $R = r$ given the observed subvector
$X_r$ almost surely. -/
def IsMAR [DecidableEq ι] (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) : Prop :=
  ∀ r : Finset ι,
    P⟦R ⁻¹' {r} | MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance⟧ =ᵐ[P]
      P⟦R ⁻¹' {r} | MeasurableSpace.comap X inferInstance⟧

/-- Definitional unfolding of `Statistics.IsMAR`. -/
lemma isMAR_def [DecidableEq ι] (P : Measure Ω)
    (R : Ω → Finset ι) (X : Ω → ∀ i, α i) :
    IsMAR P R X =
      (∀ r : Finset ι,
        P⟦R ⁻¹' {r} | MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance⟧ =ᵐ[P]
          P⟦R ⁻¹' {r} | MeasurableSpace.comap X inferInstance⟧) := by rfl

/-- Every MCAR mechanism is automatically MAR. -/
theorem IsMCAR.isMAR [DecidableEq ι] [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → Finset ι} {X : Ω → ∀ i, α i}
    (hR : Measurable R) (hX : Measurable X) (hmcar : IsMCAR P R X) :
    IsMAR P R X := by
  rw [isMCAR_def] at hmcar
  rw [isMAR_def]
  intro r
  have hr_set : MeasurableSet ({r} : Set (Finset ι)) := MeasurableSet.of_discrete
  have hsm : StronglyMeasurable[MeasurableSpace.comap R inferInstance]
      ((R ⁻¹' {r}).indicator fun _ ↦ (1 : ℝ)) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator ⟨{r}, hr_set, rfl⟩
  have hInd_R_Xr : IndepFun R (fun ω ↦ obsProjection r (X ω)) P :=
    hmcar.comp measurable_id (measurable_obsProjection r)
  have hcond_Xr :
      P⟦R ⁻¹' {r} | MeasurableSpace.comap (fun ω ↦ obsProjection r (X ω)) inferInstance⟧ =ᵐ[P]
        fun _ ↦ P[(R ⁻¹' {r}).indicator fun _ ↦ (1 : ℝ)] :=
    MeasureTheory.condExp_indep_eq hR.comap_le ((measurable_obsProjection r).comp hX).comap_le
      hsm hInd_R_Xr
  have hcond_X :
      P⟦R ⁻¹' {r} | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P]
        fun _ ↦ P[(R ⁻¹' {r}).indicator fun _ ↦ (1 : ℝ)] :=
    MeasureTheory.condExp_indep_eq hR.comap_le hX.comap_le hsm hmcar
  exact hcond_Xr.trans hcond_X.symm

end MCARMAR

end Statistics
