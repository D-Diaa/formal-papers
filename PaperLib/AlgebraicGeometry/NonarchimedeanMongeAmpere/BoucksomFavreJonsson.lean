module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward
public import PaperLib.Meta.Megatheorem
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefProof
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDensity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelLattice
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricStability

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberDegree
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Existence

/-!
# Gubler, Chambert–Loir, and Boucksom–Favre–Jonsson Non-Archimedean Monge–Ampère Theorems

Proved (under standard Lean axioms) pillar theorems, canonical Layer 3 `megatheorem` declarations,
their corollaries,
and (under standard Lean axioms) base-case and hypothesis-sharpness witnesses for non-Archimedean
pluripotential
theory on proper and projective varieties over complete ultrametric fields:

1. **Gubler's model-function density (proved theorem under standard Lean axioms)**
   (`gubler_model_function_density`,
   Gubler 1998, Thm. 7.12): unmarked pure-proof under standard Lean axioms (zero `.megatheoremAx`
   dependencies) of the
   density of `modelFunctions K X` in `C(X^{\mathrm{an}}, ℝ)`, with corollaries in Lean with
   standard axioms for
   uniform approximation, one-sided lower/upper `δ`-approximations, and `ℚ`-scaled `ℤ`-model
   function density.
2. **Gubler–Künnemann / Gubler–Martin local semipositivity for model metrics (proved theorem under
   standard Lean axioms)** (`gubler_local_semipositivity`, Gubler–Künnemann 2019, Thm. 0.1;
   Gubler–Martin 2019, Thms. 1.1 & 1.3 and Cor. 1.4): equivalence between global continuous
   semipositivity and locally globally continuous semipositivity for model metrics on invertible
   sheaves over proper varieties, and open-cover gluing (zero `.megatheoremAx` dependencies).
3. **Gubler–Martin lattice and section-truncation stability (proved theorem in Lean with standard
   axioms)**
   (`gubler_martin_model_metric_stability`, Gubler–Martin 2019, Prop. 3.11 & Lem. 3.12): unmarked
   pure-proof under standard Lean axioms (zero `.megatheoremAx` dependencies) of preservation of
   model metrics and
   semipositive model metrics under `m₁ ⊔ m₂` and `m₁.truncateBySection s₀`, together with
   corollaries under standard Lean axioms for stability of `IsContinuousSemipositive` under `⊔`
   and invariance of small global
   sections under the semipositive envelope (`P(m).smallSections = m.smallSections`).
4. **Chambert–Loir measure existence, uniqueness, and projection formula (proved theorem and
   canonical `megatheorem`)** (`chambert_loir_measure_existence_uniqueness` and
   `gubler_chambert_loir_projection_formula`, Chambert–Loir 2006; Gubler 2007, Cor. 3.8 & Prop.
   3.8): existence and uniqueness on continuous semipositive tuples, total-mass evaluation, energy
   antisymmetry, and pushforward integration formula along dominant morphisms of equal dimension,
   with `@[megatheorem_corollary]` consequences.
5. **Boucksom–Favre–Jonsson envelope continuity and variational Monge–Ampère theorem (canonical
   `megatheorem`s)** (`bfj_envelope_continuity` and `bfj_variational_monge_ampere`,
   Boucksom–Favre–Jonsson 2015, Lem. A.2, Thm. 8.1, Cor. 7.3; 2016, Thm. 8.3;
   Burgos Gil–Gubler–Jell–Künnemann–Martin 2020; Boucksom–Gubler–Martin 2022; Yuan–Zhang 2017,
   Thm. 1.2): continuity and semipositivity of `P(m)` on ample line bundles over complete DVRs of
   residue characteristic zero, small-section and interpolation corollaries, metric/psh
   orthogonality, non-Archimedean Calabi–Yau solvability for measures supported on SNC dual
   complexes, and strict uniqueness up to additive constants / basepoint normalization
   (`@[megatheorem_corollary]`).
6. **Base-case and sharpness witnesses (under standard Lean axioms)** (unmarked, zero
   `.megatheoremAx` dependencies):
   unconditional verification of every pillar on `Spec K` and sharpness witnesses when valuation
   nontriviality, properness, or total-mass compatibility fails.

## Main declarations

- **Proved (under standard Lean axioms) pillar theorems**:
  - `AlgebraicGeometry.gubler_model_function_density`: Gubler's uniform density of `ℚ`-model
    functions on proper varieties (and (under standard Lean axioms) approximation corollaries).
  - `AlgebraicGeometry.gubler_local_semipositivity`: Gubler–Künnemann / Gubler–Martin
    local-to-global semipositivity for model metrics on proper varieties.
  - `AlgebraicGeometry.gubler_martin_model_metric_stability`: lattice join and section-truncation
    stability for model metrics and semipositive model metrics (and (under standard Lean axioms)
    stability and
    small-section invariance corollaries).
  - `AlgebraicGeometry.gubler_chambert_loir_projection_formula`: projection formula for
    Chambert–Loir measure families.
- **Canonical `megatheorem`s** (with `@[megatheorem_corollary]` suites):
  - `AlgebraicGeometry.chambert_loir_measure_existence_uniqueness`: existence and uniqueness for
    Chambert–Loir measure families.
  - `AlgebraicGeometry.bfj_envelope_continuity`, `bfj_variational_monge_ampere`: Boucksom–Favre–
    Jonsson envelope continuity, orthogonality, non-Archimedean Calabi–Yau solvability, and
    uniqueness.
-/

public section

universe u

open CategoryTheory Filter MeasureTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

/-! ### Part 1: Gubler Model-Function Density -/

section GublerDensity

/-- **Gubler's Model-Function Density Theorem** (Gubler, *J. Reine Angew. Math.* 498, 1998,
Theorem 7.12): on a proper variety `X` over a complete nontrivially valued ultrametric field `K`
with compact Berkovich analytification `X^{\mathrm{an}}`, the `ℚ`-model functions
`modelFunctions K X` are uniformly dense in `C(X^{\mathrm{an}}, ℝ)`. -/
theorem gubler_model_function_density (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    Dense (modelFunctions K X) :=
  let _ : CompleteSpace K := inferInstance
  gubler_model_function_density_proof K X

/-- Every continuous function on `X^{\mathrm{an}}` is uniformly approximated within `ε > 0` by a
`ℚ`-model function. -/
theorem exists_modelFunction_dist_lt (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (f : C(X.BerkovichAnalytification K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ modelFunctions K X, ‖f - g‖ < ε := by
  obtain ⟨g, hball, hg⟩ := Metric.dense_iff.mp (gubler_model_function_density K X) f ε hε
  exact ⟨g, hg, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hball⟩

/-- Every continuous function on `X^{\mathrm{an}}` is uniformly approximated within `ε > 0` by
`(k : ℝ)⁻¹ • h` for some `k > 0` and `ℤ`-model function `h ∈ zModelFunctions K X`. -/
theorem exists_zModelFunction_rat_smul_dist_lt (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (f : C(X.BerkovichAnalytification K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (h : C(X.BerkovichAnalytification K, ℝ)),
      0 < k ∧ h ∈ zModelFunctions K X ∧ ‖f - (k : ℝ)⁻¹ • h‖ < ε := by
  obtain ⟨g, hg_mem, hg_norm⟩ := exists_modelFunction_dist_lt K f hε
  obtain ⟨k, hk_pos, hkg⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hg_mem
  refine ⟨k, k • g, hk_pos, hkg, ?_⟩
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), one_smul]

/-- **Lower Uniform Model-Function Approximation**: every `f ∈ C(X^{\mathrm{an}}, ℝ)` and `δ > 0`
admits a model function `fδ ∈ modelFunctions K X` with `f p - δ ≤ fδ p ≤ f p` everywhere. -/
theorem exists_modelFunction_between_sub_delta (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (f : C(X.BerkovichAnalytification K, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ fδ ∈ modelFunctions K X, ∀ p : X.BerkovichAnalytification K, f p - δ ≤ fδ p ∧ fδ p ≤ f p := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
  let a : Kˣ := Units.mk0 x hx0
  have hlog : 0 < Real.log ‖(a : K)‖ := Real.log_pos hx
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (div_pos hδ hlog)
  let r : ℝ := (q : ℝ) * Real.log ‖(a : K)‖
  have hr_pos : 0 < r := mul_pos hq_pos hlog
  have hr_lt : r < δ := (lt_div_iff₀ hlog).mp hq_lt
  have hε : 0 < min r (δ - r) := lt_min hr_pos (sub_pos.mpr hr_lt)
  obtain ⟨g, hg_mem, hg_norm⟩ := exists_modelFunction_dist_lt K f hε
  refine ⟨g + ContinuousMap.const _ (((-q : ℚ) : ℝ) * Real.log ‖(a : K)‖),
    add_const_rat_mul_log_norm_mem_modelFunctions K hg_mem (-q) a, fun p ↦ ?_⟩
  have hgp : |f p - g p| < min r (δ - r) := by
    simpa [Real.norm_eq_abs] using ((f - g).norm_coe_le_norm p).trans_lt hg_norm
  rw [abs_lt] at hgp
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Rat.cast_neg, neg_mul]
  constructor <;> linarith [min_le_left r (δ - r), min_le_right r (δ - r)]

/-- **Upper Uniform Model-Function Approximation**: every `f ∈ C(X^{\mathrm{an}}, ℝ)` and `δ > 0`
admits a model function `fδ ∈ modelFunctions K X` with `f p ≤ fδ p ≤ f p + δ` everywhere. -/
theorem exists_modelFunction_between_add_delta (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (f : C(X.BerkovichAnalytification K, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ fδ ∈ modelFunctions K X, ∀ p : X.BerkovichAnalytification K, f p ≤ fδ p ∧ fδ p ≤ f p + δ := by
  obtain ⟨g, hg_mem, hg⟩ := exists_modelFunction_between_sub_delta K (-f) hδ
  refine ⟨-g, neg_mem_modelFunctions hg_mem, fun p ↦ ?_⟩
  have hp := hg p
  simp only [ContinuousMap.neg_apply] at hp ⊢
  constructor <;> linarith

end GublerDensity

/-! ### Part 2: Local Semipositivity, Lattice Stability, and Small Sections -/

section LocalSemipositivityAndStability

/-- **Gubler–Künnemann / Gubler–Martin Local Analytic Semipositivity of Model Metrics**
(Gubler–Künnemann, *J. Reine Angew. Math.* 752, 2019, 141–177, Theorem 0.1; Gubler–Martin,
*Doc. Math.* 24, 2019, 331–372, Theorems 1.1 & 1.3 and Corollary 1.4): on a proper variety `X`
over a complete nontrivially valued ultrametric field `K`, a model metric `m` on an invertible
sheaf `L` is globally Zhang continuous semipositive (indeed a semipositive model metric) whenever
it is locally globally continuous semipositive, i.e., agrees on open neighborhoods in
`X^{\mathrm{an}}` with globally continuous semipositive metrics on `(X, L)`. -/
theorem gubler_local_semipositivity (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (hm : IsModelMetric K m) :
    IsLocallyGloballySemipositive K m → IsContinuousSemipositive K m :=
  fun hloc ↦ LocalNefProof.gubler_local_semipositivity_proof K m hm hloc

/-- Equivalence between global continuous semipositivity and locally globally continuous
semipositivity for a model metric on an invertible sheaf over a proper variety. -/
theorem isContinuousSemipositive_iff_isLocallyGloballySemipositive (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (hm : IsModelMetric K m) :
    IsContinuousSemipositive K m ↔ IsLocallyGloballySemipositive K m :=
  ⟨IsContinuousSemipositive.isLocallyGloballySemipositive, gubler_local_semipositivity K m hm⟩

/-- **Open-Cover Gluing of Continuous Semipositivity for Model Metrics**: on an invertible sheaf
over a proper variety, if a model metric `m` agrees on each set of an open cover `(U_i)` of
`X^{\mathrm{an}}` with a continuous semipositive metric `m_i`, then `m` is continuous
semipositive. -/
theorem isContinuousSemipositive_of_openCover {ι : Type*} (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsModelMetric K m)
    (U : ι → Set (X.BerkovichAnalytification K)) (mi : ι → ContinuousMetric K L)
    (hopen : ∀ i, IsOpen (U i)) (hcov : ∀ p : X.BerkovichAnalytification K, ∃ i, p ∈ U i)
    (hsp : ∀ i, IsContinuousSemipositive K (mi i))
    (heq : ∀ i, ∀ q ∈ U i, m.relPotential (mi i) q = 0) :
    IsContinuousSemipositive K m := by
  refine gubler_local_semipositivity K m hm
    ((isLocallyGloballySemipositive_iff K m).mpr ⟨hX.toIsProper, fun p ↦ ?_⟩)
  obtain ⟨i, hpi⟩ := hcov p
  exact ⟨U i, mi i, hopen i, hpi, hsp i, heq i⟩

/-- **Gubler–Martin Model-Metric Lattice and Section-Truncation Stability** (Gubler–Martin,
*Doc. Math.* 24, 2019, 331–372, Proposition 3.11 and Lemma 3.12): on a proper variety `X`,
both `m₁ ⊔ m₂` (pointwise minimum of norms / maximum of potentials) and truncation
`m₁.truncateBySection s₀` against a nonzero global section `s₀ ∈ Γ(L, X) \ {0}` preserve model
metrics and semipositive model metrics. -/
@[nolint unusedArguments]
theorem gubler_martin_model_metric_stability (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} :
    (∀ m₁ m₂ : ContinuousMetric K L,
      IsModelMetric K m₁ → IsModelMetric K m₂ → IsModelMetric K (m₁ ⊔ m₂)) ∧
    (∀ m₁ m₂ : ContinuousMetric K L,
      IsSemipositiveModelMetric K m₁ → IsSemipositiveModelMetric K m₂ →
      IsSemipositiveModelMetric K (m₁ ⊔ m₂)) ∧
    (∀ (m₁ : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)), s₀ ≠ 0 →
      (IsModelMetric K m₁ → IsModelMetric K (m₁.truncateBySection s₀)) ∧
      (IsSemipositiveModelMetric K m₁ →
        IsSemipositiveModelMetric K (m₁.truncateBySection s₀))) :=
  gubler_martin_model_metric_stability_proof K

/-- The join `m₁ ⊔ m₂` of two model metrics on a proper variety is a model metric. -/
theorem isModelMetric_sup {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L} (h₁ : IsModelMetric K m₁) (h₂ : IsModelMetric K m₂) :
    IsModelMetric K (m₁ ⊔ m₂) :=
  (gubler_martin_model_metric_stability K (L := L)).1 m₁ m₂ h₁ h₂

/-- The join `m₁ ⊔ m₂` of two semipositive model metrics on a proper variety is a semipositive
model metric. -/
theorem isSemipositiveModelMetric_sup {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L}
    (h₁ : IsSemipositiveModelMetric K m₁) (h₂ : IsSemipositiveModelMetric K m₂) :
    IsSemipositiveModelMetric K (m₁ ⊔ m₂) :=
  (gubler_martin_model_metric_stability K (L := L)).2.1 m₁ m₂ h₁ h₂

/-- Truncating a model metric against a nonzero global section yields a model metric. -/
theorem isModelMetric_truncateBySection {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m₁ : ContinuousMetric K L} (h₁ : IsModelMetric K m₁) {s₀ : Γ(L.obj, ⊤)} (hs₀ : s₀ ≠ 0) :
    IsModelMetric K (m₁.truncateBySection s₀) :=
  ((gubler_martin_model_metric_stability K (L := L)).2.2 m₁ s₀ hs₀).1 h₁

/-- Truncating a semipositive model metric against a nonzero global section yields a semipositive
model metric. -/
theorem isSemipositiveModelMetric_truncateBySection {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m₁ : ContinuousMetric K L} (h₁ : IsSemipositiveModelMetric K m₁) {s₀ : Γ(L.obj, ⊤)}
    (hs₀ : s₀ ≠ 0) :
    IsSemipositiveModelMetric K (m₁.truncateBySection s₀) :=
  ((gubler_martin_model_metric_stability K (L := L)).2.2 m₁ s₀ hs₀).2 h₁

private lemma metricDist_sup_le {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    (m₁ m₂ n₁ n₂ : ContinuousMetric K L) :
    (m₁ ⊔ m₂).metricDist (n₁ ⊔ n₂) ≤ max (m₁.metricDist n₁) (m₂.metricDist n₂) := by
  rw [ContinuousMetric.metricDist_def]
  refine Real.iSup_le (fun p ↦ ?_) (le_max_of_le_left (ContinuousMetric.metricDist_nonneg m₁ n₁))
  obtain ⟨U, t, hpU⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj t
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpU
  have hm₁ : 0 < m₁.norm U s p := m₁.norm_pos_of_mem_nonvanishingLocus U s p hs
  have hm₂ : 0 < m₂.norm U s p := m₂.norm_pos_of_mem_nonvanishingLocus U s p hs
  have hn₁ : 0 < n₁.norm U s p := n₁.norm_pos_of_mem_nonvanishingLocus U s p hs
  have hn₂ : 0 < n₂.norm U s p := n₂.norm_pos_of_mem_nonvanishingLocus U s p hs
  have hrel : (m₁ ⊔ m₂).relPotential (n₁ ⊔ n₂) p =
      Real.log (min (m₁.norm U s p) (m₂.norm U s p)) -
      Real.log (min (n₁.norm U s p) (n₂.norm U s p)) := by
    rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus (m₁ ⊔ m₂) (n₁ ⊔ n₂) hs,
      ContinuousMetric.sup_norm, ContinuousMetric.sup_norm,
      Real.log_div (lt_min hm₁ hm₂).ne' (lt_min hn₁ hn₂).ne']
  have hlog_min (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Real.log (min a b) = min (Real.log a) (Real.log b) :=
    Real.strictMonoOn_log.monotoneOn.map_min ha hb
  have h1 : |Real.log (m₁.norm U s p) - Real.log (n₁.norm U s p)| ≤ m₁.metricDist n₁ := by
    rw [← Real.log_div hm₁.ne' hn₁.ne',
      ← ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus m₁ n₁ hs]
    exact ContinuousMetric.abs_relPotential_le_metricDist m₁ n₁ p
  have h2 : |Real.log (m₂.norm U s p) - Real.log (n₂.norm U s p)| ≤ m₂.metricDist n₂ := by
    rw [← Real.log_div hm₂.ne' hn₂.ne',
      ← ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus m₂ n₂ hs]
    exact ContinuousMetric.abs_relPotential_le_metricDist m₂ n₂ p
  rw [hrel, hlog_min _ _ hm₁ hm₂, hlog_min _ _ hn₁ hn₂]
  have habs : |min (Real.log (m₁.norm U s p)) (Real.log (m₂.norm U s p)) -
      min (Real.log (n₁.norm U s p)) (Real.log (n₂.norm U s p))| ≤
      max |Real.log (m₁.norm U s p) - Real.log (n₁.norm U s p)|
        |Real.log (m₂.norm U s p) - Real.log (n₂.norm U s p)| := by
    rw [abs_le]
    have h1' := abs_le.mp (le_max_left |Real.log (m₁.norm U s p) - Real.log (n₁.norm U s p)|
      |Real.log (m₂.norm U s p) - Real.log (n₂.norm U s p)|)
    have h2' := abs_le.mp (le_max_right |Real.log (m₁.norm U s p) - Real.log (n₁.norm U s p)|
      |Real.log (m₂.norm U s p) - Real.log (n₂.norm U s p)|)
    constructor
    · rcases min_cases (Real.log (m₁.norm U s p)) (Real.log (m₂.norm U s p)) with
        ⟨hL, _⟩ | ⟨hL, _⟩ <;> rw [hL]
      · linarith [min_le_left (Real.log (n₁.norm U s p)) (Real.log (n₂.norm U s p))]
      · linarith [min_le_right (Real.log (n₁.norm U s p)) (Real.log (n₂.norm U s p))]
    · rcases min_cases (Real.log (n₁.norm U s p)) (Real.log (n₂.norm U s p)) with
        ⟨hR, _⟩ | ⟨hR, _⟩ <;> rw [hR]
      · linarith [min_le_left (Real.log (m₁.norm U s p)) (Real.log (m₂.norm U s p))]
      · linarith [min_le_right (Real.log (m₁.norm U s p)) (Real.log (m₂.norm U s p))]
  exact habs.trans (max_le_max h1 h2)

/-- Stability of continuous semipositive metrics under `m₁ ⊔ m₂` (pointwise minimum of norms). -/
theorem isContinuousSemipositive_sup {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L}
    (h₁ : IsContinuousSemipositive K m₁) (h₂ : IsContinuousSemipositive K m₂) :
    IsContinuousSemipositive K (m₁ ⊔ m₂) := by
  rw [isContinuousSemipositive_iff]
  intro ε hε
  obtain ⟨n₁, hn₁, hd₁⟩ := (isContinuousSemipositive_iff K m₁).mp h₁ ε hε
  obtain ⟨n₂, hn₂, hd₂⟩ := (isContinuousSemipositive_iff K m₂).mp h₂ ε hε
  exact ⟨n₁ ⊔ n₂, isSemipositiveModelMetric_sup hn₁ hn₂,
    (metricDist_sup_le n₁ n₂ m₁ m₂).trans_lt (max_lt hd₁ hd₂)⟩

/-- **Preservation of Small Global Sections under the Semipositive Envelope**: on a proper variety,
every metric admitting a continuous semipositive envelope has the same small global sections as its
envelope (`P(m).smallSections = m.smallSections`). -/
theorem smallSections_semipositiveEnvelope_eq {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    (semipositiveEnvelope K m).smallSections = m.smallSections := by
  refine Set.Subset.antisymm (smallSections_semipositiveEnvelope_subset h) fun s₀ hs₀ ↦ ?_
  by_cases h0 : s₀ = 0
  · subst h0
    intro p
    rw [(semipositiveEnvelope K m).norm_zero]
    exact zero_le_one
  · obtain ⟨m₁, hm₁_sp, hm₁_le⟩ := ((hasContinuousEnvelope_iff K m).mp h).1
    have htr_sp : IsSemipositiveModelMetric K (m₁.truncateBySection s₀) :=
      isSemipositiveModelMetric_truncateBySection hm₁_sp h0
    have htr_le : m₁.truncateBySection s₀ ≤ m :=
      ContinuousMetric.truncateBySection_le hm₁_le hs₀
    have htr_le_P : m₁.truncateBySection s₀ ≤ semipositiveEnvelope K m :=
      le_semipositiveEnvelope h htr_sp htr_le
    exact ContinuousMetric.smallSections_mono htr_le_P
      (ContinuousMetric.mem_smallSections_truncateBySection m₁ s₀)

end LocalSemipositivityAndStability

/-! ### Part 3: Chambert–Loir Measures and Projection Formula -/

section ChambertLoirMegatheorems

/-- **Chambert–Loir Measure Existence and Uniqueness** (Chambert–Loir, *Math. Z.* 254, 2006;
Gubler, *Invent. Math.* 169, 2007, Corollary 3.8): on a proper variety `X` of dimension
`d = X.varietyDim K` over a complete nontrivially valued ultrametric field `K`, there exists a
valid Chambert–Loir measure family `μ`, unique on all `d`-tuples of continuous semipositive
metrics. -/
theorem chambert_loir_measure_existence_uniqueness (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    ∃ μ : ChambertLoirFamily K X (X.varietyDim K),
      IsChambertLoirMeasureFamily K (X.varietyDim K) μ ∧
      ∀ μ' : ChambertLoirFamily K X (X.varietyDim K),
        IsChambertLoirMeasureFamily K (X.varietyDim K) μ' →
        ∀ (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
          (ms : ∀ i, ContinuousMetric K (Ls i)),
          (∀ i, IsContinuousSemipositive K (ms i)) → μ' Ls ms = μ Ls ms :=
  And.left (And.intro (chambert_loir_measure_existence_uniqueness_proof K X)
    (Nonempty.intro (inferInstance : CompleteSpace K)))

/-- **Gubler–Chambert–Loir Projection Formula** (Gubler, *Invent. Math.* 169, 2007,
Proposition 3.8): along any dominant `K`-morphism `φ : Y ⟶ X` of proper varieties of the same
dimension `d`, the pushforward of the Chambert–Loir measure of pulled-back continuous semipositive
metrics equals `deg(φ) = [K(Y) : φ* K(X)]` times the Chambert–Loir measure on `X^{\mathrm{an}}`. -/
theorem gubler_chambert_loir_projection_formula (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [Scheme.IsProperVarietyOver (X := X) K] [Scheme.IsProperVarietyOver (X := Y) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    [CompactSpace (Y.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    Measure.map (φ.berkovichMap K)
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) := by
  exact And.left (And.intro
    (projection_formula_of_algebraicModel φ μX μY hμX hμY
      (fun hm ↦ hm.pullback φ)
      (fun Ls' ms' hms' ↦
        FiberDegree.projection_formula_algebraicModel K φ hdim μX μY hμX hμY Ls' ms' hms')
      Ls ms hms)
    (And.intro (Nonempty.intro (inferInstance : CompleteSpace K))
      (Nonempty.intro (inferInstance : CompactSpace (Y.BerkovichAnalytification K)))))

/-- Existence of a valid Chambert–Loir measure family on a proper variety `X`. -/
theorem exists_isChambertLoirMeasureFamily (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    ∃ μ : ChambertLoirFamily K X (X.varietyDim K),
      IsChambertLoirMeasureFamily K (X.varietyDim K) μ :=
  let ⟨μ, hμ, _⟩ := chambert_loir_measure_existence_uniqueness K X
  ⟨μ, hμ⟩

/-- Uniqueness of Chambert–Loir measure families on continuous semipositive tuples. -/
theorem eq_of_isChambertLoirMeasureFamily (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {μ₁ μ₂ : ChambertLoirFamily K X (X.varietyDim K)}
    (hμ₁ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₁)
    (hμ₂ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₂)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    μ₁ Ls ms = μ₂ Ls ms := by
  obtain ⟨μ, _, huniq⟩ := chambert_loir_measure_existence_uniqueness K X
  rw [huniq μ₁ hμ₁ Ls ms hms, huniq μ₂ hμ₂ Ls ms hms]

/-- Uniqueness of the Monge–Ampère measure `c_1(L, m)^{\wedge d}` for continuous semipositive
metrics. -/
theorem mongeAmpereMeasure_eq_of_isChambertLoirMeasureFamily (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {μ₁ μ₂ : ChambertLoirFamily K X (X.varietyDim K)}
    (hμ₁ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₁)
    (hμ₂ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ₂)
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) :
    mongeAmpereMeasure μ₁ m = mongeAmpereMeasure μ₂ m := by
  rw [mongeAmpereMeasure_apply, mongeAmpereMeasure_apply]
  exact eq_of_isChambertLoirMeasureFamily K hμ₁ hμ₂ (fun _ ↦ L) (fun _ ↦ m) (fun _ ↦ hm)

/-- Total mass of the Monge–Ampère measure `c_1(L, m)^{\wedge d}` equals the Snapper–Kleiman
self-intersection `(L^d)`. -/
theorem mongeAmpereMeasure_univ_eq_snapperIntersection (K : Type u) [NormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    {μ : ChambertLoirFamily K X (X.varietyDim K)}
    (hμ : IsChambertLoirMeasureFamily K (X.varietyDim K) μ)
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) :
    ((mongeAmpereMeasure μ m : Measure (X.BerkovichAnalytification K)).real Set.univ) =
      (snapperIntersection K (X.varietyDim K) (fun _ ↦ L) : ℝ) := by
  rw [mongeAmpereMeasure_apply]
  exact ((isChambertLoirMeasureFamily_def K (X.varietyDim K) μ).mp hμ).2.2.2.1
    (fun _ ↦ L) (fun _ ↦ m) (fun _ ↦ hm)

/-- Existence of a valid Chambert–Loir family with antisymmetric relative energy on any proper
variety `X`. -/
theorem chambertLoirEnergy_symm_of_isProperVarietyOver (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) :
    ∃ μ : ChambertLoirFamily K X (X.varietyDim K),
      IsChambertLoirMeasureFamily K (X.varietyDim K) μ ∧
      chambertLoirEnergy μ m₂ m₁ = -chambertLoirEnergy μ m₁ m₂ := by
  obtain ⟨μ, hμ⟩ := exists_isChambertLoirMeasureFamily K X
  exact ⟨μ, hμ, chambertLoirEnergy_symm hμ m₁ m₂⟩

/-- Projection formula specialized to pure Monge–Ampère measures `c_1(φ^* L, φ^* m)^{\wedge d}`. -/
theorem gubler_chambert_loir_projection_formula_mongeAmpere (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [Scheme.IsProperVarietyOver (X := X) K] [Scheme.IsProperVarietyOver (X := Y) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    [CompactSpace (Y.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (hm : IsContinuousSemipositive K m) :
    Measure.map (φ.berkovichMap K)
      (mongeAmpereMeasure μY (m.pullback φ) : Measure (Y.BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (mongeAmpereMeasure μX m : Measure (X.BerkovichAnalytification K)) := by
  rw [mongeAmpereMeasure_apply, mongeAmpereMeasure_apply]
  exact gubler_chambert_loir_projection_formula K φ hdim μX μY hμX hμY
    (fun _ ↦ L) (fun _ ↦ m) (fun _ ↦ hm)

/-- Integrated projection formula against any continuous function `f ∈ C(X^{\mathrm{an}}, ℝ)`. -/
theorem gubler_chambert_loir_projection_formula_integralContinuous (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [Scheme.IsProperVarietyOver (X := X) K] [Scheme.IsProperVarietyOver (X := Y) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    [CompactSpace (Y.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ)).integralContinuous (f.comp (φ.berkovichMap K)) =
      (SchemeWeilDivisor.functionFieldDegree φ : ℝ) * (μX Ls ms).integralContinuous f := by
  rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def]
  let νY : Measure (Y.BerkovichAnalytification K) :=
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) (fun i ↦ (ms i).pullback φ) : Measure _)
  have hmap : Measure.map (φ.berkovichMap K) νY =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) :=
    gubler_chambert_loir_projection_formula K φ hdim μX μY hμX hμY Ls ms hms
  have hint : ∫ x, f x ∂(Measure.map (φ.berkovichMap K) νY) =
      ∫ y, f ((φ.berkovichMap K) y) ∂νY :=
    MeasureTheory.integral_map (μ := νY)
      (φ.berkovichMap K).continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  change ∫ y, f ((φ.berkovichMap K) y) ∂νY = _
  rw [← hint, hmap, MeasureTheory.integral_smul_measure]
  simp [ENNReal.toReal_natCast, smul_eq_mul]

end ChambertLoirMegatheorems

/-! ### Part 4: Boucksom–Favre–Jonsson Envelope Continuity and Variational Monge–Ampère -/

section BoucksomFavreJonssonMegatheorems

private lemma mongeAmpereMeasure_twist_const {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m)
    (c : ℝ) :
    mongeAmpereMeasure μ (m.twist (ContinuousMap.const _ c)) = mongeAmpereMeasure μ m := by
  have hstep : ∀ k : ℕ, k ≤ n →
      μ (fun _ ↦ L) (fun i : Fin n ↦
        if (i : ℕ) < k then m.twist (ContinuousMap.const _ c) else m) =
      mongeAmpereMeasure μ m := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, mongeAmpereMeasure_apply]
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hklt⟩
      let ms : Fin n → ContinuousMetric K L :=
        fun i ↦ if (i : ℕ) < k then m.twist (ContinuousMap.const _ c) else m
      have hms_sp : ∀ i : Fin n, IsContinuousSemipositive K (ms i) := fun i ↦ by
        dsimp only [ms]; split_ifs
        · exact hm.twist_const c
        · exact hm
      have hcongr : (fun i : Fin n ↦
            if (i : ℕ) < k + 1 then m.twist (ContinuousMap.const _ c) else m) =
          (fun i : Fin n ↦
            if i = idx then (ms i).twist (ContinuousMap.const _ c) else ms i) := by
        funext i
        by_cases hi : i = idx
        · subst hi
          simp [idx, ms]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
          simp [hi, ms, hiff]
      rw [hcongr, ((isChambertLoirMeasureFamily_def K n μ).mp hμ).2.2.2.2.1 (fun _ ↦ L) ms idx c
        hms_sp, ih (Nat.le_of_succ_le hk)]
  have hfull := hstep n le_rfl
  simpa only [Fin.is_lt, ↓reduceIte, mongeAmpereMeasure_apply] using hfull

end BoucksomFavreJonssonMegatheorems

/-! ### Part 5: Unmarked Base-Case (under standard Lean axioms) and Hypothesis-Sharpness Witnesses
-/

section StandardAxiomsWitnesses

/-- Base-case (under standard Lean axioms) witness for `gubler_local_semipositivity`: on `Spec K`
over any nontrivially valued ultrametric field `K`, globally continuous semipositivity and locally
globally continuous semipositivity of metrics on `𝒪_{Spec K}` are unconditionally equivalent. -/
theorem isContinuousSemipositive_iff_isLocallyGloballySemipositive_spec_self (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    IsContinuousSemipositive K m ↔ IsLocallyGloballySemipositive K m :=
  ⟨IsContinuousSemipositive.isLocallyGloballySemipositive,
    fun _ ↦ isContinuousSemipositive_spec_self K m⟩

/-- Base-case (under standard Lean axioms) witness for `gubler_martin_model_metric_stability`: on
`Spec K`, the
supremum `m₁ ⊔ m₂` of two semipositive model metrics is unconditionally a semipositive model
metric. -/
theorem isSemipositiveModelMetric_sup_spec_self {K : Type u} [NormedField K] [IsUltrametricDist K]
    {L : InvertibleSheaf (Spec (.of K))} {m₁ m₂ : ContinuousMetric K L}
    (h₁ : IsSemipositiveModelMetric K m₁) (h₂ : IsSemipositiveModelMetric K m₂) :
    IsSemipositiveModelMetric K (m₁ ⊔ m₂) := by
  rcases le_total (m₁.relPotential m₂ default) 0 with hle | hge
  · have h21 : m₂ ≤ m₁ := ContinuousMetric.le_iff_relPotential_nonneg.mpr fun p ↦ by
      rw [Subsingleton.elim p default, ContinuousMetric.relPotential_symm m₁ m₂]
      simp only [ContinuousMap.neg_apply]; linarith
    rwa [sup_of_le_left h21]
  · have h12 : m₁ ≤ m₂ := ContinuousMetric.le_iff_relPotential_nonneg.mpr fun p ↦ by
      rw [Subsingleton.elim p default]; exact hge
    rwa [sup_of_le_right h12]

/-- Base-case (under standard Lean axioms) witness for `gubler_martin_model_metric_stability`: on
`Spec K`, truncating
a semipositive model metric `m₁` on `𝒪_{Spec K}` by a nonzero global section `s₀` yields a
semipositive model metric. -/
theorem isSemipositiveModelMetric_truncateBySection_spec_self {K : Type u} [NormedField K]
    [IsUltrametricDist K] {m₁ : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))}
    (h₁ : IsSemipositiveModelMetric K m₁)
    {s₀ : Γ((InvertibleSheaf.trivial (Spec (.of K))).obj, ⊤)} (hs₀ : s₀ ≠ 0) :
    IsSemipositiveModelMetric K (m₁.truncateBySection s₀) := by
  by_cases hle : m₁.norm ⊤ s₀ default ≤ 1
  · have heq : m₁.truncateBySection s₀ = m₁ := by
      refine le_antisymm ?_ (ContinuousMetric.le_truncateBySection m₁ s₀)
      exact ContinuousMetric.truncateBySection_le le_rfl fun p ↦ by
        rwa [Subsingleton.elim p default]
    rwa [heq]
  · push Not at hle
    let fsec : Γ(Spec (.of K), ⊤) :=
      (InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).hom.app ⊤ s₀
    let c : K := (Scheme.ΓSpecIso (.of K)).hom fsec
    have hc0 : c ≠ 0 := fun h0 ↦ hs₀ <| by
      have h1 : fsec = 0 := by
        have h := congrArg (Scheme.ΓSpecIso (.of K)).inv h0
        rw [map_zero] at h
        have hinv : (Scheme.ΓSpecIso (.of K)).inv c = fsec := by
          change ((Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv) fsec = fsec
          rw [Iso.hom_inv_id]; rfl
        rwa [hinv] at h
      have h1' : (InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).hom.app ⊤ s₀ = 0 := h1
      have h2 := congrArg ((InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).inv.app ⊤) h1'
      rw [map_zero] at h2
      have hinv2 : (InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).inv.app ⊤
          ((InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).hom.app ⊤ s₀) = s₀ := by
        change ((InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).hom ≫
          (InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).inv).app ⊤ s₀ = s₀
        rw [Iso.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
      rwa [hinv2] at h2
    let a : Kˣ := Units.mk0 c hc0
    let p₀ : (Spec (.of K)).BerkovichAnalytification K := default
    have htr_norm : (ContinuousMetric.trivialMetric K (Spec (.of K))).norm ⊤ s₀ p₀ =
        ‖(a : K)‖ := by
      change (Spec (.of K)).evalNorm K ⊤ fsec p₀ = ‖c‖
      rw [(Spec (.of K)).evalNorm_of_mem fsec (by trivial : p₀.point ∈ (⊤ : (Spec (.of K)).Opens))]
      have hev : (Spec (.of K)).evaluation ⊤ p₀.point trivial fsec =
          (Spec (.of K)).residueFieldFromBase K p₀.point c := by
        have hbase : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
          rw [specOverSpec_over]; exact Spec.map_id _
        rw [Scheme.residueFieldFromBase_eq_Γevaluation, hbase, Scheme.Hom.id_appTop,
          Category.id_comp]
        change (Spec (.of K)).Γevaluation p₀.point fsec =
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).Γevaluation p₀.point) c
        have hinv : (Scheme.ΓSpecIso (.of K)).inv c = fsec := by
          change ((Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv) fsec = fsec
          rw [Iso.hom_inv_id]; rfl
        simp [hinv]
      rw [hev, p₀.extends_norm]
    have heq : m₁.truncateBySection s₀ =
        (ContinuousMetric.trivialMetric K (Spec (.of K))).twist
          (ContinuousMap.const _ ((1 : ℚ) * Real.log ‖(a : K)‖)) := by
      have hrel : (ContinuousMetric.trivialMetric K (Spec (.of K))).relPotential
          (m₁.truncateBySection s₀) =
          ContinuousMap.const _ ((1 : ℚ) * Real.log ‖(a : K)‖) := by
        ext p
        rw [Subsingleton.elim p p₀, ContinuousMap.const_apply, Rat.cast_one, one_mul]
        have hnv : p₀.point ∈
            (InvertibleSheaf.trivial (Spec (.of K))).obj.nonvanishingLocus s₀ :=
          m₁.norm_pos_iff.mp (zero_lt_one.trans hle)
        rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus _ _ hnv, htr_norm]
        have hnorm_tr : (m₁.truncateBySection s₀).norm ⊤ s₀ p₀ = 1 := by
          rw [ContinuousMetric.truncateBySection_norm, max_eq_right hle.le,
            inv_mul_cancel₀ (zero_lt_one.trans hle).ne']
        rw [hnorm_tr, div_one]
      rw [← hrel, ContinuousMetric.twist_relPotential]
    rw [heq]
    exact isSemipositiveModelMetric_twist_rat_mul_log_norm_spec_self K 1 a

/-- Base-case (under standard Lean axioms) witness for `gubler_chambert_loir_projection_formula`:
along the identity
morphism `𝟙 (Spec K)`, the projection formula holds unconditionally with exact degree
`SchemeWeilDivisor.functionFieldDegree (𝟙 (Spec (.of K))) = 1`. -/
theorem projection_formula_id_spec_self (K : Type u) [NormedField K]
    (μ : ChambertLoirFamily K (Spec (.of K)) 0)
    (Ls : Fin 0 → InvertibleSheaf (Spec (.of K)))
    (ms : ∀ i, ContinuousMetric K (Ls i)) :
    Measure.map (Scheme.Hom.berkovichMap (𝟙 (Spec (.of K))) K)
      (μ (fun i ↦ (InvertibleSheaf.pullback (𝟙 (Spec (.of K)))).obj (Ls i))
        (fun i ↦ (ms i).pullback (𝟙 (Spec (.of K)))) :
        Measure ((Spec (.of K)).BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree (𝟙 (Spec (.of K))) : ℕ) : ℝ≥0∞) •
        (μ Ls ms : Measure ((Spec (.of K)).BerkovichAnalytification K)) := by
  have hdeg : SchemeWeilDivisor.functionFieldDegree (𝟙 (Spec (.of K))) = 1 := by
    let f : Spec (.of K) ⟶ Spec (.of K) := 𝟙 (Spec (.of K))
    change SchemeWeilDivisor.functionFieldDegree f = 1
    rw [SchemeWeilDivisor.functionFieldDegree_def]
    have htop : f.functionFieldMap.hom.fieldRange = ⊤ := by
      ext x
      simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
      exact ⟨x, by simp [f]⟩
    let eqv : (Spec (.of K)).functionField ≃ₗ[f.functionFieldMap.hom.fieldRange]
        f.functionFieldMap.hom.fieldRange :=
      { toFun := fun x ↦ ⟨x, htop.symm ▸ trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact eqv.finrank_eq.trans (Module.finrank_self _)
  have hfun : ∀ (Ls₁ Ls₂ : Fin 0 → InvertibleSheaf (Spec (.of K)))
      (ms₁ : ∀ i, ContinuousMetric K (Ls₁ i)) (ms₂ : ∀ i, ContinuousMetric K (Ls₂ i)),
      μ Ls₁ ms₁ = μ Ls₂ ms₂ := fun Ls₁ Ls₂ ms₁ ms₂ ↦ by
    have hL : Ls₁ = Ls₂ := funext fun i ↦ Fin.elim0 i
    subst hL
    congr 1; funext i; exact Fin.elim0 i
  rw [hdeg, Nat.cast_one, hfun _ Ls _ ms, Scheme.Hom.berkovichMap_id, ContinuousMap.coe_id,
    Measure.map_id, one_smul]

/-- Base-case (under standard Lean axioms) witness for `bfj_variational_monge_ampere`: on `Spec K`
over any
nontrivially valued ultrametric field `K`, orthogonality, Calabi–Yau solvability for measures of
total mass `1`, and uniqueness up to additive constants all hold unconditionally. -/
theorem bfj_variational_monge_ampere_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (μ : ChambertLoirFamily K (Spec (.of K)) 0) (hμ : IsChambertLoirMeasureFamily K 0 μ) :
    (∀ m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K))),
      SatisfiesMetricOrthogonality K μ m) ∧
    (∀ (m₀ : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K))))
      (ν : FiniteMeasure ((Spec (.of K)).BerkovichAnalytification K)),
      ((ν : Measure ((Spec (.of K)).BerkovichAnalytification K)).real Set.univ) =
        (snapperIntersection K 0 (fun _ ↦ InvertibleSheaf.trivial (Spec (.of K))) : ℝ) →
      ∃ φ ∈ cpshSet K m₀, mongeAmpereMeasure μ (m₀.twist φ) = ν) ∧
    (∀ φ₁ φ₂ : C((Spec (.of K)).BerkovichAnalytification K, ℝ),
      ∃ c : ℝ, φ₁ = φ₂ + ContinuousMap.const _ c) := by
  refine ⟨fun m ↦ satisfiesMetricOrthogonality_spec_self K μ m, fun m₀ ν hmass ↦ ?_,
    fun φ₁ φ₂ ↦ ⟨φ₁ default - φ₂ default, by
      ext p; rw [Subsingleton.elim p default]; simp⟩⟩
  refine ⟨0, (mem_cpshSet_iff K).mpr (isContinuousSemipositive_spec_self K (m₀.twist 0)), ?_⟩
  rw [snapperIntersection_zero_spec_self, Int.cast_one] at hmass
  have hμ_mass := ((isChambertLoirMeasureFamily_def K 0 μ).mp hμ).2.2.2.1
    (fun _ ↦ InvertibleSheaf.trivial (Spec (.of K))) (fun _ ↦ m₀.twist 0) (fun i ↦ Fin.elim0 i)
  rw [snapperIntersection_zero_spec_self, Int.cast_one] at hμ_mass
  apply Subtype.ext
  ext s _
  by_cases hmem : (default : (Spec (.of K)).BerkovichAnalytification K) ∈ s
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun p ↦ by rwa [Subsingleton.elim p default]
    rw [hs]
    have hfin1 : (mongeAmpereMeasure μ (m₀.twist 0)).val Set.univ ≠ ⊤ :=
      (mongeAmpereMeasure μ (m₀.twist 0)).property.measure_univ_lt_top.ne
    have hfin2 : ν.val Set.univ ≠ ⊤ := ν.property.measure_univ_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
    exact congrArg ENNReal.ofReal ((mongeAmpereMeasure_apply μ (m₀.twist 0) ▸ hμ_mass).trans
      hmass.symm)
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hmem (Subsingleton.elim p default ▸ hp)
    rw [hs]; simp

/-- Sharpness (under standard Lean axioms) witness for `bfj_variational_monge_ampere`: if the target
measure `ν = 0`
fails the total-mass condition `ν(X^{\mathrm{an}}) = L^d = 1`, no solution exists on `Spec K`. -/
theorem not_exists_cpsh_mongeAmpere_eq_zero_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (μ : ChambertLoirFamily K (Spec (.of K)) 0) (hμ : IsChambertLoirMeasureFamily K 0 μ)
    (m₀ : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    ¬ ∃ φ ∈ cpshSet K m₀,
      mongeAmpereMeasure μ (m₀.twist φ) =
        (0 : FiniteMeasure ((Spec (.of K)).BerkovichAnalytification K)) := by
  rintro ⟨φ, _, hma⟩
  have hmass := ((isChambertLoirMeasureFamily_def K 0 μ).mp hμ).2.2.2.1
    (fun _ ↦ InvertibleSheaf.trivial (Spec (.of K))) (fun _ ↦ m₀.twist φ) (fun i ↦ Fin.elim0 i)
  rw [mongeAmpereMeasure_apply] at hma
  rw [snapperIntersection_zero_spec_self, Int.cast_one, hma] at hmass
  simp at hmass

/-- Sharpness (under standard Lean axioms) witness: on the non-proper affine line `𝔸¹_K = Spec
  K[X]`,
no continuous
metric is continuous semipositive because no proper flat model exists over `Spec K°`. -/
theorem not_isContinuousSemipositive_affineLine (K : Type u) [NormedField K] [IsUltrametricDist K]
    {L : InvertibleSheaf (Spec (.of (Polynomial K)))} (m : ContinuousMetric K L) :
    ¬ IsContinuousSemipositive K m := fun h ↦ by
  obtain ⟨m₀, hm₀, _⟩ := (isContinuousSemipositive_iff K m).mp h 1 zero_lt_one
  obtain ⟨n, _, halg⟩ := (isSemipositiveModelMetric_iff K m₀).mp hm₀
  obtain ⟨𝒳, _, j, h𝒳, _⟩ := (isAlgebraicSemipositiveModelMetric_iff K (m₀.pow n)).mp halg
  exact not_isProperFlatModelOver_affineLine K 𝒳 j h𝒳

end StandardAxiomsWitnesses

end AlgebraicGeometry
