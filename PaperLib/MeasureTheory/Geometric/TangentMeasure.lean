module

public import PaperLib.MeasureTheory.Geometric.FlatSeminorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preiss Tangent Measure Cones, Dilation Cones, and the Closed-Basis Theorem

Building on `PaperLib.MeasureTheory.Geometric.FlatSeminorm`, this module develops David Preiss's
theory of measure cones, dilation cones ($d$-cones), unit flat-mass bases, and tangent measure cones
$\mathrm{Tan}(\mu, x)$ and $\mathrm{Tan}_\alpha(\mu, x)$:

1. **Measure cones, dilation cones, and tangent measure cones**: `MeasureTheory.IsMeasureCone`,
   `MeasureTheory.IsDilationCone`, `MeasureTheory.unitFlatBasis`,
   `MeasureTheory.HasClosedUnitBasis`, `MeasureTheory.tangentMeasureCone`, and
   `MeasureTheory.alphaTangentMeasures`.
2. **Locality and dilation-cone structure**: neighborhood locality of $\mathrm{Tan}(\mu, x)$ and
   $\mathrm{Tan}_\alpha(\mu, x)$, the inclusion $\mathrm{Tan}_\alpha(\mu, x) \setminus \{0\}
   \subseteq \mathrm{Tan}(\mu, x)$, and the dilation-cone theorem
   `MeasureTheory.isDilationCone_tangentMeasureCone`.
3. **Closed-basis equivalence and Preiss's closed-basis theorem**: on proper nontrivial real normed
   Borel spaces, a $d$-cone has a closed unit basis if and only if it is sequentially closed under
   `MeasureTheory.TendstoLocalFlat` among nonzero locally finite measures
   (`MeasureTheory.IsDilationCone.hasClosedUnitBasis_iff`), and every Borel measure has a closed
   tangent unit basis (`MeasureTheory.hasClosedUnitBasis_tangentMeasureCone`).
4. **Euclidean witnesses**: on $\mathbb{R}^n$ ($n \ge 1$), $\mathrm{Tan}(\mathcal{L}^n, x) =
   \{c \mathcal{L}^n : c > 0\}$, the Dirac ray $\{c \delta_0 : c > 0\}$ is a nonempty $d$-cone with
   unit basis $\{\delta_0\}$ and `MeasureTheory.HasClosedUnitBasis`, whereas the punctured $d$-cone
   $\{\nu \ne 0 : \nu \text{ locally finite and } \nu(\{0\}) = 0\}$ fails
   `MeasureTheory.HasClosedUnitBasis`.

## Main declarations

- `MeasureTheory.IsMeasureCone`, `MeasureTheory.IsDilationCone`, `MeasureTheory.unitFlatBasis`,
  `MeasureTheory.HasClosedUnitBasis`
- `MeasureTheory.tangentMeasureCone`, `MeasureTheory.alphaTangentMeasures`
- `MeasureTheory.tangentMeasureCone_congr_of_restrict_eq`,
  `MeasureTheory.alphaTangentMeasures_congr_of_restrict_eq`,
  `MeasureTheory.isDilationCone_tangentMeasureCone`
- `MeasureTheory.IsDilationCone.hasClosedUnitBasis_iff`,
  `MeasureTheory.hasClosedUnitBasis_tangentMeasureCone`
- `MeasureTheory.tangentMeasureCone_volume_euclideanSpace`,
  `MeasureTheory.unitFlatBasis_diracZeroRay`,
  `MeasureTheory.not_hasClosedUnitBasis_puncturedMeasures`
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section MeasureCones

variable {E : Type*} [MeasurableSpace E]

/-- A family $\mathfrak{M}$ of measures on $E$ is a *measure cone* if $0 \notin \mathfrak{M}$ and
$c\mu \in \mathfrak{M}$ for every $\mu \in \mathfrak{M}$ and $c \in (0, \infty)$. -/
def IsMeasureCone (M : Set (Measure E)) : Prop :=
  (0 : Measure E) ∉ M ∧ ∀ μ ∈ M, ∀ c : ℝ≥0, 0 < c → c • μ ∈ M

/-- Definitional unfolding of `MeasureTheory.IsMeasureCone`. -/
lemma isMeasureCone_def (M : Set (Measure E)) :
    IsMeasureCone M = ((0 : Measure E) ∉ M ∧ ∀ μ ∈ M, ∀ c : ℝ≥0, 0 < c → c • μ ∈ M) := rfl

/-- Characterization of `MeasureTheory.IsMeasureCone` by exclusion of `0` and positive scaling. -/
@[simp, grind =]
lemma isMeasureCone_iff {M : Set (Measure E)} :
    IsMeasureCone M ↔ (0 : Measure E) ∉ M ∧ ∀ μ ∈ M, ∀ c : ℝ≥0, 0 < c → c • μ ∈ M := Iff.rfl

/-- The zero measure does not belong to any measure cone. -/
lemma IsMeasureCone.zero_notMem {M : Set (Measure E)} (hM : IsMeasureCone M) :
    (0 : Measure E) ∉ M := hM.1

/-- Every element of a measure cone is nonzero. -/
lemma IsMeasureCone.ne_zero {M : Set (Measure E)} (hM : IsMeasureCone M) {μ : Measure E}
    (hμ : μ ∈ M) : μ ≠ 0 := fun h0 ↦ hM.1 (h0 ▸ hμ)

/-- A measure cone is closed under strictly positive `ℝ≥0` scalar multiplication. -/
lemma IsMeasureCone.smul_mem {M : Set (Measure E)} (hM : IsMeasureCone M) {μ : Measure E}
    (hμ : μ ∈ M) {c : ℝ≥0} (hc : 0 < c) : c • μ ∈ M := hM.2 μ hμ c hc

private lemma smul_measure_ne_zero {c : ℝ≥0} (hc : 0 < c) {ν : Measure E} (hν : ν ≠ 0) :
    c • ν ≠ 0 := by
  intro h0; apply hν; ext S _
  have hS := congr_arg (fun m : Measure E ↦ m S) h0
  change (c : ℝ≥0∞) * ν S = 0 at hS
  simpa using (mul_eq_zero.mp hS).resolve_left (ENNReal.coe_ne_zero.mpr hc.ne')

end MeasureCones

section UnitFlatBasis

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- Preiss's unit flat-mass basis $\mathfrak{M}_1 := \{\Psi \in \mathfrak{M} : F_1(\Psi) = 1\}$. -/
def unitFlatBasis (M : Set (Measure E)) : Set (Measure E) :=
  {Ψ ∈ M | preissBallFlatMass 1 Ψ = 1}

/-- Definitional unfolding of `MeasureTheory.unitFlatBasis`. -/
lemma unitFlatBasis_def (M : Set (Measure E)) :
    unitFlatBasis M = {Ψ ∈ M | preissBallFlatMass 1 Ψ = 1} := rfl

/-- Membership characterization for `MeasureTheory.unitFlatBasis`. -/
@[simp, grind =]
lemma mem_unitFlatBasis_iff {M : Set (Measure E)} {Ψ : Measure E} :
    Ψ ∈ unitFlatBasis M ↔ Ψ ∈ M ∧ preissBallFlatMass 1 Ψ = 1 := Iff.rfl

/-- The unit flat-mass basis of `M` is a subset of `M`. -/
lemma unitFlatBasis_subset (M : Set (Measure E)) : unitFlatBasis M ⊆ M := fun _ h ↦ h.1

/-- A family $\mathfrak{M}$ has a *closed unit basis* if every sequence in $\mathfrak{M}_1$
converging in the local flat topology to a locally finite measure $\Psi$ has limit
$\Psi \in \mathfrak{M}_1$. -/
def HasClosedUnitBasis (M : Set (Measure E)) : Prop :=
  ∀ (Ψs : ℕ → Measure E) (Ψ : Measure E),
    (∀ i, Ψs i ∈ unitFlatBasis M) → IsLocallyFiniteMeasure Ψ →
      TendstoLocalFlat Ψs Ψ → Ψ ∈ unitFlatBasis M

/-- Definitional unfolding of `MeasureTheory.HasClosedUnitBasis`. -/
lemma hasClosedUnitBasis_def (M : Set (Measure E)) :
    HasClosedUnitBasis M = ∀ (Ψs : ℕ → Measure E) (Ψ : Measure E),
      (∀ i, Ψs i ∈ unitFlatBasis M) → IsLocallyFiniteMeasure Ψ →
        TendstoLocalFlat Ψs Ψ → Ψ ∈ unitFlatBasis M := rfl

/-- Sequential local-flat closedness characterization of `MeasureTheory.HasClosedUnitBasis`. -/
@[simp, grind =]
lemma hasClosedUnitBasis_iff {M : Set (Measure E)} :
    HasClosedUnitBasis M ↔ ∀ (Ψs : ℕ → Measure E) (Ψ : Measure E),
      (∀ i, Ψs i ∈ unitFlatBasis M) → IsLocallyFiniteMeasure Ψ →
        TendstoLocalFlat Ψs Ψ → Ψ ∈ unitFlatBasis M := Iff.rfl

end UnitFlatBasis

section DilationAndTangentCones

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A family $\mathfrak{M}$ of measures on a real normed space $E$ is a *dilation cone* ($d$-cone)
if it is a measure cone closed under origin blow-ups $T_{0, r\#}\mu$ for all $r > 0$. -/
def IsDilationCone (M : Set (Measure E)) : Prop :=
  IsMeasureCone M ∧ ∀ μ ∈ M, ∀ r : ℝ, 0 < r → blowUpMeasure 0 r μ ∈ M

/-- Definitional unfolding of `MeasureTheory.IsDilationCone`. -/
lemma isDilationCone_def (M : Set (Measure E)) :
    IsDilationCone M = (IsMeasureCone M ∧ ∀ μ ∈ M, ∀ r : ℝ, 0 < r → blowUpMeasure 0 r μ ∈ M) := rfl

/-- Characterization of `MeasureTheory.IsDilationCone` as a measure cone closed under origin
blow-ups. -/
@[simp, grind =]
lemma isDilationCone_iff {M : Set (Measure E)} :
    IsDilationCone M ↔ IsMeasureCone M ∧ ∀ μ ∈ M, ∀ r : ℝ, 0 < r → blowUpMeasure 0 r μ ∈ M :=
  Iff.rfl

/-- Every dilation cone is a measure cone. -/
lemma IsDilationCone.isMeasureCone {M : Set (Measure E)} (hM : IsDilationCone M) :
    IsMeasureCone M := hM.1

/-- A dilation cone is closed under origin blow-ups `blowUpMeasure 0 r` for all `r > 0`. -/
lemma IsDilationCone.blowUpMeasure_zero_mem {M : Set (Measure E)} (hM : IsDilationCone M)
    {μ : Measure E} (hμ : μ ∈ M) {r : ℝ} (hr : 0 < r) : blowUpMeasure 0 r μ ∈ M :=
  hM.2 μ hμ r hr

/-- Preiss's tangent measure cone $\mathrm{Tan}(\mu, x)$ of $\mu$ at $x \in E$: all nonzero locally
finite measures $\nu$ of the form $\lim_{i \to \infty} c_i T_{x, r_i\#}\mu$ in the local flat
topology for $r_i > 0$ with $r_i \to 0$ and $c_i > 0$. -/
def tangentMeasureCone (μ : Measure E) (x : E) : Set (Measure E) :=
  {ν | ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
    ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
      ∃ cs : ℕ → ℝ≥0, (∀ i, 0 < cs i) ∧
        TendstoLocalFlat (fun i ↦ cs i • blowUpMeasure x (rs i) μ) ν}

/-- Definitional unfolding of `MeasureTheory.tangentMeasureCone`. -/
lemma tangentMeasureCone_def (μ : Measure E) (x : E) :
    tangentMeasureCone μ x = {ν | ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
        ∃ cs : ℕ → ℝ≥0, (∀ i, 0 < cs i) ∧
          TendstoLocalFlat (fun i ↦ cs i • blowUpMeasure x (rs i) μ) ν} := rfl

/-- Membership characterization for `MeasureTheory.tangentMeasureCone`. -/
@[simp, grind =]
lemma mem_tangentMeasureCone_iff {μ : Measure E} {x : E} {ν : Measure E} :
    ν ∈ tangentMeasureCone μ x ↔ ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
        ∃ cs : ℕ → ℝ≥0, (∀ i, 0 < cs i) ∧
          TendstoLocalFlat (fun i ↦ cs i • blowUpMeasure x (rs i) μ) ν := Iff.rfl

/-- Preiss's $\alpha$-dimensional tangent measures $\mathrm{Tan}_\alpha(\mu, x)$: locally finite
limits of $r_i^{-\alpha} T_{x, r_i\#}\mu$ in the local flat topology as $r_i \downarrow 0$. -/
def alphaTangentMeasures (α : ℝ) (μ : Measure E) (x : E) : Set (Measure E) :=
  {ν | IsLocallyFiniteMeasure ν ∧
    ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
      TendstoLocalFlat (fun i ↦ Real.toNNReal (rs i ^ (-α)) • blowUpMeasure x (rs i) μ) ν}

/-- Definitional unfolding of `MeasureTheory.alphaTangentMeasures`. -/
lemma alphaTangentMeasures_def (α : ℝ) (μ : Measure E) (x : E) :
    alphaTangentMeasures α μ x = {ν | IsLocallyFiniteMeasure ν ∧
      ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
        TendstoLocalFlat (fun i ↦ Real.toNNReal (rs i ^ (-α)) • blowUpMeasure x (rs i) μ) ν} := rfl

/-- Membership characterization for `MeasureTheory.alphaTangentMeasures`. -/
@[simp, grind =]
lemma mem_alphaTangentMeasures_iff {α : ℝ} {μ : Measure E} {x : E} {ν : Measure E} :
    ν ∈ alphaTangentMeasures α μ x ↔ IsLocallyFiniteMeasure ν ∧
      ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
        TendstoLocalFlat (fun i ↦ Real.toNNReal (rs i ^ (-α)) • blowUpMeasure x (rs i) μ) ν :=
  Iff.rfl

/-- Every nonzero $\alpha$-tangent measure belongs to Preiss's tangent measure cone:
$\mathrm{Tan}_\alpha(\mu, x) \setminus \{0\} \subseteq \mathrm{Tan}(\mu, x)$. -/
theorem alphaTangentMeasures_diff_zero_subset_tangentMeasureCone (α : ℝ) (μ : Measure E) (x : E) :
    alphaTangentMeasures α μ x \ {0} ⊆ tangentMeasureCone μ x := by
  rintro ν ⟨⟨hloc, rs, hrs_pos, hrs_lim, hlim⟩, hne⟩
  exact ⟨mem_singleton_iff.not.mp hne, hloc, rs, hrs_pos, hrs_lim,
    fun i ↦ Real.toNNReal (rs i ^ (-α)),
    fun i ↦ Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (hrs_pos i) (-α)), hlim⟩

/-- Sequential closedness of `MeasureTheory.tangentMeasureCone` among nonzero locally finite
measures under local flat convergence, proved via Preiss's diagonalization argument. -/
theorem mem_tangentMeasureCone_of_tendstoLocalFlat {μ : Measure E} {x : E}
    {νs : ℕ → Measure E} {ν : Measure E} (hνs : ∀ k, νs k ∈ tangentMeasureCone μ x)
    (hν_loc : IsLocallyFiniteMeasure ν) (hν_ne : ν ≠ 0) (hlim : TendstoLocalFlat νs ν) :
    ν ∈ tangentMeasureCone μ x := by
  classical
  have hex : ∀ k : ℕ, ∃ r : ℝ, ∃ c : ℝ≥0, 0 < r ∧ r < ((k : ℝ) + 1)⁻¹ ∧ 0 < c ∧
      preissBallFlatSeminorm ((k : ℝ) + 1) (c • blowUpMeasure x r μ) (νs k) <
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    obtain ⟨-, -, rs, hrs_pos, hrs_lim, cs, hcs_pos, hflat⟩ := hνs k
    have hk_real : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hk_enn : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (by finiteness)
    have hev1 := hrs_lim.eventually (gt_mem_nhds hk_real)
    have hev2 := (tendstoLocalFlat_iff.mp hflat ((k : ℝ) + 1) (by positivity)).eventually
      (gt_mem_nhds hk_enn)
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    exact ⟨rs j, cs j, hrs_pos j, hj1, hcs_pos j, hj2⟩
  choose rs cs hrs_pos hrs_lt hcs_pos hflat_lt using hex
  have hrs_lim : Tendsto rs atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun k ↦ (hrs_pos k).le) (Eventually.of_forall fun k ↦ (hrs_lt k).le)
  refine ⟨hν_ne, hν_loc, rs, hrs_pos, hrs_lim, cs, hcs_pos, tendstoLocalFlat_iff.mpr fun R hR ↦ ?_⟩
  have hinv_enn : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by simp [Function.comp_apply]
  have hsum : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹ + preissBallFlatSeminorm R (νs k) ν)
      atTop (𝓝 0) := by simpa using hinv_enn.add (tendstoLocalFlat_iff.mp hlim R hR)
  obtain ⟨K, hK⟩ := exists_nat_ge R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hRk : R ≤ (k : ℝ) + 1 := hK.trans (by exact_mod_cast ( hk.trans (Nat.le_succ k) ))
  calc
    preissBallFlatSeminorm R (cs k • blowUpMeasure x (rs k) μ) ν
      ≤ preissBallFlatSeminorm R (cs k • blowUpMeasure x (rs k) μ) (νs k) +
          preissBallFlatSeminorm R (νs k) ν := preissBallFlatSeminorm_triangle R _ (νs k) ν
    _ ≤ preissBallFlatSeminorm ((k : ℝ) + 1) (cs k • blowUpMeasure x (rs k) μ) (νs k) +
          preissBallFlatSeminorm R (νs k) ν :=
        add_le_add (preissBallFlatSeminorm_mono hRk _ _) le_rfl
    _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ + preissBallFlatSeminorm R (νs k) ν :=
        add_le_add (hflat_lt k).le le_rfl

section BorelLocalityAndDilation

variable [BorelSpace E]

private lemma tendstoLocalFlat_blowUpMeasure_zero {μs : ℕ → Measure E} {μ : Measure E}
    (h : TendstoLocalFlat μs μ) {s : ℝ} (hs : 0 < s) :
    TendstoLocalFlat (fun i ↦ blowUpMeasure 0 s (μs i)) (blowUpMeasure 0 s μ) := by
  rw [tendstoLocalFlat_iff]
  intro R hR
  simp_rw [preissBallFlatSeminorm_blowUpMeasure_zero hs R]
  have hinv : (ENNReal.ofReal s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne'
  simpa using ENNReal.Tendsto.const_mul (tendstoLocalFlat_iff.mp h (R * s) (mul_pos hR hs))
    (Or.inr hinv)

private lemma tendstoLocalFlat_smul_blowUpMeasure_congr_of_restrict_eq {μ σ : Measure E} {x : E}
    {U : Set E} (hU : U ∈ 𝓝 x) (hμσ : μ.restrict U = σ.restrict U) {rs : ℕ → ℝ}
    (hrs_pos : ∀ i, 0 < rs i) (hrs_lim : Tendsto rs atTop (𝓝 0)) (cs : ℕ → ℝ≥0)
    (ν : Measure E) :
    TendstoLocalFlat (fun i ↦ cs i • blowUpMeasure x (rs i) μ) ν ↔
      TendstoLocalFlat (fun i ↦ cs i • blowUpMeasure x (rs i) σ) ν := by
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.mp hU
  refine TendstoLocalFlat.congr fun R hR ↦ ?_
  have hRrs : Tendsto (fun i ↦ R * rs i) atTop (𝓝 (0 : ℝ)) := by
    simpa using hrs_lim.const_mul R
  filter_upwards [hRrs.eventually (gt_mem_nhds hδ_pos)] with i hi
  have hsub : Metric.closedBall x (R * rs i) ⊆ Metric.ball x δ :=
    Metric.closedBall_subset_ball hi
  have hF0 : preissFlatSeminorm (Metric.closedBall x (R * rs i)) μ σ = 0 :=
    preissFlatSeminorm_eq_zero_of_restrict_eq hsub hδU Metric.isOpen_ball.measurableSet hμσ
  rw [preissFlatSeminorm_closedBall_mul (hrs_pos i) R μ σ] at hF0
  have hball0 : preissBallFlatSeminorm R (blowUpMeasure x (rs i) μ) (blowUpMeasure x (rs i) σ) =
      0 := (mul_eq_zero.mp hF0).resolve_left (ENNReal.ofReal_pos.mpr (hrs_pos i)).ne'
  rw [preissBallFlatSeminorm_smul, hball0, mul_zero]

/-- **Neighborhood locality of Preiss's tangent measure cone**: if $\mu \llcorner U =
\sigma \llcorner U$ on a neighborhood $U \in \mathcal{N}(x)$, then
$\mathrm{Tan}(\mu, x) = \mathrm{Tan}(\sigma, x)$. -/
theorem tangentMeasureCone_congr_of_restrict_eq {μ σ : Measure E} {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (hμσ : μ.restrict U = σ.restrict U) :
    tangentMeasureCone μ x = tangentMeasureCone σ x := by
  ext ν; simp only [mem_tangentMeasureCone_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun rs ↦
    and_congr_right fun hrs_pos ↦ and_congr_right fun hrs_lim ↦ exists_congr fun cs ↦
      and_congr_right fun _ ↦
        tendstoLocalFlat_smul_blowUpMeasure_congr_of_restrict_eq hU hμσ hrs_pos hrs_lim cs ν

/-- **Neighborhood locality of $\alpha$-tangent measures**: if $\mu \llcorner U =
\sigma \llcorner U$ on $U \in \mathcal{N}(x)$, then $\mathrm{Tan}_\alpha(\mu, x) =
\mathrm{Tan}_\alpha(\sigma, x)$. -/
theorem alphaTangentMeasures_congr_of_restrict_eq (α : ℝ) {μ σ : Measure E} {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (hμσ : μ.restrict U = σ.restrict U) :
    alphaTangentMeasures α μ x = alphaTangentMeasures α σ x := by
  ext ν; simp only [mem_alphaTangentMeasures_iff]
  refine and_congr_right fun _ ↦ exists_congr fun rs ↦
    and_congr_right fun hrs_pos ↦ and_congr_right fun hrs_lim ↦
      tendstoLocalFlat_smul_blowUpMeasure_congr_of_restrict_eq hU hμσ hrs_pos hrs_lim _ ν

/-- **Dilation-cone structure of Preiss's tangent measure cone**: for every Borel measure $\mu$ on
$E$ and every $x \in E$, $\mathrm{Tan}(\mu, x)$ is a dilation cone ($d$-cone). -/
theorem isDilationCone_tangentMeasureCone (μ : Measure E) (x : E) :
    IsDilationCone (tangentMeasureCone μ x) := by
  refine ⟨⟨fun h0 ↦ h0.1 rfl, ?_⟩, ?_⟩
  · rintro ν ⟨hν_ne, hν_loc, rs, hrs_pos, hrs_lim, cs, hcs_pos, hlim⟩ c hc
    have : IsLocallyFiniteMeasure ν := hν_loc
    refine ⟨smul_measure_ne_zero hc hν_ne, inferInstance, rs, hrs_pos, hrs_lim,
      fun i ↦ c * cs i, fun i ↦ mul_pos hc (hcs_pos i), ?_⟩
    simpa only [mul_smul] using hlim.smul c
  · rintro ν ⟨hν_ne, hν_loc, rs, hrs_pos, hrs_lim, cs, hcs_pos, hlim⟩ s hs
    have : IsLocallyFiniteMeasure ν := hν_loc
    refine ⟨(blowUpMeasure_eq_zero_iff hs.ne').not.mpr hν_ne,
      isLocallyFiniteMeasure_blowUpMeasure 0 hs.ne' ν, fun i ↦ rs i * s,
      fun i ↦ mul_pos (hrs_pos i) hs, by simpa using hrs_lim.mul_const s, cs, hcs_pos, ?_⟩
    have hlim' := tendstoLocalFlat_blowUpMeasure_zero hlim hs
    refine (TendstoLocalFlat.congr fun r _ ↦ Eventually.of_forall fun i ↦ ?_).mp hlim'
    rw [blowUpMeasure_nnreal_smul, blowUpMeasure_zero_blowUpMeasure (hrs_pos i).ne',
      preissBallFlatSeminorm_self]

end BorelLocalityAndDilation

end DilationAndTangentCones

section SeminormedHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

private lemma tendstoLocalFlat_smul_of_tendsto {cs : ℕ → ℝ≥0} {c : ℝ≥0}
    (hc : Tendsto cs atTop (𝓝 c)) {σs : ℕ → Measure E} {σ : Measure E}
    (hσs : TendstoLocalFlat σs σ) (hfin : ∀ r : ℝ, 0 < r → preissBallFlatMass r σ ≠ ⊤) :
    TendstoLocalFlat (fun i ↦ cs i • σs i) (c • σ) := by
  rw [tendstoLocalFlat_iff]
  intro r hr
  have h1 : Tendsto (fun i ↦ (cs i : ℝ≥0∞) * preissBallFlatSeminorm r (σs i) σ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul (ENNReal.tendsto_coe.mpr hc) (Or.inr ENNReal.zero_ne_top)
      (tendstoLocalFlat_iff.mp hσs r hr) (Or.inr ENNReal.coe_ne_top)
  have h2 : Tendsto (fun i ↦ edist (cs i) c * preissBallFlatMass r σ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_iff_edist_tendsto_0.mp hc) (Or.inr (hfin r hr))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1.add h2) (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun i ↦ ?_)
  refine (preissBallFlatSeminorm_triangle r (cs i • σs i) (cs i • σ) (c • σ)).trans ?_
  rw [preissBallFlatSeminorm_smul, preissBallFlatSeminorm_def r (cs i • σ) (c • σ),
    preissFlatSeminorm_smul_same (cs i) c (preissBallFlatMass_def r σ ▸ hfin r hr),
    ENNReal.edist_coe, ← preissBallFlatMass_def]

end SeminormedHelpers

section MetricUniqueness

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma eq_of_forall_preissBallFlatSeminorm_eq_zero {μ σ : Measure E}
    (hμ : ∀ r : ℝ, 0 < r → μ (Metric.closedBall 0 r) ≠ ⊤)
    (hσ : ∀ r : ℝ, 0 < r → σ (Metric.closedBall 0 r) ≠ ⊤)
    (hF : ∀ r : ℝ, 0 < r → preissBallFlatSeminorm r μ σ = 0) : μ = σ := by
  have hclosed : ∀ {R : ℝ}, 0 < R → ∀ {F : Set E}, IsClosed F →
      F ⊆ Metric.closedBall 0 R → μ F = σ F := by
    intro R hR F hFc hFR
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    let g : ℕ → E → ℝ := fun n x ↦ max 0 (((n : ℝ) + 1)⁻¹ - Metric.infDist x F)
    let h : ℕ → E → ℝ≥0∞ :=
      fun n x ↦ ENNReal.ofReal (max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F))
    have hg_adm : ∀ n, IsPreissTestFun (Metric.closedBall 0 (R + 1)) (g n) := by
      intro n; rw [isPreissTestFun_iff]
      refine ⟨fun _ ↦ le_max_left 0 _, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_⟩
      · rw [NNReal.coe_one, one_mul, Real.dist_eq]
        refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp) ?_)
        simpa [sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq] using
          (Metric.lipschitz_infDist_pt F).dist_le_mul x y
      · have hlt : Metric.infDist x F < ((n : ℝ) + 1)⁻¹ := by
          by_contra! hge; exact (mem_support.mp hx) (max_eq_left (sub_nonpos.mpr hge))
        obtain ⟨y, hyF, hxy⟩ := (Metric.infDist_lt_iff hFne).mp
          (hlt.trans_le (inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)))
        rw [Metric.mem_closedBall]
        exact (dist_triangle x y 0).trans
          ((add_le_add hxy.le (Metric.mem_closedBall.mp (hFR hyF))).trans_eq (add_comm 1 R))
    have hlint_eq : ∀ n, (∫⁻ x, h n x ∂μ) = ∫⁻ x, h n x ∂σ := by
      intro n
      have hed : edist (∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (∫⁻ x, ENNReal.ofReal (g n x) ∂σ) = 0 :=
        le_antisymm ((edist_lintegral_le_preissFlatSeminorm (hg_adm n) μ σ).trans_eq
          (preissBallFlatSeminorm_def (R + 1) μ σ ▸ hF (R + 1) (by linarith))) zero_le
      have hle1 := ENNReal.le_add_edist
        (∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (∫⁻ x, ENNReal.ofReal (g n x) ∂σ)
      have hle2 := ENNReal.le_add_edist
        (∫⁻ x, ENNReal.ofReal (g n x) ∂σ) (∫⁻ x, ENNReal.ofReal (g n x) ∂μ)
      rw [hed, add_zero] at hle1; rw [edist_comm, hed, add_zero] at hle2
      have heq_g := le_antisymm hle1 hle2
      have hmul : ∀ x, h n x = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (g n x) := fun x ↦ by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        rw [← ENNReal.ofReal_mul hn.le, mul_max_of_nonneg _ _ hn.le, mul_zero, mul_sub,
          mul_inv_cancel₀ hn.ne']
      simp_rw [hmul]
      rw [lintegral_const_mul _ ((hg_adm n).continuous.measurable.ennreal_ofReal),
        lintegral_const_mul _ ((hg_adm n).continuous.measurable.ennreal_ofReal), heq_g]
    have hmeas : ∀ n, Measurable (h n) := fun n ↦ by fun_prop
    have hanti : Antitone h := fun m n hmn x ↦
      ENNReal.ofReal_le_ofReal (max_le_max le_rfl (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
          Metric.infDist_nonneg) 1))
    have h0_le : ∀ x, h 0 x ≤ (Metric.closedBall 0 (R + 1)).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall 0 (R + 1)
      · simp only [hx, indicator_of_mem, Pi.one_apply, h, Nat.cast_zero, zero_add, one_mul,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (max_le zero_le_one (sub_le_self 1 Metric.infDist_nonneg))
      · have hg0 : g 0 x = 0 := (hg_adm 0).apply_eq_zero_of_notMem hx
        have h0x : h 0 x = ENNReal.ofReal (g 0 x) := by simp [h, g]
        simp [hx, h0x, hg0]
    have hiInf : ∀ x, (⨅ n, h n x) = F.indicator 1 x := fun x ↦ by
      by_cases hxF : x ∈ F
      · simp [hxF, h, Metric.infDist_zero_of_mem hxF]
      · have hd : 0 < Metric.infDist x F := (hFc.notMem_iff_infDist_pos hFne).mp hxF
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x F)⁻¹
        have hzeroN : h N x = 0 := by
          have h1 : 1 ≤ ((N : ℝ) + 1) * Metric.infDist x F :=
            (inv_le_iff_one_le_mul₀ hd).mp (hN.le.trans (by linarith))
          simp [h, sub_nonpos.mpr h1]
        have hle0 : (⨅ n, h n x) ≤ 0 := (iInf_le (fun n ↦ h n x) N).trans_eq hzeroN
        simp [hxF, le_antisymm hle0 zero_le]
    have hfin_μ : (∫⁻ x, h 0 x ∂μ) ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          simpa using hμ (R + 1) (by linarith))
      (lintegral_mono h0_le)
    have hfin_σ : (∫⁻ x, h 0 x ∂σ) ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          simpa using hσ (R + 1) (by linarith))
      (lintegral_mono h0_le)
    calc
      μ F = ∫⁻ x, ⨅ n, h n x ∂μ := by simp_rw [hiInf, lintegral_indicator hFc.measurableSet]; simp
      _ = ⨅ n, ∫⁻ x, h n x ∂μ := lintegral_iInf hmeas hanti hfin_μ
      _ = ⨅ n, ∫⁻ x, h n x ∂σ := by simp_rw [hlint_eq]
      _ = ∫⁻ x, ⨅ n, h n x ∂σ := (lintegral_iInf hmeas hanti hfin_σ).symm
      _ = σ F := by simp_rw [hiInf, lintegral_indicator hFc.measurableSet]; simp
  have hrest : ∀ N : ℕ, μ.restrict (Metric.closedBall 0 ((N : ℝ) + 1)) =
      σ.restrict (Metric.closedBall 0 ((N : ℝ) + 1)) := by
    intro N
    let B_N := Metric.closedBall (0 : E) ((N : ℝ) + 1)
    have hBN_pos : 0 < (N : ℝ) + 1 := by positivity
    have : IsFiniteMeasure (μ.restrict B_N) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (hμ _ hBN_pos).lt_top⟩
    have key : ∀ F : Set E, IsClosed F → (μ.restrict B_N) F = (σ.restrict B_N) F := fun F hFc ↦ by
      rw [Measure.restrict_apply hFc.measurableSet, Measure.restrict_apply hFc.measurableSet]
      exact hclosed hBN_pos (hFc.inter Metric.isClosed_closedBall) inter_subset_right
    refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hFc ↦ key F hFc)
      (key univ isClosed_univ)
    rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  ext S hS
  have hcov : (⋃ N : ℕ, S ∩ Metric.closedBall 0 ((N : ℝ) + 1)) = S := by
    ext x; simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x 0)
    exact ⟨N, hx, hN.trans (by linarith)⟩
  have hmono : Monotone fun N : ℕ ↦ S ∩ Metric.closedBall (0 : E) ((N : ℝ) + 1) :=
    fun _ _ hmn ↦ inter_subset_inter_right S
      (Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
  rw [← hcov, hmono.measure_iUnion, hmono.measure_iUnion]
  exact iSup_congr fun N ↦ by
    simpa [Measure.restrict_apply hS] using congr_arg (fun m : Measure E ↦ m S) (hrest N)

private lemma tendstoLocalFlat_unique [ProperSpace E] {μs : ℕ → Measure E} {μ σ : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ]
    (hμ : TendstoLocalFlat μs μ) (hσ : TendstoLocalFlat μs σ) : μ = σ := by
  refine eq_of_forall_preissBallFlatSeminorm_eq_zero
    (fun r _ ↦ (isCompact_closedBall 0 r).measure_lt_top.ne)
    (fun r _ ↦ (isCompact_closedBall 0 r).measure_lt_top.ne) fun r hr ↦ ?_
  have hlim : Tendsto (fun _ : ℕ ↦ preissBallFlatSeminorm r μ σ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendstoLocalFlat_iff.mp hμ r hr).add (tendstoLocalFlat_iff.mp hσ r hr))
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun i ↦ by
        simpa [preissBallFlatSeminorm_comm r μ (μs i)] using
          preissBallFlatSeminorm_triangle r μ (μs i) σ)
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end MetricUniqueness

section ClosedBasisTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial real normed Borel space, a Borel measure $\nu$ is nonzero if and only if
$F_r(\nu) > 0$ for some radius $r > 0$. -/
theorem ne_zero_iff_exists_preissBallFlatMass_pos {ν : Measure E} :
    ν ≠ 0 ↔ ∃ r : ℝ, 0 < r ∧ 0 < preissBallFlatMass r ν := by
  refine ⟨fun hν ↦ ?_, ?_⟩
  · by_contra! hle
    apply hν; rw [← Measure.measure_univ_eq_zero]
    have hcov : (univ : Set E) = ⋃ m : ℕ, Metric.closedBall (0 : E) ((m : ℝ) + 1) := by
      ext x; simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, true_iff]
      obtain ⟨m, hm⟩ := exists_nat_ge (dist x 0)
      exact ⟨m, hm.trans (by linarith)⟩
    rw [hcov]
    refine measure_iUnion_null fun m ↦ ?_
    have hr : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have h0 : preissBallFlatMass (2 * ((m : ℝ) + 1)) ν = 0 := nonpos_iff_eq_zero.mp (hle _ hr)
    have hlow := ofReal_div_two_mul_measure_closedBall_le_preissFlatMass 0 (2 * ((m : ℝ) + 1)) ν
    rw [← preissBallFlatMass_def, h0, mul_div_cancel_left₀ _ two_ne_zero, nonpos_iff_eq_zero,
      mul_eq_zero] at hlow
    exact hlow.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rintro ⟨r, -, hpos⟩ rfl
    simp at hpos

section Proper

variable [ProperSpace E]

/-- On a proper nontrivial real normed Borel space, a locally finite measure $\nu$ is nonzero if
and only if $0 < F_r(\nu) < \infty$ for some radius $r > 0$. -/
theorem ne_zero_iff_exists_preissBallFlatMass_pos_lt_top {ν : Measure E}
    (hν : IsLocallyFiniteMeasure ν) :
    ν ≠ 0 ↔ ∃ r : ℝ, 0 < r ∧ 0 < preissBallFlatMass r ν ∧ preissBallFlatMass r ν < ⊤ := by
  have : IsLocallyFiniteMeasure ν := hν
  refine ⟨fun hne ↦ ?_, fun ⟨r, hr, hpos, _⟩ ↦
    ne_zero_iff_exists_preissBallFlatMass_pos.mpr ⟨r, hr, hpos⟩⟩
  obtain ⟨r, hr, hpos⟩ := ne_zero_iff_exists_preissBallFlatMass_pos.mp hne
  exact ⟨r, hr, hpos, preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 r).measure_lt_top.ne⟩

/-- **Closed-unit-basis characterization for dilation cones**: on a proper nontrivial real normed
Borel space, a $d$-cone $\mathfrak{M}$ has a closed unit basis $\mathfrak{M}_1$ if and only if
$\mathfrak{M}$ is sequentially closed under `MeasureTheory.TendstoLocalFlat` among nonzero locally
finite Borel measures. -/
theorem IsDilationCone.hasClosedUnitBasis_iff {M : Set (Measure E)} (hM : IsDilationCone M) :
    HasClosedUnitBasis M ↔
      ∀ (μs : ℕ → Measure E) (ν₀ : Measure E),
        (∀ i, μs i ∈ M) → IsLocallyFiniteMeasure ν₀ → ν₀ ≠ 0 →
          TendstoLocalFlat μs ν₀ → ν₀ ∈ M := by
  refine ⟨fun hbasis μs ν₀ hμs hν₀_loc hν₀_ne hlim ↦ ?_,
    fun hclosed Ψs Ψ hΨs hΨ_loc hlim ↦ ?_⟩
  · have : IsLocallyFiniteMeasure ν₀ := hν₀_loc
    obtain ⟨r, hr, hFr_pos, hFr_lt⟩ :=
      (ne_zero_iff_exists_preissBallFlatMass_pos_lt_top hν₀_loc).mp hν₀_ne
    have hFr_lim := hlim.tendsto_preissBallFlatMass hr
    have hev : ∀ᶠ i in atTop, preissBallFlatMass r (μs i) ∈ Ioo (0 : ℝ≥0∞) ⊤ :=
      hFr_lim.eventually (isOpen_Ioo.mem_nhds ⟨hFr_pos, hFr_lt⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let m : ℕ → ℝ≥0∞ := fun k ↦ preissBallFlatMass r (μs (k + N))
    have hm_pos : ∀ k, 0 < m k := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hm_lt : ∀ k, m k < ⊤ := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
    have hr_pos_enn : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
    let cs : ℕ → ℝ≥0 := fun k ↦ (ENNReal.ofReal r / m k).toNNReal
    let c₀ : ℝ≥0 := (ENNReal.ofReal r / preissBallFlatMass r ν₀).toNNReal
    have hcs_coe : ∀ k, (cs k : ℝ≥0∞) = ENNReal.ofReal r / m k := fun k ↦
      ENNReal.coe_toNNReal (ENNReal.div_lt_top ENNReal.ofReal_ne_top (hm_pos k).ne').ne
    have hc₀_coe : (c₀ : ℝ≥0∞) = ENNReal.ofReal r / preissBallFlatMass r ν₀ :=
      ENNReal.coe_toNNReal (ENNReal.div_lt_top ENNReal.ofReal_ne_top hFr_pos.ne').ne
    have hcs_pos : ∀ k, 0 < cs k := fun k ↦ ENNReal.coe_pos.mp
      (by rw [hcs_coe k]; exact ENNReal.div_pos hr_pos_enn.ne' (hm_lt k).ne)
    have hc₀_pos : 0 < c₀ := ENNReal.coe_pos.mp
      (by rw [hc₀_coe]; exact ENNReal.div_pos hr_pos_enn.ne' hFr_lt.ne)
    have hcs_lim : Tendsto cs atTop (𝓝 c₀) :=
      (ENNReal.tendsto_toNNReal (ENNReal.div_lt_top ENNReal.ofReal_ne_top hFr_pos.ne').ne).comp
        (ENNReal.Tendsto.const_div (hFr_lim.comp (tendsto_add_atTop_nat N))
          (Or.inr ENNReal.ofReal_ne_top))
    let Ψs : ℕ → Measure E := fun k ↦ cs k • blowUpMeasure 0 r (μs (k + N))
    let Ψ : Measure E := c₀ • blowUpMeasure 0 r ν₀
    have hΨs_basis : ∀ k, Ψs k ∈ unitFlatBasis M := by
      intro k; rw [mem_unitFlatBasis_iff]
      refine ⟨hM.isMeasureCone.smul_mem (hM.blowUpMeasure_zero_mem (hμs (k + N)) hr) (hcs_pos k),
        ?_⟩
      rw [preissBallFlatMass_smul, preissBallFlatMass_blowUpMeasure_zero hr 1, one_mul, hcs_coe k,
        div_eq_mul_inv, mul_mul_mul_comm,
        ENNReal.mul_inv_cancel hr_pos_enn.ne' ENNReal.ofReal_ne_top, one_mul,
        ENNReal.inv_mul_cancel (hm_pos k).ne' (hm_lt k).ne]
    have : IsLocallyFiniteMeasure (blowUpMeasure 0 r ν₀) :=
      isLocallyFiniteMeasure_blowUpMeasure 0 hr.ne' ν₀
    have hΨ_loc : IsLocallyFiniteMeasure Ψ := inferInstance
    have hσs_lim : TendstoLocalFlat (fun k ↦ blowUpMeasure 0 r (μs (k + N)))
        (blowUpMeasure 0 r ν₀) :=
      tendstoLocalFlat_blowUpMeasure_zero
        (tendstoLocalFlat_iff.mpr fun R hR ↦
          (tendstoLocalFlat_iff.mp hlim R hR).comp (tendsto_add_atTop_nat N)) hr
    have hΨ_lim : TendstoLocalFlat Ψs Ψ := tendstoLocalFlat_smul_of_tendsto hcs_lim hσs_lim
      fun R _ ↦ (preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 R).measure_lt_top.ne).ne
    have hΨ_mem : Ψ ∈ M := (hbasis Ψs Ψ hΨs_basis hΨ_loc hΨ_lim).1
    have hrec : c₀⁻¹ • blowUpMeasure 0 r⁻¹ Ψ ∈ M :=
      hM.isMeasureCone.smul_mem (hM.blowUpMeasure_zero_mem hΨ_mem (inv_pos.mpr hr))
        (inv_pos.mpr hc₀_pos)
    simpa [Ψ, blowUpMeasure_nnreal_smul, blowUpMeasure_zero_inv_blowUpMeasure_zero hr.ne',
      smul_smul, inv_mul_cancel₀ hc₀_pos.ne'] using hrec
  · have h1 : preissBallFlatMass 1 Ψ = 1 := by
      have hconst : Tendsto (fun i ↦ preissBallFlatMass 1 (Ψs i)) atTop (𝓝 (1 : ℝ≥0∞)) := by
        simp [fun i ↦ (hΨs i).2]
      exact tendsto_nhds_unique (hlim.tendsto_preissBallFlatMass zero_lt_one) hconst
    have hΨ_ne : Ψ ≠ 0 := ne_zero_iff_exists_preissBallFlatMass_pos.mpr
      ⟨1, zero_lt_one, h1 ▸ zero_lt_one⟩
    exact ⟨hclosed Ψs Ψ (fun i ↦ (hΨs i).1) hΨ_loc hΨ_ne hlim, h1⟩

/-- **Preiss's closed-basis theorem**: on a proper nontrivial real normed Borel space, the tangent
measure cone $\mathrm{Tan}(\mu, x)$ of any Borel measure $\mu$ has a closed unit basis. -/
theorem hasClosedUnitBasis_tangentMeasureCone (μ : Measure E) (x : E) :
    HasClosedUnitBasis (tangentMeasureCone μ x) :=
  (isDilationCone_tangentMeasureCone μ x).hasClosedUnitBasis_iff.mpr
    fun _ _ hmem hloc hne hlim ↦ mem_tangentMeasureCone_of_tendstoLocalFlat hmem hloc hne hlim

end Proper
end ClosedBasisTheorem

section EuclideanWitnesses

private lemma blowUpMeasure_volume_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    blowUpMeasure x r (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      Real.toNNReal (r ^ n) • volume := by
  let F := EuclideanSpace ℝ (Fin n)
  have hg : Measurable fun w : F ↦ r⁻¹ • w := by fun_prop
  have hf : Measurable fun z : F ↦ z - x := by fun_prop
  have hcomp : affineBlowUp x r = (fun w : F ↦ r⁻¹ • w) ∘ fun z : F ↦ z - x :=
    funext fun z ↦ affineBlowUp_apply x r z
  rw [blowUpMeasure_def, hcomp, ← Measure.map_map hg hf, map_sub_right_eq_self volume x,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin]
  have habs : |((r⁻¹) ^ n)⁻¹| = r ^ n := by rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr n)]
  rw [habs]; rfl

/-- **Tangent measure cone of Lebesgue measure on $\mathbb{R}^n$** ($n \ge 1$): for every
$x \in \mathbb{R}^n$, $\mathrm{Tan}(\mathcal{L}^n, x) = \{c \mathcal{L}^n : c > 0\}$. -/
theorem tangentMeasureCone_volume_euclideanSpace {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentMeasureCone (volume : Measure (EuclideanSpace ℝ (Fin n))) x =
      {ν | ∃ c : ℝ≥0, 0 < c ∧ ν = c • volume} := by
  let vol : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hvol_ne : vol ≠ 0 := fun h ↦
    Measure.IsOpenPosMeasure.open_pos (μ := vol) univ isOpen_univ univ_nonempty (by rw [h]; simp)
  have hF1_lt : preissBallFlatMass 1 vol < ⊤ :=
    preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 1).measure_lt_top.ne
  have hF1_pos : 0 < preissBallFlatMass 1 vol := by
    have hball_pos : 0 < vol (Metric.closedBall 0 (1 / 2 : ℝ)) :=
      Metric.measure_closedBall_pos vol 0 (by norm_num)
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hball_pos.ne').trans_le
      (ofReal_div_two_mul_measure_closedBall_le_preissFlatMass 0 1 vol)
  ext ν; simp only [mem_tangentMeasureCone_iff, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hν_ne, hν_loc, rs, hrs_pos, -, cs, -, hlim⟩
    have : IsLocallyFiniteMeasure ν := hν_loc
    let ds : ℕ → ℝ≥0 := fun i ↦ cs i * Real.toNNReal (rs i ^ n)
    have hds_lim_meas : TendstoLocalFlat (fun i ↦ ds i • vol) ν := by
      refine (TendstoLocalFlat.congr fun r _ ↦ Eventually.of_forall fun i ↦ ?_).mp hlim
      rw [blowUpMeasure_volume_euclideanSpace n x (hrs_pos i), smul_smul,
        preissBallFlatSeminorm_self]
    have hF1_tendsto := hds_lim_meas.tendsto_preissBallFlatMass zero_lt_one
    simp_rw [preissBallFlatMass_smul] at hF1_tendsto
    have hF1ν_lt : preissBallFlatMass 1 ν < ⊤ :=
      preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 1).measure_lt_top.ne
    let c : ℝ≥0 := (preissBallFlatMass 1 ν / preissBallFlatMass 1 vol).toNNReal
    have hc_coe : (c : ℝ≥0∞) = preissBallFlatMass 1 ν / preissBallFlatMass 1 vol :=
      ENNReal.coe_toNNReal (ENNReal.div_lt_top hF1ν_lt.ne hF1_pos.ne').ne
    have hds_tendsto : Tendsto ds atTop (𝓝 c) := by
      have hdiv := ENNReal.Tendsto.div_const hF1_tendsto (Or.inr hF1_pos.ne')
      simp_rw [ENNReal.mul_div_cancel_right hF1_pos.ne' hF1_lt.ne] at hdiv
      exact (ENNReal.tendsto_toNNReal (ENNReal.div_lt_top hF1ν_lt.ne hF1_pos.ne').ne).comp hdiv
    have hds_cvol : TendstoLocalFlat (fun i ↦ ds i • vol) (c • vol) :=
      tendstoLocalFlat_smul_of_tendsto hds_tendsto (.const vol)
        fun r _ ↦ (preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 r).measure_lt_top.ne).ne
    have hν_eq : ν = c • vol := tendstoLocalFlat_unique hds_lim_meas hds_cvol
    have hc_pos : 0 < c := pos_iff_ne_zero.mpr fun hc0 ↦ hν_ne (by simp [hν_eq, hc0])
    exact ⟨c, hc_pos, hν_eq⟩
  · rintro ⟨c, hc_pos, rfl⟩
    let rs : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
    have hrs_pos : ∀ i, 0 < rs i := fun i ↦ by positivity
    have hrs_lim : Tendsto rs atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let cs : ℕ → ℝ≥0 := fun i ↦ c * (Real.toNNReal (rs i ^ n))⁻¹
    have hcs_pos : ∀ i, 0 < cs i := fun i ↦
      mul_pos hc_pos (inv_pos.mpr (Real.toNNReal_pos.mpr (pow_pos (hrs_pos i) n)))
    refine ⟨smul_measure_ne_zero hc_pos hvol_ne, inferInstance, rs, hrs_pos, hrs_lim, cs,
      hcs_pos, ?_⟩
    refine (TendstoLocalFlat.congr fun r _ ↦ Eventually.of_forall fun i ↦ ?_).mpr (.const (c • vol))
    have hpow_ne : Real.toNNReal (rs i ^ n) ≠ 0 :=
      (Real.toNNReal_pos.mpr (pow_pos (hrs_pos i) n)).ne'
    rw [blowUpMeasure_volume_euclideanSpace n x (hrs_pos i), smul_smul, mul_assoc,
      inv_mul_cancel₀ hpow_ne, mul_one, preissBallFlatSeminorm_self]

/-- On $\mathbb{R}^n$, the Dirac ray $\{c \delta_0 : c > 0\}$ is a nonempty dilation cone. -/
theorem isDilationCone_diracZeroRay (n : ℕ) :
    ({ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac 0}).Nonempty ∧
    IsDilationCone {ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac 0} := by
  have hd_ne : (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h; have h1 := congr_arg (fun m : Measure _ ↦ m univ) h; simp at h1
  refine ⟨⟨Measure.dirac 0, 1, zero_lt_one, (one_smul _ _).symm⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨c, hc, h0⟩; exact smul_measure_ne_zero hc hd_ne h0.symm
  · rintro _ ⟨c, hc, rfl⟩ c' hc'; exact ⟨c' * c, mul_pos hc' hc, (mul_smul c' c _).symm⟩
  · rintro _ ⟨c, hc, rfl⟩ r hr
    refine ⟨c, hc, ?_⟩
    rw [blowUpMeasure_nnreal_smul, blowUpMeasure_dirac, affineBlowUp_apply, sub_self, smul_zero]

/-- On $\mathbb{R}^n$ ($n \ge 1$), the unit flat-mass basis of $\{c \delta_0 : c > 0\}$ is
$\{\delta_0\}$. -/
theorem unitFlatBasis_diracZeroRay {n : ℕ} [NeZero n] :
    unitFlatBasis {ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac 0} = {Measure.dirac 0} := by
  ext ν; simp only [mem_unitFlatBasis_iff, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨c, -, rfl⟩, h1⟩
    rw [preissBallFlatMass_smul, preissBallFlatMass_dirac, radialTent_apply, dist_self, sub_zero,
      max_eq_right zero_le_one, ENNReal.ofReal_one, mul_one] at h1
    have hc1 : c = 1 := ENNReal.coe_inj.mp h1
    simp [hc1]
  · rintro rfl
    refine ⟨⟨1, zero_lt_one, (one_smul _ _).symm⟩, ?_⟩
    rw [preissBallFlatMass_dirac, radialTent_apply, dist_self, sub_zero,
      max_eq_right zero_le_one, ENNReal.ofReal_one]

/-- On $\mathbb{R}^n$ ($n \ge 1$), the Dirac ray $\{c \delta_0 : c > 0\}$ satisfies
`MeasureTheory.HasClosedUnitBasis`. -/
theorem hasClosedUnitBasis_diracZeroRay {n : ℕ} [NeZero n] :
    HasClosedUnitBasis {ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac 0} := by
  rw [hasClosedUnitBasis_iff, unitFlatBasis_diracZeroRay]
  intro Ψs Ψ hΨs hΨ_loc hlim
  have : IsLocallyFiniteMeasure Ψ := hΨ_loc
  have hΨs_eq : Ψs = fun _ ↦ Measure.dirac 0 := funext fun i ↦ mem_singleton_iff.mp (hΨs i)
  have hconst : TendstoLocalFlat Ψs (Measure.dirac 0) :=
    hΨs_eq ▸ TendstoLocalFlat.const (Measure.dirac 0)
  exact mem_singleton_iff.mpr (tendstoLocalFlat_unique hlim hconst)

/-- The punctured measure family $\mathfrak{M}_{\ne 0} := \{\nu \ne 0 : \nu \text{ locally finite
and } \nu(\{0\}) = 0\}$ on $\mathbb{R}^n$ is a dilation cone. -/
theorem isDilationCone_puncturedMeasures (n : ℕ) :
    IsDilationCone {ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧ ν {0} = 0} := by
  refine ⟨⟨fun h0 ↦ h0.1 rfl, ?_⟩, ?_⟩
  · rintro ν ⟨hν_ne, hν_loc, hν0⟩ c hc
    have : IsLocallyFiniteMeasure ν := hν_loc
    exact ⟨smul_measure_ne_zero hc hν_ne, inferInstance, by simp [hν0]⟩
  · rintro ν ⟨hν_ne, hν_loc, hν0⟩ r hr
    have : IsLocallyFiniteMeasure ν := hν_loc
    refine ⟨(blowUpMeasure_eq_zero_iff hr.ne').not.mpr hν_ne,
      isLocallyFiniteMeasure_blowUpMeasure 0 hr.ne' ν, ?_⟩
    have hball := blowUpMeasure_closedBall (x := 0) hr ν 0 0
    simpa [Metric.closedBall_zero] using hball.trans (by simpa [Metric.closedBall_zero] using hν0)

/-- **Negative witness for `MeasureTheory.HasClosedUnitBasis`** on $\mathbb{R}^n$ ($n \ge 1$): the
$d$-cone $\mathfrak{M}_{\ne 0} = \{\nu \ne 0 : \nu \text{ locally finite and } \nu(\{0\}) = 0\}$
fails `MeasureTheory.HasClosedUnitBasis`, as $(1 - s_k)^{-1} \delta_{s_k e_0}$ converges to
$\delta_0 \notin \mathfrak{M}_{\ne 0}$. -/
theorem not_hasClosedUnitBasis_puncturedMeasures {n : ℕ} [NeZero n] :
    ¬ HasClosedUnitBasis {ν : Measure (EuclideanSpace ℝ (Fin n)) |
      ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧ ν {0} = 0} := by
  intro hclosed
  let M := {ν : Measure (EuclideanSpace ℝ (Fin n)) |
    ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧ ν {0} = 0}
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by positivity
  have hs_lt1 : ∀ k, s k < 1 := fun k ↦ inv_lt_one_of_one_lt₀ (by linarith)
  let cs : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((1 - s k)⁻¹)
  have hcs_pos : ∀ k, 0 < cs k := fun k ↦
    Real.toNNReal_pos.mpr (inv_pos.mpr (sub_pos.mpr (hs_lt1 k)))
  let Ψs : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ cs k • Measure.dirac (s k • u)
  have hΨs_basis : ∀ k, Ψs k ∈ unitFlatBasis M := by
    intro k; rw [mem_unitFlatBasis_iff]
    have hd_ne : (Measure.dirac (s k • u)) ≠ 0 := by
      intro h; have h1 := congr_arg (fun m : Measure _ ↦ m univ) h; simp at h1
    have hpt_ne : (0 : EuclideanSpace ℝ (Fin n)) ≠ s k • u := by
      intro h0
      have hn := congr_arg norm h0.symm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos k), hu_norm, mul_one, norm_zero] at hn
      exact (hs_pos k).ne' hn
    have h0_zero : (Ψs k) {0} = 0 := by
      simp [Ψs, Measure.dirac_apply' _ (measurableSet_singleton _), hpt_ne]
    refine ⟨⟨smul_measure_ne_zero (hcs_pos k) hd_ne, inferInstance, h0_zero⟩, ?_⟩
    have h1s : 0 < 1 - s k := sub_pos.mpr (hs_lt1 k)
    dsimp only [Ψs, cs]
    rw [preissBallFlatMass_smul, preissBallFlatMass_dirac, radialTent_apply, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos k), hu_norm, mul_one, max_eq_right h1s.le]
    change ENNReal.ofReal (1 - s k)⁻¹ * ENNReal.ofReal (1 - s k) = 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h1s.le), inv_mul_cancel₀ h1s.ne', ENNReal.ofReal_one]
  have hs_lim : Tendsto s atTop (𝓝 (0 : ℝ)) := by
    have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp htop
  have hcs_lim : Tendsto cs atTop (𝓝 (1 : ℝ≥0)) := by
    have hreal : Tendsto (fun k ↦ (1 - s k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).inv₀ (by norm_num)
    have h1 : Real.toNNReal 1 = 1 := by simp
    exact h1 ▸ (continuous_real_toNNReal.tendsto 1).comp hreal
  have hdirac_lim : TendstoLocalFlat (fun k ↦ Measure.dirac (s k • u)) (Measure.dirac 0) := by
    rw [tendstoLocalFlat_iff]; intro r _
    have hpt_lim : Tendsto (fun k ↦ s k • u) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa using hs_lim.smul_const u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.mp hpt_lim) (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun k ↦ preissFlatSeminorm_dirac_le _ _ _)
  have hΨs_lim : TendstoLocalFlat Ψs (Measure.dirac 0) := by
    simpa only [one_smul] using tendstoLocalFlat_smul_of_tendsto hcs_lim hdirac_lim
      fun r _ ↦ (preissFlatMass_closedBall_lt_top (isCompact_closedBall 0 r).measure_lt_top.ne).ne
  have hmem := (hclosed Ψs (Measure.dirac 0) hΨs_basis inferInstance hΨs_lim).1.2.2
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)] at hmem

/-- **Negative witness for `MeasureTheory.IsMeasureCone`** on $\mathbb{R}^2$: the singleton family
$\{0\}$ fails `MeasureTheory.IsMeasureCone` because $0 \in \{0\}$. -/
theorem not_isMeasureCone_singleton_zero_fin_two :
    ¬ IsMeasureCone
      ({(0 : Measure (EuclideanSpace ℝ (Fin 2)))} : Set (Measure (EuclideanSpace ℝ (Fin 2)))) :=
  fun h ↦ h.zero_notMem (mem_singleton 0)

/-- **Negative witness for `MeasureTheory.IsDilationCone`** on $\mathbb{R}^2$: the off-origin Dirac
ray $\{c \delta_{e_0} : c > 0\}$ is a measure cone, yet fails `MeasureTheory.IsDilationCone` since
$T_{0, 2\#}\delta_{e_0} = \delta_{\frac{1}{2} e_0}$ leaves the ray. -/
theorem not_isDilationCone_offOriginDiracRay_fin_two :
    ¬ IsDilationCone {ν : Measure (EuclideanSpace ℝ (Fin 2)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} := by
  intro hcone
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hmem : Measure.dirac e₀ ∈ {ν : Measure (EuclideanSpace ℝ (Fin 2)) |
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • Measure.dirac e₀} := ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  obtain ⟨c, -, hc⟩ := hcone.blowUpMeasure_zero_mem hmem (by norm_num : (0 : ℝ) < 2)
  change blowUpMeasure 0 2 (Measure.dirac e₀) = c • Measure.dirac e₀ at hc
  rw [blowUpMeasure_dirac, affineBlowUp_apply, sub_zero] at hc
  have hne : e₀ ≠ (2 : ℝ)⁻¹ • e₀ := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [e₀] at h0
  have heval := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {(2 : ℝ)⁻¹ • e₀}) hc
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at heval

end EuclideanWitnesses

end MeasureTheory
