module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Transport
import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.Approximation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compact Approximation Properties and Bidual Operator Embeddings

This module develops the compact approximation property (CAP), the bounded compact
approximation property with norm bound $C$ ($C$-BCAP), and the compact metric approximation
property (CMAP, $C = 1$) for normed spaces over a nontrivially normed field $\mathbb{K}$, parallel
to `TauCeti.HasApproximationProperty` and `TauCeti.HasMetricApproximationProperty`.

## Main declarations

- `PaperLib.NormedSpace.HasCompactApproximationProperty`,
  `PaperLib.NormedSpace.HasCompactBoundedApproximationPropertyWith`,
  `PaperLib.NormedSpace.HasCompactBoundedApproximationProperty`,
  `PaperLib.NormedSpace.HasCompactMetricApproximationProperty`: compact approximation properties
  with `_def` and `@[grind =]` `_iff` characterizations, monotonicity, and implications from the
  finite-rank approximation properties over locally compact fields.
- `PaperLib.NormedSpace.HasCompactBoundedApproximationPropertyWith.of_tendsto`,
  `PaperLib.NormedSpace.HasCompactMetricApproximationProperty.of_tendsto`: pointwise-convergence
  criterion for uniformly bounded nets of compact operators.
- `PaperLib.NormedSpace.HasCompactApproximationProperty.of_leftInverse`,
  `PaperLib.NormedSpace.HasCompactBoundedApproximationPropertyWith.of_leftInverse`,
  `PaperLib.NormedSpace.HasCompactMetricApproximationProperty.of_projection`,
  `PaperLib.ContinuousLinearEquiv.hasCompactApproximationProperty_iff`,
  `PaperLib.LinearIsometryEquiv.hasCompactMetricApproximationProperty_iff`: retract, projection, and
  equivalence transport.
- `PaperLib.NormedSpace.hasCompactMetricApproximationProperty_of_innerProductSpace`,
  `PaperLib.NormedSpace.hasCompactMetricApproximationProperty_lp`,
  `PaperLib.NormedSpace.hasCompactMetricApproximationProperty_zeroAtInfty`: base cases in Lean with
  standard axioms for inner product / Hilbert spaces, $\ell^p(\iota, \mathbb{K})$
  ($1 \le p < \infty$), and $C_0(\iota, \mathbb{K})$ on discrete index types.
- `PaperLib.NormedSpace.not_exists_isCompactOperator_norm_sub_le_closedBall`,
  `PaperLib.NormedSpace.not_exists_isCompactOperator_norm_sub_lt_closedBall`: infinite-dimensional
  sharpness obstruction showing that compactness of the test set $K$ cannot be relaxed to
  boundedness of the closed unit ball.
- `PaperLib.NormedSpace.hasCompactMetricApproximationProperty_of_forall_isCompact_precomp`:
  Hahn--Banach descent from compact-contractive precomposition on compact subsets of $E^*$ to CMAP
  on $E$.
- `PaperLib.NormedSpace.compactOperatorBidualEmbeddingRight`,
  `PaperLib.NormedSpace.compactOperatorBidualEmbeddingRight_coe`,
  `PaperLib.NormedSpace.compactOperatorBidualEmbeddingLeft`,
  `PaperLib.NormedSpace.compactOperatorBidualEmbeddingLeft_coe`,
  `PaperLib.NormedSpace.compactOperatorDualTargetBidualEmbedding`,
  `PaperLib.NormedSpace.compactOperatorDualTargetBidualEmbedding_coe`: ultrafilter-based canonical
  linear isometric embeddings $\mathcal{L}(X, Y) \hookrightarrow \mathcal{K}(X, Y)^{**}$ (when $Y$
  has CMAP or $X$ has dual-precomposition CMAP) and
  $\mathcal{L}(X, Y^*) \hookrightarrow \mathcal{K}(X, Y^*)^{**}$ (when $X^*$ or $Y^*$ has CMAP),
  extending the bidual inclusion $\mathcal{K} \hookrightarrow \mathcal{K}^{**}$ together with
  norm-transfer identities for directional perturbations.

## References

- P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Math. **1547**, Springer, 1993, Chapter VI.4, p. 334.
- R. E. Megginson, *An Introduction to Banach Space Theory*, Section 3.4.
-/

public section

open Filter Set TauCeti
open scoped NNReal Topology lp ZeroAtInfty ENNReal

namespace PaperLib.NormedSpace

section Definitions

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The identity can be approximated uniformly on every norm-compact set by compact continuous
linear operators. -/
@[expose]
def HasCompactApproximationProperty : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
    IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

/-- The compact approximation property with common operator norm bound `C`. -/
@[expose]
def HasCompactBoundedApproximationPropertyWith (C : ℝ≥0) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
    IsCompactOperator T ∧ ‖T‖ ≤ C ∧ ∀ x ∈ K, ‖T x - x‖ < ε

/-- The identity admits compact approximations uniformly on compact sets with some common finite
operator norm bound independent of the compact set and tolerance. -/
@[expose]
def HasCompactBoundedApproximationProperty : Prop :=
  ∃ C : ℝ≥0, HasCompactBoundedApproximationPropertyWith 𝕜 E C

/-- The identity can be approximated uniformly on compact sets by compact contractions. -/
@[expose]
def HasCompactMetricApproximationProperty : Prop :=
  HasCompactBoundedApproximationPropertyWith 𝕜 E 1

variable {𝕜 E}

/-- Defining formula for `HasCompactApproximationProperty`. -/
theorem hasCompactApproximationProperty_def :
    HasCompactApproximationProperty 𝕜 E =
      ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
        IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε :=
  rfl

/-- Characterization of the compact approximation property by uniform compact-set approximations. -/
@[grind =]
theorem hasCompactApproximationProperty_iff :
    HasCompactApproximationProperty 𝕜 E ↔
      ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
        IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε :=
  Iff.rfl

/-- Defining formula for `HasCompactBoundedApproximationPropertyWith`. -/
theorem hasCompactBoundedApproximationPropertyWith_def (C : ℝ≥0) :
    HasCompactBoundedApproximationPropertyWith 𝕜 E C =
      ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
        IsCompactOperator T ∧ ‖T‖ ≤ C ∧ ∀ x ∈ K, ‖T x - x‖ < ε :=
  rfl

/-- Characterization of the compact approximation property with a prescribed norm bound. -/
@[grind =]
theorem hasCompactBoundedApproximationPropertyWith_iff {C : ℝ≥0} :
    HasCompactBoundedApproximationPropertyWith 𝕜 E C ↔
      ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ T : E →L[𝕜] E,
        IsCompactOperator T ∧ ‖T‖ ≤ C ∧ ∀ x ∈ K, ‖T x - x‖ < ε :=
  Iff.rfl

/-- Defining formula for `HasCompactBoundedApproximationProperty`. -/
theorem hasCompactBoundedApproximationProperty_def :
    HasCompactBoundedApproximationProperty 𝕜 E =
      ∃ C : ℝ≥0, HasCompactBoundedApproximationPropertyWith 𝕜 E C :=
  rfl

/-- Characterization of the bounded compact approximation property by a common finite bound. -/
@[grind =]
theorem hasCompactBoundedApproximationProperty_iff :
    HasCompactBoundedApproximationProperty 𝕜 E ↔
      ∃ C : ℝ≥0, HasCompactBoundedApproximationPropertyWith 𝕜 E C :=
  Iff.rfl

/-- Defining formula for `HasCompactMetricApproximationProperty`. -/
theorem hasCompactMetricApproximationProperty_def :
    HasCompactMetricApproximationProperty 𝕜 E =
      HasCompactBoundedApproximationPropertyWith 𝕜 E 1 :=
  rfl

/-- Characterization of the compact metric approximation property as norm bound one. -/
@[grind =]
theorem hasCompactMetricApproximationProperty_iff :
    HasCompactMetricApproximationProperty 𝕜 E ↔
      HasCompactBoundedApproximationPropertyWith 𝕜 E 1 :=
  Iff.rfl

/-- A larger norm bound preserves the bounded compact approximation property. -/
theorem HasCompactBoundedApproximationPropertyWith.mono {C D : ℝ≥0}
    (h : HasCompactBoundedApproximationPropertyWith 𝕜 E C) (hCD : C ≤ D) :
    HasCompactBoundedApproximationPropertyWith 𝕜 E D := by
  intro K hK ε hε
  obtain ⟨T, hT, hnorm, herr⟩ := h K hK ε hε
  exact ⟨T, hT, hnorm.trans (by exact_mod_cast hCD), herr⟩

/-- Forgetting a prescribed norm bound yields the compact approximation property. -/
theorem HasCompactBoundedApproximationPropertyWith.hasCompactApproximationProperty {C : ℝ≥0}
    (h : HasCompactBoundedApproximationPropertyWith 𝕜 E C) :
    HasCompactApproximationProperty 𝕜 E := by
  intro K hK ε hε
  obtain ⟨T, hT, _, herr⟩ := h K hK ε hε
  exact ⟨T, hT, herr⟩

/-- A prescribed finite bound witnesses the bounded compact approximation property. -/
theorem HasCompactBoundedApproximationPropertyWith.hasCompactBoundedApproximationProperty
    {C : ℝ≥0} (h : HasCompactBoundedApproximationPropertyWith 𝕜 E C) :
    HasCompactBoundedApproximationProperty 𝕜 E :=
  ⟨C, h⟩

/-- The bounded compact approximation property implies the compact approximation property. -/
theorem HasCompactBoundedApproximationProperty.hasCompactApproximationProperty
    (h : HasCompactBoundedApproximationProperty 𝕜 E) :
    HasCompactApproximationProperty 𝕜 E := by
  obtain ⟨C, hC⟩ := h
  exact hC.hasCompactApproximationProperty

/-- The compact metric approximation property implies the bounded compact approximation property. -/
theorem HasCompactMetricApproximationProperty.hasCompactBoundedApproximationProperty
    (h : HasCompactMetricApproximationProperty 𝕜 E) :
    HasCompactBoundedApproximationProperty 𝕜 E :=
  HasCompactBoundedApproximationPropertyWith.hasCompactBoundedApproximationProperty h

/-- The compact metric approximation property implies the compact approximation property. -/
theorem HasCompactMetricApproximationProperty.hasCompactApproximationProperty
    (h : HasCompactMetricApproximationProperty 𝕜 E) :
    HasCompactApproximationProperty 𝕜 E :=
  HasCompactBoundedApproximationPropertyWith.hasCompactApproximationProperty h

/-- A uniformly bounded net of compact operators converging pointwise to the identity gives the
bounded compact approximation property with the same norm bound. -/
theorem HasCompactBoundedApproximationPropertyWith.of_tendsto {ι : Type*} {l : Filter ι}
    [l.NeBot] {C : ℝ≥0} (T : ι → E →L[𝕜] E) (hcompact : ∀ i, IsCompactOperator (T i))
    (hbound : ∀ i, ‖T i‖ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 x)) :
    HasCompactBoundedApproximationPropertyWith 𝕜 E C := by
  have hbounded : ∃ D : ℝ, ∀ i, ‖T i‖ ≤ D := ⟨C, hbound⟩
  have heq : Equicontinuous (fun i x ↦ T i x) :=
    ((NormedSpace.equicontinuous_tfae T).out 6 2).mp hbounded
  intro K hK ε hε
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpoint : Tendsto (fun i (x : K) ↦ T i x) l (𝓝 fun x : K ↦ (x : E)) :=
    tendsto_pi_nhds.mpr fun x ↦ hlim x
  have hunif : TendstoUniformly (fun i (x : K) ↦ T i x) (fun x ↦ (x : E)) l := by
    apply UniformFun.tendsto_iff_tendstoUniformly.mp
    exact ((equicontinuous_restrict_iff _).mpr (heq.equicontinuousOn K)).tendsto_uniformFun_iff_pi
      l _ |>.mpr hpoint
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.mp hunif ε hε).exists
  refine ⟨T i, hcompact i, hbound i, fun x hx ↦ ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hi ⟨x, hx⟩

/-- A net of compact contractions converging pointwise to the identity gives the compact metric
approximation property. -/
theorem HasCompactMetricApproximationProperty.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (T : ι → E →L[𝕜] E) (hcompact : ∀ i, IsCompactOperator (T i))
    (hbound : ∀ i, ‖T i‖ ≤ 1) (hlim : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 x)) :
    HasCompactMetricApproximationProperty 𝕜 E :=
  HasCompactBoundedApproximationPropertyWith.of_tendsto T hcompact
    (fun i ↦ by simpa using hbound i) hlim

end Definitions

section Implications

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over a locally compact field, the approximation property implies the compact approximation
property. -/
theorem HasApproximationProperty.hasCompactApproximationProperty
    (h : HasApproximationProperty 𝕜 E) : HasCompactApproximationProperty 𝕜 E := by
  rw [hasApproximationProperty_iff] at h
  intro K hK ε hε
  obtain ⟨T, hT, herr⟩ := h K hK ε hε
  exact ⟨T, hT.isCompactOperator, herr⟩

/-- Over a locally compact field, the bounded approximation property with bound `C` implies the
bounded compact approximation property with bound `C`. -/
theorem HasBoundedApproximationPropertyWith.hasCompactBoundedApproximationPropertyWith
    {C : ℝ≥0} (h : HasBoundedApproximationPropertyWith 𝕜 E C) :
    HasCompactBoundedApproximationPropertyWith 𝕜 E C := by
  rw [hasBoundedApproximationPropertyWith_iff] at h
  intro K hK ε hε
  obtain ⟨T, hT, hnorm, herr⟩ := h K hK ε hε
  exact ⟨T, hT.isCompactOperator, hnorm, herr⟩

/-- Over a locally compact field, the bounded approximation property implies the bounded compact
approximation property. -/
theorem HasBoundedApproximationProperty.hasCompactBoundedApproximationProperty
    (h : HasBoundedApproximationProperty 𝕜 E) :
    HasCompactBoundedApproximationProperty 𝕜 E := by
  rw [hasBoundedApproximationProperty_iff] at h
  obtain ⟨C, hC⟩ := h
  exact ⟨C, HasBoundedApproximationPropertyWith.hasCompactBoundedApproximationPropertyWith hC⟩

/-- Over a locally compact field, the metric approximation property implies the compact metric
approximation property. -/
theorem HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    (h : HasMetricApproximationProperty 𝕜 E) :
    HasCompactMetricApproximationProperty 𝕜 E :=
  HasBoundedApproximationPropertyWith.hasCompactBoundedApproximationPropertyWith
    (hasMetricApproximationProperty_iff.mp h)

/-- Over a locally compact field, every finite-dimensional normed space has the compact metric
approximation property. -/
theorem hasCompactMetricApproximationProperty_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    HasCompactMetricApproximationProperty 𝕜 E :=
  HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    (hasMetricApproximationProperty_of_finiteDimensional (𝕜 := 𝕜) (E := E))

end Implications

section Transport

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The compact approximation property passes to a bounded linear retract. -/
theorem HasCompactApproximationProperty.of_leftInverse
    (h : HasCompactApproximationProperty 𝕜 E)
    (i : F →L[𝕜] E) (p : E →L[𝕜] F) (hp : Function.LeftInverse p i) :
    HasCompactApproximationProperty 𝕜 F := by
  rw [hasCompactApproximationProperty_iff] at h ⊢
  intro K hK ε hε
  obtain ⟨T, hT, herr⟩ := h (i '' K) (hK.image i.continuous) (ε / (‖p‖ + 1))
    (div_pos hε (by positivity))
  refine ⟨p.comp (T.comp i), (hT.comp_clm i).clm_comp p, fun x hx ↦ ?_⟩
  have herror := herr (i x) (mem_image_of_mem i hx)
  calc
    ‖p.comp (T.comp i) x - x‖ = ‖p (T (i x) - i x)‖ := by simp [hp x]
    _ ≤ ‖p‖ * ‖T (i x) - i x‖ := p.le_opNorm _
    _ ≤ (‖p‖ + 1) * ‖T (i x) - i x‖ := by gcongr; linarith
    _ < (‖p‖ + 1) * (ε / (‖p‖ + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- A bounded linear retract inherits a bounded compact approximation bound multiplied by the norms
of the retraction and section. -/
theorem HasCompactBoundedApproximationPropertyWith.of_leftInverse {C : ℝ≥0}
    (h : HasCompactBoundedApproximationPropertyWith 𝕜 E C)
    (i : F →L[𝕜] E) (p : E →L[𝕜] F) (hp : Function.LeftInverse p i) :
    HasCompactBoundedApproximationPropertyWith 𝕜 F (C * ‖p‖₊ * ‖i‖₊) := by
  rw [hasCompactBoundedApproximationPropertyWith_iff] at h ⊢
  intro K hK ε hε
  obtain ⟨T, hT, hnorm, herr⟩ := h (i '' K) (hK.image i.continuous) (ε / (‖p‖ + 1))
    (div_pos hε (by positivity))
  refine ⟨p.comp (T.comp i), (hT.comp_clm i).clm_comp p, ?_, fun x hx ↦ ?_⟩
  · calc
      ‖p.comp (T.comp i)‖ ≤ ‖p‖ * (‖T‖ * ‖i‖) :=
        (p.opNorm_comp_le _).trans (by gcongr; exact T.opNorm_comp_le i)
      _ ≤ ‖p‖ * (C * ‖i‖) := by gcongr
      _ = ↑(C * ‖p‖₊ * ‖i‖₊) := by push_cast; ring
  · have herror := herr (i x) (mem_image_of_mem i hx)
    calc
      ‖p.comp (T.comp i) x - x‖ = ‖p (T (i x) - i x)‖ := by simp [hp x]
      _ ≤ ‖p‖ * ‖T (i x) - i x‖ := p.le_opNorm _
      _ ≤ (‖p‖ + 1) * ‖T (i x) - i x‖ := by gcongr; linarith
      _ < (‖p‖ + 1) * (ε / (‖p‖ + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The bounded compact approximation property passes to a bounded linear retract. -/
theorem HasCompactBoundedApproximationProperty.of_leftInverse
    (h : HasCompactBoundedApproximationProperty 𝕜 E)
    (i : F →L[𝕜] E) (p : E →L[𝕜] F) (hp : Function.LeftInverse p i) :
    HasCompactBoundedApproximationProperty 𝕜 F := by
  obtain ⟨C, hC⟩ := hasCompactBoundedApproximationProperty_iff.mp h
  exact (hC.of_leftInverse i p hp).hasCompactBoundedApproximationProperty

/-- The compact metric approximation property passes along a contractive linear retract. -/
theorem HasCompactMetricApproximationProperty.of_leftInverse
    (h : HasCompactMetricApproximationProperty 𝕜 E)
    (i : F →L[𝕜] E) (p : E →L[𝕜] F) (hp : Function.LeftInverse p i)
    (hi : ‖i‖ ≤ 1) (hpnorm : ‖p‖ ≤ 1) :
    HasCompactMetricApproximationProperty 𝕜 F := by
  rw [hasCompactMetricApproximationProperty_iff] at h ⊢
  apply (h.of_leftInverse i p hp).mono
  have hip : ‖i‖₊ ≤ 1 := hi
  have hpp : ‖p‖₊ ≤ 1 := hpnorm
  simpa using mul_le_mul_of_nonneg_left (mul_le_one' hpp hip) zero_le_one

/-- The compact approximation property passes to the range of a bounded projection. -/
theorem HasCompactApproximationProperty.of_projection
    (h : HasCompactApproximationProperty 𝕜 E)
    (S : Submodule 𝕜 E) (p : E →L[𝕜] S) (hp : ∀ x : S, p x = x) :
    HasCompactApproximationProperty 𝕜 S :=
  h.of_leftInverse S.subtypeL p hp

/-- A projection onto a subspace multiplies its inherited bounded compact approximation bound by at
most the norm of the projection. -/
theorem HasCompactBoundedApproximationPropertyWith.of_projection {C : ℝ≥0}
    (h : HasCompactBoundedApproximationPropertyWith 𝕜 E C)
    (S : Submodule 𝕜 E) (p : E →L[𝕜] S) (hp : ∀ x : S, p x = x) :
    HasCompactBoundedApproximationPropertyWith 𝕜 S (C * ‖p‖₊) := by
  apply (h.of_leftInverse S.subtypeL p hp).mono
  have hsub : ‖S.subtypeL‖₊ ≤ 1 := S.norm_subtypeL_le
  simpa using mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ C * ‖p‖₊)

/-- The bounded compact approximation property passes to the range of a bounded projection. -/
theorem HasCompactBoundedApproximationProperty.of_projection
    (h : HasCompactBoundedApproximationProperty 𝕜 E)
    (S : Submodule 𝕜 E) (p : E →L[𝕜] S) (hp : ∀ x : S, p x = x) :
    HasCompactBoundedApproximationProperty 𝕜 S :=
  h.of_leftInverse S.subtypeL p hp

/-- A contractive projection preserves the compact metric approximation property. -/
theorem HasCompactMetricApproximationProperty.of_projection
    (h : HasCompactMetricApproximationProperty 𝕜 E)
    (S : Submodule 𝕜 E) (p : E →L[𝕜] S) (hp : ∀ x : S, p x = x) (hnorm : ‖p‖ ≤ 1) :
    HasCompactMetricApproximationProperty 𝕜 S := by
  rw [hasCompactMetricApproximationProperty_iff] at h ⊢
  apply (h.of_projection S p hp).mono
  have hpbound : ‖p‖₊ ≤ 1 := hnorm
  simpa using hpbound

end Transport

end PaperLib.NormedSpace

namespace PaperLib.ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The compact approximation property is invariant under continuous linear equivalence. -/
theorem hasCompactApproximationProperty_iff (e : E ≃L[𝕜] F) :
    NormedSpace.HasCompactApproximationProperty 𝕜 E ↔
      NormedSpace.HasCompactApproximationProperty 𝕜 F :=
  ⟨fun h ↦ h.of_leftInverse e.symm.toContinuousLinearMap e.toContinuousLinearMap e.apply_symm_apply,
    fun h ↦ h.of_leftInverse e.toContinuousLinearMap e.symm.toContinuousLinearMap
      e.symm_apply_apply⟩

/-- Transport a prescribed bounded compact approximation property bound along a continuous linear
equivalence. -/
theorem hasCompactBoundedApproximationPropertyWith (e : E ≃L[𝕜] F) {C : ℝ≥0}
    (h : NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 E C) :
    NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 F
      (C * ‖e.toContinuousLinearMap‖₊ * ‖e.symm.toContinuousLinearMap‖₊) :=
  h.of_leftInverse e.symm.toContinuousLinearMap e.toContinuousLinearMap e.apply_symm_apply

/-- The bounded compact approximation property is invariant under continuous linear equivalence. -/
theorem hasCompactBoundedApproximationProperty_iff (e : E ≃L[𝕜] F) :
    NormedSpace.HasCompactBoundedApproximationProperty 𝕜 E ↔
      NormedSpace.HasCompactBoundedApproximationProperty 𝕜 F :=
  ⟨fun h ↦ h.of_leftInverse e.symm.toContinuousLinearMap e.toContinuousLinearMap e.apply_symm_apply,
    fun h ↦ h.of_leftInverse e.toContinuousLinearMap e.symm.toContinuousLinearMap
      e.symm_apply_apply⟩

end PaperLib.ContinuousLinearEquiv

namespace PaperLib.LinearIsometryEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Linear isometric equivalences preserve the compact approximation property. -/
theorem hasCompactApproximationProperty_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasCompactApproximationProperty 𝕜 E ↔
      NormedSpace.HasCompactApproximationProperty 𝕜 F :=
  PaperLib.ContinuousLinearEquiv.hasCompactApproximationProperty_iff e.toContinuousLinearEquiv

/-- Linear isometric equivalences preserve the bounded compact approximation property. -/
theorem hasCompactBoundedApproximationProperty_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasCompactBoundedApproximationProperty 𝕜 E ↔
      NormedSpace.HasCompactBoundedApproximationProperty 𝕜 F :=
  PaperLib.ContinuousLinearEquiv.hasCompactBoundedApproximationProperty_iff
    e.toContinuousLinearEquiv

/-- Linear isometric equivalences preserve a prescribed bounded compact approximation bound. -/
theorem hasCompactBoundedApproximationPropertyWith (e : E ≃ₗᵢ[𝕜] F) {C : ℝ≥0}
    (h : NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 E C) :
    NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 F C := by
  apply (h.of_leftInverse e.symm.toLinearIsometry.toContinuousLinearMap
    e.toLinearIsometry.toContinuousLinearMap e.apply_symm_apply).mono
  calc
    C * ‖e.toLinearIsometry.toContinuousLinearMap‖₊ *
        ‖e.symm.toLinearIsometry.toContinuousLinearMap‖₊ ≤ C * 1 * 1 := by
      gcongr
      · exact e.toLinearIsometry.norm_toContinuousLinearMap_le
      · exact e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    _ = C := by simp

/-- A prescribed bounded compact approximation property is invariant under linear isometric
equivalence. -/
theorem hasCompactBoundedApproximationPropertyWith_iff (e : E ≃ₗᵢ[𝕜] F) {C : ℝ≥0} :
    NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 E C ↔
      NormedSpace.HasCompactBoundedApproximationPropertyWith 𝕜 F C :=
  ⟨hasCompactBoundedApproximationPropertyWith e,
    hasCompactBoundedApproximationPropertyWith e.symm⟩

/-- The compact metric approximation property is invariant under linear isometric equivalence. -/
theorem hasCompactMetricApproximationProperty_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasCompactMetricApproximationProperty 𝕜 E ↔
      NormedSpace.HasCompactMetricApproximationProperty 𝕜 F := by
  simp only [NormedSpace.hasCompactMetricApproximationProperty_iff,
    hasCompactBoundedApproximationPropertyWith_iff e]

end PaperLib.LinearIsometryEquiv

namespace PaperLib.NormedSpace

section BaseCasesAndSharpness

/-- Every inner product space over `ℝ` or `ℂ` (in particular, every Hilbert space) has the compact
metric approximation property. -/
theorem hasCompactMetricApproximationProperty_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    HasCompactMetricApproximationProperty 𝕜 H :=
  HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    (hasMetricApproximationProperty_of_innerProductSpace (𝕜 := 𝕜) (H := H))

/-- Every scalar `lp` space with `1 ≤ p < ∞` over a locally compact nontrivially normed field has
the compact metric approximation property. -/
theorem hasCompactMetricApproximationProperty_lp {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [LocallyCompactSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasCompactMetricApproximationProperty 𝕜 ℓ^p(ι, 𝕜) :=
  HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    (hasMetricApproximationProperty_lp hp)

/-- The space of scalar families vanishing at infinity on a discrete index type over a locally
compact nontrivially normed field has the compact metric approximation property. -/
theorem hasCompactMetricApproximationProperty_zeroAtInfty {ι 𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] [TopologicalSpace ι]
    [DiscreteTopology ι] :
    HasCompactMetricApproximationProperty 𝕜 C₀(ι, 𝕜) :=
  HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    hasMetricApproximationProperty_zeroAtInfty

/-- **Infinite-dimensional sharpness of compact test sets**: on an infinite-dimensional Banach space
over `ℝ` or `ℂ`, no compact operator `T` approximates the identity uniformly within `r < 1` on the
closed unit ball `closedBall 0 1` (since `‖1 - T‖ ≤ r < 1` would invert `T` by Neumann series and
make the identity operator compact). -/
theorem not_exists_isCompactOperator_norm_sub_le_closedBall
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) {r : ℝ} (hr : r < 1) :
    ¬ ∃ T : E →L[𝕜] E, IsCompactOperator T ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - x‖ ≤ r := by
  rintro ⟨T, hT, hball⟩
  have hr0 : 0 ≤ r :=
    (norm_nonneg (T 0 - 0)).trans (hball 0 (Metric.mem_closedBall_self zero_le_one))
  have hnorm : ‖(1 : E →L[𝕜] E) - T‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hr0 fun x hx ↦ ?_
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    exact hball x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.le)
  let u : (E →L[𝕜] E)ˣ := Units.oneSub ((1 : E →L[𝕜] E) - T) (hnorm.trans_lt hr)
  have hu : (u : E →L[𝕜] E) = T := by
    change (1 : E →L[𝕜] E) - ((1 : E →L[𝕜] E) - T) = T
    exact sub_sub_cancel _ _
  have hid_eq : ContinuousLinearMap.id 𝕜 E = ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp T := by
    rw [← hu, ← ContinuousLinearMap.mul_def]
    exact (Units.inv_mul u).symm
  have hid_comp : IsCompactOperator (id : E → E) := by
    change IsCompactOperator (ContinuousLinearMap.id 𝕜 E)
    rw [hid_eq]
    exact hT.clm_comp _
  exact hinf (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid_comp)

/-- Special case `r = 1 / 2` with strict inequality on the closed unit ball: on any
infinite-dimensional Banach space over `ℝ` or `ℂ`, no compact operator `T` satisfies
`‖T x - x‖ < 1 / 2` for all `x ∈ Metric.closedBall (0 : E) 1`. -/
theorem not_exists_isCompactOperator_norm_sub_lt_closedBall
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ ∃ T : E →L[𝕜] E, IsCompactOperator T ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - x‖ < 1 / 2 := by
  rintro ⟨T, hT, hball⟩
  exact not_exists_isCompactOperator_norm_sub_le_closedBall hinf (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨T, hT, fun x hx ↦ (hball x hx).le⟩

end BaseCasesAndSharpness

section DualCompactApprox

/-- If every norm-compact subset of `StrongDual 𝕜 E` admits a compact contraction `T : E →L[𝕜] E`
whose adjoint `ContinuousLinearMap.precomp 𝕜 T` uniformly approximates the identity on that compact
subset, then `E` itself has the compact metric approximation property. -/
theorem hasCompactMetricApproximationProperty_of_forall_isCompact_precomp
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε) :
    HasCompactMetricApproximationProperty 𝕜 E := by
  classical
  rw [hasCompactMetricApproximationProperty_iff, hasCompactBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  obtain ⟨s, -, hs, hcover⟩ := hK.finite_cover_balls (div_pos hε three_pos)
  let F : Finset E := hs.toFinset
  have hFcover : K ⊆ ⋃ y ∈ F, Metric.ball (y : E) (ε / 3) := by
    simpa [F] using hcover
  by_cases hFe : F.Nonempty
  · let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let S : Set (↥F → E) :=
      { v | ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧ v = fun y : ↥F ↦ T y }
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨T₁, hT₁c, hT₁n, rfl⟩ _ ⟨T₂, hT₂c, hT₂n, rfl⟩ a b ha hb hab
      refine ⟨((a : 𝕜) • T₁ + (b : 𝕜) • T₂),
        (hT₁c.smul (a : 𝕜)).add (hT₂c.smul (b : 𝕜)), ?_, funext fun y ↦ ?_⟩
      · calc ‖(a : 𝕜) • T₁ + (b : 𝕜) • T₂‖
            ≤ ‖(a : 𝕜) • T₁‖ + ‖(b : 𝕜) • T₂‖ := norm_add_le _ _
          _ = ‖(a : 𝕜)‖ * ‖T₁‖ + ‖(b : 𝕜)‖ * ‖T₂‖ := by rw [norm_smul, norm_smul]
          _ = a * ‖T₁‖ + b * ‖T₂‖ := by
            simp [abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
      · simp [Pi.add_apply, Pi.smul_apply, algebraMap_smul]
    let z₀ : ↥F → E := fun y ↦ y
    have hz₀ : z₀ ∈ closure S := by
      by_contra hz_not
      obtain ⟨Φ, u, hS_lt, hz_gt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
        hS_conv.closure isClosed_closure hz_not
      let singleCLM (y : ↥F) : E →L[𝕜] (↥F → E) :=
        LinearMap.mkContinuous
          { toFun := fun a y' ↦ if y' = y then a else 0
            map_add' := fun a b ↦ by ext y'; by_cases h : y' = y <;> simp [h]
            map_smul' := fun c a ↦ by ext y'; by_cases h : y' = y <;> simp [h] }
          1 (fun a ↦ by
            rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg a)]
            intro y'
            by_cases h : y' = y <;> simp [h])
      let f (y : ↥F) : StrongDual 𝕜 E := Φ.comp (singleCLM y)
      have hΦ_sum (v : ↥F → E) : Φ v = ∑ y : ↥F, f y (v y) := by
        have hv : v = ∑ y : ↥F, singleCLM y (v y) := by
          ext y'
          simp [singleCLM, Finset.sum_apply]
        conv_lhs => rw [hv]
        simp [f, map_sum]
      let C : Set (StrongDual 𝕜 E) := Set.range f
      have hC : IsCompact C := (Set.finite_range f).isCompact
      let D : ℝ := ∑ y : ↥F, (‖(y : E)‖ + 1)
      have hD_pos : 0 < D := by
        obtain ⟨y₀, hy₀⟩ := hFe
        have hle : ‖y₀‖ + 1 ≤ D :=
          Finset.single_le_sum (f := fun y : ↥F ↦ ‖(y : E)‖ + 1)
            (fun _ _ ↦ by positivity) (Finset.mem_univ (⟨y₀, hy₀⟩ : ↥F))
        linarith [norm_nonneg y₀]
      let δ : ℝ := (RCLike.re (Φ z₀) - u) / D
      have hδ : 0 < δ := div_pos (sub_pos.mpr hz_gt) hD_pos
      obtain ⟨T, hTc, hTn, hTpre⟩ := hE C hC δ hδ
      let vT : ↥F → E := fun y ↦ T y
      have hvT_mem : vT ∈ closure S := subset_closure ⟨T, hTc, hTn, rfl⟩
      have hvT_lt : RCLike.re (Φ vT) < u := hS_lt vT hvT_mem
      have hdiff_lt : RCLike.re (Φ z₀) - RCLike.re (Φ vT) < RCLike.re (Φ z₀) - u := by
        have hsub : RCLike.re (Φ z₀) - RCLike.re (Φ vT) =
            ∑ y : ↥F, RCLike.re ((f y - ContinuousLinearMap.precomp 𝕜 T (f y)) y) := by
          rw [hΦ_sum z₀, hΦ_sum vT, map_sum, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← map_sub]
          rfl
        rw [hsub]
        have hterm (y : ↥F) :
            RCLike.re ((f y - ContinuousLinearMap.precomp 𝕜 T (f y)) y) <
              δ * (‖(y : E)‖ + 1) := by
          have hnorm : ‖ContinuousLinearMap.precomp 𝕜 T (f y) - f y‖ < δ :=
            hTpre (f y) ⟨y, rfl⟩
          calc RCLike.re ((f y - ContinuousLinearMap.precomp 𝕜 T (f y)) y)
              ≤ ‖(f y - ContinuousLinearMap.precomp 𝕜 T (f y)) y‖ := RCLike.re_le_norm _
            _ = ‖(ContinuousLinearMap.precomp 𝕜 T (f y) - f y) y‖ := by
              rw [← norm_neg]; simp [neg_sub]
            _ ≤ ‖ContinuousLinearMap.precomp 𝕜 T (f y) - f y‖ * ‖(y : E)‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖ContinuousLinearMap.precomp 𝕜 T (f y) - f y‖ * (‖(y : E)‖ + 1) := by
              gcongr; linarith
            _ < δ * (‖(y : E)‖ + 1) := mul_lt_mul_of_pos_right hnorm (by positivity)
        have : Nonempty ↥F := ⟨⟨hFe.choose, hFe.choose_spec⟩⟩
        calc ∑ y : ↥F, RCLike.re ((f y - ContinuousLinearMap.precomp 𝕜 T (f y)) y)
            < ∑ y : ↥F, δ * (‖(y : E)‖ + 1) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hterm y
          _ = δ * D := by rw [← Finset.mul_sum]
          _ = RCLike.re (Φ z₀) - u := div_mul_cancel₀ _ hD_pos.ne'
      linarith
    obtain ⟨v, hvS, hv_dist⟩ := Metric.mem_closure_iff.mp hz₀ (ε / 3) (div_pos hε three_pos)
    rcases hvS with ⟨T, hTc, hTn, rfl⟩
    refine ⟨T, hTc, ?_, fun x hx ↦ ?_⟩
    · simpa using hTn
    · obtain ⟨y, hyF, hyx⟩ := mem_iUnion₂.mp (hFcover hx)
      have hxy : ‖x - y‖ < ε / 3 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hyx
      have hTy : ‖T y - y‖ < ε / 3 := by
        have hpi : ‖(z₀ - fun w : ↥F ↦ T w) ⟨y, hyF⟩‖ ≤
            ‖z₀ - fun w : ↥F ↦ T w‖ :=
          norm_le_pi_norm (z₀ - fun w : ↥F ↦ T w) ⟨y, hyF⟩
        rw [dist_eq_norm] at hv_dist
        have h1 : ‖y - T y‖ < ε / 3 := hpi.trans_lt hv_dist
        rwa [norm_sub_rev] at h1
      calc ‖T x - x‖ = ‖T (x - y) + (T y - y) + (y - x)‖ := by
            rw [map_sub]; abel_nf
        _ ≤ ‖T (x - y)‖ + ‖T y - y‖ + ‖y - x‖ := by
            grw [norm_add_le, norm_add_le]
        _ ≤ ‖T‖ * ‖x - y‖ + ‖T y - y‖ + ‖x - y‖ := by
            rw [norm_sub_rev (y : E) x]; gcongr; exact T.le_opNorm _
        _ ≤ 1 * ‖x - y‖ + ‖T y - y‖ + ‖x - y‖ := by gcongr
        _ < 1 * (ε / 3) + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
  · have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFe
    have hK_empty : K = ∅ := Set.subset_empty_iff.mp (by simpa [hF0] using hFcover)
    refine ⟨0, isCompactOperator_zero, by simp, fun x hx ↦ ?_⟩
    simp [hK_empty] at hx

end DualCompactApprox

section BidualEmbeddings

private structure CompactApproxIndex (E : Type*) [TopologicalSpace E] where
  compact : Set E
  isCompact : IsCompact compact
  tol : ℝ
  tol_pos : 0 < tol

private instance (E : Type*) [TopologicalSpace E] : Nonempty (CompactApproxIndex E) :=
  ⟨⟨∅, isCompact_empty, 1, one_pos⟩⟩

private instance (E : Type*) [TopologicalSpace E] : Preorder (CompactApproxIndex E) where
  le i j := i.compact ⊆ j.compact ∧ j.tol ≤ i.tol
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h12 h23 := ⟨h12.1.trans h23.1, h23.2.trans h12.2⟩

private instance (E : Type*) [TopologicalSpace E] : IsDirectedOrder (CompactApproxIndex E) where
  directed i j :=
    ⟨⟨i.compact ∪ j.compact, i.isCompact.union j.isCompact, min i.tol j.tol,
      lt_min i.tol_pos j.tol_pos⟩,
      ⟨subset_union_left, min_le_left _ _⟩,
      ⟨subset_union_right, min_le_right _ _⟩⟩

private lemma exists_tendsto_ultrafilter_eval
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ∃ z : 𝕜, ‖z‖ ≤ ‖Φ‖ * ‖B‖ ∧ Tendsto (fun i ↦ Φ (S i B)) 𝓤 (𝓝 z) := by
  have hmem : (fun i ↦ Φ (S i B)) ⁻¹' Metric.closedBall 0 (‖Φ‖ * ‖B‖) ∈ (𝓤 : Filter ι) :=
    Filter.Eventually.of_forall fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS_norm i B) (norm_nonneg Φ))
  obtain ⟨z, hz_mem, hz_lim⟩ :=
    (isCompact_closedBall (0 : 𝕜) (‖Φ‖ * ‖B‖)).ultrafilter_le_nhds'
      (𝓤.map fun i ↦ Φ (S i B)) (Ultrafilter.mem_map.2 hmem)
  exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem, hz_lim⟩

private noncomputable def ultrafilterEval
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) : 𝕜 :=
  (exists_tendsto_ultrafilter_eval 𝓤 S hS_norm B Φ).choose

private lemma ultrafilterEval_tendsto
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    Tendsto (fun i ↦ Φ (S i B)) 𝓤 (𝓝 (ultrafilterEval 𝓤 S hS_norm B Φ)) :=
  (exists_tendsto_ultrafilter_eval 𝓤 S hS_norm B Φ).choose_spec.2

private lemma norm_ultrafilterEval_le
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ‖ultrafilterEval 𝓤 S hS_norm B Φ‖ ≤ ‖Φ‖ * ‖B‖ :=
  (exists_tendsto_ultrafilter_eval 𝓤 S hS_norm B Φ).choose_spec.1

private lemma ultrafilterEval_add_right
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (Φ₁ Φ₂ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ultrafilterEval 𝓤 S hS_norm B (Φ₁ + Φ₂) =
      ultrafilterEval 𝓤 S hS_norm B Φ₁ + ultrafilterEval 𝓤 S hS_norm B Φ₂ := by
  refine tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm B (Φ₁ + Φ₂)) ?_
  simpa using (ultrafilterEval_tendsto 𝓤 S hS_norm B Φ₁).add
    (ultrafilterEval_tendsto 𝓤 S hS_norm B Φ₂)

private lemma ultrafilterEval_smul_right
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B : X →L[𝕜] Z) (c : 𝕜) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ultrafilterEval 𝓤 S hS_norm B (c • Φ) = c * ultrafilterEval 𝓤 S hS_norm B Φ := by
  refine tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm B (c • Φ)) ?_
  simpa using tendsto_const_nhds.mul (ultrafilterEval_tendsto 𝓤 S hS_norm B Φ)

private lemma ultrafilterEval_add_left
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (B₁ B₂ : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ultrafilterEval 𝓤 S hS_norm (B₁ + B₂) Φ =
      ultrafilterEval 𝓤 S hS_norm B₁ Φ + ultrafilterEval 𝓤 S hS_norm B₂ Φ := by
  refine tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm (B₁ + B₂) Φ) ?_
  simpa only [map_add] using (ultrafilterEval_tendsto 𝓤 S hS_norm B₁ Φ).add
    (ultrafilterEval_tendsto 𝓤 S hS_norm B₂ Φ)

private lemma ultrafilterEval_smul_left
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (c : 𝕜) (B : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) :
    ultrafilterEval 𝓤 S hS_norm (c • B) Φ = c * ultrafilterEval 𝓤 S hS_norm B Φ := by
  refine tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm (c • B) Φ) ?_
  simpa only [map_smul, smul_eq_mul] using
    tendsto_const_nhds.mul (ultrafilterEval_tendsto 𝓤 S hS_norm B Φ)

private noncomputable def compactOperatorUltrafilterBidualMap
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖) :
    (X →L[𝕜] Z) →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) where
  toFun B :=
    let f : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z) →ₗ[𝕜] 𝕜 :=
      { toFun := ultrafilterEval 𝓤 S hS_norm B
        map_add' := ultrafilterEval_add_right 𝓤 S hS_norm B
        map_smul' := fun c Φ ↦ by
          simpa [smul_eq_mul] using ultrafilterEval_smul_right 𝓤 S hS_norm B c Φ }
    f.mkContinuous ‖B‖ (fun Φ ↦ (norm_ultrafilterEval_le 𝓤 S hS_norm B Φ).trans_eq (mul_comm _ _))
  map_add' B₁ B₂ := by
    ext Φ
    exact ultrafilterEval_add_left 𝓤 S hS_norm B₁ B₂ Φ
  map_smul' c B := by
    ext Φ
    simpa [smul_eq_mul] using ultrafilterEval_smul_left 𝓤 S hS_norm c B Φ

private lemma norm_compactOperatorUltrafilterBidualMap_le
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖) (B : X →L[𝕜] Z) :
    ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun Φ ↦
    (norm_ultrafilterEval_le 𝓤 S hS_norm B Φ).trans_eq (mul_comm _ _)

private noncomputable def linearIsometryOfBidualBound
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    (hnorm_lb : ∀ B : X →L[𝕜] Z,
      ‖B‖ ≤ ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B‖) :
    (X →L[𝕜] Z) →ₗᵢ[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) where
  toLinearMap := compactOperatorUltrafilterBidualMap 𝓤 S hS_norm
  norm_map' B :=
    le_antisymm (norm_compactOperatorUltrafilterBidualMap_le 𝓤 S hS_norm B) (hnorm_lb B)

private lemma compactOperatorUltrafilterBidualMap_coe_of_tendsto
    {𝕜 X Z ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (𝓤 : Ultrafilter ι)
    (S : ι → (X →L[𝕜] Z) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Z)
    (hS_norm : ∀ i B, ‖S i B‖ ≤ ‖B‖)
    {K : compactOperator (RingHom.id 𝕜) X Z}
    (hK : Tendsto (fun i ↦ S i (K : X →L[𝕜] Z)) 𝓤 (𝓝 K)) :
    compactOperatorUltrafilterBidualMap 𝓤 S hS_norm (K : X →L[𝕜] Z) =
      NormedSpace.inclusionInDoubleDual 𝕜 (compactOperator (RingHom.id 𝕜) X Z) K := by
  ext Φ
  have h1 := ultrafilterEval_tendsto 𝓤 S hS_norm (K : X →L[𝕜] Z) Φ
  have h2 : Tendsto (fun i ↦ Φ (S i (K : X →L[𝕜] Z))) 𝓤 (𝓝 (Φ K)) :=
    (Φ.continuous.tendsto K).comp hK
  exact tendsto_nhds_unique h1 h2

private noncomputable def approxOp
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : HasCompactMetricApproximationProperty 𝕜 E)
    (i : CompactApproxIndex E) : E →L[𝕜] E :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose

private lemma approxOp_isCompactOperator
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : HasCompactMetricApproximationProperty 𝕜 E)
    (i : CompactApproxIndex E) : IsCompactOperator (approxOp hE i) :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.1

private lemma approxOp_norm_le
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : HasCompactMetricApproximationProperty 𝕜 E)
    (i : CompactApproxIndex E) : ‖approxOp hE i‖ ≤ 1 := by
  dsimp only [approxOp]
  simpa using (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.2.1

private lemma approxOp_norm_sub_lt
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : HasCompactMetricApproximationProperty 𝕜 E)
    (i : CompactApproxIndex E) {x : E} (hx : x ∈ i.compact) :
    ‖approxOp hE i x - x‖ < i.tol :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.2.2 x hx

private lemma tendsto_approxOp_apply
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : HasCompactMetricApproximationProperty 𝕜 E) (x : E) :
    Tendsto (fun i ↦ approxOp hE i x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine eventually_atTop.2 ⟨⟨{x}, isCompact_singleton, ε, hε⟩, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  exact (approxOp_norm_sub_lt hE j (hj.1 (mem_singleton x))).trans_le hj.2

private noncomputable def compactOperatorRightLinearFamily
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : HasCompactMetricApproximationProperty 𝕜 Y)
    (i : CompactApproxIndex Y) :
    (X →L[𝕜] Y) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Y where
  toFun B := ⟨(approxOp hY i).comp B, (approxOp_isCompactOperator hY i).comp_clm B⟩
  map_add' B₁ B₂ := by ext x; simp
  map_smul' c B := by ext x; simp

private lemma compactOperatorRightLinearFamily_norm_le
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : HasCompactMetricApproximationProperty 𝕜 Y)
    (i : CompactApproxIndex Y) (B : X →L[𝕜] Y) :
    ‖compactOperatorRightLinearFamily hY i B‖ ≤ ‖B‖ := by
  change ‖(approxOp hY i).comp B‖ ≤ ‖B‖
  calc ‖(approxOp hY i).comp B‖ ≤ ‖approxOp hY i‖ * ‖B‖ := (approxOp hY i).opNorm_comp_le B
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right (approxOp_norm_le hY i) (norm_nonneg B)
    _ = ‖B‖ := one_mul _

/-- When `Y` has the compact metric approximation property over `ℝ` or `ℂ`, the bounded linear
operators `X →L[𝕜] Y` embed linearly and isometrically into the bidual of `compactOperator _ X Y`,
extending the canonical bidual inclusion `NormedSpace.inclusionInDoubleDual` on compact
operators. -/
noncomputable def compactOperatorBidualEmbeddingRight
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : HasCompactMetricApproximationProperty 𝕜 Y) :
    (X →L[𝕜] Y) →ₗᵢ[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) :=
  let 𝓤 : Ultrafilter (CompactApproxIndex Y) := Ultrafilter.of atTop
  let S := compactOperatorRightLinearFamily (X := X) hY
  let hS_norm := compactOperatorRightLinearFamily_norm_le (X := X) hY
  let L := compactOperatorUltrafilterBidualMap 𝓤 S hS_norm
  linearIsometryOfBidualBound 𝓤 S hS_norm fun B ↦ by
    refine ContinuousLinearMap.opNorm_le_bound B (norm_nonneg (L B)) fun x ↦ ?_
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' 𝕜 (B x)
    let ev : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) :=
      (g.comp (ContinuousLinearMap.apply 𝕜 Y x)).comp
        (compactOperator (RingHom.id 𝕜) X Y).subtypeL
    have hev_norm : ‖ev‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound ev (norm_nonneg x) fun K ↦ ?_
      calc ‖ev K‖ = ‖g ((K : X →L[𝕜] Y) x)‖ := rfl
        _ ≤ ‖g‖ * ‖(K : X →L[𝕜] Y) x‖ := g.le_opNorm _
        _ ≤ 1 * (‖K‖ * ‖x‖) := by
          gcongr
          exact (K : X →L[𝕜] Y).le_opNorm x
        _ = ‖x‖ * ‖K‖ := by ring
    have hev_lim : Tendsto (fun i ↦ ev (S i B)) 𝓤 (𝓝 (g (B x))) :=
      ((g.continuous.tendsto (B x)).comp (tendsto_approxOp_apply hY (B x))).mono_left
        (Ultrafilter.of_le atTop)
    have hev_eq : L B ev = g (B x) :=
      tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm B ev) hev_lim
    calc ‖B x‖ = ‖((‖B x‖ : ℝ) : 𝕜)‖ := by simp
      _ = ‖g (B x)‖ := by rw [← hg_eq]
      _ = ‖L B ev‖ := by rw [hev_eq]
      _ ≤ ‖L B‖ * ‖ev‖ := (L B).le_opNorm ev
      _ ≤ ‖L B‖ * ‖x‖ := mul_le_mul_of_nonneg_left hev_norm (norm_nonneg (L B))

/-- The embedding `compactOperatorBidualEmbeddingRight` agrees with
`NormedSpace.inclusionInDoubleDual` on every compact operator `K`. -/
@[simp, grind =]
theorem compactOperatorBidualEmbeddingRight_coe
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : HasCompactMetricApproximationProperty 𝕜 Y)
    (K : compactOperator (RingHom.id 𝕜) X Y) :
    compactOperatorBidualEmbeddingRight hY (K : X →L[𝕜] Y) =
      NormedSpace.inclusionInDoubleDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) K := by
  let 𝓤 : Ultrafilter (CompactApproxIndex Y) := Ultrafilter.of atTop
  let S := compactOperatorRightLinearFamily (X := X) hY
  let hS_norm := compactOperatorRightLinearFamily_norm_le (X := X) hY
  refine compactOperatorUltrafilterBidualMap_coe_of_tendsto 𝓤 S hS_norm ?_
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : Set Y := closure ((K : X →L[𝕜] Y) '' Metric.closedBall (0 : X) 1)
  have hC : IsCompact C := K.2.isCompact_closure_image_closedBall 1
  refine eventually_atTop.2 ⟨⟨C, hC, ε / 2, half_pos hε⟩, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  change ‖(approxOp hY j).comp (K : X →L[𝕜] Y) - (K : X →L[𝕜] Y)‖ < ε
  have hle : ‖(approxOp hY j).comp (K : X →L[𝕜] Y) - (K : X →L[𝕜] Y)‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun x hx ↦ ?_
    have hxC : (K : X →L[𝕜] Y) x ∈ j.compact :=
      hj.1 (subset_closure ⟨x, by simp [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩)
    exact (approxOp_norm_sub_lt hY j hxC).le.trans hj.2
  exact hle.trans_lt (half_lt_self hε)

private lemma isCompactOperator_flip
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] StrongDual 𝕜 F} (hT : IsCompactOperator T) :
    IsCompactOperator T.flip := by
  have h : T.flip = (ContinuousLinearMap.precomp 𝕜 T).comp
      (NormedSpace.inclusionInDoubleDual 𝕜 F) := by
    ext x y
    rfl
  rw [h]
  exact hT.precomp.comp_clm _

private noncomputable def compactOperatorLeftLinearFamily
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXstar : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X))
    (i : CompactApproxIndex (StrongDual 𝕜 X)) :
    (X →L[𝕜] StrongDual 𝕜 Y) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y) where
  toFun B :=
    ⟨((approxOp hXstar i).comp B.flip).flip,
      isCompactOperator_flip ((approxOp_isCompactOperator hXstar i).comp_clm B.flip)⟩
  map_add' B₁ B₂ := by ext x y; simp
  map_smul' c B := by ext x y; simp

private lemma compactOperatorLeftLinearFamily_norm_le
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXstar : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X))
    (i : CompactApproxIndex (StrongDual 𝕜 X)) (B : X →L[𝕜] StrongDual 𝕜 Y) :
    ‖compactOperatorLeftLinearFamily hXstar i B‖ ≤ ‖B‖ := by
  change ‖((approxOp hXstar i).comp B.flip).flip‖ ≤ ‖B‖
  rw [ContinuousLinearMap.opNorm_flip]
  calc ‖(approxOp hXstar i).comp B.flip‖ ≤ ‖approxOp hXstar i‖ * ‖B.flip‖ :=
        (approxOp hXstar i).opNorm_comp_le B.flip
    _ = ‖approxOp hXstar i‖ * ‖B‖ := by rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right (approxOp_norm_le hXstar i) (norm_nonneg B)
    _ = ‖B‖ := one_mul _

private lemma compactOperatorDualTargetLeft_norm_le
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXstar : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X))
    (B : X →L[𝕜] StrongDual 𝕜 Y) :
    ‖B‖ ≤ ‖compactOperatorUltrafilterBidualMap
      (Ultrafilter.of (atTop : Filter (CompactApproxIndex (StrongDual 𝕜 X))))
      (compactOperatorLeftLinearFamily (Y := Y) hXstar)
      (compactOperatorLeftLinearFamily_norm_le (Y := Y) hXstar) B‖ := by
  let 𝓤 : Ultrafilter (CompactApproxIndex (StrongDual 𝕜 X)) := Ultrafilter.of atTop
  let S := compactOperatorLeftLinearFamily (Y := Y) hXstar
  let hS_norm := compactOperatorLeftLinearFamily_norm_le (Y := Y) hXstar
  refine ContinuousLinearMap.opNorm_le_bound B (by positivity) fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound (B x) (by positivity) fun y ↦ ?_
  let ev : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) :=
    ((ContinuousLinearMap.apply 𝕜 𝕜 y).comp
      (ContinuousLinearMap.apply 𝕜 (StrongDual 𝕜 Y) x)).comp
      (compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)).subtypeL
  have hev_norm : ‖ev‖ ≤ ‖x‖ * ‖y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound ev
      (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun K ↦ ?_
    calc ‖ev K‖ = ‖((K : X →L[𝕜] StrongDual 𝕜 Y) x) y‖ := rfl
      _ ≤ ‖(K : X →L[𝕜] StrongDual 𝕜 Y) x‖ * ‖y‖ :=
        ((K : X →L[𝕜] StrongDual 𝕜 Y) x).le_opNorm y
      _ ≤ (‖K‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((K : X →L[𝕜] StrongDual 𝕜 Y).le_opNorm x) (norm_nonneg y)
      _ = ‖x‖ * ‖y‖ * ‖K‖ := by ring
  have hev_pt (i : CompactApproxIndex (StrongDual 𝕜 X)) :
      ev (S i B) = (approxOp hXstar i (B.flip y)) x := rfl
  have hev_lim : Tendsto (fun i ↦ ev (S i B)) 𝓤 (𝓝 ((B x) y)) := by
    have heval_cont : Continuous fun f : StrongDual 𝕜 X ↦ f x :=
      (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous
    have hpt : Tendsto (fun i ↦ (approxOp hXstar i (B.flip y)) x) atTop (𝓝 ((B.flip y) x)) :=
      (heval_cont.tendsto (B.flip y)).comp (tendsto_approxOp_apply hXstar (B.flip y))
    simp_rw [hev_pt]
    exact hpt.mono_left (Ultrafilter.of_le atTop)
  have hev_eq : compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B ev = (B x) y :=
    tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm B ev) hev_lim
  calc ‖(B x) y‖ = ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B ev‖ := by rw [hev_eq]
    _ ≤ ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B‖ * ‖ev‖ :=
      (compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B).le_opNorm ev
    _ ≤ ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B‖ * (‖x‖ * ‖y‖) := by gcongr
    _ = ‖compactOperatorUltrafilterBidualMap 𝓤 S hS_norm B‖ * ‖x‖ * ‖y‖ := by ring

private noncomputable def compactOperatorDualTargetBidualEmbeddingLeft
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXstar : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X)) :=
  @linearIsometryOfBidualBound 𝕜 X (StrongDual 𝕜 Y) _ _ _ _ _ _
    (Ultrafilter.of (atTop : Filter (CompactApproxIndex (StrongDual 𝕜 X))))
    (compactOperatorLeftLinearFamily (Y := Y) hXstar)
    (compactOperatorLeftLinearFamily_norm_le (Y := Y) hXstar)
    (compactOperatorDualTargetLeft_norm_le (Y := Y) hXstar)

private lemma compactOperatorDualTargetBidualEmbeddingLeft_coe
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXstar : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X))
    (K : compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) :
    compactOperatorDualTargetBidualEmbeddingLeft hXstar (K : X →L[𝕜] StrongDual 𝕜 Y) =
      NormedSpace.inclusionInDoubleDual 𝕜
        (compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) K := by
  let 𝓤 : Ultrafilter (CompactApproxIndex (StrongDual 𝕜 X)) := Ultrafilter.of atTop
  let S := compactOperatorLeftLinearFamily (Y := Y) hXstar
  let hS_norm := compactOperatorLeftLinearFamily_norm_le (Y := Y) hXstar
  refine compactOperatorUltrafilterBidualMap_coe_of_tendsto 𝓤 S hS_norm ?_
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Kflip : Y →L[𝕜] StrongDual 𝕜 X := (K : X →L[𝕜] StrongDual 𝕜 Y).flip
  have hKflip : IsCompactOperator Kflip := isCompactOperator_flip K.2
  let C : Set (StrongDual 𝕜 X) := closure (Kflip '' Metric.closedBall (0 : Y) 1)
  have hC : IsCompact C := hKflip.isCompact_closure_image_closedBall 1
  refine eventually_atTop.2 ⟨⟨C, hC, ε / 2, half_pos hε⟩, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  change ‖((approxOp hXstar j).comp Kflip).flip - Kflip.flip‖ < ε
  have hflip_sub :
      ((approxOp hXstar j).comp Kflip).flip - Kflip.flip =
        ((approxOp hXstar j).comp Kflip - Kflip).flip := by
    ext x y
    rfl
  rw [hflip_sub, ContinuousLinearMap.opNorm_flip]
  have hle : ‖(approxOp hXstar j).comp Kflip - Kflip‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun y hy ↦ ?_
    have hyC : Kflip y ∈ j.compact :=
      hj.1 (subset_closure ⟨y, by simp [Metric.mem_closedBall, dist_zero_right, hy], rfl⟩)
    exact (approxOp_norm_sub_lt hXstar j hyC).le.trans hj.2
  exact hle.trans_lt (half_lt_self hε)

/-- When either `StrongDual 𝕜 X` or `StrongDual 𝕜 Y` has the compact metric approximation property
over `ℝ` or `ℂ`, the operator space `X →L[𝕜] StrongDual 𝕜 Y` embeds linearly and isometrically
into the bidual of `compactOperator _ X (StrongDual 𝕜 Y)`, extending `inclusionInDoubleDual`. -/
noncomputable def compactOperatorDualTargetBidualEmbedding
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXY : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X) ∨
      HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 Y)) :=
  @dite _ (HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 Y))
    (Classical.propDecidable _)
    (fun hYstar ↦ compactOperatorBidualEmbeddingRight (X := X) (Y := StrongDual 𝕜 Y) hYstar)
    (fun hYstar ↦ compactOperatorDualTargetBidualEmbeddingLeft (Y := Y) (hXY.resolve_right hYstar))

/-- The embedding `compactOperatorDualTargetBidualEmbedding` agrees with
`NormedSpace.inclusionInDoubleDual` on every compact operator `K`. -/
@[simp, grind =]
theorem compactOperatorDualTargetBidualEmbedding_coe
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXY : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X) ∨
      HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 Y))
    (K : compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) :
    compactOperatorDualTargetBidualEmbedding hXY (K : X →L[𝕜] StrongDual 𝕜 Y) =
      NormedSpace.inclusionInDoubleDual 𝕜
        (compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) K := by
  dsimp only [compactOperatorDualTargetBidualEmbedding]
  split_ifs with hYstar
  · exact compactOperatorBidualEmbeddingRight_coe hYstar K
  · exact compactOperatorDualTargetBidualEmbeddingLeft_coe (hXY.resolve_right hYstar) K

/-- Directional-norm preservation for `compactOperatorBidualEmbeddingRight` at a compact operator
`K` perturbed by `t • B`: `‖inclusionInDoubleDual K + t • embed B‖ = ‖K + t • B‖`. -/
theorem norm_inclusionInDoubleDual_add_smul_compactOperatorBidualEmbeddingRight
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hY : HasCompactMetricApproximationProperty 𝕜 Y)
    (K : compactOperator (RingHom.id 𝕜) X Y) (t : 𝕜) (B : X →L[𝕜] Y) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) K +
        t • compactOperatorBidualEmbeddingRight hY B‖ = ‖(K : X →L[𝕜] Y) + t • B‖ := by
  rw [← compactOperatorBidualEmbeddingRight_coe hY K, ← map_smul, ← map_add]
  exact (compactOperatorBidualEmbeddingRight hY).norm_map _

/-- Directional-norm preservation for `compactOperatorDualTargetBidualEmbedding` at a compact
operator `K` perturbed by `t • B`: `‖inclusionInDoubleDual K + t • embed B‖ = ‖K + t • B‖`. -/
theorem norm_inclusionInDoubleDual_add_smul_compactOperatorDualTargetBidualEmbedding
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXY : HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 X) ∨
      HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 Y))
    (K : compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y))
    (t : 𝕜) (B : X →L[𝕜] StrongDual 𝕜 Y) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜
          (compactOperator (RingHom.id 𝕜) X (StrongDual 𝕜 Y)) K +
        t • compactOperatorDualTargetBidualEmbedding hXY B‖ =
      ‖(K : X →L[𝕜] StrongDual 𝕜 Y) + t • B‖ := by
  rw [← compactOperatorDualTargetBidualEmbedding_coe hXY K, ← map_smul, ← map_add]
  exact (compactOperatorDualTargetBidualEmbedding hXY).norm_map _

private noncomputable def dualApproxOp
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 E)) : E →L[𝕜] E :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose

private lemma dualApproxOp_isCompactOperator
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 E)) : IsCompactOperator (dualApproxOp hE i) :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.1

private lemma dualApproxOp_norm_le
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 E)) : ‖dualApproxOp hE i‖ ≤ 1 := by
  dsimp only [dualApproxOp]
  exact (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.2.1

private lemma dualApproxOp_precomp_norm_sub_lt
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 E)) {f : StrongDual 𝕜 E} (hf : f ∈ i.compact) :
    ‖ContinuousLinearMap.precomp 𝕜 (dualApproxOp hE i) f - f‖ < i.tol :=
  (hE i.compact i.isCompact i.tol i.tol_pos).choose_spec.2.2 f hf

private lemma tendsto_dualApproxOp_precomp
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ∀ C : Set (StrongDual 𝕜 E), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (f : StrongDual 𝕜 E) :
    Tendsto (fun i ↦ ContinuousLinearMap.precomp 𝕜 (dualApproxOp hE i) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine eventually_atTop.2 ⟨⟨{f}, isCompact_singleton, ε, hε⟩, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  exact (dualApproxOp_precomp_norm_sub_lt hE j (hj.1 (mem_singleton f))).trans_le hj.2

private noncomputable def compactOperatorPrecompLinearFamily
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : ∀ C : Set (StrongDual 𝕜 X), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : X →L[𝕜] X, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 X)) :
    (X →L[𝕜] Y) →ₗ[𝕜] compactOperator (RingHom.id 𝕜) X Y where
  toFun B := ⟨B.comp (dualApproxOp hX i), (dualApproxOp_isCompactOperator hX i).clm_comp B⟩
  map_add' B₁ B₂ := by ext x; simp
  map_smul' c B := by ext x; simp

private lemma compactOperatorPrecompLinearFamily_norm_le
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : ∀ C : Set (StrongDual 𝕜 X), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : X →L[𝕜] X, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (i : CompactApproxIndex (StrongDual 𝕜 X)) (B : X →L[𝕜] Y) :
    ‖compactOperatorPrecompLinearFamily hX i B‖ ≤ ‖B‖ := by
  change ‖B.comp (dualApproxOp hX i)‖ ≤ ‖B‖
  calc ‖B.comp (dualApproxOp hX i)‖ ≤ ‖B‖ * ‖dualApproxOp hX i‖ :=
        B.opNorm_comp_le (dualApproxOp hX i)
    _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left (dualApproxOp_norm_le hX i) (norm_nonneg B)
    _ = ‖B‖ := mul_one _

/-- When compact subsets of `StrongDual 𝕜 X` admit uniform precomposition approximation by compact
contractions on `X` over `ℝ` or `ℂ`, the bounded linear operators `X →L[𝕜] Y` embed linearly and
isometrically into the bidual of `compactOperator _ X Y`, extending `inclusionInDoubleDual`. -/
noncomputable def compactOperatorBidualEmbeddingLeft
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : ∀ C : Set (StrongDual 𝕜 X), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : X →L[𝕜] X, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε) :
    (X →L[𝕜] Y) →ₗᵢ[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) :=
  let 𝓤 : Ultrafilter (CompactApproxIndex (StrongDual 𝕜 X)) := Ultrafilter.of atTop
  let S := compactOperatorPrecompLinearFamily (Y := Y) hX
  let hS_norm := compactOperatorPrecompLinearFamily_norm_le (Y := Y) hX
  let L := compactOperatorUltrafilterBidualMap 𝓤 S hS_norm
  linearIsometryOfBidualBound 𝓤 S hS_norm fun B ↦ by
    refine ContinuousLinearMap.opNorm_le_bound B (norm_nonneg (L B)) fun x ↦ ?_
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' 𝕜 (B x)
    let ev : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) :=
      (g.comp (ContinuousLinearMap.apply 𝕜 Y x)).comp
        (compactOperator (RingHom.id 𝕜) X Y).subtypeL
    have hev_norm : ‖ev‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound ev (norm_nonneg x) fun K ↦ ?_
      calc ‖ev K‖ = ‖g ((K : X →L[𝕜] Y) x)‖ := rfl
        _ ≤ ‖g‖ * ‖(K : X →L[𝕜] Y) x‖ := g.le_opNorm _
        _ ≤ 1 * (‖K‖ * ‖x‖) := by
          gcongr
          exact (K : X →L[𝕜] Y).le_opNorm x
        _ = ‖x‖ * ‖K‖ := by ring
    have hev_pt (i : CompactApproxIndex (StrongDual 𝕜 X)) :
        ev (S i B) =
          (ContinuousLinearMap.precomp 𝕜 (dualApproxOp hX i)
            (ContinuousLinearMap.precomp 𝕜 B g)) x := rfl
    have hev_lim : Tendsto (fun i ↦ ev (S i B)) 𝓤 (𝓝 (g (B x))) := by
      have heval_cont : Continuous fun f : StrongDual 𝕜 X ↦ f x :=
        (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous
      have hpt : Tendsto
          (fun i ↦ (ContinuousLinearMap.precomp 𝕜 (dualApproxOp hX i)
            (ContinuousLinearMap.precomp 𝕜 B g)) x)
          atTop (𝓝 ((ContinuousLinearMap.precomp 𝕜 B g) x)) :=
        (heval_cont.tendsto _).comp
          (tendsto_dualApproxOp_precomp hX (ContinuousLinearMap.precomp 𝕜 B g))
      simp_rw [hev_pt]
      exact hpt.mono_left (Ultrafilter.of_le atTop)
    have hev_eq : L B ev = g (B x) :=
      tendsto_nhds_unique (ultrafilterEval_tendsto 𝓤 S hS_norm B ev) hev_lim
    calc ‖B x‖ = ‖((‖B x‖ : ℝ) : 𝕜)‖ := by simp
      _ = ‖g (B x)‖ := by rw [← hg_eq]
      _ = ‖L B ev‖ := by rw [hev_eq]
      _ ≤ ‖L B‖ * ‖ev‖ := (L B).le_opNorm ev
      _ ≤ ‖L B‖ * ‖x‖ := mul_le_mul_of_nonneg_left hev_norm (norm_nonneg (L B))

/-- The embedding `compactOperatorBidualEmbeddingLeft` agrees with
`NormedSpace.inclusionInDoubleDual` on every compact operator `K`. -/
@[simp, grind =]
theorem compactOperatorBidualEmbeddingLeft_coe
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : ∀ C : Set (StrongDual 𝕜 X), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : X →L[𝕜] X, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (K : compactOperator (RingHom.id 𝕜) X Y) :
    compactOperatorBidualEmbeddingLeft hX (K : X →L[𝕜] Y) =
      NormedSpace.inclusionInDoubleDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) K := by
  let 𝓤 : Ultrafilter (CompactApproxIndex (StrongDual 𝕜 X)) := Ultrafilter.of atTop
  let S := compactOperatorPrecompLinearFamily (Y := Y) hX
  let hS_norm := compactOperatorPrecompLinearFamily_norm_le (Y := Y) hX
  refine compactOperatorUltrafilterBidualMap_coe_of_tendsto 𝓤 S hS_norm ?_
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Kadj : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.precomp 𝕜 (K : X →L[𝕜] Y)
  have hKadj : IsCompactOperator Kadj := K.2.precomp
  let C : Set (StrongDual 𝕜 X) := closure (Kadj '' Metric.closedBall (0 : StrongDual 𝕜 Y) 1)
  have hC : IsCompact C := hKadj.isCompact_closure_image_closedBall 1
  refine eventually_atTop.2 ⟨⟨C, hC, ε / 2, half_pos hε⟩, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  change ‖(K : X →L[𝕜] Y).comp (dualApproxOp hX j) - (K : X →L[𝕜] Y)‖ < ε
  rw [← ContinuousLinearMap.norm_precomp]
  refine (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun g hg ↦ ?_).trans_lt
    (half_lt_self hε)
  have hpre :
      ContinuousLinearMap.precomp 𝕜
          ((K : X →L[𝕜] Y).comp (dualApproxOp hX j) - (K : X →L[𝕜] Y)) g =
        ContinuousLinearMap.precomp 𝕜 (dualApproxOp hX j) (Kadj g) - Kadj g := by
    ext x
    simp [Kadj]
  have hgC : Kadj g ∈ j.compact :=
    hj.1 (subset_closure ⟨g, by simp [Metric.mem_closedBall, dist_zero_right, hg], rfl⟩)
  rw [hpre]
  exact (dualApproxOp_precomp_norm_sub_lt hX j hgC).le.trans hj.2

/-- Directional-norm preservation for `compactOperatorBidualEmbeddingLeft` at a compact operator
`K` perturbed by `t • B`: `‖inclusionInDoubleDual K + t • embed B‖ = ‖K + t • B‖`. -/
theorem norm_inclusionInDoubleDual_add_smul_compactOperatorBidualEmbeddingLeft
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : ∀ C : Set (StrongDual 𝕜 X), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ T : X →L[𝕜] X, IsCompactOperator T ∧ ‖T‖ ≤ 1 ∧
        ∀ f ∈ C, ‖ContinuousLinearMap.precomp 𝕜 T f - f‖ < ε)
    (K : compactOperator (RingHom.id 𝕜) X Y) (t : 𝕜) (B : X →L[𝕜] Y) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) K +
        t • compactOperatorBidualEmbeddingLeft hX B‖ = ‖(K : X →L[𝕜] Y) + t • B‖ := by
  rw [← compactOperatorBidualEmbeddingLeft_coe hX K, ← map_smul, ← map_add]
  exact (compactOperatorBidualEmbeddingLeft hX).norm_map _

end BidualEmbeddings


/-- The strong dual of any finite-dimensional normed space over `ℝ` or `ℂ` has the compact metric
approximation property. -/
theorem hasCompactMetricApproximationProperty_strongDual_of_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 E) :=
  hasCompactMetricApproximationProperty_of_finiteDimensional

/-- The strong dual of any real or complex Hilbert space has the compact metric approximation
property via finite-rank orthogonal projections and the Fréchet--Riesz isometry. -/
theorem hasCompactMetricApproximationProperty_strongDual_of_innerProductSpace
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    HasCompactMetricApproximationProperty 𝕜 (StrongDual 𝕜 H) :=
  HasMetricApproximationProperty.hasCompactMetricApproximationProperty
    (TauCeti.hasMetricApproximationProperty_strongDual_of_innerProductSpace (𝕜 := 𝕜) (H := H))

end PaperLib.NormedSpace
