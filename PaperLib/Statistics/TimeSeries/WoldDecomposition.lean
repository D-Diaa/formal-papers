module

public import PaperLib.Probability.Filtering.LinearPredictor
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Multivariate Hilbert-Space Wold Decomposition and Innovation Representation

Formalizes the multivariate Wold decomposition theorem and canonical innovation moving-average
representation for discrete-time Hilbert-space stationary processes $X : \mathbb{Z} \to
\mathrm{Fin}\,T \to H$ over an arbitrary complex Hilbert space $H$, with an $L^2(\mu)$ bridge and
nontrivial bivariate ($T = 2$) positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.IsHilbertStationary`, `ProbabilityTheory.spanTimeSeries`,
  `ProbabilityTheory.closedSpanTimeSeries`, `ProbabilityTheory.pastSpanTimeSeries`,
  `ProbabilityTheory.closedPastSpanTimeSeries`, `ProbabilityTheory.singularSubspace`,
  `ProbabilityTheory.regularSubspace`, `ProbabilityTheory.IsRegularTimeSeries`,
  `ProbabilityTheory.IsSingularTimeSeries`, `ProbabilityTheory.singularPart`,
  `ProbabilityTheory.regularPart`, `ProbabilityTheory.IsOrthonormalInnovations`.
- `ProbabilityTheory.IsHilbertStationary.shiftEquiv`, `ProbabilityTheory.woldDecomposition`,
  `ProbabilityTheory.eq_singularPart_regularPart_of_orthogonal`.
- `ProbabilityTheory.innovationSubspace`, `ProbabilityTheory.innovationSubspace0`,
  `ProbabilityTheory.finrank_innovationSubspace0_le`, `ProbabilityTheory.canonicalInnovations`,
  `ProbabilityTheory.canonicalInnovationCoeff`,
  `ProbabilityTheory.exists_innovation_movingAverage_of_isRegular`,
  `ProbabilityTheory.exists_wold_movingAverage`,
  `ProbabilityTheory.isRegularTimeSeries_of_movingAverage`,
  `ProbabilityTheory.isRegularTimeSeries_iff_exists_movingAverage`.
- `ProbabilityTheory.inner_toLp_eq_integral`, `ProbabilityTheory.isHilbertStationary_toLp_iff`,
  `ProbabilityTheory.hilbertLinearInnovationLp_comp_mem_innovationSubspace`,
  `ProbabilityTheory.woldDecomposition_infinitePi_fairCoin`,
  `ProbabilityTheory.rademacherBivariateInnovations`, `ProbabilityTheory.correlatedBivariateMA1`,
  `ProbabilityTheory.exists_nontrivial_regular_bivariate_ma1_lp`,
  `ProbabilityTheory.constBivariateBoolProcess`,
  `ProbabilityTheory.exists_nontrivial_singular_bivariate_bool_lp`.
-/

@[expose] public section

open ComplexConjugate Filter MeasureTheory Submodule
open scoped InnerProductSpace ProbabilityTheory Topology

namespace ProbabilityTheory

section WoldSubspacesDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}

/-- A $T$-variate process $X : \mathbb{Z} \to \mathrm{Fin}\,T \to H$ is Hilbert stationary if
$\langle X_{s+k}(q), X_{t+k}(p) \rangle_{\mathbb{C}} = \langle X_s(q), X_t(p) \rangle$. -/
def IsHilbertStationary (X : ℤ → Fin T → H) : Prop :=
  ∀ t s k : ℤ, ∀ p q : Fin T, ⟪X (s + k) q, X (t + k) p⟫_ℂ = ⟪X s q, X t p⟫_ℂ
lemma isHilbertStationary_def (X : ℤ → Fin T → H) : IsHilbertStationary X =
    (∀ t s k : ℤ, ∀ p q : Fin T, ⟪X (s + k) q, X (t + k) p⟫_ℂ = ⟪X s q, X t p⟫_ℂ) := rfl
@[grind =] lemma isHilbertStationary_iff {X : ℤ → Fin T → H} : IsHilbertStationary X ↔
    ∀ t s k : ℤ, ∀ p q : Fin T, ⟪X (s + k) q, X (t + k) p⟫_ℂ = ⟪X s q, X t p⟫_ℂ := Iff.rfl
@[simp, grind =] lemma isHilbertStationary_zero : IsHilbertStationary (0 : ℤ → Fin T → H) :=
  fun _ _ _ _ _ ↦ by simp
lemma IsHilbertStationary.inner_eq {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    (t s k : ℤ) (p q : Fin T) : ⟪X (s + k) q, X (t + k) p⟫_ℂ = ⟪X s q, X t p⟫_ℂ := hX t s k p q

/-- Algebraic trajectory span $\mathrm{span}_{\mathbb{C}}\{X_t(p) : t \in \mathbb{Z}\}$. -/
noncomputable def spanTimeSeries (X : ℤ → Fin T → H) : Submodule ℂ H :=
  Submodule.span ℂ {v : H | ∃ t : ℤ, ∃ p : Fin T, v = X t p}
lemma spanTimeSeries_def (X : ℤ → Fin T → H) :
    spanTimeSeries X = Submodule.span ℂ {v : H | ∃ t : ℤ, ∃ p : Fin T, v = X t p} := rfl
@[simp, grind =] lemma spanTimeSeries_zero : spanTimeSeries (0 : ℤ → Fin T → H) = ⊥ := by
  rw [spanTimeSeries_def, Submodule.span_eq_bot]; rintro _ ⟨_, _, rfl⟩; rfl
lemma mem_spanTimeSeries_self (X : ℤ → Fin T → H) (t : ℤ) (p : Fin T) :
    X t p ∈ spanTimeSeries X := Submodule.subset_span ⟨t, p, rfl⟩

/-- Closed trajectory span $\mathcal{H}(X) := \overline{\mathrm{span}}_{\mathbb{C}}\{X_t(p)\}$. -/
noncomputable def closedSpanTimeSeries (X : ℤ → Fin T → H) : Submodule ℂ H :=
  (spanTimeSeries X).topologicalClosure
lemma closedSpanTimeSeries_def (X : ℤ → Fin T → H) :
    closedSpanTimeSeries X = (spanTimeSeries X).topologicalClosure := rfl
@[simp, grind =] lemma closedSpanTimeSeries_zero :
    closedSpanTimeSeries (0 : ℤ → Fin T → H) = ⊥ := by
  rw [closedSpanTimeSeries_def, spanTimeSeries_zero]
  exact le_bot_iff.mp (Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton)
lemma mem_closedSpanTimeSeries_self (X : ℤ → Fin T → H) (t : ℤ) (p : Fin T) :
    X t p ∈ closedSpanTimeSeries X :=
  Submodule.le_topologicalClosure _ (mem_spanTimeSeries_self X t p)
lemma isClosed_closedSpanTimeSeries (X : ℤ → Fin T → H) :
    IsClosed (closedSpanTimeSeries X : Set H) := Submodule.isClosed_topologicalClosure _
lemma closedSpanTimeSeries_le_iff {X : ℤ → Fin T → H} {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) :
    closedSpanTimeSeries X ≤ K ↔ ∀ t : ℤ, ∀ p : Fin T, X t p ∈ K :=
  ⟨fun h t p ↦ h (mem_closedSpanTimeSeries_self X t p), fun h ↦ Submodule.topologicalClosure_minimal
    _ (by rw [spanTimeSeries_def, Submodule.span_le]; rintro _ ⟨t, p, rfl⟩; exact h t p) hK⟩

/-- Algebraic past span $\mathrm{span}_{\mathbb{C}}\{X_t(p) : t \le q\}$. -/
noncomputable def pastSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) : Submodule ℂ H :=
  Submodule.span ℂ {v : H | ∃ t : ℤ, t ≤ q ∧ ∃ p : Fin T, v = X t p}
lemma pastSpanTimeSeries_def (X : ℤ → Fin T → H) (q : ℤ) : pastSpanTimeSeries X q =
    Submodule.span ℂ {v : H | ∃ t : ℤ, t ≤ q ∧ ∃ p : Fin T, v = X t p} := rfl
@[simp, grind =] lemma pastSpanTimeSeries_zero (q : ℤ) :
    pastSpanTimeSeries (0 : ℤ → Fin T → H) q = ⊥ := by
  rw [pastSpanTimeSeries_def, Submodule.span_eq_bot]; rintro _ ⟨_, _, _, rfl⟩; rfl
lemma mem_pastSpanTimeSeries_self (X : ℤ → Fin T → H) {t q : ℤ} (htq : t ≤ q) (p : Fin T) :
    X t p ∈ pastSpanTimeSeries X q := Submodule.subset_span ⟨t, htq, p, rfl⟩
lemma pastSpanTimeSeries_mono (X : ℤ → Fin T → H) {q₁ q₂ : ℤ} (h : q₁ ≤ q₂) :
    pastSpanTimeSeries X q₁ ≤ pastSpanTimeSeries X q₂ :=
  Submodule.span_mono fun _ ⟨t, ht, p, hv⟩ ↦ ⟨t, ht.trans h, p, hv⟩

/-- Closed past span $\mathcal{H}^q(X) := \overline{\mathrm{span}}_{\mathbb{C}}\{X_t(p) :
t \le q\}$. -/
noncomputable def closedPastSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) : Submodule ℂ H :=
  (pastSpanTimeSeries X q).topologicalClosure
lemma closedPastSpanTimeSeries_def (X : ℤ → Fin T → H) (q : ℤ) :
    closedPastSpanTimeSeries X q = (pastSpanTimeSeries X q).topologicalClosure := rfl
@[simp, grind =] lemma closedPastSpanTimeSeries_zero (q : ℤ) :
    closedPastSpanTimeSeries (0 : ℤ → Fin T → H) q = ⊥ := by
  rw [closedPastSpanTimeSeries_def, pastSpanTimeSeries_zero]
  exact le_bot_iff.mp (Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton)
lemma mem_closedPastSpanTimeSeries_self (X : ℤ → Fin T → H) {t q : ℤ} (htq : t ≤ q) (p : Fin T) :
    X t p ∈ closedPastSpanTimeSeries X q :=
  Submodule.le_topologicalClosure _ (mem_pastSpanTimeSeries_self X htq p)
lemma closedPastSpanTimeSeries_mono (X : ℤ → Fin T → H) {q₁ q₂ : ℤ} (h : q₁ ≤ q₂) :
    closedPastSpanTimeSeries X q₁ ≤ closedPastSpanTimeSeries X q₂ :=
  Submodule.topologicalClosure_mono (pastSpanTimeSeries_mono X h)
lemma closedPastSpanTimeSeries_le_closedSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) :
    closedPastSpanTimeSeries X q ≤ closedSpanTimeSeries X :=
  Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨t, _, p, hv⟩ ↦ ⟨t, p, hv⟩)
lemma isClosed_closedPastSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) :
    IsClosed (closedPastSpanTimeSeries X q : Set H) := Submodule.isClosed_topologicalClosure _
lemma closedPastSpanTimeSeries_le_iff {X : ℤ → Fin T → H} {q : ℤ} {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) :
    closedPastSpanTimeSeries X q ≤ K ↔ ∀ t : ℤ, t ≤ q → ∀ p : Fin T, X t p ∈ K :=
  ⟨fun h t ht p ↦ h (mem_closedPastSpanTimeSeries_self X ht p), fun h ↦
    Submodule.topologicalClosure_minimal _
      (by rw [pastSpanTimeSeries_def, Submodule.span_le]; rintro _ ⟨t, ht, p, rfl⟩; exact h t ht p)
      hK⟩

private lemma mem_orthogonal_topologicalClosure_span_iff {s : Set H} {v : H} :
    v ∈ (Submodule.span ℂ s).topologicalClosureᗮ ↔ ∀ u ∈ s, ⟪u, v⟫_ℂ = 0 := by
  refine ⟨fun hv u hu ↦ hv u (Submodule.le_topologicalClosure _ (Submodule.subset_span hu)),
    fun h ↦ ?_⟩
  have hle : (Submodule.span ℂ s).topologicalClosure ≤ (ℂ ∙ v)ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun u hu z hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [inner_smul_left, inner_eq_zero_symm.mp (h u hu), mul_zero])
      (Submodule.isClosed_orthogonal _)
  exact fun u hu ↦ inner_eq_zero_symm.mp (hle hu v (Submodule.mem_span_singleton_self v))

lemma mem_orthogonal_closedSpanTimeSeries_iff (X : ℤ → Fin T → H) (v : H) :
    v ∈ (closedSpanTimeSeries X)ᗮ ↔ ∀ t : ℤ, ∀ p : Fin T, ⟪X t p, v⟫_ℂ = 0 := by
  rw [closedSpanTimeSeries_def, spanTimeSeries_def, mem_orthogonal_topologicalClosure_span_iff]
  exact ⟨fun h t p ↦ h _ ⟨t, p, rfl⟩, by rintro h _ ⟨t, p, rfl⟩; exact h t p⟩
lemma mem_orthogonal_closedPastSpanTimeSeries_iff (X : ℤ → Fin T → H) (q : ℤ) (v : H) :
    v ∈ (closedPastSpanTimeSeries X q)ᗮ ↔ ∀ t : ℤ, t ≤ q → ∀ p : Fin T, ⟪X t p, v⟫_ℂ = 0 := by
  rw [closedPastSpanTimeSeries_def, pastSpanTimeSeries_def,
    mem_orthogonal_topologicalClosure_span_iff]
  exact ⟨fun h t ht p ↦ h _ ⟨t, ht, p, rfl⟩, by rintro h _ ⟨t, ht, p, rfl⟩; exact h t ht p⟩

/-- Remote-past singular subspace $\mathcal{S}(X) := \bigcap_{q \in \mathbb{Z}} \mathcal{H}^q(X)$.
-/
noncomputable def singularSubspace (X : ℤ → Fin T → H) : Submodule ℂ H :=
  ⨅ q : ℤ, closedPastSpanTimeSeries X q
lemma singularSubspace_def (X : ℤ → Fin T → H) :
    singularSubspace X = ⨅ q : ℤ, closedPastSpanTimeSeries X q := rfl
@[simp, grind =] lemma singularSubspace_zero : singularSubspace (0 : ℤ → Fin T → H) = ⊥ :=
  le_antisymm (iInf_le_of_le 0 (by simp)) bot_le
lemma singularSubspace_le_closedPastSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) :
    singularSubspace X ≤ closedPastSpanTimeSeries X q := iInf_le _ q
lemma singularSubspace_le_closedSpanTimeSeries (X : ℤ → Fin T → H) :
    singularSubspace X ≤ closedSpanTimeSeries X :=
  (singularSubspace_le_closedPastSpanTimeSeries X 0).trans
    (closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0)
lemma isClosed_singularSubspace (X : ℤ → Fin T → H) : IsClosed (singularSubspace X : Set H) := by
  rw [singularSubspace_def, Submodule.coe_iInf]
  exact isClosed_iInter fun q ↦ isClosed_closedPastSpanTimeSeries X q

/-- Regular subspace $\mathcal{R}(X) := \mathcal{S}(X)^{\perp} \cap \mathcal{H}(X)$. -/
noncomputable def regularSubspace (X : ℤ → Fin T → H) : Submodule ℂ H :=
  (singularSubspace X)ᗮ ⊓ closedSpanTimeSeries X
lemma regularSubspace_def (X : ℤ → Fin T → H) :
    regularSubspace X = (singularSubspace X)ᗮ ⊓ closedSpanTimeSeries X := rfl
@[simp, grind =] lemma regularSubspace_zero : regularSubspace (0 : ℤ → Fin T → H) = ⊥ := by
  rw [regularSubspace_def, closedSpanTimeSeries_zero, inf_bot_eq]
lemma regularSubspace_le_closedSpanTimeSeries (X : ℤ → Fin T → H) :
    regularSubspace X ≤ closedSpanTimeSeries X := inf_le_right
lemma regularSubspace_orthogonal_singularSubspace (X : ℤ → Fin T → H) :
    regularSubspace X ⟂ singularSubspace X :=
  (Submodule.isOrtho_orthogonal_left _).mono_left inf_le_left
lemma isClosed_regularSubspace (X : ℤ → Fin T → H) : IsClosed (regularSubspace X : Set H) :=
  (Submodule.isClosed_orthogonal _).inter (isClosed_closedSpanTimeSeries X)

/-- A process $X$ is regular if $\mathcal{H}(X) = \mathcal{R}(X)$. -/
def IsRegularTimeSeries (X : ℤ → Fin T → H) : Prop := closedSpanTimeSeries X = regularSubspace X
lemma isRegularTimeSeries_def (X : ℤ → Fin T → H) :
    IsRegularTimeSeries X = (closedSpanTimeSeries X = regularSubspace X) := rfl
@[grind =] lemma isRegularTimeSeries_iff {X : ℤ → Fin T → H} :
    IsRegularTimeSeries X ↔ closedSpanTimeSeries X = regularSubspace X := Iff.rfl
@[simp] lemma isRegularTimeSeries_zero : IsRegularTimeSeries (0 : ℤ → Fin T → H) := by
  rw [isRegularTimeSeries_iff, closedSpanTimeSeries_zero, regularSubspace_zero]
/-- $X$ is regular if and only if $\mathcal{S}(X) = \{0\}$. -/
theorem isRegularTimeSeries_iff_singularSubspace_eq_bot {X : ℤ → Fin T → H} :
    IsRegularTimeSeries X ↔ singularSubspace X = ⊥ := by
  refine ⟨fun hreg ↦ ?_, fun hbot ↦ ?_⟩
  · have hle : singularSubspace X ≤ (singularSubspace X)ᗮ :=
      (singularSubspace_le_closedSpanTimeSeries X).trans (hreg ▸ inf_le_left)
    exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ inner_self_eq_zero.mp ((hle hx) x hx)
  · rw [isRegularTimeSeries_iff, regularSubspace_def, hbot, Submodule.bot_orthogonal_eq_top,
      top_inf_eq]

/-- A process $X$ is singular if $\mathcal{H}(X) = \mathcal{S}(X)$. -/
def IsSingularTimeSeries (X : ℤ → Fin T → H) : Prop := closedSpanTimeSeries X = singularSubspace X
lemma isSingularTimeSeries_def (X : ℤ → Fin T → H) :
    IsSingularTimeSeries X = (closedSpanTimeSeries X = singularSubspace X) := rfl
@[grind =] lemma isSingularTimeSeries_iff {X : ℤ → Fin T → H} :
    IsSingularTimeSeries X ↔ closedSpanTimeSeries X = singularSubspace X := Iff.rfl
@[simp] lemma isSingularTimeSeries_zero : IsSingularTimeSeries (0 : ℤ → Fin T → H) := by
  rw [isSingularTimeSeries_iff, closedSpanTimeSeries_zero, singularSubspace_zero]
/-- $X$ is singular iff $\mathcal{H}^q(X) = \mathcal{H}(X)$ for all $q \in \mathbb{Z}$. -/
theorem isSingularTimeSeries_iff_forall_closedPastSpanTimeSeries {X : ℤ → Fin T → H} :
    IsSingularTimeSeries X ↔ ∀ q : ℤ, closedPastSpanTimeSeries X q = closedSpanTimeSeries X :=
  ⟨fun hs q ↦ le_antisymm (closedPastSpanTimeSeries_le_closedSpanTimeSeries X q)
    (hs ▸ singularSubspace_le_closedPastSpanTimeSeries X q), fun hall ↦
    le_antisymm (le_iInf fun q ↦ (hall q).ge) (singularSubspace_le_closedSpanTimeSeries X)⟩

/-- One-step innovation subspace $\mathcal{W}_r(X) := \mathcal{H}^r(X) \cap
(\mathcal{H}^{r-1}(X))^{\perp}$. -/
noncomputable def innovationSubspace (X : ℤ → Fin T → H) (r : ℤ) : Submodule ℂ H :=
  closedPastSpanTimeSeries X r ⊓ (closedPastSpanTimeSeries X (r - 1))ᗮ
lemma innovationSubspace_def (X : ℤ → Fin T → H) (r : ℤ) : innovationSubspace X r =
    closedPastSpanTimeSeries X r ⊓ (closedPastSpanTimeSeries X (r - 1))ᗮ := rfl
@[simp, grind =] lemma innovationSubspace_zero (r : ℤ) :
    innovationSubspace (0 : ℤ → Fin T → H) r = ⊥ := by
  rw [innovationSubspace_def, closedPastSpanTimeSeries_zero, bot_inf_eq]

/-- Time-$0$ innovation subspace $\mathcal{W}_0(X) := \mathcal{H}^0(X) \cap
(\mathcal{H}^{-1}(X))^{\perp}$. -/
noncomputable def innovationSubspace0 (X : ℤ → Fin T → H) : Submodule ℂ H :=
  closedPastSpanTimeSeries X 0 ⊓ (closedPastSpanTimeSeries X (-1))ᗮ
lemma innovationSubspace0_def (X : ℤ → Fin T → H) : innovationSubspace0 X =
    closedPastSpanTimeSeries X 0 ⊓ (closedPastSpanTimeSeries X (-1))ᗮ := rfl
lemma innovationSubspace0_eq_innovationSubspace (X : ℤ → Fin T → H) :
    innovationSubspace0 X = innovationSubspace X 0 := by
  rw [innovationSubspace0_def, innovationSubspace_def, zero_sub]
@[simp, grind =] lemma innovationSubspace0_zero :
    innovationSubspace0 (0 : ℤ → Fin T → H) = ⊥ := by
  rw [innovationSubspace0_eq_innovationSubspace, innovationSubspace_zero]

/-- A $q$-variate orthonormal innovation sequence for $X$. -/
def IsOrthonormalInnovations {q : ℕ} (X : ℤ → Fin T → H) (ε : ℤ → Fin q → H) : Prop :=
  (∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0) ∧
    (∀ r : ℤ, closedPastSpanTimeSeries X r = closedPastSpanTimeSeries ε r)
lemma isOrthonormalInnovations_def {q : ℕ} (X : ℤ → Fin T → H) (ε : ℤ → Fin q → H) :
    IsOrthonormalInnovations X ε =
      ((∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0) ∧
        (∀ r : ℤ, closedPastSpanTimeSeries X r = closedPastSpanTimeSeries ε r)) := rfl
@[grind =] lemma isOrthonormalInnovations_iff {q : ℕ} {X : ℤ → Fin T → H} {ε : ℤ → Fin q → H} :
    IsOrthonormalInnovations X ε ↔
      (∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0) ∧
        (∀ r : ℤ, closedPastSpanTimeSeries X r = closedPastSpanTimeSeries ε r) := Iff.rfl

/-- One-sided convergent sums of lagged innovations satisfy
$\mathcal{H}^r(X) \le \mathcal{H}^r(\varepsilon)$ at every horizon $r \in \mathbb{Z}$. -/
theorem closedPastSpanTimeSeries_le_of_hasSum_lag {q : ℕ} {X : ℤ → Fin T → H}
    {ε : ℤ → Fin q → H} {φ : Fin T → Fin q → ℕ → ℂ}
    (h_sum : ∀ m : ℤ, ∀ p : Fin T,
      HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) (X m p))
    (r : ℤ) : closedPastSpanTimeSeries X r ≤ closedPastSpanTimeSeries ε r := by
  rw [closedPastSpanTimeSeries_le_iff (isClosed_closedPastSpanTimeSeries ε r)]
  intro t htr p
  refine (isClosed_closedPastSpanTimeSeries ε r).mem_of_tendsto (h_sum t p)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (mem_closedPastSpanTimeSeries_self ε (by omega) j))

end WoldSubspacesDefs

section CompleteSubspacesAndParts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : ℕ}

instance instCompleteSpaceClosedSpanTimeSeries (X : ℤ → Fin T → H) :
    CompleteSpace (closedSpanTimeSeries X) := (isClosed_closedSpanTimeSeries X).completeSpace_coe
instance instCompleteSpaceClosedPastSpanTimeSeries (X : ℤ → Fin T → H) (q : ℤ) :
    CompleteSpace (closedPastSpanTimeSeries X q) :=
  (isClosed_closedPastSpanTimeSeries X q).completeSpace_coe
instance instCompleteSpaceSingularSubspace (X : ℤ → Fin T → H) :
    CompleteSpace (singularSubspace X) := (isClosed_singularSubspace X).completeSpace_coe
instance instCompleteSpaceRegularSubspace (X : ℤ → Fin T → H) :
    CompleteSpace (regularSubspace X) := (isClosed_regularSubspace X).completeSpace_coe

/-- Singular Wold component $X_S(m, p) := P_{\mathcal{S}(X)}(X_m(p))$. -/
noncomputable def singularPart (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) : H :=
  (singularSubspace X).starProjection (X m p)

lemma singularPart_def (X : ℤ → Fin T → H) :
    singularPart X = fun m p ↦ (singularSubspace X).starProjection (X m p) := rfl
@[simp, grind =] lemma singularPart_apply (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    singularPart X m p = (singularSubspace X).starProjection (X m p) := rfl
@[simp, grind =] lemma singularPart_zero : singularPart (0 : ℤ → Fin T → H) = 0 := by ext m p; simp
lemma singularPart_mem_singularSubspace (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    singularPart X m p ∈ singularSubspace X := Submodule.starProjection_apply_mem _ _
lemma singularPart_mem_closedPastSpanTimeSeries (X : ℤ → Fin T → H) (m q : ℤ) (p : Fin T) :
    singularPart X m p ∈ closedPastSpanTimeSeries X q :=
  singularSubspace_le_closedPastSpanTimeSeries X q (singularPart_mem_singularSubspace X m p)
lemma singularPart_mem_closedSpanTimeSeries (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    singularPart X m p ∈ closedSpanTimeSeries X :=
  singularSubspace_le_closedSpanTimeSeries X (singularPart_mem_singularSubspace X m p)

/-- Regular Wold component $X_R(m, p) := X_m(p) - X_S(m, p)$. -/
noncomputable def regularPart (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) : H :=
  X m p - singularPart X m p

lemma regularPart_def (X : ℤ → Fin T → H) :
    regularPart X = fun m p ↦ X m p - singularPart X m p := rfl
@[simp, grind =] lemma regularPart_apply (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    regularPart X m p = X m p - singularPart X m p := rfl
@[simp, grind =] lemma regularPart_zero : regularPart (0 : ℤ → Fin T → H) = 0 := by ext m p; simp
lemma singularPart_add_regularPart (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    singularPart X m p + regularPart X m p = X m p := add_sub_cancel _ _
lemma regularPart_mem_regularSubspace (X : ℤ → Fin T → H) (m : ℤ) (p : Fin T) :
    regularPart X m p ∈ regularSubspace X :=
  ⟨Submodule.sub_starProjection_mem_orthogonal _, Submodule.sub_mem _
    (mem_closedSpanTimeSeries_self X m p) (singularPart_mem_closedSpanTimeSeries X m p)⟩

/-- All coordinates of `regularPart X` and `singularPart X` are mutually orthogonal. -/
theorem inner_regularPart_singularPart_eq_zero (X : ℤ → Fin T → H) (m k : ℤ) (p r : Fin T) :
    ⟪regularPart X m p, singularPart X k r⟫_ℂ = 0 :=
  (regularSubspace_orthogonal_singularSubspace X).inner_eq
    (regularPart_mem_regularSubspace X m p) (singularPart_mem_singularSubspace X k r)

end CompleteSubspacesAndParts

section WoldShiftOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}

private noncomputable def spanGenMap (X : ℤ → Fin T → H) :
    ((ℤ × Fin T) →₀ ℂ) →ₗ[ℂ] closedSpanTimeSeries X :=
  (Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2)).codRestrict
    (closedSpanTimeSeries X) fun c ↦ Submodule.le_topologicalClosure _ <| by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (mem_spanTimeSeries_self X z.1 z.2)

private lemma denseRange_spanGenMap (X : ℤ → Fin T → H) : DenseRange (spanGenMap X) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  have hx : (x : H) ∈ closure (spanTimeSeries X : Set H) :=
    (Submodule.topologicalClosure_coe (spanTimeSeries X)).symm ▸ x.2
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hset : Set.range (fun z : ℤ × Fin T ↦ X z.1 z.2) =
      {v : H | ∃ t : ℤ, ∃ p : Fin T, v = X t p} := by ext v; simp [Prod.exists, eq_comm]
  have hy_range : y ∈ LinearMap.range
      (Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2)) := by
    rw [Finsupp.range_linearCombination, hset]; exact hy_mem
  obtain ⟨c, rfl⟩ := hy_range; exact ⟨c, hy_dist⟩

private noncomputable def shiftIndexEquiv (T : ℕ) : (ℤ × Fin T) ≃ (ℤ × Fin T) :=
  Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl (Fin T))

private lemma norm_spanGenMap_domLCongr {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    (c : (ℤ × Fin T) →₀ ℂ) :
    ‖spanGenMap X ((Finsupp.domLCongr (shiftIndexEquiv T) :
        ((ℤ × Fin T) →₀ ℂ) ≃ₗ[ℂ] _) c)‖ = ‖spanGenMap X c‖ := by
  change ‖Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2)
      (Finsupp.domCongr (shiftIndexEquiv T) c)‖ =
    ‖Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2) c‖
  rw [Finsupp.domCongr_apply, Finsupp.linearCombination_equivMapDomain]
  exact Finsupp.norm_linearCombination_eq_of_inner_eq c fun a b ↦ hX.inner_eq b.1 a.1 1 b.2 a.2

variable [CompleteSpace H]

private noncomputable def shiftEquivAux {X : ℤ → Fin T → H} (hX : IsHilbertStationary X) :
    closedSpanTimeSeries X ≃ₗᵢ[ℂ] closedSpanTimeSeries X :=
  (Finsupp.domLCongr (shiftIndexEquiv T) :
      ((ℤ × Fin T) →₀ ℂ) ≃ₗ[ℂ] ((ℤ × Fin T) →₀ ℂ)).extendOfIsometry
    (spanGenMap X) (spanGenMap X) (denseRange_spanGenMap X) (denseRange_spanGenMap X)
    (norm_spanGenMap_domLCongr hX)

private lemma shiftEquivAux_apply_generator {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    (t : ℤ) (p : Fin T) :
    shiftEquivAux hX ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ =
      ⟨X (t + 1) p, mem_closedSpanTimeSeries_self X (t + 1) p⟩ := by
  have h1 : spanGenMap X (Finsupp.single (t, p) 1) =
      ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ := Subtype.ext <| by
    change Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2)
      (Finsupp.single (t, p) 1) = X t p; simp
  have h2 : spanGenMap X ((Finsupp.domLCongr (shiftIndexEquiv T) :
      ((ℤ × Fin T) →₀ ℂ) ≃ₗ[ℂ] _) (Finsupp.single (t, p) 1)) =
      ⟨X (t + 1) p, mem_closedSpanTimeSeries_self X (t + 1) p⟩ := by
    rw [Finsupp.domLCongr_single]; refine Subtype.ext ?_
    change Finsupp.linearCombination ℂ (fun z : ℤ × Fin T ↦ X z.1 z.2)
      (Finsupp.single (shiftIndexEquiv T (t, p)) 1) = X (t + 1) p; simp [shiftIndexEquiv]
  rw [← h1, ← h2]; exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (Finsupp.single (t, p) 1)

/-- **Unitary shift equivalence** on `closedSpanTimeSeries X` mapping
$\langle X_t(p) \rangle \mapsto \langle X_{t+1}(p) \rangle$. -/
@[no_expose] noncomputable def IsHilbertStationary.shiftEquiv {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) : closedSpanTimeSeries X ≃ₗᵢ[ℂ] closedSpanTimeSeries X :=
  shiftEquivAux hX

@[simp] theorem IsHilbertStationary.shiftEquiv_apply_generator {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (t : ℤ) (p : Fin T) :
    hX.shiftEquiv ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ =
      ⟨X (t + 1) p, mem_closedSpanTimeSeries_self X (t + 1) p⟩ :=
  shiftEquivAux_apply_generator hX t p

@[simp] theorem IsHilbertStationary.shiftEquiv_symm_apply_generator {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (t : ℤ) (p : Fin T) :
    hX.shiftEquiv.symm ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ =
      ⟨X (t - 1) p, mem_closedSpanTimeSeries_self X (t - 1) p⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq]; simp [hX.shiftEquiv_apply_generator (t - 1) p]

private lemma IsHilbertStationary.shiftEquiv_zpow_add {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (a b : ℤ) (v : closedSpanTimeSeries X) :
    (hX.shiftEquiv ^ a) ((hX.shiftEquiv ^ b) v) = (hX.shiftEquiv ^ (a + b)) v := by
  change ((hX.shiftEquiv ^ a * hX.shiftEquiv ^ b) v) = _; rw [← zpow_add]

private lemma IsHilbertStationary.shiftEquiv_zpow_cancel {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) (v : closedSpanTimeSeries X) :
    (hX.shiftEquiv ^ k) ((hX.shiftEquiv ^ (-k)) v) = v := by
  rw [hX.shiftEquiv_zpow_add, add_neg_cancel, zpow_zero, LinearIsometryEquiv.coe_one, id_eq]

@[simp] theorem IsHilbertStationary.shiftEquiv_zpow_apply_generator {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k t : ℤ) (p : Fin T) :
    ((hX.shiftEquiv ^ k) ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ : H) = X (t + k) p := by
  have hpow : ∀ n : ℕ, ((hX.shiftEquiv ^ (n : ℤ))
      ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ : H) = X (t + n) p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, ← hX.shiftEquiv_zpow_add 1 n, zpow_one,
        show (hX.shiftEquiv ^ (n : ℤ)) ⟨X t p, _⟩ =
          ⟨X (t + n) p, mem_closedSpanTimeSeries_self X (t + n) p⟩ from Subtype.ext ih,
        hX.shiftEquiv_apply_generator]; push_cast; ring_nf
  have hneg : ∀ n : ℕ, ((hX.shiftEquiv ^ (-(n : ℤ)))
      ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ : H) = X (t - n) p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, neg_add_rev, ← hX.shiftEquiv_zpow_add (-1) (-(n : ℤ)),
        zpow_neg_one, LinearIsometryEquiv.coe_inv,
        show (hX.shiftEquiv ^ (-(n : ℤ))) ⟨X t p, _⟩ =
          ⟨X (t - n) p, mem_closedSpanTimeSeries_self X (t - n) p⟩ from Subtype.ext ih,
        hX.shiftEquiv_symm_apply_generator]; push_cast; ring_nf
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hpow n
  · simpa [sub_eq_add_neg] using hneg n

private lemma IsHilbertStationary.shiftEquiv_zpow_mem_closedPast {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k q : ℤ) {x : H} (hx : x ∈ closedPastSpanTimeSeries X q) :
    ((hX.shiftEquiv ^ k) ⟨x, closedPastSpanTimeSeries_le_closedSpanTimeSeries X q hx⟩ : H) ∈
      closedPastSpanTimeSeries X (q + k) := by
  let L : closedSpanTimeSeries X →L[ℂ] H :=
    (closedSpanTimeSeries X).subtypeL.comp (hX.shiftEquiv ^ k : closedSpanTimeSeries X →L[ℂ] _)
  let K : Submodule ℂ H :=
    ((closedPastSpanTimeSeries X (q + k)).comap L.toLinearMap).map (closedSpanTimeSeries X).subtype
  have hK_closed : IsClosed (K : Set H) := by
    rw [show (K : Set H) = (closedSpanTimeSeries X).subtype ''
      ((closedPastSpanTimeSeries X (q + k)).comap L.toLinearMap : Set (closedSpanTimeSeries X))
      from by ext y; simp [K]]
    exact (isClosed_closedSpanTimeSeries X).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed
      |>.mp ((isClosed_closedPastSpanTimeSeries X (q + k)).preimage L.continuous)
  have h_clos : closedPastSpanTimeSeries X q ≤ K := by
    rw [closedPastSpanTimeSeries_le_iff hK_closed]; intro t ht p
    refine ⟨⟨X t p, mem_closedSpanTimeSeries_self X t p⟩, ?_, rfl⟩
    change ((hX.shiftEquiv ^ k) ⟨X t p, mem_closedSpanTimeSeries_self X t p⟩ : H) ∈
      closedPastSpanTimeSeries X (q + k)
    rw [hX.shiftEquiv_zpow_apply_generator]; exact mem_closedPastSpanTimeSeries_self X (by omega) p
  rcases h_clos hx with ⟨⟨z, hz⟩, hLz, rfl⟩; exact hLz

/-- Integer powers of `shiftEquiv` map `closedPastSpanTimeSeries X q` bijectively onto
`closedPastSpanTimeSeries X (q + k)`. -/
theorem IsHilbertStationary.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k q : ℤ) {x : H} (hx : x ∈ closedSpanTimeSeries X) :
    ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) ∈ closedPastSpanTimeSeries X (q + k) ↔
      x ∈ closedPastSpanTimeSeries X q := by
  refine ⟨fun hy ↦ ?_, fun hxp ↦ hX.shiftEquiv_zpow_mem_closedPast k q hxp⟩
  have h := hX.shiftEquiv_zpow_mem_closedPast (-k) (q + k) hy
  change ((hX.shiftEquiv ^ (-k)) ((hX.shiftEquiv ^ k) ⟨x, hx⟩) : H) ∈
    closedPastSpanTimeSeries X (q + k + -k) at h
  rw [hX.shiftEquiv_zpow_add, neg_add_cancel, zpow_zero] at h
  simpa [add_neg_cancel_right] using h

/-- Integer powers of `shiftEquiv` leave `singularSubspace X` invariant. -/
theorem IsHilbertStationary.shiftEquiv_zpow_mem_singularSubspace_iff {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) {x : H} (hx : x ∈ closedSpanTimeSeries X) :
    ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) ∈ singularSubspace X ↔ x ∈ singularSubspace X := by
  simp only [singularSubspace_def, Submodule.mem_iInf]
  refine ⟨fun h q ↦ (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff k q hx).mp (h (q + k)),
    fun h r ↦ ?_⟩
  rw [← sub_add_cancel r k]
  exact (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff k (r - k) hx).mpr (h (r - k))

lemma IsHilbertStationary.inner_shiftEquiv_zpow {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) {x y : H}
    (hx : x ∈ closedSpanTimeSeries X) (hy : y ∈ closedSpanTimeSeries X) :
    ⟪((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H), ((hX.shiftEquiv ^ k) ⟨y, hy⟩ : H)⟫_ℂ = ⟪x, y⟫_ℂ :=
  (hX.shiftEquiv ^ k).inner_map_map ⟨x, hx⟩ ⟨y, hy⟩

/-- Integer powers of `shiftEquiv` leave `regularSubspace X` invariant. -/
theorem IsHilbertStationary.shiftEquiv_zpow_mem_regularSubspace_iff {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) {x : H} (hx : x ∈ closedSpanTimeSeries X) :
    ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) ∈ regularSubspace X ↔ x ∈ regularSubspace X := by
  rw [regularSubspace_def, Submodule.mem_inf, Submodule.mem_inf]
  refine ⟨fun ⟨horth, _⟩ ↦ ⟨fun s hs ↦ ?_, hx⟩,
    fun ⟨horth, _⟩ ↦ ⟨fun s hs ↦ ?_, SetLike.coe_mem _⟩⟩
  · have hs_span := singularSubspace_le_closedSpanTimeSeries X hs
    rw [← hX.inner_shiftEquiv_zpow k hs_span hx]
    exact horth _ ((hX.shiftEquiv_zpow_mem_singularSubspace_iff k hs_span).mpr hs)
  · have hs_span := singularSubspace_le_closedSpanTimeSeries X hs
    have hback : ((hX.shiftEquiv ^ k) ((hX.shiftEquiv ^ (-k)) ⟨s, hs_span⟩) : H) = s :=
      congrArg Subtype.val (hX.shiftEquiv_zpow_cancel k ⟨s, hs_span⟩)
    have hinner := horth _ ((hX.shiftEquiv_zpow_mem_singularSubspace_iff (-k) hs_span).mpr hs)
    rw [← hX.inner_shiftEquiv_zpow k (SetLike.coe_mem _) hx] at hinner
    simpa [hback] using hinner

private lemma IsHilbertStationary.starProjection_shiftEquiv_zpow_of_equiv {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) (U V : Submodule ℂ H) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (hU : U ≤ closedSpanTimeSeries X)
    (hV : V ≤ closedSpanTimeSeries X)
    (hUV : ∀ u (hu : u ∈ U), ((hX.shiftEquiv ^ k) ⟨u, hU hu⟩ : H) ∈ V)
    (hVU : ∀ v (hv : v ∈ V), ((hX.shiftEquiv ^ (-k)) ⟨v, hV hv⟩ : H) ∈ U)
    {x : H} (hx : x ∈ closedSpanTimeSeries X) :
    V.starProjection ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) =
      ((hX.shiftEquiv ^ k)
        ⟨U.starProjection x, hU (Submodule.starProjection_apply_mem _ x)⟩ : H) := by
  let px := U.starProjection x
  have hpx_U := Submodule.starProjection_apply_mem U x
  have hpx_span := hU hpx_U; have hrem_span := Submodule.sub_mem _ hx hpx_span
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hUV px hpx_U) fun w hw ↦ ?_
  have hdiff : ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) - ((hX.shiftEquiv ^ k) ⟨px, hpx_span⟩ : H) =
      ((hX.shiftEquiv ^ k) ⟨x - px, hrem_span⟩ : H) := by
    change (((hX.shiftEquiv ^ k) ⟨x, hx⟩ - (hX.shiftEquiv ^ k) ⟨px, hpx_span⟩ :
        closedSpanTimeSeries X) : H) = _; rw [← map_sub]; rfl
  rw [hdiff]
  have hback : ((hX.shiftEquiv ^ k) ((hX.shiftEquiv ^ (-k)) ⟨w, hV hw⟩) : H) = w :=
    congrArg Subtype.val (hX.shiftEquiv_zpow_cancel k ⟨w, hV hw⟩)
  have h0 := Submodule.sub_starProjection_mem_orthogonal x _ (hVU w hw)
  rw [inner_eq_zero_symm, ← hX.inner_shiftEquiv_zpow k hrem_span (SetLike.coe_mem _)] at h0
  simpa [hback] using h0

/-- Integer powers of `shiftEquiv` commute with projection onto `singularSubspace X`. -/
theorem IsHilbertStationary.starProjection_singularSubspace_shiftEquiv_zpow {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (k : ℤ) {x : H} (hx : x ∈ closedSpanTimeSeries X) :
    (singularSubspace X).starProjection ((hX.shiftEquiv ^ k) ⟨x, hx⟩ : H) =
      ((hX.shiftEquiv ^ k) ⟨(singularSubspace X).starProjection x,
        singularSubspace_le_closedSpanTimeSeries X (Submodule.starProjection_apply_mem _ x)⟩ : H) :=
  hX.starProjection_shiftEquiv_zpow_of_equiv k (singularSubspace X) (singularSubspace X)
    (singularSubspace_le_closedSpanTimeSeries X) (singularSubspace_le_closedSpanTimeSeries X)
    (fun _ hu ↦ (hX.shiftEquiv_zpow_mem_singularSubspace_iff k
      (singularSubspace_le_closedSpanTimeSeries X hu)).mpr hu)
    (fun _ hv ↦ (hX.shiftEquiv_zpow_mem_singularSubspace_iff (-k)
      (singularSubspace_le_closedSpanTimeSeries X hv)).mpr hv) hx

theorem IsHilbertStationary.singularPart_add_eq_shiftEquiv_zpow {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (m k : ℤ) (p : Fin T) :
    singularPart X (m + k) p =
      ((hX.shiftEquiv ^ k)
        ⟨singularPart X m p, singularPart_mem_closedSpanTimeSeries X m p⟩ : H) := by
  rw [singularPart_apply, ← hX.shiftEquiv_zpow_apply_generator k m p,
    hX.starProjection_singularSubspace_shiftEquiv_zpow k (mem_closedSpanTimeSeries_self X m p)]
  rfl

theorem IsHilbertStationary.regularPart_add_eq_shiftEquiv_zpow {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (m k : ℤ) (p : Fin T) :
    regularPart X (m + k) p =
      ((hX.shiftEquiv ^ k)
        ⟨regularPart X m p,
          regularSubspace_le_closedSpanTimeSeries X (regularPart_mem_regularSubspace X m p)⟩ :
          H) := by
  rw [regularPart_apply, hX.singularPart_add_eq_shiftEquiv_zpow m k p,
    ← hX.shiftEquiv_zpow_apply_generator k m p]
  change (((hX.shiftEquiv ^ k) ⟨X m p, mem_closedSpanTimeSeries_self X m p⟩ -
      (hX.shiftEquiv ^ k) ⟨singularPart X m p, singularPart_mem_closedSpanTimeSeries X m p⟩ :
      closedSpanTimeSeries X) : H) = _; rw [← map_sub]; rfl

end WoldShiftOperator

section WoldDecompositionTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}

private lemma isClosed_sup_of_orthogonal {A B U : Submodule ℂ H} [U.HasOrthogonalProjection]
    (hAU : A ≤ U) (hBU : B ≤ Uᗮ) (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H)) :
    IsClosed ((A ⊔ B : Submodule ℂ H) : Set H) := by
  let P := U.starProjection
  have heq : ((A ⊔ B : Submodule ℂ H) : Set H) =
      (P ⁻¹' (A : Set H)) ∩ ((ContinuousLinearMap.id ℂ H - P) ⁻¹' (B : Set H)) := by
    ext w
    simp only [SetLike.mem_coe, Submodule.mem_sup, Set.mem_inter_iff, Set.mem_preimage,
      FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
    refine ⟨?_, fun ⟨hPw, hwP⟩ ↦ ⟨P w, hPw, w - P w, hwP, add_sub_cancel _ _⟩⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    have hPab : P (a + b) = a := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hAU ha),
        (Submodule.starProjection_apply_eq_zero_iff U).mpr (hBU hb), add_zero]
    exact ⟨by simpa [hPab] using ha, by simpa [hPab] using hb⟩
  rw [heq]
  exact (hA.preimage P.continuous).inter (hB.preimage (ContinuousLinearMap.id ℂ H - P).continuous)

variable [CompleteSpace H]

/-- The singular Wold component `singularPart X` is Hilbert stationary. -/
theorem IsHilbertStationary.isHilbertStationary_singularPart {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) : IsHilbertStationary (singularPart X) := fun t s k p q ↦ by
  rw [hX.singularPart_add_eq_shiftEquiv_zpow s k q, hX.singularPart_add_eq_shiftEquiv_zpow t k p]
  exact hX.inner_shiftEquiv_zpow k _ _

/-- The regular Wold component `regularPart X` is Hilbert stationary. -/
theorem IsHilbertStationary.isHilbertStationary_regularPart {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) : IsHilbertStationary (regularPart X) := fun t s k p q ↦ by
  rw [hX.regularPart_add_eq_shiftEquiv_zpow s k q, hX.regularPart_add_eq_shiftEquiv_zpow t k p]
  exact hX.inner_shiftEquiv_zpow k _ _

/-- The closed span of `singularPart X` equals `singularSubspace X`. -/
theorem closedSpanTimeSeries_singularPart (X : ℤ → Fin T → H) :
    closedSpanTimeSeries (singularPart X) = singularSubspace X := by
  refine le_antisymm ((closedSpanTimeSeries_le_iff (isClosed_singularSubspace X)).mpr
    (singularPart_mem_singularSubspace X)) fun v hv ↦ ?_
  let P := (singularSubspace X).starProjection
  have hP_pre : closedSpanTimeSeries X ≤
      (closedSpanTimeSeries (singularPart X)).comap P.toLinearMap :=
    (closedSpanTimeSeries_le_iff (K := (closedSpanTimeSeries (singularPart X)).comap P.toLinearMap)
      ((isClosed_closedSpanTimeSeries (singularPart X)).preimage P.continuous)).mpr
      fun m p ↦ mem_closedSpanTimeSeries_self (singularPart X) m p
  have hmem := hP_pre (singularSubspace_le_closedSpanTimeSeries X hv)
  change P v ∈ closedSpanTimeSeries (singularPart X) at hmem
  rwa [Submodule.starProjection_eq_self_iff.mpr hv] at hmem

/-- The closed span of `regularPart X` equals `regularSubspace X`. -/
theorem closedSpanTimeSeries_regularPart (X : ℤ → Fin T → H) :
    closedSpanTimeSeries (regularPart X) = regularSubspace X := by
  refine le_antisymm ((closedSpanTimeSeries_le_iff (isClosed_regularSubspace X)).mpr
    (regularPart_mem_regularSubspace X)) fun v hv ↦ ?_
  let Q := ContinuousLinearMap.id ℂ H - (singularSubspace X).starProjection
  have hQ_pre : closedSpanTimeSeries X ≤
      (closedSpanTimeSeries (regularPart X)).comap Q.toLinearMap :=
    (closedSpanTimeSeries_le_iff (K := (closedSpanTimeSeries (regularPart X)).comap Q.toLinearMap)
      ((isClosed_closedSpanTimeSeries (regularPart X)).preimage Q.continuous)).mpr
      fun m p ↦ mem_closedSpanTimeSeries_self (regularPart X) m p
  have hmem := hQ_pre (regularSubspace_le_closedSpanTimeSeries X hv)
  change Q v ∈ closedSpanTimeSeries (regularPart X) at hmem
  simpa [Q, (Submodule.starProjection_apply_eq_zero_iff (singularSubspace X)).mpr hv.1] using hmem

/-- Closed past spans split orthogonally into singular and regular past spans. -/
theorem closedPastSpanTimeSeries_eq_sup_singularPart_regularPart (X : ℤ → Fin T → H) (q : ℤ) :
    closedPastSpanTimeSeries X q =
      closedPastSpanTimeSeries (singularPart X) q ⊔
        closedPastSpanTimeSeries (regularPart X) q := by
  have hS_le : closedPastSpanTimeSeries (singularPart X) q ≤ closedPastSpanTimeSeries X q :=
    (closedPastSpanTimeSeries_le_iff (isClosed_closedPastSpanTimeSeries X q)).mpr
      fun t _ p ↦ singularPart_mem_closedPastSpanTimeSeries X t q p
  have hR_le : closedPastSpanTimeSeries (regularPart X) q ≤ closedPastSpanTimeSeries X q :=
    (closedPastSpanTimeSeries_le_iff (isClosed_closedPastSpanTimeSeries X q)).mpr fun t ht p ↦
      Submodule.sub_mem _ (mem_closedPastSpanTimeSeries_self X ht p)
        (singularPart_mem_closedPastSpanTimeSeries X t q p)
  refine le_antisymm ?_ (sup_le hS_le hR_le)
  have hclosed_sup := isClosed_sup_of_orthogonal (U := singularSubspace X)
    ((closedPastSpanTimeSeries_le_closedSpanTimeSeries (singularPart X) q).trans
      (closedSpanTimeSeries_singularPart X).le)
    ((closedPastSpanTimeSeries_le_closedSpanTimeSeries (regularPart X) q).trans
      ((closedSpanTimeSeries_regularPart X).le.trans inf_le_left))
    (isClosed_closedPastSpanTimeSeries _ q) (isClosed_closedPastSpanTimeSeries _ q)
  refine (closedPastSpanTimeSeries_le_iff hclosed_sup).mpr fun t ht p ↦ ?_
  rw [← singularPart_add_regularPart X t p]
  exact Submodule.add_mem_sup (mem_closedPastSpanTimeSeries_self (singularPart X) ht p)
    (mem_closedPastSpanTimeSeries_self (regularPart X) ht p)

/-- The singular Wold component `singularPart X` is singular. -/
theorem isSingularTimeSeries_singularPart (X : ℤ → Fin T → H) :
    IsSingularTimeSeries (singularPart X) := by
  rw [isSingularTimeSeries_iff, closedSpanTimeSeries_singularPart]
  refine le_antisymm (le_iInf fun q v hv ↦ ?_) ((singularSubspace_le_closedSpanTimeSeries
    (singularPart X)).trans (closedSpanTimeSeries_singularPart X).le)
  have hq := (closedPastSpanTimeSeries_eq_sup_singularPart_regularPart X q) ▸
    singularSubspace_le_closedPastSpanTimeSeries X q hv
  rcases Submodule.mem_sup.mp hq with ⟨a, ha, b, hb, hab⟩
  have ha_sing : a ∈ singularSubspace X :=
    (closedSpanTimeSeries_singularPart X) ▸ closedPastSpanTimeSeries_le_closedSpanTimeSeries _ q ha
  have hb_orth : b ∈ (singularSubspace X)ᗮ := ((closedSpanTimeSeries_regularPart X).le
    (closedPastSpanTimeSeries_le_closedSpanTimeSeries _ q hb)).1
  have hb0 : b = 0 := (Submodule.eq_bot_iff _).mp
    (Submodule.inf_orthogonal_eq_bot (singularSubspace X)) b
    ⟨by rw [← add_sub_cancel_left a b, hab]; exact Submodule.sub_mem _ hv ha_sing, hb_orth⟩
  rwa [← hab, hb0, add_zero]

/-- The regular Wold component `regularPart X` is regular. -/
theorem isRegularTimeSeries_regularPart (X : ℤ → Fin T → H) :
    IsRegularTimeSeries (regularPart X) := by
  rw [isRegularTimeSeries_iff_singularSubspace_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have hv_reg : v ∈ regularSubspace X :=
    (closedSpanTimeSeries_regularPart X) ▸ singularSubspace_le_closedSpanTimeSeries _ hv
  have hv_sing : v ∈ singularSubspace X := (Submodule.mem_iInf _).mpr fun q ↦ by
    rw [closedPastSpanTimeSeries_eq_sup_singularPart_regularPart]
    exact Submodule.mem_sup_right
      (singularSubspace_le_closedPastSpanTimeSeries (regularPart X) q hv)
  exact (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot (singularSubspace X)) v
    ⟨hv_sing, hv_reg.1⟩

/-- **Multivariate Wold Decomposition Theorem**. -/
theorem woldDecomposition {X : ℤ → Fin T → H} (hX : IsHilbertStationary X) :
    (∀ m : ℤ, ∀ p : Fin T, X m p = singularPart X m p + regularPart X m p) ∧
      IsHilbertStationary (singularPart X) ∧ IsHilbertStationary (regularPart X) ∧
      IsSingularTimeSeries (singularPart X) ∧ IsRegularTimeSeries (regularPart X) ∧
      closedSpanTimeSeries (singularPart X) = singularSubspace X ∧
      closedSpanTimeSeries (regularPart X) = regularSubspace X ∧
      (∀ m k : ℤ, ∀ p r : Fin T, ⟪regularPart X m p, singularPart X k r⟫_ℂ = 0) :=
  ⟨fun m p ↦ (singularPart_add_regularPart X m p).symm,
    hX.isHilbertStationary_singularPart, hX.isHilbertStationary_regularPart,
    isSingularTimeSeries_singularPart X, isRegularTimeSeries_regularPart X,
    closedSpanTimeSeries_singularPart X, closedSpanTimeSeries_regularPart X,
    inner_regularPart_singularPart_eq_zero X⟩

/-- **Uniqueness of the Wold decomposition** among causal orthogonal singular/regular splittings. -/
theorem eq_singularPart_regularPart_of_orthogonal {X X_S X_R : ℤ → Fin T → H}
    (h_add : X = X_S + X_R) (hS : IsSingularTimeSeries X_S) (hR : IsRegularTimeSeries X_R)
    (horth : ∀ m k : ℤ, ∀ p r : Fin T, ⟪X_R m p, X_S k r⟫_ℂ = 0)
    (hsubS : ∀ q : ℤ, closedPastSpanTimeSeries X_S q ≤ closedPastSpanTimeSeries X q)
    (hsubR : ∀ q : ℤ, closedPastSpanTimeSeries X_R q ≤ closedPastSpanTimeSeries X q) :
    X_S = singularPart X ∧ X_R = regularPart X := by
  have hS_orth_R : closedSpanTimeSeries X_R ≤ (closedSpanTimeSeries X_S)ᗮ := by
    rw [closedSpanTimeSeries_le_iff (Submodule.isClosed_orthogonal _)]
    intro m p; rw [mem_orthogonal_closedSpanTimeSeries_iff]
    intro k r; rw [inner_eq_zero_symm]; exact horth m k p r
  have h_past_eq : ∀ q : ℤ,
      closedPastSpanTimeSeries X q =
        closedPastSpanTimeSeries X_S q ⊔ closedPastSpanTimeSeries X_R q := fun q ↦ by
    refine le_antisymm ?_ (sup_le (hsubS q) (hsubR q))
    have hclosed := isClosed_sup_of_orthogonal (U := closedSpanTimeSeries X_S)
      (closedPastSpanTimeSeries_le_closedSpanTimeSeries X_S q)
      ((closedPastSpanTimeSeries_le_closedSpanTimeSeries X_R q).trans hS_orth_R)
      (isClosed_closedPastSpanTimeSeries X_S q) (isClosed_closedPastSpanTimeSeries X_R q)
    refine (closedPastSpanTimeSeries_le_iff hclosed).mpr fun t ht p ↦ ?_
    rw [show X t p = X_S t p + X_R t p from congrFun (congrFun h_add t) p]
    exact Submodule.add_mem_sup (mem_closedPastSpanTimeSeries_self X_S ht p)
      (mem_closedPastSpanTimeSeries_self X_R ht p)
  have h_sing_eq : singularSubspace X = closedSpanTimeSeries X_S := by
    refine le_antisymm (fun s hs ↦ ?_) ((isSingularTimeSeries_iff.mp hS) ▸
      le_iInf fun q ↦ (singularSubspace_le_closedPastSpanTimeSeries X_S q).trans (hsubS q))
    let P := (closedSpanTimeSeries X_S).starProjection
    have hrem_sing : s - P s ∈ singularSubspace X_R := (Submodule.mem_iInf _).mpr fun q ↦ by
      rcases Submodule.mem_sup.mp ((h_past_eq q) ▸
          singularSubspace_le_closedPastSpanTimeSeries X q hs) with ⟨a, ha, b, hb, hab⟩
      have hPs : P s = a := by
        rw [← hab, map_add, Submodule.starProjection_eq_self_iff.mpr
            (closedPastSpanTimeSeries_le_closedSpanTimeSeries X_S q ha),
          (Submodule.starProjection_apply_eq_zero_iff (closedSpanTimeSeries X_S)).mpr
            (hS_orth_R (closedPastSpanTimeSeries_le_closedSpanTimeSeries X_R q hb)), add_zero]
      rwa [hPs, ← hab, add_sub_cancel_left]
    rw [isRegularTimeSeries_iff_singularSubspace_eq_bot.mp hR, Submodule.mem_bot,
      sub_eq_zero] at hrem_sing
    exact hrem_sing ▸ Submodule.starProjection_apply_mem _ s
  have hX_S : X_S = singularPart X := by
    ext m p; rw [singularPart_apply]; symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (h_sing_eq ▸ mem_closedSpanTimeSeries_self X_S m p) fun w hw ↦ ?_
    rw [show X m p - X_S m p = X_R m p by
      rw [show X m p = X_S m p + X_R m p from congrFun (congrFun h_add m) p, add_sub_cancel_left]]
    rw [h_sing_eq] at hw; rw [inner_eq_zero_symm]
    exact hS_orth_R (mem_closedSpanTimeSeries_self X_R m p) w hw
  exact ⟨hX_S, by ext m p; rw [regularPart_apply, ← hX_S,
    show X m p = X_S m p + X_R m p from congrFun (congrFun h_add m) p, add_sub_cancel_left]⟩

end WoldDecompositionTheorem

section WoldMovingAverage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}

/-- Any orthonormal family $\varepsilon : \mathbb{Z} \to \mathrm{Fin}\,q \to H$ has
$\mathcal{S}(\varepsilon) = \{0\}$. -/
theorem singularSubspace_eq_bot_of_orthonormal {q : ℕ} {ε : ℤ → Fin q → H}
    (hε : ∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0) :
    singularSubspace ε = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  have hx_orth_all : ∀ u : ℤ, ∀ j : Fin q, ⟪ε u j, x⟫_ℂ = 0 := fun u j ↦ by
    have hu_orth : ε u j ∈ (closedPastSpanTimeSeries ε (u - 1))ᗮ := by
      rw [mem_orthogonal_closedPastSpanTimeSeries_iff]; intro v hvu k
      rw [hε u v j k, ite_eq_right_iff.mpr fun h ↦ by omega]
    exact inner_eq_zero_symm.mp
      (hu_orth x (singularSubspace_le_closedPastSpanTimeSeries ε (u - 1) hx))
  exact (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot (closedSpanTimeSeries ε)) x
    ⟨singularSubspace_le_closedSpanTimeSeries ε hx,
      (mem_orthogonal_closedSpanTimeSeries_iff ε x).mpr hx_orth_all⟩

private lemma hilbertBasis_closedPastSpan_orthonormal {q : ℕ} (ε : ℤ → Fin q → H)
    (hε : ∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0)
    (m : ℤ) : Orthonormal ℂ (fun kj : ℕ × Fin q ↦ (⟨ε (m - (kj.1 : ℤ)) kj.2,
      mem_closedPastSpanTimeSeries_self ε (by omega) kj.2⟩ : closedPastSpanTimeSeries ε m)) := by
  classical
  rw [orthonormal_iff_ite]; rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  change ⟪ε (m - (k₁ : ℤ)) j₁, ε (m - (k₂ : ℤ)) j₂⟫_ℂ = if (k₁, j₁) = (k₂, j₂) then 1 else 0
  rw [hε (m - (k₂ : ℤ)) (m - (k₁ : ℤ)) j₂ j₁]
  have heq : (m - (k₂ : ℤ) = m - (k₁ : ℤ) ∧ j₂ = j₁) ↔ (k₁, j₁) = (k₂, j₂) := by
    simp only [Prod.ext_iff]; omega
  simp only [heq]

private lemma hilbertBasis_closedPastSpan_dense {q : ℕ} (ε : ℤ → Fin q → H) (m : ℤ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun kj : ℕ × Fin q ↦ (⟨ε (m - (kj.1 : ℤ)) kj.2,
      mem_closedPastSpanTimeSeries_self ε (by omega) kj.2⟩ :
      closedPastSpanTimeSeries ε m)))).topologicalClosure := by
  rintro x -
  let v : ℕ × Fin q → closedPastSpanTimeSeries ε m := fun kj ↦
    ⟨ε (m - (kj.1 : ℤ)) kj.2, mem_closedPastSpanTimeSeries_self ε (by omega) kj.2⟩
  have hmap : (Submodule.span ℂ (Set.range v)).map (closedPastSpanTimeSeries ε m).subtype =
      pastSpanTimeSeries ε m := by
    rw [Submodule.map_span, pastSpanTimeSeries_def]; congr 1; ext w
    simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, Prod.exists, v]
    constructor
    · rintro ⟨_, ⟨k, j, rfl⟩, rfl⟩; exact ⟨m - (k : ℤ), by omega, j, rfl⟩
    · rintro ⟨u, _, j, rfl⟩
      refine ⟨v ((m - u).toNat, j), ⟨(m - u).toNat, j, rfl⟩, ?_⟩
      dsimp [v]; congr 1; omega
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro δ hδ
  have hx : (x : H) ∈ closure (pastSpanTimeSeries ε m : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact x.2
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx δ hδ
  change y ∈ pastSpanTimeSeries ε m at hy_mem; rw [← hmap, Submodule.mem_map] at hy_mem
  rcases hy_mem with ⟨y', hy', rfl⟩; exact ⟨y', hy', hy_dist⟩

variable [CompleteSpace H]

/-- `innovationSubspace X r` is spanned by the $T$ one-step prediction residuals. -/
theorem innovationSubspace_eq_span_sub_starProjection (X : ℤ → Fin T → H) (r : ℤ) :
    innovationSubspace X r = Submodule.span ℂ (Set.range fun p : Fin T ↦
      X r p - (closedPastSpanTimeSeries X (r - 1)).starProjection (X r p)) := by
  let Hprev := closedPastSpanTimeSeries X (r - 1)
  let P := Hprev.starProjection
  let e : Fin T → H := fun p ↦ X r p - P (X r p)
  let E : Submodule ℂ H := Submodule.span ℂ (Set.range e)
  have hE_le : E ≤ innovationSubspace X r := Submodule.span_le.mpr <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨Submodule.sub_mem _ (mem_closedPastSpanTimeSeries_self X le_rfl p)
      (closedPastSpanTimeSeries_mono X (by omega) (Submodule.starProjection_apply_mem _ _)),
      Submodule.sub_starProjection_mem_orthogonal _⟩
  have hE_fin : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hsup_closed := isClosed_sup_of_orthogonal (U := Hprev) le_rfl (hE_le.trans inf_le_right)
    (isClosed_closedPastSpanTimeSeries X (r - 1)) E.isClosed_of_finiteDimensional
  have h_curr_le : closedPastSpanTimeSeries X r ≤ Hprev ⊔ E :=
    (closedPastSpanTimeSeries_le_iff hsup_closed).mpr fun t htr p ↦ by
      rcases lt_or_eq_of_le htr with hlt | rfl
      · exact Submodule.mem_sup_left (mem_closedPastSpanTimeSeries_self X (by omega) p)
      · rw [← add_sub_cancel (P (X t p)) (X t p)]
        exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ _)
          (Submodule.subset_span ⟨p, rfl⟩)
  refine le_antisymm (fun v hv ↦ ?_) hE_le
  rcases Submodule.mem_sup.mp (h_curr_le hv.1) with ⟨u, hu, w, hw, rfl⟩
  have hu0 : u = 0 := (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot Hprev) u
    ⟨hu, by rw [← add_sub_cancel_right u w]; exact Submodule.sub_mem _ hv.2 (hE_le hw).2⟩
  simpa [hu0] using hw

instance instFiniteDimensionalInnovationSubspace (X : ℤ → Fin T → H) (r : ℤ) :
    FiniteDimensional ℂ (innovationSubspace X r) := by
  rw [innovationSubspace_eq_span_sub_starProjection]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
instance instFiniteDimensionalInnovationSubspace0 (X : ℤ → Fin T → H) :
    FiniteDimensional ℂ (innovationSubspace0 X) := by
  rw [innovationSubspace0_eq_innovationSubspace]; infer_instance
/-- The dimension of `innovationSubspace X r` is at most $T$. -/
theorem finrank_innovationSubspace_le (X : ℤ → Fin T → H) (r : ℤ) :
    Module.finrank ℂ (innovationSubspace X r) ≤ T := by
  rw [innovationSubspace_eq_span_sub_starProjection, ← Fintype.range_linearCombination]
  exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun ℂ)
/-- The dimension of `innovationSubspace0 X` is at most $T$. -/
theorem finrank_innovationSubspace0_le (X : ℤ → Fin T → H) :
    Module.finrank ℂ (innovationSubspace0 X) ≤ T := by
  rw [innovationSubspace0_eq_innovationSubspace]; exact finrank_innovationSubspace_le X 0

/-- Canonical orthonormal basis of `innovationSubspace0 X`. -/
noncomputable def canonicalInnovationBasis (X : ℤ → Fin T → H) :
    OrthonormalBasis (Fin (Module.finrank ℂ (innovationSubspace0 X))) ℂ (innovationSubspace0 X) :=
  stdOrthonormalBasis ℂ (innovationSubspace0 X)

/-- Canonical orthonormal innovation sequence $\varepsilon_u(j) := U^u b_j$. -/
noncomputable def canonicalInnovations {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (u : ℤ)
    (j : Fin (Module.finrank ℂ (innovationSubspace0 X))) : H :=
  ((hX.shiftEquiv ^ u) ⟨(canonicalInnovationBasis X j : H),
    closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0 (canonicalInnovationBasis X j).2.1⟩ : H)

/-- Each canonical innovation coordinate $\varepsilon_u(j)$ lies in `innovationSubspace X u`. -/
theorem canonicalInnovations_mem_innovationSubspace {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (u : ℤ)
    (j : Fin (Module.finrank ℂ (innovationSubspace0 X))) :
    canonicalInnovations hX u j ∈ innovationSubspace X u := by
  let bj : H := (canonicalInnovationBasis X j : H)
  have hbj_0 : bj ∈ closedPastSpanTimeSeries X 0 := (canonicalInnovationBasis X j).2.1
  have hbj_orth : bj ∈ (closedPastSpanTimeSeries X (-1))ᗮ := (canonicalInnovationBasis X j).2.2
  have hbj_span := closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0 hbj_0
  refine ⟨by simpa [canonicalInnovations, bj, zero_add] using
    (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff u 0 hbj_span).mpr hbj_0, fun w hw ↦ ?_⟩
  have hw_span := closedPastSpanTimeSeries_le_closedSpanTimeSeries X (u - 1) hw
  have hw_back : ((hX.shiftEquiv ^ (-u)) ⟨w, hw_span⟩ : H) ∈ closedPastSpanTimeSeries X (-1) := by
    have h := (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff (-u) (u - 1) hw_span).mpr hw
    have hidx : u - 1 + -u = -1 := by ring
    rwa [hidx] at h
  have hback : ((hX.shiftEquiv ^ u) ((hX.shiftEquiv ^ (-u)) ⟨w, hw_span⟩) : H) = w :=
    congrArg Subtype.val (hX.shiftEquiv_zpow_cancel u ⟨w, hw_span⟩)
  have h0 := hbj_orth _ hw_back
  rw [← hX.inner_shiftEquiv_zpow u (SetLike.coe_mem _) hbj_span] at h0
  simpa [hback, canonicalInnovations, bj] using h0

/-- Pairwise inner products of `canonicalInnovations hX`. -/
theorem inner_canonicalInnovations_eq_ite {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (u v : ℤ)
    (j k : Fin (Module.finrank ℂ (innovationSubspace0 X))) :
    ⟪canonicalInnovations hX v k, canonicalInnovations hX u j⟫_ℂ =
      if u = v ∧ j = k then 1 else 0 := by
  classical
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact (canonicalInnovations_mem_innovationSubspace hX u j).2 _
      (closedPastSpanTimeSeries_mono X (by omega)
        (canonicalInnovations_mem_innovationSubspace hX v k).1)
  · rw [canonicalInnovations, canonicalInnovations, hX.inner_shiftEquiv_zpow v]
    have hb := (orthonormal_iff_ite.mp (canonicalInnovationBasis X).orthonormal) k j
    simpa [Submodule.coe_inner, eq_comm] using hb
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, inner_eq_zero_symm]
    exact (canonicalInnovations_mem_innovationSubspace hX v k).2 _
      (closedPastSpanTimeSeries_mono X (by omega)
        (canonicalInnovations_mem_innovationSubspace hX u j).1)

/-- `singularSubspace X` is orthogonal to `closedPastSpanTimeSeries (canonicalInnovations hX) r`. -/
theorem singularSubspace_orthogonal_closedPastSpanTimeSeries_canonicalInnovations
    {X : ℤ → Fin T → H} (hX : IsHilbertStationary X) (r : ℤ) :
    singularSubspace X ⟂ closedPastSpanTimeSeries (canonicalInnovations hX) r := by
  rw [Submodule.isOrtho_iff_le]; intro s hs
  rw [mem_orthogonal_closedPastSpanTimeSeries_iff]; intro u _ j; rw [inner_eq_zero_symm]
  exact (canonicalInnovations_mem_innovationSubspace hX u j).2 s
    (singularSubspace_le_closedPastSpanTimeSeries X (u - 1) hs)

private lemma innovationSubspace_eq_span_canonicalInnovations {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (u : ℤ) :
    innovationSubspace X u = Submodule.span ℂ (Set.range (canonicalInnovations hX u)) := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩; exact canonicalInnovations_mem_innovationSubspace hX u j)
  have hw_span := closedPastSpanTimeSeries_le_closedSpanTimeSeries X u hw.1
  let y : H := ((hX.shiftEquiv ^ (-u)) ⟨w, hw_span⟩ : H)
  have hy0 : y ∈ closedPastSpanTimeSeries X 0 := by
    simpa [y, add_neg_cancel] using
      (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff (-u) u hw_span).mpr hw.1
  have hy_orth : y ∈ (closedPastSpanTimeSeries X (-1))ᗮ := fun z hz ↦ by
    have hz_span := closedPastSpanTimeSeries_le_closedSpanTimeSeries X (-1) hz
    have hzk : ((hX.shiftEquiv ^ u) ⟨z, hz_span⟩ : H) ∈ closedPastSpanTimeSeries X (u - 1) := by
      have h := (hX.shiftEquiv_zpow_mem_closedPastSpanTimeSeries_iff u (-1) hz_span).mpr hz
      have hidx : -1 + u = u - 1 := by ring
      rwa [hidx] at h
    have hback : ((hX.shiftEquiv ^ u) ((hX.shiftEquiv ^ (-u)) ⟨w, hw_span⟩) : H) = w :=
      congrArg Subtype.val (hX.shiftEquiv_zpow_cancel u ⟨w, hw_span⟩)
    have h0 := hw.2 _ hzk
    rw [← hX.inner_shiftEquiv_zpow u hz_span
      (closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0 hy0)]
    simpa [y, hback] using h0
  let c := fun j ↦ ⟪canonicalInnovationBasis X j, ⟨y, hy0, hy_orth⟩⟫_ℂ
  have hsub : (⟨y, closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0 hy0⟩ :
      closedSpanTimeSeries X) = ∑ j, c j • ⟨(canonicalInnovationBasis X j : H),
      closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0
        ((canonicalInnovationBasis X j).2.1)⟩ := Subtype.ext <| by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, c] using
      congrArg Subtype.val ((canonicalInnovationBasis X).sum_repr' ⟨y, hy0, hy_orth⟩).symm
  have hback : ((hX.shiftEquiv ^ u) ((hX.shiftEquiv ^ (-u)) ⟨w, hw_span⟩) : H) = w :=
    congrArg Subtype.val (hX.shiftEquiv_zpow_cancel u ⟨w, hw_span⟩)
  rw [← hback]
  change (((hX.shiftEquiv ^ u) ⟨y, closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0 hy0⟩ :
      closedSpanTimeSeries X) : H) ∈ _
  rw [hsub, map_sum]; simp only [Submodule.coe_sum, map_smul, Submodule.coe_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Orthogonal past-span decomposition against the canonical innovations. -/
theorem closedPastSpanTimeSeries_eq_singularSubspace_sup_canonicalInnovations
    {X : ℤ → Fin T → H} (hX : IsHilbertStationary X) (r : ℤ) :
    closedPastSpanTimeSeries X r =
      singularSubspace X ⊔ closedPastSpanTimeSeries (canonicalInnovations hX) r := by
  let ε := canonicalInnovations hX
  have hε_le : closedPastSpanTimeSeries ε r ≤ closedPastSpanTimeSeries X r :=
    (closedPastSpanTimeSeries_le_iff (isClosed_closedPastSpanTimeSeries X r)).mpr fun u hur j ↦
      closedPastSpanTimeSeries_mono X hur (canonicalInnovations_mem_innovationSubspace hX u j).1
  have hsup_le := sup_le (singularSubspace_le_closedPastSpanTimeSeries X r) hε_le
  have hsup_closed := isClosed_sup_of_orthogonal (U := singularSubspace X) le_rfl
    (Submodule.isOrtho_iff_le.mp
      (singularSubspace_orthogonal_closedPastSpanTimeSeries_canonicalInnovations hX r).symm)
    (isClosed_singularSubspace X) (isClosed_closedPastSpanTimeSeries ε r)
  have : CompleteSpace ↥(singularSubspace X ⊔ closedPastSpanTimeSeries ε r) :=
    hsup_closed.completeSpace_coe
  have hcompl := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hsup_le
  suffices hbot : (singularSubspace X ⊔ closedPastSpanTimeSeries ε r)ᗮ ⊓
      closedPastSpanTimeSeries X r = ⊥ by rw [hbot, sup_bot_eq] at hcompl; exact hcompl.symm
  refine (Submodule.eq_bot_iff _).mpr fun y ⟨hy_orth, hy_r⟩ ↦ ?_
  have hy_ind : ∀ n : ℕ, y ∈ closedPastSpanTimeSeries X (r - (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => simpa using hy_r
    | succ n ih =>
      have hsplit := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
        (closedPastSpanTimeSeries_mono X (by omega : r - (n : ℤ) - 1 ≤ r - (n : ℤ)))
      rw [← inf_comm, ← innovationSubspace_def] at hsplit
      rcases Submodule.mem_sup.mp (hsplit ▸ ih) with ⟨u, hu, w, hw, huw⟩
      have hw_ε : w ∈ closedPastSpanTimeSeries ε r :=
        (Submodule.span_le.mpr (by
          rintro _ ⟨j, rfl⟩; exact mem_closedPastSpanTimeSeries_self ε (by omega) j))
          (innovationSubspace_eq_span_canonicalInnovations hX _ ▸ hw)
      have hww0 : ⟪w, w⟫_ℂ = 0 := by
        calc ⟪w, w⟫_ℂ = ⟪u + w, w⟫_ℂ := by rw [inner_add_left, hw.2 u hu, zero_add]
          _ = ⟪y, w⟫_ℂ := by rw [huw]
          _ = 0 := inner_eq_zero_symm.mp (hy_orth w (Submodule.mem_sup_right hw_ε))
      rw [inner_self_eq_zero.mp hww0, add_zero] at huw
      have hidx : r - ((n + 1 : ℕ) : ℤ) = r - (n : ℤ) - 1 := by push_cast; ring
      rwa [hidx, ← huw]
  exact inner_self_eq_zero.mp (hy_orth y (Submodule.mem_sup_left <|
    (Submodule.mem_iInf _).mpr fun q ↦ closedPastSpanTimeSeries_mono X
      (by omega : r - ((r - q).toNat : ℤ) ≤ q) (hy_ind (r - q).toNat)))

/-- When $X$ is regular and Hilbert stationary, `canonicalInnovations hX` satisfies
`IsOrthonormalInnovations X`. -/
theorem isOrthonormalInnovations_canonicalInnovations {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (hreg : IsRegularTimeSeries X) :
    IsOrthonormalInnovations X (canonicalInnovations hX) :=
  ⟨inner_canonicalInnovations_eq_ite hX, fun r ↦ by
    rw [closedPastSpanTimeSeries_eq_singularSubspace_sup_canonicalInnovations hX r,
      isRegularTimeSeries_iff_singularSubspace_eq_bot.mp hreg, bot_sup_eq]⟩

/-- Canonical moving-average coefficient matrix $\varphi_{p,j}(k) := \langle \varepsilon_{-k}(j),
X_0(p) \rangle_{\mathbb{C}}$. -/
noncomputable def canonicalInnovationCoeff {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (p : Fin T)
    (j : Fin (Module.finrank ℂ (innovationSubspace0 X))) (k : ℕ) : ℂ :=
  ⟪canonicalInnovations hX (0 - (k : ℤ)) j, X 0 p⟫_ℂ

private lemma inner_canonicalInnovations_sub_eq_coeff {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (m : ℤ) (p : Fin T)
    (j : Fin (Module.finrank ℂ (innovationSubspace0 X))) (k : ℕ) :
    ⟪canonicalInnovations hX (m - (k : ℤ)) j, X m p⟫_ℂ =
      canonicalInnovationCoeff hX p j k := by
  let bj : H := (canonicalInnovationBasis X j : H)
  have hbj_span := closedPastSpanTimeSeries_le_closedSpanTimeSeries X 0
    (canonicalInnovationBasis X j).2.1
  have hε0 : canonicalInnovations hX (0 - (k : ℤ)) j ∈ closedSpanTimeSeries X :=
    SetLike.coe_mem ((hX.shiftEquiv ^ (0 - (k : ℤ))) ⟨bj, hbj_span⟩)
  have hshift_e : ((hX.shiftEquiv ^ m) ⟨canonicalInnovations hX (0 - (k : ℤ)) j, hε0⟩ : H) =
      canonicalInnovations hX (m - (k : ℤ)) j := by
    change (((hX.shiftEquiv ^ m) ((hX.shiftEquiv ^ (0 - (k : ℤ))) ⟨bj, hbj_span⟩) :
        closedSpanTimeSeries X) : H) = _
    rw [hX.shiftEquiv_zpow_add, show m + (0 - (k : ℤ)) = m - (k : ℤ) by ring]; rfl
  have hshift_X : ((hX.shiftEquiv ^ m) ⟨X 0 p, mem_closedSpanTimeSeries_self X 0 p⟩ : H) =
      X m p := by simp
  rw [← hshift_X, ← hshift_e, hX.inner_shiftEquiv_zpow m hε0 (mem_closedSpanTimeSeries_self X 0 p)]
  rfl

private lemma hasSum_movingAverage_of_orthonormal {q : ℕ} (ε : ℤ → Fin q → H)
    (hε : ∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0)
    (m : ℤ) {x : H} (hx : x ∈ closedPastSpanTimeSeries ε m) :
    HasSum (fun k : ℕ ↦ ∑ j : Fin q, ⟪ε (m - (k : ℤ)) j, x⟫_ℂ • ε (m - (k : ℤ)) j) x ∧
      Summable (fun k : ℕ ↦ ∑ j : Fin q, ‖⟪ε (m - (k : ℤ)) j, x⟫_ℂ‖ ^ 2) := by
  let B : HilbertBasis (ℕ × Fin q) ℂ (closedPastSpanTimeSeries ε m) :=
    HilbertBasis.mk (hilbertBasis_closedPastSpan_orthonormal ε hε m)
      (hilbertBasis_closedPastSpan_dense ε m)
  have hB : ∀ kj : ℕ × Fin q, (B kj : H) = ε (m - (kj.1 : ℤ)) kj.2 := fun kj ↦ by
    dsimp only [B]; rw [HilbertBasis.coe_mk]
  have hrepr : ∀ kj : ℕ × Fin q, B.repr ⟨x, hx⟩ kj = ⟪ε (m - (kj.1 : ℤ)) kj.2, x⟫_ℂ := fun kj ↦ by
    rw [B.repr_apply_apply, Submodule.coe_inner, hB kj]
  have h1 : HasSum (fun kj : ℕ × Fin q ↦
      ⟪ε (m - (kj.1 : ℤ)) kj.2, x⟫_ℂ • ε (m - (kj.1 : ℤ)) kj.2) x := by
    refine ((B.hasSum_repr ⟨x, hx⟩).mapL (closedPastSpanTimeSeries ε m).subtypeL).congr_fun
      fun kj ↦ ?_
    dsimp only [ContinuousLinearMap.coe_coe, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.coe_smul]
    rw [hrepr kj, hB kj]
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) (B.repr ⟨x, hx⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hrepr, B.repr.norm_map] at h2
  exact ⟨h1.prod_fiberwise fun _ ↦ hasSum_fintype _,
    (h2.prod_fiberwise fun _ ↦ hasSum_fintype _).summable⟩

/-- **Canonical moving-average representation for regular Hilbert-stationary processes**. -/
theorem exists_innovation_movingAverage_of_isRegular {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (hreg : IsRegularTimeSeries X) :
    ∃ (q : ℕ) (ε : ℤ → Fin q → H) (φ : Fin T → Fin q → ℕ → ℂ),
      q ≤ T ∧ IsOrthonormalInnovations X ε ∧
        Summable (fun k : ℕ ↦ ∑ p : Fin T, ∑ j : Fin q, ‖φ p j k‖ ^ 2) ∧
        (∀ m : ℤ, ∀ p : Fin T,
          HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) (X m p)) ∧
        (∀ m : ℤ, ∀ p : Fin T,
          X m p = ∑' k : ℕ, ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) := by
  have hε_inn := isOrthonormalInnovations_canonicalInnovations hX hreg
  have hhas : ∀ m : ℤ, ∀ p : Fin T,
      HasSum (fun k : ℕ ↦ ∑ j : Fin (Module.finrank ℂ (innovationSubspace0 X)),
        canonicalInnovationCoeff hX p j k • canonicalInnovations hX (m - (k : ℤ)) j) (X m p) :=
    fun m p ↦ (hasSum_movingAverage_of_orthonormal (canonicalInnovations hX)
      (inner_canonicalInnovations_eq_ite hX) m
      (hε_inn.2 m ▸ mem_closedPastSpanTimeSeries_self X le_rfl p)).1.congr_fun fun k ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [inner_canonicalInnovations_sub_eq_coeff hX m p j k]
  refine ⟨Module.finrank ℂ (innovationSubspace0 X), canonicalInnovations hX,
    canonicalInnovationCoeff hX, finrank_innovationSubspace0_le X, hε_inn, ?_, hhas,
    fun m p ↦ (hhas m p).tsum_eq.symm⟩
  exact summable_sum fun p _ ↦ ((hasSum_movingAverage_of_orthonormal (canonicalInnovations hX)
    (inner_canonicalInnovations_eq_ite hX) 0
    (hε_inn.2 0 ▸ mem_closedPastSpanTimeSeries_self X le_rfl p)).2).congr fun k ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [inner_canonicalInnovations_sub_eq_coeff hX 0 p j k]

/-- **General Wold moving-average representation** decomposing any stationary process into its
singular part plus a causal $\ell^2$ moving average of orthogonal orthonormal innovations. -/
theorem exists_wold_movingAverage {X : ℤ → Fin T → H} (hX : IsHilbertStationary X) :
    ∃ (q : ℕ) (ε : ℤ → Fin q → H) (φ : Fin T → Fin q → ℕ → ℂ),
      q ≤ T ∧ IsOrthonormalInnovations (regularPart X) ε ∧
        Summable (fun k : ℕ ↦ ∑ p : Fin T, ∑ j : Fin q, ‖φ p j k‖ ^ 2) ∧
        (∀ m k : ℤ, ∀ p : Fin T, ∀ j : Fin q, ⟪ε k j, singularPart X m p⟫_ℂ = 0) ∧
        (∀ m : ℤ, ∀ p : Fin T,
          HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) (regularPart X m p)) ∧
        (∀ m : ℤ, ∀ p : Fin T,
          X m p = singularPart X m p + ∑' k : ℕ, ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) := by
  obtain ⟨q, ε, φ, hq, hε, hφ, hhas, htsum⟩ := exists_innovation_movingAverage_of_isRegular
    hX.isHilbertStationary_regularPart (isRegularTimeSeries_regularPart X)
  refine ⟨q, ε, φ, hq, hε, hφ, fun m k p j ↦ ?_, hhas,
    fun m p ↦ by rw [← htsum m p, singularPart_add_regularPart]⟩
  have hε_reg : ε k j ∈ regularSubspace X := (closedSpanTimeSeries_regularPart X) ▸
    closedPastSpanTimeSeries_le_closedSpanTimeSeries (regularPart X) k
      (hε.2 k ▸ mem_closedPastSpanTimeSeries_self ε le_rfl j)
  exact (regularSubspace_orthogonal_singularSubspace X).inner_eq
    hε_reg (singularPart_mem_singularSubspace X m p)

omit [CompleteSpace H] in
/-- **Converse of the Wold moving-average theorem**: a causal moving average of orthonormal
innovations generating the same past spans is regular (`IsRegularTimeSeries X`). -/
theorem isRegularTimeSeries_of_movingAverage {q : ℕ} {X : ℤ → Fin T → H}
    {ε : ℤ → Fin q → H} {φ : Fin T → Fin q → ℕ → ℂ}
    (hε : ∀ u v : ℤ, ∀ j k : Fin q, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0)
    (h_past : ∀ r : ℤ, closedPastSpanTimeSeries X r = closedPastSpanTimeSeries ε r) :
    Summable (fun k : ℕ ↦ ∑ p : Fin T, ∑ j : Fin q, ‖φ p j k‖ ^ 2) →
    (∀ m : ℤ, ∀ p : Fin T,
      HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) (X m p)) →
    IsRegularTimeSeries X := by
  intro _ _
  rw [isRegularTimeSeries_iff_singularSubspace_eq_bot]
  have hle : singularSubspace X ≤ singularSubspace ε := le_iInf fun r ↦
    (singularSubspace_le_closedPastSpanTimeSeries X r).trans (h_past r).le
  exact le_bot_iff.mp (hle.trans (singularSubspace_eq_bot_of_orthonormal hε).le)

/-- Characterization of regularity via a causal orthonormal moving-average representation. -/
theorem isRegularTimeSeries_iff_exists_movingAverage {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) :
    IsRegularTimeSeries X ↔
      ∃ (q : ℕ) (ε : ℤ → Fin q → H) (φ : Fin T → Fin q → ℕ → ℂ),
        q ≤ T ∧ IsOrthonormalInnovations X ε ∧
          Summable (fun k : ℕ ↦ ∑ p : Fin T, ∑ j : Fin q, ‖φ p j k‖ ^ 2) ∧
          (∀ m : ℤ, ∀ p : Fin T,
            HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j) (X m p)) :=
  ⟨fun hreg ↦ let ⟨q, ε, φ, hq, hε, hφ, hhas, _⟩ :=
      exists_innovation_movingAverage_of_isRegular hX hreg
    ⟨q, ε, φ, hq, hε, hφ, hhas⟩,
   fun ⟨_, _, _, _, hε, hφ, hhas⟩ ↦ isRegularTimeSeries_of_movingAverage hε.1 hε.2 hφ hhas⟩

end WoldMovingAverage

section WoldLpBridgeAndWitnesses
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : ℕ}

/-- $L^2(\mu)$ inner product of `MemLp.toLp` equals the integral of $\overline{f} g$. -/
theorem inner_toLp_eq_integral {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ ω, starRingEnd ℂ (f ω) * g ω ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg
  simp [hωf, hωg, mul_comm]

/-- Complex $L^2(\mu)$ Hilbert stationarity in terms of cross-moment integrals. -/
theorem isHilbertStationary_toLp_iff (Y : ℤ → Fin T → Ω → ℂ)
    (hY : ∀ t : ℤ, ∀ p : Fin T, MemLp (Y t p) 2 μ) :
    IsHilbertStationary (fun t p ↦ (hY t p).toLp (Y t p)) ↔
      ∀ t s k : ℤ, ∀ p q : Fin T,
        ∫ ω, starRingEnd ℂ (Y (s + k) q ω) * Y (t + k) p ω ∂μ =
          ∫ ω, starRingEnd ℂ (Y s q ω) * Y t p ω ∂μ := by
  rw [isHilbertStationary_iff]
  refine forall₅_congr fun t s k p q ↦ ?_; rw [inner_toLp_eq_integral, inner_toLp_eq_integral]

/-- Complexification of a real `LinearPredictor` innovation belongs to `innovationSubspace`. -/
theorem hilbertLinearInnovationLp_comp_mem_innovationSubspace
    (Y : ℤ → Fin T → Lp ℝ 2 μ) (n : ℤ) (i : Fin T) :
    Complex.ofRealCLM.compLpL 2 μ (hilbertLinearInnovationLp Y n i) ∈
      innovationSubspace (fun t p ↦ Complex.ofRealCLM.compLpL 2 μ (Y t p)) n := by
  let ιLp := Complex.ofRealCLM.compLpL 2 μ
  let X := fun t p ↦ ιLp (Y t p)
  have h_inner_ofReal : ∀ u v : Lp ℝ 2 μ, ⟪ιLp u, ιLp v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := fun u v ↦ by
    rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u,
      ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM v] with ω hu hv
    simp [ιLp, hu, hv, Complex.conj_ofReal, RCLike.inner_apply, mul_comm]
  have h_map_le : ∀ r : ℤ,
      (closedPastObservationSubmodule Y r).map (ιLp : Lp ℝ 2 μ →ₗ[ℝ] Lp ℂ 2 μ) ≤
        (closedPastSpanTimeSeries X r).restrictScalars ℝ := fun r ↦ by
    rw [Submodule.map_le_iff_le_comap, closedPastObservationSubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_closedPastSpanTimeSeries X r).preimage ιLp.continuous)
    rw [pastObservationSubmodule_def, Submodule.span_le]
    rintro _ ⟨k, hkr, j, rfl⟩; exact mem_closedPastSpanTimeSeries_self X hkr j
  refine ⟨h_map_le n (Submodule.mem_map_of_mem (hilbertLinearInnovationLp_mem_curr Y n i)), ?_⟩
  change _ ∈ (closedPastSpanTimeSeries X (n - 1))ᗮ
  rw [mem_orthogonal_closedPastSpanTimeSeries_iff]; intro k hkn j
  rw [inner_eq_zero_symm, h_inner_ofReal,
    hilbertLinearInnovationLp_inner_past_eq_zero Y hkn i j, Complex.ofReal_zero]

/-- Specialization of the Wold decomposition to `Lp ℂ 2` on `ℤ → Bool`. -/
theorem woldDecomposition_infinitePi_fairCoin {X : ℤ → Fin T →
      Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure))}
    (hX : IsHilbertStationary X) :
    (∀ m : ℤ, ∀ p : Fin T, X m p = singularPart X m p + regularPart X m p) ∧
      IsSingularTimeSeries (singularPart X) ∧ IsRegularTimeSeries (regularPart X) ∧
      (∀ m k : ℤ, ∀ p r : Fin T, ⟪regularPart X m p, singularPart X k r⟫_ℂ = 0) :=
  let ⟨hadd, _, _, hsing, hreg, _, _, horth⟩ := woldDecomposition hX; ⟨hadd, hsing, hreg, horth⟩

section BivariateWitnesses
/-- Bivariate ($q = 2$) orthonormal Rademacher innovation process on `ℤ → Bool`. -/
noncomputable def rademacherBivariateInnovations (u : ℤ) (j : Fin 2) :
    Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) :=
  (isWhiteNoise_rademacherCoordProcess.memLp (2 * u + (j : ℤ))).ofReal.toLp
    (fun ω ↦ (rademacherCoordProcess (2 * u + (j : ℤ)) ω : ℂ))
lemma rademacherBivariateInnovations_def (u : ℤ) (j : Fin 2) :
    rademacherBivariateInnovations u j =
      (isWhiteNoise_rademacherCoordProcess.memLp (2 * u + (j : ℤ))).ofReal.toLp
        (fun ω ↦ (rademacherCoordProcess (2 * u + (j : ℤ)) ω : ℂ)) := rfl

/-- Exact orthonormality of `rademacherBivariateInnovations` in `Lp ℂ 2`. -/
theorem inner_rademacherBivariateInnovations_eq_ite (u v : ℤ) (j k : Fin 2) :
    ⟪rademacherBivariateInnovations v k, rademacherBivariateInnovations u j⟫_ℂ =
      if u = v ∧ j = k then 1 else 0 := by
  rw [rademacherBivariateInnovations_def, rademacherBivariateInnovations_def,
    inner_toLp_eq_integral]
  have hreal : (fun ω : ℤ → Bool ↦
      starRingEnd ℂ (rademacherCoordProcess (2 * v + (k : ℤ)) ω : ℂ) *
        (rademacherCoordProcess (2 * u + (j : ℤ)) ω : ℂ)) = fun ω : ℤ → Bool ↦
      ((rademacherCoordProcess (2 * v + (k : ℤ)) ω *
        rademacherCoordProcess (2 * u + (j : ℤ)) ω : ℝ) : ℂ) := by
    ext ω; simp only [Complex.conj_ofReal, Complex.ofReal_mul]
  rw [hreal, integral_complex_ofReal]
  have hwn := isWhiteNoise_rademacherCoordProcess
  by_cases huv : u = v ∧ j = k
  · rcases huv with ⟨rfl, rfl⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
    have hsq : (fun ω : ℤ → Bool ↦ rademacherCoordProcess (2 * u + (j : ℤ)) ω *
        rademacherCoordProcess (2 * u + (j : ℤ)) ω) =
        fun ω ↦ (rademacherCoordProcess (2 * u + (j : ℤ)) ω) ^ 2 := by ext ω; ring
    rw [hsq, hwn.integral_sq_eq, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    have hne : 2 * v + (k : ℤ) ≠ 2 * u + (j : ℤ) := by
      intro heq; apply huv; fin_cases j <;> fin_cases k <;> simp_all <;> omega
    rw [hwn.integral_mul_eq_zero hne, Complex.ofReal_zero]

/-- Genuinely correlated bivariate ($T = 2$) causal `MA(1)` process on `Lp ℂ 2` over `ℤ → Bool`. -/
noncomputable def correlatedBivariateMA1 (t : ℤ) (p : Fin 2) :
    Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) :=
  if p = 0 then
    rademacherBivariateInnovations t 0 + (1 / 2 : ℂ) • rademacherBivariateInnovations (t - 1) 0
  else
    (1 / 2 : ℂ) • rademacherBivariateInnovations t 0 + rademacherBivariateInnovations t 1 +
      (1 / 2 : ℂ) • rademacherBivariateInnovations (t - 1) 1

@[simp] lemma correlatedBivariateMA1_zero (t : ℤ) : correlatedBivariateMA1 t 0 =
    rademacherBivariateInnovations t 0 +
      (1 / 2 : ℂ) • rademacherBivariateInnovations (t - 1) 0 := rfl
@[simp] lemma correlatedBivariateMA1_one (t : ℤ) : correlatedBivariateMA1 t 1 =
    (1 / 2 : ℂ) • rademacherBivariateInnovations t 0 + rademacherBivariateInnovations t 1 +
      (1 / 2 : ℂ) • rademacherBivariateInnovations (t - 1) 1 := rfl
private lemma conj_half_eq : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
  rw [one_div, map_inv₀, map_ofNat]

/-- `correlatedBivariateMA1` is Hilbert stationary in `Lp ℂ 2`. -/
theorem isHilbertStationary_correlatedBivariateMA1 :
    IsHilbertStationary correlatedBivariateMA1 := fun t s k p q ↦ by
  have hε := inner_rademacherBivariateInnovations_eq_ite
  have hsub : ∀ a : ℤ, a + k - 1 = (a - 1) + k := fun a ↦ by omega
  rcases p with ⟨_ | _ | _, hp⟩ <;> rcases q with ⟨_ | _ | _, hq⟩ <;> try omega
  · simp only [show (⟨0, hp⟩ : Fin 2) = 0 from rfl, correlatedBivariateMA1_zero, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, hsub, hε, conj_half_eq, add_left_inj]
  · simp only [show (⟨0, hp⟩ : Fin 2) = 0 from rfl, show (⟨1, hq⟩ : Fin 2) = 1 from rfl,
      correlatedBivariateMA1_zero, correlatedBivariateMA1_one, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hsub, hε, conj_half_eq, add_left_inj]
  · simp only [show (⟨1, hp⟩ : Fin 2) = 1 from rfl, show (⟨0, hq⟩ : Fin 2) = 0 from rfl,
      correlatedBivariateMA1_zero, correlatedBivariateMA1_one, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hsub, hε, conj_half_eq, add_left_inj]
  · simp only [show (⟨1, hp⟩ : Fin 2) = 1 from rfl, correlatedBivariateMA1_one, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, hsub, hε, conj_half_eq, add_left_inj]

/-- Contemporaneous cross-channel correlation of `correlatedBivariateMA1`: $1/2 \neq 0$. -/
theorem inner_correlatedBivariateMA1_zero_one :
    ⟪correlatedBivariateMA1 0 0, correlatedBivariateMA1 0 1⟫_ℂ = (1 / 2 : ℂ) := by
  simp only [correlatedBivariateMA1_zero, correlatedBivariateMA1_one, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right,
    inner_rademacherBivariateInnovations_eq_ite, conj_half_eq]; norm_num

/-- Lag-$1$ serial correlation of `correlatedBivariateMA1`: $1/2 \neq 0$. -/
theorem inner_correlatedBivariateMA1_one_zero :
    ⟪correlatedBivariateMA1 1 0, correlatedBivariateMA1 0 0⟫_ℂ = (1 / 2 : ℂ) := by
  simp only [correlatedBivariateMA1_zero, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_rademacherBivariateInnovations_eq_ite, conj_half_eq]; norm_num

private lemma mem_closed_of_half_lag_recursion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) (y e : ℤ → E)
    (hy : ∀ s : ℤ, y s = e s + (1 / 2 : ℂ) • e (s - 1)) (he : ∀ s : ℤ, ‖e s‖ = 1) (t : ℤ)
    (hyK : ∀ s ≤ t, y s ∈ K) : e t ∈ K := by
  let S : ℕ → E := fun N ↦ ∑ k ∈ Finset.range N, ((-1 / 2 : ℂ) ^ k) • y (t - (k : ℤ))
  have hS_eq : ∀ N : ℕ, S N = e t - ((-1 / 2 : ℂ) ^ N) • e (t - (N : ℤ)) := fun N ↦ by
    have hterm : ∀ k : ℕ, ((-1 / 2 : ℂ) ^ k) • y (t - (k : ℤ)) =
        ((-1 / 2 : ℂ) ^ k) • e (t - (k : ℤ)) -
          ((-1 / 2 : ℂ) ^ (k + 1)) • e (t - ((k + 1 : ℕ) : ℤ)) := fun k ↦ by
      rw [hy (t - (k : ℤ)), smul_add, smul_smul, show t - (k : ℤ) - 1 = t - ((k + 1 : ℕ) : ℤ) by
        push_cast; ring, show (-1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) = -((-1 / 2 : ℂ) ^ (k + 1)) by ring,
        neg_smul, ← sub_eq_add_neg]
    simp only [S]; simp_rw [hterm]
    simpa [sub_zero] using Finset.sum_range_sub'
      (fun k : ℕ ↦ ((-1 / 2 : ℂ) ^ k) • e (t - (k : ℤ))) N
  have htend : Tendsto S atTop (nhds (e t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖S N - e t‖ = (1 / 2 : ℝ) ^ N := fun N ↦ by
      rw [hS_eq N, sub_sub_cancel_left, norm_neg, norm_smul, norm_pow, he, mul_one,
        show ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    simp_rw [hnorm]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hK.mem_of_tendsto htend (Eventually.of_forall fun N ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hyK (t - (k : ℤ)) (by omega)))

/-- `correlatedBivariateMA1` and `rademacherBivariateInnovations` generate the same closed past
subspaces at every horizon $r \in \mathbb{Z}$. -/
theorem closedPastSpanTimeSeries_correlatedBivariateMA1 (r : ℤ) :
    closedPastSpanTimeSeries correlatedBivariateMA1 r =
      closedPastSpanTimeSeries rademacherBivariateInnovations r := by
  refine le_antisymm ?_ ?_
  · rw [closedPastSpanTimeSeries_le_iff
      (isClosed_closedPastSpanTimeSeries rademacherBivariateInnovations r)]
    intro t htr p; rcases p with ⟨_ | _ | _, hp⟩ <;> try omega
    · rw [show (⟨0, hp⟩ : Fin 2) = 0 from rfl, correlatedBivariateMA1_zero]
      exact Submodule.add_mem _ (mem_closedPastSpanTimeSeries_self _ htr 0)
        (Submodule.smul_mem _ _ (mem_closedPastSpanTimeSeries_self _ (by omega) 0))
    · rw [show (⟨1, hp⟩ : Fin 2) = 1 from rfl, correlatedBivariateMA1_one]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem_closedPastSpanTimeSeries_self _ htr 0))
        (mem_closedPastSpanTimeSeries_self _ htr 1))
        (Submodule.smul_mem _ _ (mem_closedPastSpanTimeSeries_self _ (by omega) 1))
  · rw [closedPastSpanTimeSeries_le_iff
      (isClosed_closedPastSpanTimeSeries correlatedBivariateMA1 r)]
    have hnorm : ∀ j : Fin 2, ∀ s : ℤ, ‖rademacherBivariateInnovations s j‖ = 1 := fun j s ↦ by
      have hsq : ‖rademacherBivariateInnovations s j‖ ^ 2 = 1 := by
        rw [@norm_sq_eq_re_inner ℂ, inner_rademacherBivariateInnovations_eq_ite]; simp
      nlinarith [norm_nonneg (rademacherBivariateInnovations s j)]
    have h0_mem : ∀ t : ℤ, rademacherBivariateInnovations t 0 ∈
        closedPastSpanTimeSeries correlatedBivariateMA1 t := fun t ↦
      mem_closed_of_half_lag_recursion _ (isClosed_closedPastSpanTimeSeries _ t)
        (fun s ↦ correlatedBivariateMA1 s 0) (fun s ↦ rademacherBivariateInnovations s 0)
        correlatedBivariateMA1_zero (hnorm 0) t
        (fun s hs ↦ mem_closedPastSpanTimeSeries_self _ hs 0)
    have h1_mem : ∀ t : ℤ, rademacherBivariateInnovations t 1 ∈
        closedPastSpanTimeSeries correlatedBivariateMA1 t := fun t ↦
      mem_closed_of_half_lag_recursion _ (isClosed_closedPastSpanTimeSeries _ t)
        (fun s ↦ correlatedBivariateMA1 s 1 - (1 / 2 : ℂ) • rademacherBivariateInnovations s 0)
        (fun s ↦ rademacherBivariateInnovations s 1)
        (fun s ↦ by rw [correlatedBivariateMA1_one]; abel) (hnorm 1) t
        (fun s hs ↦ Submodule.sub_mem _ (mem_closedPastSpanTimeSeries_self _ hs 1)
          (Submodule.smul_mem _ _ (closedPastSpanTimeSeries_mono correlatedBivariateMA1 hs
            (h0_mem s))))
    intro t htr j; rcases j with ⟨_ | _ | _, hj⟩ <;> try omega
    · exact closedPastSpanTimeSeries_mono correlatedBivariateMA1 htr (h0_mem t)
    · exact closedPastSpanTimeSeries_mono correlatedBivariateMA1 htr (h1_mem t)

/-- `correlatedBivariateMA1` is regular (`IsRegularTimeSeries`). -/
theorem isRegularTimeSeries_correlatedBivariateMA1 :
    IsRegularTimeSeries correlatedBivariateMA1 := by
  rw [isRegularTimeSeries_iff_singularSubspace_eq_bot]
  have hsing : singularSubspace correlatedBivariateMA1 =
      singularSubspace rademacherBivariateInnovations := by
    simp only [singularSubspace_def, closedPastSpanTimeSeries_correlatedBivariateMA1]
  rw [hsing]
  exact singularSubspace_eq_bot_of_orthonormal inner_rademacherBivariateInnovations_eq_ite

/-- `innovationSubspace0 correlatedBivariateMA1` has full dimension $q = 2 = T$. -/
theorem finrank_innovationSubspace0_correlatedBivariateMA1 :
    Module.finrank ℂ (innovationSubspace0 correlatedBivariateMA1) = 2 := by
  refine le_antisymm (finrank_innovationSubspace0_le correlatedBivariateMA1) ?_
  have hmem : ∀ j : Fin 2, rademacherBivariateInnovations 0 j ∈
      innovationSubspace0 correlatedBivariateMA1 := fun j ↦ by
    refine ⟨(closedPastSpanTimeSeries_correlatedBivariateMA1 0) ▸
      mem_closedPastSpanTimeSeries_self _ le_rfl j, ?_⟩
    change _ ∈ (closedPastSpanTimeSeries correlatedBivariateMA1 (-1))ᗮ
    rw [closedPastSpanTimeSeries_correlatedBivariateMA1 (-1),
      mem_orthogonal_closedPastSpanTimeSeries_iff]
    intro v hv k
    rw [inner_rademacherBivariateInnovations_eq_ite 0 v j k, ite_eq_right_iff.mpr fun h ↦ by omega]
  let ε0 : Fin 2 → innovationSubspace0 correlatedBivariateMA1 := fun j ↦
    ⟨rademacherBivariateInnovations 0 j, hmem j⟩
  have hortho : Orthonormal ℂ ε0 := by
    rw [orthonormal_iff_ite]; intro j k
    simpa [ε0, Submodule.coe_inner, eq_comm] using
      inner_rademacherBivariateInnovations_eq_ite 0 0 k j
  simpa [Fintype.card_fin] using hortho.linearIndependent.fintype_card_le_finrank

/-- **Positive bivariate $L^2$ witness ($T = 2$, $q = 2$)**: genuinely correlated regular `MA(1)`
process on `ℤ → Bool`. -/
theorem exists_nontrivial_regular_bivariate_ma1_lp :
    ∃ (X : ℤ → Fin 2 → Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure))),
      IsHilbertStationary X ∧ IsRegularTimeSeries X ∧
        Module.finrank ℂ (innovationSubspace0 X) = 2 ∧
        ⟪X 0 0, X 0 1⟫_ℂ ≠ 0 ∧ ⟪X 1 0, X 0 0⟫_ℂ ≠ 0 :=
  ⟨correlatedBivariateMA1, isHilbertStationary_correlatedBivariateMA1,
    isRegularTimeSeries_correlatedBivariateMA1, finrank_innovationSubspace0_correlatedBivariateMA1,
    by rw [inner_correlatedBivariateMA1_zero_one]; norm_num,
    by rw [inner_correlatedBivariateMA1_one_zero]; norm_num⟩

/-- Nonzero time-constant bivariate ($T = 2$) process on `Bool` in `Lp ℂ 2 fairCoinMeasure`. -/
noncomputable def constBivariateBoolProcess (_ : ℤ) (p : Fin 2) : Lp ℂ 2 fairCoinMeasure :=
  if p = 0 then (memLp_const (1 : ℂ)).toLp _
  else (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun b : Bool ↦ by cases b <;> simp)).toLp
      (fun b : Bool ↦ if b then (1 : ℂ) else -1)

lemma constBivariateBoolProcess_def (t : ℤ) (p : Fin 2) :
    constBivariateBoolProcess t p =
      if p = 0 then (memLp_const (1 : ℂ)).toLp _
      else (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun b : Bool ↦ by cases b <;> simp)).toLp
          (fun b : Bool ↦ if b then (1 : ℂ) else -1) := rfl

/-- `constBivariateBoolProcess` is nonzero in both coordinates at every time. -/
theorem constBivariateBoolProcess_ne_zero (t : ℤ) (p : Fin 2) :
    constBivariateBoolProcess t p ≠ 0 := by
  intro h0
  have hnorm : ‖constBivariateBoolProcess t p‖ ^ 2 = 0 := by
    rw [h0, norm_zero, zero_pow two_ne_zero]
  have hinner : ⟪constBivariateBoolProcess t p, constBivariateBoolProcess t p⟫_ℂ = 1 := by
    rcases p with ⟨_ | _ | _, hp⟩ <;> try omega
    · rw [show (⟨0, hp⟩ : Fin 2) = 0 from rfl, constBivariateBoolProcess_def]
      simp only [↓reduceIte, inner_toLp_eq_integral, map_one, mul_one, integral_const,
        probReal_univ, one_smul]
    · rw [show (⟨1, hp⟩ : Fin 2) = 1 from rfl, constBivariateBoolProcess_def]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, inner_toLp_eq_integral]
      have hsq : (fun b : Bool ↦
          starRingEnd ℂ (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1)) =
          fun _ ↦ (1 : ℂ) := by ext b; cases b <;> norm_num
      rw [hsq, integral_const, probReal_univ, one_smul]
  have h1 : ‖constBivariateBoolProcess t p‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, hinner]; simp
  linarith

/-- `constBivariateBoolProcess` is Hilbert stationary. -/
theorem isHilbertStationary_constBivariateBoolProcess :
    IsHilbertStationary constBivariateBoolProcess := fun _ _ _ _ _ ↦ rfl
/-- `constBivariateBoolProcess` is singular (`IsSingularTimeSeries`). -/
theorem isSingularTimeSeries_constBivariateBoolProcess :
    IsSingularTimeSeries constBivariateBoolProcess := by
  rw [isSingularTimeSeries_iff_forall_closedPastSpanTimeSeries]; intro q
  refine le_antisymm (closedPastSpanTimeSeries_le_closedSpanTimeSeries _ q) ?_
  rw [closedSpanTimeSeries_le_iff (isClosed_closedPastSpanTimeSeries _ q)]
  exact fun t p ↦ mem_closedPastSpanTimeSeries_self constBivariateBoolProcess (t := q) le_rfl p
/-- The regular Wold part of `constBivariateBoolProcess` vanishes identically. -/
theorem regularPart_constBivariateBoolProcess_eq_zero :
    regularPart constBivariateBoolProcess = 0 := by
  ext m p
  have hmem : constBivariateBoolProcess m p ∈ singularSubspace constBivariateBoolProcess :=
    (isSingularTimeSeries_iff.mp isSingularTimeSeries_constBivariateBoolProcess) ▸
      mem_closedSpanTimeSeries_self _ m p
  rw [regularPart_apply, singularPart_apply, Submodule.starProjection_eq_self_iff.mpr hmem,
    sub_self, Pi.zero_apply, Pi.zero_apply]
/-- `constBivariateBoolProcess` is not regular. -/
theorem not_isRegularTimeSeries_constBivariateBoolProcess :
    ¬ IsRegularTimeSeries constBivariateBoolProcess := by
  intro hreg
  have hmem : constBivariateBoolProcess 0 0 ∈ singularSubspace constBivariateBoolProcess :=
    (isSingularTimeSeries_iff.mp isSingularTimeSeries_constBivariateBoolProcess) ▸
      mem_closedSpanTimeSeries_self _ 0 0
  rw [isRegularTimeSeries_iff_singularSubspace_eq_bot.mp hreg, Submodule.mem_bot] at hmem
  exact constBivariateBoolProcess_ne_zero 0 0 hmem
/-- **Negative singular bivariate witness on `Bool` ($T = 2$)**: nonzero stationary singular
process with `regularPart = 0`. -/
theorem exists_nontrivial_singular_bivariate_bool_lp :
    ∃ (X : ℤ → Fin 2 → Lp ℂ 2 fairCoinMeasure),
      X ≠ 0 ∧ IsHilbertStationary X ∧ IsSingularTimeSeries X ∧
        regularPart X = 0 ∧ ¬ IsRegularTimeSeries X :=
  ⟨constBivariateBoolProcess,
    fun h0 ↦ constBivariateBoolProcess_ne_zero 0 0 (congrFun (congrFun h0 0) 0),
    isHilbertStationary_constBivariateBoolProcess, isSingularTimeSeries_constBivariateBoolProcess,
    regularPart_constBivariateBoolProcess_eq_zero,
    not_isRegularTimeSeries_constBivariateBoolProcess⟩
end BivariateWitnesses
end WoldLpBridgeAndWitnesses
end ProbabilityTheory
