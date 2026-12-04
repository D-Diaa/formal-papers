module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Topology.UniformSpace.Dini

/-!
# Idempotent (Maslov) Measures and Max-Plus Analysis on Topological Spaces

This module develops the foundational functional-analytic and order-theoretic theory of idempotent
(Maslov) measures and idempotent probabilities on topological, metric, and compact spaces over the
max-plus semiring $\mathbb{R}_{\max} = \mathbb{R} \cup \{-\infty\}$, modeled canonically by
`WithBot ℝ` with `⊥` for $-\infty$, `max` / `⊔` for $\oplus$, `+` for $\odot$, and `sSup` for
$\bigoplus$, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.continuousConstAdd`: max-plus scalar action $(a \odot f)(x) = a + f(x)$
  on $C(X, \mathbb{R})$.
- `PaperLib.MeasureTheory.IsMaslovMeasure`, `PaperLib.MeasureTheory.IdempotentMeasure`: typeclass
  and bundled max-plus linear functionals $C(X, \mathbb{R}) \to \mathbb{R}$.
- `PaperLib.MeasureTheory.IsIdempotentProb`, `PaperLib.MeasureTheory.IdempotentProb`: normalized
  idempotent measures satisfying $m(0) = 0$.
- `PaperLib.MeasureTheory.diracIdempotentMeasure`, `PaperLib.MeasureTheory.diracIdempotentProb`:
  Dirac idempotent measures and probabilities concentrated at a point.
- `PaperLib.MeasureTheory.expWithBot`, `PaperLib.MeasureTheory.idempotentExpDist`,
  `PaperLib.MeasureTheory.TendstoIdempotentPointwise`: exponential metric on `WithBot ℝ` and
  pointwise convergence in that metric.
- `PaperLib.MeasureTheory.diracDensity`, `PaperLib.MeasureTheory.diracZeroApprox`,
  `PaperLib.MeasureTheory.diracApprox`: max-plus Dirac densities and their monotone continuous
  approximations on pseudometric spaces.
- `PaperLib.MeasureTheory.idempotentSupport`, `PaperLib.MeasureTheory.IsMaslovDensity`,
  `PaperLib.MeasureTheory.IsNormalizedMaslovDensity`: idempotent support and (normalized) Maslov
  densities in $U(X, \mathbb{R}_{\max})$.
- `PaperLib.MeasureTheory.idempotentFunctional`,
  `PaperLib.MeasureTheory.idempotentMeasureOfBounded`,
  `PaperLib.MeasureTheory.idempotentProbOfBounded`,
  `PaperLib.MeasureTheory.maslovMeasureOfDensity`,
  `PaperLib.MeasureTheory.maslovProbOfDensity`: supremal Maslov functionals and induced idempotent
  measures and probabilities on compact spaces.

## Main results

- **Monotonicity, extrema bounds, and sup-norm nonexpansiveness**:
  `PaperLib.MeasureTheory.IdempotentMeasure.monotone`,
  `PaperLib.MeasureTheory.IdempotentMeasure.map_finset_sup'`,
  `PaperLib.MeasureTheory.IdempotentMeasure.sInf_range_le_sub_zero`,
  `PaperLib.MeasureTheory.IdempotentMeasure.sub_zero_le_sSup_range`,
  `PaperLib.MeasureTheory.IdempotentMeasure.abs_sub_le_norm`,
  `PaperLib.MeasureTheory.IdempotentMeasure.lipschitzWith_one`,
  `PaperLib.MeasureTheory.IdempotentMeasure.continuous`,
  `PaperLib.MeasureTheory.IdempotentProb.monotone`,
  `PaperLib.MeasureTheory.IdempotentProb.map_finset_sup'`,
  `PaperLib.MeasureTheory.IdempotentProb.sInf_range_le`,
  `PaperLib.MeasureTheory.IdempotentProb.le_sSup_range`,
  `PaperLib.MeasureTheory.IdempotentProb.abs_sub_le_norm`,
  `PaperLib.MeasureTheory.IdempotentProb.lipschitzWith_one`,
  `PaperLib.MeasureTheory.IdempotentProb.continuous`.
- **Exponential metric properties and Dini's theorem**:
  `PaperLib.MeasureTheory.expWithBot_strictMono`, `PaperLib.MeasureTheory.expWithBot_add`,
  `PaperLib.MeasureTheory.expWithBot_max`,
  `PaperLib.MeasureTheory.tendstoIdempotentPointwise_iff`,
  `PaperLib.MeasureTheory.tendsto_atTop_of_antitone_tendsto_continuous`.
- **Continuous approximation of Dirac densities**:
  `PaperLib.MeasureTheory.antitone_diracApprox`, `PaperLib.MeasureTheory.diracApprox_le`,
  `PaperLib.MeasureTheory.diracDensity_le_diracApprox`,
  `PaperLib.MeasureTheory.diracApprox_eq_of_dist_le`,
  `PaperLib.MeasureTheory.diracApprox_eq_of_two_div_le`,
  `PaperLib.MeasureTheory.tendstoIdempotentPointwise_diracApprox`.
- **Maslov densities and supremal functionals**:
  `PaperLib.MeasureTheory.IsMaslovDensity.upperSemicontinuous`,
  `PaperLib.MeasureTheory.IsMaslovDensity.nonempty_idempotentSupport`,
  `PaperLib.MeasureTheory.IsNormalizedMaslovDensity.isMaslovDensity`,
  `PaperLib.MeasureTheory.IsNormalizedMaslovDensity.sSup_range_eq_zero`,
  `PaperLib.MeasureTheory.upperSemicontinuous_add_continuous_coe`,
  `PaperLib.MeasureTheory.bddAbove_range_withBot_of_upperSemicontinuous`,
  `PaperLib.MeasureTheory.IsMaslovDensity.exists_isMax_add_continuous`,
  `PaperLib.MeasureTheory.idempotentFunctional_ne_bot`,
  `PaperLib.MeasureTheory.coe_idempotentMeasureOfBounded_apply`,
  `PaperLib.MeasureTheory.idempotentSupport_nonempty_of_sSup_eq_zero`,
  `PaperLib.MeasureTheory.coe_idempotentProbOfBounded_apply`,
  `PaperLib.MeasureTheory.coe_maslovMeasureOfDensity_apply`,
  `PaperLib.MeasureTheory.coe_maslovProbOfDensity_apply`,
  `PaperLib.MeasureTheory.maslovProbOfDensity_diracDensity_zero`.

## References

- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis as a tool of control theory and optimal
  synthesis. I*, Functional Analysis and Its Applications (1989), `doi:10.1007/bf01078568`.
- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis and its applications*, Kluwer Academic
  Publishers, Dordrecht (1997), ISBN `0-7923-4500-2`.
- V. P. Maslov and S. N. Samborskiĭ, *Idempotent Analysis*, American Mathematical Society,
  Providence (1992), `doi:10.1090/advsov/013`.
- M. Akian, *Densities of idempotent measures and large deviations*, Transactions of the American
  Mathematical Society (1999), `doi:10.1090/s0002-9947-99-02153-4`.
- G. L. Litvinov, *Maslov dequantization, idempotent and tropical mathematics: A brief
  introduction*, Journal of Mathematical Sciences (2007), `doi:10.1007/s10958-007-0450-5`.
- L. Bazylevych, D. Repovš, and M. Zarichnyi, *Spaces of idempotent measures of compact metric
  spaces*, Topology and its Applications (2009), `doi:10.1016/j.topol.2009.04.040`.

## Tags

idempotent measure, Maslov measure, idempotent probability, max-plus analysis, Maslov density,
upper semicontinuous
-/

public section

open Filter Set Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Max-Plus Continuous Action and Maslov / Idempotent Measures -/

section ContinuousConstAdd

variable {X : Type*} [TopologicalSpace X]

/-- Max-plus scalar action $(a \odot f)(x) = a + f(x)$ of $a \in \mathbb{R}$ on
$f \in C(X, \mathbb{R})$. -/
def continuousConstAdd (a : ℝ) (f : C(X, ℝ)) : C(X, ℝ) :=
  ContinuousMap.const X a + f

/-- Definitional unfolding of `PaperLib.MeasureTheory.continuousConstAdd`. -/
lemma continuousConstAdd_def (a : ℝ) (f : C(X, ℝ)) :
    continuousConstAdd a f = ContinuousMap.const X a + f := by rfl

@[simp, grind =]
lemma continuousConstAdd_apply (a : ℝ) (f : C(X, ℝ)) (x : X) :
    continuousConstAdd a f x = a + f x := by rfl

@[simp]
lemma continuousConstAdd_zero (f : C(X, ℝ)) : continuousConstAdd 0 f = f := by ext x; simp

@[simp]
lemma continuousConstAdd_zero_right (a : ℝ) :
    continuousConstAdd a (0 : C(X, ℝ)) = ContinuousMap.const X a := by ext x; simp

/-- Associativity of the max-plus scalar action on $C(X, \mathbb{R})$. -/
lemma continuousConstAdd_add (a b : ℝ) (f : C(X, ℝ)) :
    continuousConstAdd (a + b) f = continuousConstAdd a (continuousConstAdd b f) := by
  ext x; simp [add_assoc]

/-- Distributivity of `continuousConstAdd` over pointwise binary suprema in $C(X, \mathbb{R})$. -/
lemma continuousConstAdd_sup (a : ℝ) (f g : C(X, ℝ)) :
    continuousConstAdd a (f ⊔ g) = continuousConstAdd a f ⊔ continuousConstAdd a g := by
  ext x; simp [add_max]

end ContinuousConstAdd

section IdempotentMeasureClass

variable {X : Type*} [TopologicalSpace X]

/-- Typeclass characterizing an idempotent (Maslov) measure on a topological space $X$: a
max-plus linear functional $m : C(X, \mathbb{R}) \to \mathbb{R}$ satisfying max-plus homogeneity
$m(a \odot f) = a + m(f)$ and max-plus additivity $m(f \oplus g) = \max(m(f), m(g))$. -/
class IsMaslovMeasure (m : C(X, ℝ) → ℝ) : Prop where
  /-- Max-plus homogeneity under additive constant shifts. -/
  map_const_add : ∀ (a : ℝ) (f : C(X, ℝ)), m (continuousConstAdd a f) = a + m f
  /-- Preservation of pointwise binary suprema. -/
  map_sup : ∀ f g : C(X, ℝ), m (f ⊔ g) = max (m f) (m g)

@[grind =]
lemma isMaslovMeasure_iff {m : C(X, ℝ) → ℝ} :
    IsMaslovMeasure m ↔
      (∀ (a : ℝ) (f : C(X, ℝ)), m (continuousConstAdd a f) = a + m f) ∧
      (∀ f g : C(X, ℝ), m (f ⊔ g) = max (m f) (m g)) :=
  ⟨fun h ↦ ⟨h.map_const_add, h.map_sup⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Typeclass characterizing an idempotent (Maslov) probability on $X$: an idempotent measure
$m : C(X, \mathbb{R}) \to \mathbb{R}$ normalized by $m(0) = 0$. -/
class IsIdempotentProb (m : C(X, ℝ) → ℝ) : Prop extends IsMaslovMeasure m where
  /-- Normalization on the zero function (the max-plus multiplicative unit). -/
  map_zero : m 0 = 0

@[grind =]
lemma isIdempotentProb_iff {m : C(X, ℝ) → ℝ} :
    IsIdempotentProb m ↔ IsMaslovMeasure m ∧ m 0 = 0 :=
  ⟨fun h ↦ ⟨h.toIsMaslovMeasure, h.map_zero⟩, fun ⟨h₁, h₂⟩ ↦ { __ := h₁, map_zero := h₂ }⟩

end IdempotentMeasureClass

section IdempotentMeasureStructs

/-- Bundled idempotent (Maslov) measure on a topological space $X$: a max-plus linear functional
$C(X, \mathbb{R}) \to \mathbb{R}$. -/
structure IdempotentMeasure (X : Type*) [TopologicalSpace X] where
  /-- Underlying functional $C(X, \mathbb{R}) \to \mathbb{R}$. -/
  toFun : C(X, ℝ) → ℝ
  /-- Max-plus homogeneity: $m(a \odot f) = a + m(f)$. -/
  map_const_add' : ∀ (a : ℝ) (f : C(X, ℝ)), toFun (continuousConstAdd a f) = a + toFun f
  /-- Max-plus additivity: $m(f \oplus g) = \max(m(f), m(g))$. -/
  map_sup' : ∀ f g : C(X, ℝ), toFun (f ⊔ g) = max (toFun f) (toFun g)

/-- Bundled idempotent (Maslov) probability on a topological space $X$: an idempotent measure
normalized by $\mu(0) = 0$. -/
structure IdempotentProb (X : Type*) [TopologicalSpace X] extends IdempotentMeasure X where
  /-- Normalization $\mu(0) = 0$. -/
  map_zero' : toFun 0 = 0

end IdempotentMeasureStructs

namespace IdempotentMeasure

section BasicAPI

variable {X : Type*} [TopologicalSpace X]

/-- Function-like coercion instance for `IdempotentMeasure`. -/
instance instFunLike : FunLike (IdempotentMeasure X) C(X, ℝ) ℝ where
  coe := IdempotentMeasure.toFun
  coe_injective m₁ m₂ h := by cases m₁; cases m₂; congr

@[simp, grind =]
lemma toFun_eq_coe (m : IdempotentMeasure X) : m.toFun = ⇑m := rfl

@[simp, grind =]
lemma coe_mk (f : C(X, ℝ) → ℝ)
    (hadd : ∀ (a : ℝ) (g : C(X, ℝ)), f (continuousConstAdd a g) = a + f g)
    (hsup : ∀ g₁ g₂ : C(X, ℝ), f (g₁ ⊔ g₂) = max (f g₁) (f g₂)) :
    ⇑(⟨f, hadd, hsup⟩ : IdempotentMeasure X) = f := rfl

/-- Two idempotent measures are equal if and only if they agree on every continuous function. -/
@[ext]
lemma ext {m₁ m₂ : IdempotentMeasure X} (h : ∀ f : C(X, ℝ), m₁ f = m₂ f) : m₁ = m₂ :=
  DFunLike.ext m₁ m₂ h

/-- Every bundled `IdempotentMeasure` satisfies `IsMaslovMeasure`. -/
instance instIsMaslovMeasure (m : IdempotentMeasure X) :
    IsMaslovMeasure (m : C(X, ℝ) → ℝ) where
  map_const_add := m.map_const_add'
  map_sup := m.map_sup'

@[simp, grind =]
lemma map_const_add (m : IdempotentMeasure X) (a : ℝ) (f : C(X, ℝ)) :
    m (continuousConstAdd a f) = a + m f := m.map_const_add' a f

@[simp, grind =]
lemma map_sup (m : IdempotentMeasure X) (f g : C(X, ℝ)) :
    m (f ⊔ g) = max (m f) (m g) := m.map_sup' f g

/-- Evaluation of an `IdempotentMeasure` on a constant function $c_X$ equals $c + m(0)$. -/
lemma map_const (m : IdempotentMeasure X) (c : ℝ) :
    m (ContinuousMap.const X c) = c + m 0 := by
  rw [← continuousConstAdd_zero_right c, m.map_const_add]

/-- No idempotent measure exists on an empty topological space, since $1_X = 0_X$ in
$C(X, \mathbb{R})$ would force $1 + m(0) = m(0)$. -/
instance instIsEmptyOfIsEmpty [IsEmpty X] : IsEmpty (IdempotentMeasure X) where
  false m := by
    have h10 : ContinuousMap.const X (1 : ℝ) = 0 := Subsingleton.elim _ _
    have hval : m (ContinuousMap.const X (1 : ℝ)) = m 0 := congrArg m h10
    rw [m.map_const] at hval
    linarith

/-- The existence of an idempotent measure on $X$ implies that $X$ is nonempty. -/
lemma nonempty (m : IdempotentMeasure X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact IsEmpty.false m

end BasicAPI

/-! ### Section 2: Monotonicity, Bounds, and Sup-Norm Nonexpansiveness -/

section OrderAndLipschitz

variable {X : Type*} [TopologicalSpace X]

/-- Every idempotent measure is order-preserving on $C(X, \mathbb{R})$. -/
theorem monotone (m : IdempotentMeasure X) : Monotone m := by
  intro f g hfg
  have hsup : f ⊔ g = g := sup_eq_right.mpr hfg
  calc
    m f ≤ max (m f) (m g) := le_max_left _ _
    _ = m (f ⊔ g) := (m.map_sup f g).symm
    _ = m g := by rw [hsup]

/-- Every idempotent measure preserves nonempty finite pointwise suprema. -/
theorem map_finset_sup' (m : IdempotentMeasure X) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (φ : ι → C(X, ℝ)) :
    m (s.sup' hs φ) = s.sup' hs (fun i ↦ m (φ i)) :=
  Finset.apply_sup'_eq_sup'_comp hs (fun f : C(X, ℝ) ↦ m f) m.map_sup

/-- Lower bound $\inf_{x \in X} f(x) \le m(f) - m(0)$ for an idempotent measure on a nonempty
compact space. -/
theorem sInf_range_le_sub_zero [CompactSpace X] [Nonempty X]
    (m : IdempotentMeasure X) (f : C(X, ℝ)) :
    sInf (Set.range f) ≤ m f - m 0 := by
  obtain ⟨x₀, hx₀⟩ := (isCompact_range f.continuous).sInf_mem (Set.range_nonempty f)
  have hle : ContinuousMap.const X (f x₀) ≤ f := fun x ↦ by
    change f x₀ ≤ f x
    rw [hx₀]
    exact csInf_le (isCompact_range f.continuous).bddBelow (Set.mem_range_self x)
  have hm := m.monotone hle
  rw [m.map_const, hx₀] at hm
  linarith

/-- Upper bound $m(f) - m(0) \le \sup_{x \in X} f(x)$ for an idempotent measure on a nonempty
compact space. -/
theorem sub_zero_le_sSup_range [CompactSpace X] [Nonempty X]
    (m : IdempotentMeasure X) (f : C(X, ℝ)) :
    m f - m 0 ≤ sSup (Set.range f) := by
  obtain ⟨x₀, hx₀⟩ := (isCompact_range f.continuous).sSup_mem (Set.range_nonempty f)
  have hle : f ≤ ContinuousMap.const X (f x₀) := fun x ↦ by
    change f x ≤ f x₀
    rw [hx₀]
    exact le_csSup (isCompact_range f.continuous).bddAbove (Set.mem_range_self x)
  have hm := m.monotone hle
  rw [m.map_const, hx₀] at hm
  linarith

/-- Every idempotent measure on a compact space is nonexpansive with respect to the supremum norm
on $C(X, \mathbb{R})$: $|m(f) - m(g)| \le \|f - g\|$. -/
theorem abs_sub_le_norm [CompactSpace X] (m : IdempotentMeasure X) (f g : C(X, ℝ)) :
    |m f - m g| ≤ ‖f - g‖ := by
  have hbound : ∀ u v : C(X, ℝ), m u - m v ≤ ‖u - v‖ := by
    intro u v
    have hle : u ≤ continuousConstAdd ‖u - v‖ v := fun x ↦ by
      change u x ≤ continuousConstAdd ‖u - v‖ v x
      rw [continuousConstAdd_apply]
      have hx : (u - v) x ≤ ‖u - v‖ := ContinuousMap.apply_le_norm (u - v) x
      rw [ContinuousMap.sub_apply] at hx
      linarith
    have hm := m.monotone hle
    rw [m.map_const_add] at hm
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hbound f g, by simpa [norm_sub_rev] using hbound g f⟩

/-- Every idempotent measure on a compact space is $1$-Lipschitz with respect to the supremum
metric on $C(X, \mathbb{R})$. -/
theorem lipschitzWith_one [CompactSpace X] (m : IdempotentMeasure X) :
    LipschitzWith 1 (m : C(X, ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using m.abs_sub_le_norm f g

/-- Every idempotent measure on a compact space is continuous on $C(X, \mathbb{R})$. -/
@[continuity, fun_prop]
theorem continuous [CompactSpace X] (m : IdempotentMeasure X) :
    Continuous (m : C(X, ℝ) → ℝ) :=
  m.lipschitzWith_one.continuous

end OrderAndLipschitz

end IdempotentMeasure

namespace IdempotentProb

section BasicAPI

variable {X : Type*} [TopologicalSpace X]

/-- Function-like coercion instance for `IdempotentProb`. -/
instance instFunLike : FunLike (IdempotentProb X) C(X, ℝ) ℝ where
  coe μ := μ.toFun
  coe_injective μ₁ μ₂ h := by
    cases μ₁ with | mk m₁ h₁ =>
    cases μ₂ with | mk m₂ h₂ =>
    congr
    exact DFunLike.coe_injective h

@[simp]
lemma coe_toIdempotentMeasure (μ : IdempotentProb X) :
    ⇑μ.toIdempotentMeasure = (μ : C(X, ℝ) → ℝ) := rfl

@[grind =]
lemma toIdempotentMeasure_apply (μ : IdempotentProb X) (f : C(X, ℝ)) :
    μ.toIdempotentMeasure f = μ f := rfl

/-- Two idempotent probabilities are equal if and only if they agree on every continuous map. -/
@[ext]
lemma ext {μ₁ μ₂ : IdempotentProb X} (h : ∀ f : C(X, ℝ), μ₁ f = μ₂ f) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

/-- The forgetful projection from `IdempotentProb X` to `IdempotentMeasure X` is injective. -/
lemma toIdempotentMeasure_injective :
    Function.Injective (IdempotentProb.toIdempotentMeasure (X := X)) := by
  intro μ₁ μ₂ h
  ext f
  exact DFunLike.congr_fun h f

@[simp, grind =]
lemma coe_mk (m : IdempotentMeasure X) (h₀ : m 0 = 0) :
    ⇑(⟨m, h₀⟩ : IdempotentProb X) = ⇑m := rfl

/-- Every bundled `IdempotentProb` satisfies `IsIdempotentProb`. -/
instance instIsIdempotentProb (μ : IdempotentProb X) :
    IsIdempotentProb (μ : C(X, ℝ) → ℝ) where
  map_const_add := μ.toIdempotentMeasure.map_const_add
  map_sup := μ.toIdempotentMeasure.map_sup
  map_zero := μ.map_zero'

@[simp, grind =]
lemma map_zero (μ : IdempotentProb X) : μ 0 = 0 := μ.map_zero'

@[simp, grind =]
lemma map_const_add (μ : IdempotentProb X) (a : ℝ) (f : C(X, ℝ)) :
    μ (continuousConstAdd a f) = a + μ f := μ.toIdempotentMeasure.map_const_add a f

@[simp, grind =]
lemma map_sup (μ : IdempotentProb X) (f g : C(X, ℝ)) :
    μ (f ⊔ g) = max (μ f) (μ g) := μ.toIdempotentMeasure.map_sup f g

@[simp, grind =]
lemma map_const (μ : IdempotentProb X) (c : ℝ) :
    μ (ContinuousMap.const X c) = c := by
  simpa [μ.map_zero] using μ.toIdempotentMeasure.map_const c

/-- No idempotent probability exists on an empty topological space. -/
instance instIsEmptyOfIsEmpty [IsEmpty X] : IsEmpty (IdempotentProb X) where
  false μ := IsEmpty.false μ.toIdempotentMeasure

/-- The existence of an idempotent probability on $X$ implies that $X$ is nonempty. -/
lemma nonempty (μ : IdempotentProb X) : Nonempty X := μ.toIdempotentMeasure.nonempty

/-- Every idempotent probability is order-preserving on $C(X, \mathbb{R})$. -/
theorem monotone (μ : IdempotentProb X) : Monotone μ := μ.toIdempotentMeasure.monotone

/-- Every idempotent probability preserves nonempty finite pointwise suprema. -/
theorem map_finset_sup' (μ : IdempotentProb X) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (φ : ι → C(X, ℝ)) :
    μ (s.sup' hs φ) = s.sup' hs (fun i ↦ μ (φ i)) :=
  μ.toIdempotentMeasure.map_finset_sup' hs φ

/-- Lower bound $\inf_{x \in X} f(x) \le \mu(f)$ for an idempotent probability on a nonempty
compact space. -/
theorem sInf_range_le [CompactSpace X] [Nonempty X] (μ : IdempotentProb X) (f : C(X, ℝ)) :
    sInf (Set.range f) ≤ μ f := by
  simpa [μ.map_zero] using μ.toIdempotentMeasure.sInf_range_le_sub_zero f

/-- Upper bound $\mu(f) \le \sup_{x \in X} f(x)$ for an idempotent probability on a nonempty
compact space. -/
theorem le_sSup_range [CompactSpace X] [Nonempty X] (μ : IdempotentProb X) (f : C(X, ℝ)) :
    μ f ≤ sSup (Set.range f) := by
  simpa [μ.map_zero] using μ.toIdempotentMeasure.sub_zero_le_sSup_range f

/-- Sup-norm nonexpansiveness $|\mu(f) - \mu(g)| \le \|f - g\|$ of an idempotent probability on a
compact space. -/
theorem abs_sub_le_norm [CompactSpace X] (μ : IdempotentProb X) (f g : C(X, ℝ)) :
    |μ f - μ g| ≤ ‖f - g‖ :=
  μ.toIdempotentMeasure.abs_sub_le_norm f g

/-- Every idempotent probability on a compact space is $1$-Lipschitz in the supremum metric. -/
theorem lipschitzWith_one [CompactSpace X] (μ : IdempotentProb X) :
    LipschitzWith 1 (μ : C(X, ℝ) → ℝ) :=
  μ.toIdempotentMeasure.lipschitzWith_one

/-- Every idempotent probability on a compact space is continuous on $C(X, \mathbb{R})$. -/
@[continuity, fun_prop]
theorem continuous [CompactSpace X] (μ : IdempotentProb X) :
    Continuous (μ : C(X, ℝ) → ℝ) :=
  μ.toIdempotentMeasure.continuous

end BasicAPI

end IdempotentProb

section DiracMeasuresAndWitnesses

/-- The Dirac idempotent measure $\delta_x : C(X, \mathbb{R}) \to \mathbb{R}$ concentrated at
$x \in X$, given by $\delta_x(f) = f(x)$. -/
def diracIdempotentMeasure {X : Type*} [TopologicalSpace X] (x : X) : IdempotentMeasure X where
  toFun f := f x
  map_const_add' _ _ := rfl
  map_sup' _ _ := rfl

lemma diracIdempotentMeasure_def {X : Type*} [TopologicalSpace X] (x : X) :
    diracIdempotentMeasure x =
      ⟨fun f ↦ f x, fun a f ↦ continuousConstAdd_apply a f x, fun _ _ ↦ rfl⟩ := by
  rfl

@[simp, grind =]
lemma diracIdempotentMeasure_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℝ)) :
    diracIdempotentMeasure x f = f x := by rfl

/-- The Dirac idempotent probability $\delta_x \in I(X)$ concentrated at $x \in X$. -/
def diracIdempotentProb {X : Type*} [TopologicalSpace X] (x : X) : IdempotentProb X where
  toIdempotentMeasure := diracIdempotentMeasure x
  map_zero' := diracIdempotentMeasure_apply x 0

lemma diracIdempotentProb_def {X : Type*} [TopologicalSpace X] (x : X) :
    diracIdempotentProb x = ⟨diracIdempotentMeasure x, diracIdempotentMeasure_apply x 0⟩ := by
  rfl

@[simp, grind =]
lemma toIdempotentMeasure_diracIdempotentProb {X : Type*} [TopologicalSpace X] (x : X) :
    (diracIdempotentProb x).toIdempotentMeasure = diracIdempotentMeasure x := by rfl

@[simp, grind =]
lemma diracIdempotentProb_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℝ)) :
    diracIdempotentProb x f = f x := by rfl

/-- The space of idempotent probabilities on the compact unit interval $[0, 1]$ is nontrivial,
witnessed by $\delta_0 \ne \delta_1$. -/
theorem nontrivial_idempotentProb_Icc :
    Nontrivial (IdempotentProb (Set.Icc (0 : ℝ) 1)) := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  refine ⟨⟨diracIdempotentProb x₀, diracIdempotentProb x₁, fun h ↦ ?_⟩⟩
  have hval := DFunLike.congr_fun h (ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (.id ℝ))
  simp only [diracIdempotentProb_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply, x₀, x₁] at hval
  exact zero_ne_one hval

/-- The space of idempotent measures on $[0, 1]$ is nontrivial. -/
theorem nontrivial_idempotentMeasure_Icc :
    Nontrivial (IdempotentMeasure (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨μ₁, μ₂, hne⟩ := nontrivial_idempotentProb_Icc
  exact ⟨⟨μ₁.toIdempotentMeasure, μ₂.toIdempotentMeasure,
    fun h ↦ hne (IdempotentProb.toIdempotentMeasure_injective h)⟩⟩

/-- The identically zero functional on $C([0, 1], \mathbb{R})$ fails `IsMaslovMeasure`
because it violates max-plus homogeneity under constant shifts. -/
theorem not_isMaslovMeasure_const_zero :
    ¬ IsMaslovMeasure (fun _ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (0 : ℝ)) := by
  intro h
  have h1 := h.map_const_add 1 0
  norm_num at h1

/-- On the two-point compact space `Bool`, the minimum functional $f \mapsto \min(f(\mathrm{false}),
f(\mathrm{true}))$ satisfies $m(a \odot f) = a + m(f)$ and $m(0) = 0$ yet fails max-plus
additivity `IsMaslovMeasure`. -/
theorem not_isMaslovMeasure_bool_min :
    ¬ IsMaslovMeasure (fun f : C(Bool, ℝ) ↦ min (f false) (f true)) := by
  intro h
  let f : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  let g : C(Bool, ℝ) := ⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
  have hsup := h.map_sup f g
  have hf : min (f false) (f true) = 0 := by simp [f]
  have hg : min (g false) (g true) = 0 := by simp [g]
  have hfg : min ((f ⊔ g) false) ((f ⊔ g) true) = 1 := by simp [f, g]
  rw [hf, hg, hfg] at hsup
  norm_num at hsup

end DiracMeasuresAndWitnesses

/-! ### Section 3: Exponential Metric on `WithBot ℝ`, Pointwise Convergence, and Dini's Theorem -/

section ExpWithBotAndDini

/-- Extension of the real exponential to $\mathbb{R}_{\max} = \text{`WithBot ℝ`}$, mapping
$\bot = -\infty \mapsto 0$ and $(r : \mathbb{R}) \mapsto e^r$. -/
noncomputable def expWithBot (a : WithBot ℝ) : ℝ :=
  match a with
  | ⊥ => 0
  | (r : ℝ) => Real.exp r

lemma expWithBot_def (a : WithBot ℝ) :
    expWithBot a = match a with | ⊥ => 0 | (r : ℝ) => Real.exp r := by rfl

@[simp, grind =] lemma expWithBot_bot : expWithBot ⊥ = 0 := by rfl

@[simp, grind =] lemma expWithBot_coe (r : ℝ) : expWithBot (r : WithBot ℝ) = Real.exp r := by rfl

@[simp, grind =]
lemma expWithBot_zero : expWithBot 0 = 1 := by
  rw [← WithBot.coe_zero, expWithBot_coe, Real.exp_zero]

/-- Nonnegativity of `expWithBot` on `WithBot ℝ`. -/
lemma expWithBot_nonneg (a : WithBot ℝ) : 0 ≤ expWithBot a := by
  cases a with
  | bot => simp
  | coe r => exact (Real.exp_pos r).le

@[simp, grind =]
lemma expWithBot_eq_zero_iff {a : WithBot ℝ} : expWithBot a = 0 ↔ a = ⊥ := by
  cases a with
  | bot => simp
  | coe r => simp [(Real.exp_pos r).ne']

@[simp, grind =]
lemma expWithBot_pos_iff {a : WithBot ℝ} : 0 < expWithBot a ↔ a ≠ ⊥ := by
  cases a with
  | bot => simp
  | coe r => simp [Real.exp_pos r]

/-- Strict monotonicity of `expWithBot` from `WithBot ℝ` to `ℝ`. -/
theorem expWithBot_strictMono : StrictMono expWithBot := by
  intro a b hab
  cases a with
  | bot =>
    cases b with
    | bot => exact (lt_irrefl _ hab).elim
    | coe s => simp [Real.exp_pos s]
  | coe r =>
    cases b with
    | bot => exact (not_lt_bot hab).elim
    | coe s =>
      simp only [expWithBot_coe, WithBot.coe_lt_coe] at hab ⊢
      exact Real.exp_strictMono hab

/-- Monotonicity of `expWithBot` on `WithBot ℝ`. -/
theorem expWithBot_mono : Monotone expWithBot := expWithBot_strictMono.monotone

/-- Injectivity of `expWithBot` on `WithBot ℝ`. -/
theorem expWithBot_injective : Function.Injective expWithBot := expWithBot_strictMono.injective

/-- `expWithBot` converts max-plus multiplication $+$ into real multiplication $*$. -/
@[simp]
theorem expWithBot_add (a b : WithBot ℝ) :
    expWithBot (a + b) = expWithBot a * expWithBot b := by
  cases a <;> cases b <;> simp [← WithBot.coe_add, Real.exp_add]

/-- `expWithBot` preserves binary maxima ($\oplus$). -/
@[simp]
theorem expWithBot_max (a b : WithBot ℝ) :
    expWithBot (max a b) = max (expWithBot a) (expWithBot b) :=
  expWithBot_mono.map_max

@[simp, grind =]
lemma expWithBot_le_one_iff {a : WithBot ℝ} : expWithBot a ≤ 1 ↔ a ≤ 0 := by
  rw [← expWithBot_zero]; exact expWithBot_strictMono.le_iff_le

@[simp, grind =]
lemma expWithBot_eq_one_iff {a : WithBot ℝ} : expWithBot a = 1 ↔ a = 0 := by
  rw [← expWithBot_zero]; exact expWithBot_injective.eq_iff

/-- Exponential distance $\rho(a, b) = |\exp(a) - \exp(b)|$ on $\mathbb{R}_{\max} =
\text{`WithBot ℝ`}$. -/
noncomputable def idempotentExpDist (a b : WithBot ℝ) : ℝ :=
  |expWithBot a - expWithBot b|

lemma idempotentExpDist_def (a b : WithBot ℝ) :
    idempotentExpDist a b = |expWithBot a - expWithBot b| := by rfl

@[simp, grind =]
lemma idempotentExpDist_self (a : WithBot ℝ) : idempotentExpDist a a = 0 := by
  simp [idempotentExpDist]

/-- Symmetry $\rho(a, b) = \rho(b, a)$ of `idempotentExpDist`. -/
lemma idempotentExpDist_comm (a b : WithBot ℝ) :
    idempotentExpDist a b = idempotentExpDist b a := abs_sub_comm _ _

/-- Nonnegativity $0 \le \rho(a, b)$ of `idempotentExpDist`. -/
lemma idempotentExpDist_nonneg (a b : WithBot ℝ) : 0 ≤ idempotentExpDist a b := abs_nonneg _

@[simp, grind =]
lemma idempotentExpDist_eq_zero_iff {a b : WithBot ℝ} :
    idempotentExpDist a b = 0 ↔ a = b := by
  rw [idempotentExpDist, abs_eq_zero, sub_eq_zero, expWithBot_injective.eq_iff]

/-- Triangle inequality $\rho(a, c) \le \rho(a, b) + \rho(b, c)$ for `idempotentExpDist`. -/
lemma idempotentExpDist_triangle (a b c : WithBot ℝ) :
    idempotentExpDist a c ≤ idempotentExpDist a b + idempotentExpDist b c :=
  abs_sub_le (expWithBot a) (expWithBot b) (expWithBot c)

/-- Pointwise convergence of a sequence of continuous real-valued functions
$f_n \in C(X, \mathbb{R})$ to a function $g : X \to \mathbb{R}_{\max}$ with respect to the
exponential metric $\rho$: $\lim_{n \to \infty} \rho(f_n(x), g(x)) = 0$ for every $x \in X$. -/
def TendstoIdempotentPointwise {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(X, ℝ)) (g : X → WithBot ℝ) : Prop :=
  ∀ x, Tendsto (fun n ↦ idempotentExpDist (f n x) (g x)) atTop (𝓝 0)

lemma tendstoIdempotentPointwise_def {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(X, ℝ)) (g : X → WithBot ℝ) :
    TendstoIdempotentPointwise f g =
      ∀ x, Tendsto (fun n ↦ idempotentExpDist (f n x) (g x)) atTop (𝓝 0) := by rfl

/-- Pointwise convergence in the exponential metric on $\mathbb{R}_{\max}$ is equivalent to
ordinary real convergence $f_n(x) \to r$ at points where $g(x) = r \in \mathbb{R}$ together with
divergence $f_n(x) \to -\infty$ (`Filter.atBot`) at points where $g(x) = \bot$. -/
theorem tendstoIdempotentPointwise_iff {X : Type*} [TopologicalSpace X]
    {f : ℕ → C(X, ℝ)} {g : X → WithBot ℝ} :
    TendstoIdempotentPointwise f g ↔
      (∀ (x : X) (r : ℝ), g x = r → Tendsto (fun n ↦ f n x) atTop (𝓝 r)) ∧
      (∀ x : X, g x = ⊥ → Tendsto (fun n ↦ f n x) atTop atBot) := by
  have hdist : ∀ x : X,
      Tendsto (fun n ↦ idempotentExpDist (f n x) (g x)) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ Real.exp (f n x)) atTop (𝓝 (expWithBot (g x))) := by
    intro x
    simpa [idempotentExpDist, Real.dist_eq] using
      (tendsto_iff_dist_tendsto_zero (f := fun n ↦ Real.exp (f n x))
        (a := expWithBot (g x))).symm
  constructor
  · intro h
    refine ⟨fun x r hgx ↦ ?_, fun x hgx ↦ ?_⟩
    · have hexp : Tendsto (fun n ↦ Real.exp (f n x)) atTop (𝓝 (Real.exp r)) := by
        simpa [hgx] using (hdist x).mp (h x)
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [hexp.eventually (Ioi_mem_nhds (Real.exp_lt_exp.mpr ha))] with n hn
        exact Real.exp_lt_exp.mp hn
      · filter_upwards [hexp.eventually (Iio_mem_nhds (Real.exp_lt_exp.mpr hb))] with n hn
        exact Real.exp_lt_exp.mp hn
    · have hexp : Tendsto (fun n ↦ Real.exp (f n x)) atTop (𝓝 0) := by
        simpa [hgx] using (hdist x).mp (h x)
      rw [tendsto_atBot]
      intro B
      filter_upwards [hexp.eventually (Iio_mem_nhds (Real.exp_pos B))] with n hn
      exact (Real.exp_lt_exp.mp hn).le
  · rintro ⟨hreal, hbot⟩ x
    rw [hdist x]
    cases hgx : g x with
    | bot =>
      rw [expWithBot_bot]
      exact Real.tendsto_exp_atBot.comp (hbot x hgx)
    | coe r =>
      rw [expWithBot_coe]
      exact (Real.continuous_exp.tendsto r).comp (hreal x r hgx)

/-- **Dini's theorem** for antitone sequences in $C(X, \mathbb{R})$ on a compact space: if
$f : \mathbb{N} \to C(X, \mathbb{R})$ is antitone and converges pointwise to
$g \in C(X, \mathbb{R})$, then $f_n \to g$ uniformly (in the topology of $C(X, \mathbb{R})$). -/
theorem tendsto_atTop_of_antitone_tendsto_continuous
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hf : Antitone f)
    (hfg : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  have hunif : TendstoUniformly (fun n x ↦ f n x) g atTop :=
    Antitone.tendstoUniformly_of_forall_tendsto (fun n ↦ (f n).continuous)
      (fun m n hmn x ↦ hf hmn x) g.continuous hfg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  simpa [dist_comm] using hN n hn x

end ExpWithBotAndDini

/-! ### Section 4: Dirac Functions and Monotone Continuous Approximations -/

section DiracApprox

/-- Max-plus Dirac density $g^a_x : X \to \mathbb{R}_{\max}$ taking value $a$ at $y = x$ and
$\bot = -\infty$ for $y \ne x$. -/
noncomputable def diracDensity {X : Type*} (a : ℝ) (x : X) (y : X) : WithBot ℝ := by
  classical
  exact if y = x then (a : WithBot ℝ) else ⊥

/-- Evaluation of `diracDensity a x` at $y = x$ yields $a$. -/
@[simp, grind =]
lemma diracDensity_self {X : Type*} (a : ℝ) (x : X) :
    diracDensity a x x = (a : WithBot ℝ) := by simp [diracDensity]

/-- Evaluation of `diracDensity a x` away from $x$ yields $\bot = -\infty$. -/
@[grind =]
lemma diracDensity_of_ne {X : Type*} (a : ℝ) {x y : X} (hy : y ≠ x) :
    diracDensity a x y = ⊥ := by simp [diracDensity, hy]

/-- Max-plus homogeneity of `diracDensity`: $g^a_x(y) = a \odot g^0_x(y)$. -/
lemma diracDensity_eq_add_zero {X : Type*} (a : ℝ) (x y : X) :
    diracDensity a x y = (a : WithBot ℝ) + diracDensity 0 x y := by
  classical
  by_cases h : y = x
  · subst h; simp
  · simp [diracDensity_of_ne _ h]

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Standard continuous approximation of the normalized Dirac density $g^0_x$ at level $n \in
\mathbb{N}$, equal to $0$ on $\{y \mid d(y, x) \le \frac{1}{n+1}\}$, equal to $-(n+1)$ on
$\{y \mid d(y, x) \ge \frac{2}{n+1}\}$, and affine in $d(y, x)$ in between. -/
noncomputable def diracZeroApprox (x : X) (n : ℕ) : C(X, ℝ) where
  toFun y :=
    max (-(n + 1 : ℝ)) (min 0 (-(n + 1 : ℝ) ^ 2 * (dist y x - 1 / (n + 1 : ℝ))))
  continuous_toFun := by
    refine continuous_const.max (continuous_const.min ?_)
    exact continuous_const.mul ((continuous_id.dist continuous_const).sub continuous_const)

@[simp, grind =]
lemma diracZeroApprox_apply (x : X) (n : ℕ) (y : X) :
    diracZeroApprox x n y =
      max (-(n + 1 : ℝ)) (min 0 (-(n + 1 : ℝ) ^ 2 * (dist y x - 1 / (n + 1 : ℝ)))) := by rfl

/-- Standard continuous approximation $f_n = a \odot \varphi_n \in C(X, \mathbb{R})$ of the
max-plus Dirac density $g^a_x$. -/
noncomputable def diracApprox (a : ℝ) (x : X) (n : ℕ) : C(X, ℝ) :=
  continuousConstAdd a (diracZeroApprox x n)

lemma diracApprox_def (a : ℝ) (x : X) (n : ℕ) :
    diracApprox a x n = continuousConstAdd a (diracZeroApprox x n) := by rfl

@[simp, grind =]
lemma diracApprox_apply (a : ℝ) (x : X) (n : ℕ) (y : X) :
    diracApprox a x n y = a + diracZeroApprox x n y := by rfl

/-- For every $a \in \mathbb{R}$ and $x \in X$, `diracApprox a x n` is bounded above by $a$. -/
theorem diracApprox_le (a : ℝ) (x : X) (n : ℕ) (y : X) :
    diracApprox a x n y ≤ a := by
  have h0 : diracZeroApprox x n y ≤ 0 := by
    rw [diracZeroApprox_apply]
    exact max_le (by linarith) (min_le_left _ _)
  linarith [diracApprox_apply a x n y]

/-- On the closed ball $d(y, x) \le \frac{1}{n + 1}$, `diracApprox a x n y` equals $a$. -/
theorem diracApprox_eq_of_dist_le (a : ℝ) {x y : X} {n : ℕ}
    (hd : dist y x ≤ 1 / (n + 1 : ℝ)) :
    diracApprox a x n y = a := by
  have hnonneg : 0 ≤ -(n + 1 : ℝ) ^ 2 * (dist y x - 1 / (n + 1 : ℝ)) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (sub_nonpos.mpr hd)
  have hmin : min 0 (-(n + 1 : ℝ) ^ 2 * (dist y x - 1 / (n + 1 : ℝ))) = 0 :=
    min_eq_left hnonneg
  have hmax : max (-(n + 1 : ℝ)) (0 : ℝ) = 0 :=
    max_eq_right (by linarith : -(n + 1 : ℝ) ≤ 0)
  rw [diracApprox_apply, diracZeroApprox_apply, hmin, hmax, add_zero]

/-- Evaluating `diracApprox a x n` at its center point `x` yields `a`. -/
lemma diracApprox_self (a : ℝ) (x : X) (n : ℕ) : diracApprox a x n x = a :=
  diracApprox_eq_of_dist_le a (by rw [dist_self]; positivity)

/-- Outside the ball of radius $\frac{2}{n + 1}$, `diracApprox a x n y` equals $a - (n + 1)$. -/
theorem diracApprox_eq_of_two_div_le (a : ℝ) {x y : X} {n : ℕ}
    (hd : 2 / (n + 1 : ℝ) ≤ dist y x) :
    diracApprox a x n y = a - (n + 1 : ℝ) := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hdN : 2 / N ≤ dist y x := hd
  have hsub : 1 / N ≤ dist y x - 1 / N := by
    have h2 : 2 * (1 / N) = 2 / N := by ring
    linarith [hdN, h2]
  have hle_negN : -N ^ 2 * (dist y x - 1 / N) ≤ -N := by
    have hmul : N ^ 2 * (1 / N) ≤ N ^ 2 * (dist y x - 1 / N) :=
      mul_le_mul_of_nonneg_left hsub (sq_nonneg N)
    have hN_eq : N ^ 2 * (1 / N) = N := by field_simp
    linarith
  have hmin : min 0 (-N ^ 2 * (dist y x - 1 / N)) = -N ^ 2 * (dist y x - 1 / N) :=
    min_eq_right (hle_negN.trans (by linarith))
  have hmax : max (-N) (-N ^ 2 * (dist y x - 1 / N)) = -N :=
    max_eq_left hle_negN
  simp only [diracApprox_apply, diracZeroApprox_apply]
  change a + max (-N) (min 0 (-N ^ 2 * (dist y x - 1 / N))) = a - N
  rw [hmin, hmax]
  ring

/-- Every `diracApprox a x n` dominates `diracDensity a x` pointwise in `WithBot ℝ`. -/
theorem diracDensity_le_diracApprox (a : ℝ) (x : X) (n : ℕ) (y : X) :
    diracDensity a x y ≤ (diracApprox a x n y : WithBot ℝ) := by
  classical
  by_cases hy : y = x
  · subst hy; rw [diracDensity_self, diracApprox_self]
  · rw [diracDensity_of_ne a hy]; exact bot_le

/-- For every $a \in \mathbb{R}$ and $x \in X$, the sequence `diracApprox a x` is monotone
nonincreasing (`Antitone`) in $n \in \mathbb{N}$. -/
theorem antitone_diracApprox (a : ℝ) (x : X) :
    Antitone (diracApprox a x) := by
  intro m n hmn y
  change diracApprox a x n y ≤ diracApprox a x m y
  set M : ℝ := (m : ℝ) + 1
  set N : ℝ := (n : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hMN : M ≤ N := by dsimp [M, N]; linarith [(Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)]
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  rcases le_total (dist y x) (1 / N) with hd | hd
  · have hdM : dist y x ≤ 1 / M := hd.trans (one_div_le_one_div_of_le hM_pos hMN)
    rw [diracApprox_eq_of_dist_le a hd, diracApprox_eq_of_dist_le a hdM]
  · have hN_prod : 1 ≤ N * dist y x := (div_le_iff₀' hN_pos).mp hd
    have hM_prod : 0 ≤ M * dist y x := mul_nonneg hM_pos.le dist_nonneg
    have hlin : -N ^ 2 * (dist y x - 1 / N) ≤ -M ^ 2 * (dist y x - 1 / M) := by
      have h1 : -N ^ 2 * (dist y x - 1 / N) = -N ^ 2 * dist y x + N := by field_simp; ring
      have h2 : -M ^ 2 * (dist y x - 1 / M) = -M ^ 2 * dist y x + M := by field_simp; ring
      rw [h1, h2]
      have hdiff : (-M ^ 2 * dist y x + M) - (-N ^ 2 * dist y x + N) =
          (N - M) * ((N + M) * dist y x - 1) := by ring
      have hpos_factor : 0 ≤ (N - M) * ((N + M) * dist y x - 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith [hdiff, hpos_factor]
    have hzero : diracZeroApprox x n y ≤ diracZeroApprox x m y := by
      simp only [diracZeroApprox_apply]
      change max (-N) (min 0 (-N ^ 2 * (dist y x - 1 / N))) ≤
        max (-M) (min 0 (-M ^ 2 * (dist y x - 1 / M)))
      exact max_le_max (by linarith) (min_le_min_left 0 hlin)
    linarith [diracApprox_apply a x n y, diracApprox_apply a x m y]

end PseudoMetric

/-- On any metric space $X$, `diracApprox a x` converges pointwise in the exponential metric on
$\mathbb{R}_{\max}$ to the Dirac density `diracDensity a x`. -/
theorem tendstoIdempotentPointwise_diracApprox {X : Type*} [MetricSpace X] (a : ℝ) (x : X) :
    TendstoIdempotentPointwise (diracApprox a x) (diracDensity a x) := by
  rw [tendstoIdempotentPointwise_iff]
  refine ⟨fun y r hyr ↦ ?_, fun y hybot ↦ ?_⟩
  · classical
    by_cases hy : y = x
    · subst hy
      rw [diracDensity_self, WithBot.coe_inj] at hyr
      subst hyr
      simp only [diracApprox_self]
      exact tendsto_const_nhds
    · rw [diracDensity_of_ne a hy] at hyr
      exact absurd hyr.symm WithBot.coe_ne_bot
  · have hyx : y ≠ x := by intro h; subst h; simp at hybot
    have hd_pos : 0 < dist y x := dist_pos.mpr hyx
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / dist y x)
    have hN₀_mul : 2 < (N₀ : ℝ) * dist y x := (div_lt_iff₀ hd_pos).mp hN₀
    have hev : (fun n : ℕ ↦ diracApprox a x n y) =ᶠ[atTop] (fun n : ℕ ↦ a - (n + 1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      apply diracApprox_eq_of_two_div_le
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hnR : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le.mpr hn : (N₀ : ℝ) ≤ n)]
      have hmul : (N₀ : ℝ) * dist y x ≤ ((n : ℝ) + 1) * dist y x :=
        mul_le_mul_of_nonneg_right hnR hd_pos.le
      linarith
    refine Tendsto.congr' hev.symm ?_
    rw [tendsto_atBot]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (a - B)
    filter_upwards [eventually_ge_atTop K] with n hn
    linarith [(Nat.cast_le.mpr hn : (K : ℝ) ≤ n)]

end DiracApprox

/-! ### Section 5: Maslov Density Space $U(X, \mathbb{R}_{\max})$ and Bounded-Above Functionals -/

section MaslovDensity

/-- The idempotent support $\mathrm{supp}(\lambda) = \{x \in X \mid \lambda(x) \ne \bot\}$ of a
function $\lambda : X \to \mathbb{R}_{\max}$. -/
def idempotentSupport {X : Type*} (lam : X → WithBot ℝ) : Set X := {x | lam x ≠ ⊥}

lemma idempotentSupport_def {X : Type*} (lam : X → WithBot ℝ) :
    idempotentSupport lam = {x | lam x ≠ ⊥} := by rfl

@[simp, grind =]
lemma mem_idempotentSupport {X : Type*} {lam : X → WithBot ℝ} {x : X} :
    x ∈ idempotentSupport lam ↔ lam x ≠ ⊥ := Iff.rfl

/-- Predicate defining the Maslov density space $U(X, \mathbb{R}_{\max})$: upper semicontinuous
functions $\lambda : X \to \mathbb{R}_{\max}$ whose idempotent support is nonempty. -/
def IsMaslovDensity {X : Type*} [TopologicalSpace X] (lam : X → WithBot ℝ) : Prop :=
  UpperSemicontinuous lam ∧ (idempotentSupport lam).Nonempty

lemma isMaslovDensity_def {X : Type*} [TopologicalSpace X] (lam : X → WithBot ℝ) :
    IsMaslovDensity lam = (UpperSemicontinuous lam ∧ (idempotentSupport lam).Nonempty) := by rfl

@[grind =]
lemma isMaslovDensity_iff {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ} :
    IsMaslovDensity lam ↔ UpperSemicontinuous lam ∧ (idempotentSupport lam).Nonempty := Iff.rfl

/-- Every Maslov density is upper semicontinuous. -/
lemma IsMaslovDensity.upperSemicontinuous {X : Type*} [TopologicalSpace X]
    {lam : X → WithBot ℝ} (hlam : IsMaslovDensity lam) :
    UpperSemicontinuous lam :=
  hlam.1

/-- Every Maslov density has nonempty idempotent support. -/
lemma IsMaslovDensity.nonempty_idempotentSupport {X : Type*} [TopologicalSpace X]
    {lam : X → WithBot ℝ} (hlam : IsMaslovDensity lam) :
    (idempotentSupport lam).Nonempty :=
  hlam.2

/-- Predicate for normalized Maslov densities: $\lambda \in U(X, \mathbb{R}_{\max})$ satisfying
$\bigoplus_{x \in X} \lambda(x) = \sup_{x \in X} \lambda(x) = 0$. -/
def IsNormalizedMaslovDensity {X : Type*} [TopologicalSpace X] (lam : X → WithBot ℝ) : Prop :=
  IsMaslovDensity lam ∧ sSup (Set.range lam) = 0

lemma isNormalizedMaslovDensity_def {X : Type*} [TopologicalSpace X] (lam : X → WithBot ℝ) :
    IsNormalizedMaslovDensity lam = (IsMaslovDensity lam ∧ sSup (Set.range lam) = 0) := by rfl

@[grind =]
lemma isNormalizedMaslovDensity_iff {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ} :
    IsNormalizedMaslovDensity lam ↔ IsMaslovDensity lam ∧ sSup (Set.range lam) = 0 := Iff.rfl

/-- Every normalized Maslov density is a Maslov density. -/
lemma IsNormalizedMaslovDensity.isMaslovDensity {X : Type*} [TopologicalSpace X]
    {lam : X → WithBot ℝ} (hlam : IsNormalizedMaslovDensity lam) :
    IsMaslovDensity lam :=
  hlam.1

/-- Every normalized Maslov density has supremum `0`. -/
lemma IsNormalizedMaslovDensity.sSup_range_eq_zero {X : Type*} [TopologicalSpace X]
    {lam : X → WithBot ℝ} (hlam : IsNormalizedMaslovDensity lam) :
    sSup (Set.range lam) = 0 :=
  hlam.2

/-- Adding a coerced real-valued continuous function $h : X \to \mathbb{R}$ preserves upper
semicontinuity into `WithBot ℝ`. -/
theorem upperSemicontinuous_add_continuous_coe
    {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ} {h : X → ℝ}
    (hlam : UpperSemicontinuous lam) (hh : Continuous h) :
    UpperSemicontinuous (fun x ↦ lam x + (h x : WithBot ℝ)) := by
  intro x₀ y hy
  cases y with
  | bot => exact (not_lt_bot hy).elim
  | coe c =>
    have hexM : ∃ M : ℝ, lam x₀ < (M : WithBot ℝ) ∧ h x₀ < c - M := by
      cases hx₀ : lam x₀ with
      | bot => exact ⟨c - h x₀ - 1, WithBot.bot_lt_coe _, by linarith⟩
      | coe r₀ =>
        dsimp only at hy
        rw [hx₀, ← WithBot.coe_add, WithBot.coe_lt_coe] at hy
        exact ⟨(r₀ + (c - h x₀)) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
    obtain ⟨M, hlamM, hhM⟩ := hexM
    filter_upwards [hlam x₀ (M : WithBot ℝ) hlamM,
      hh.continuousAt.eventually (Iio_mem_nhds hhM)] with x hx₁ hx₂
    cases hlamx : lam x with
    | bot => simp
    | coe r =>
      rw [hlamx, WithBot.coe_lt_coe] at hx₁
      rw [← WithBot.coe_add, WithBot.coe_lt_coe]
      linarith

/-- On a compact space, every upper semicontinuous function into `WithBot ℝ` has bounded-above
range. -/
theorem bddAbove_range_withBot_of_upperSemicontinuous
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {lam : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) :
    BddAbove (Set.range lam) := by
  rw [← Set.image_univ]
  exact (hlam.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ

/-- On a compact space, if $\lambda \in U(X, \mathbb{R}_{\max})$ is a Maslov density and
$h : X \to \mathbb{R}$ is continuous, then $x \mapsto \lambda(x) \odot h(x)$ attains its global
maximum at a point in `idempotentSupport lam`. -/
theorem IsMaslovDensity.exists_isMax_add_continuous
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {lam : X → WithBot ℝ} (hlam : IsMaslovDensity lam) {h : X → ℝ} (hh : Continuous h) :
    ∃ x₀ ∈ idempotentSupport lam, IsMaxOn (fun x ↦ lam x + (h x : WithBot ℝ)) Set.univ x₀ := by
  obtain ⟨y₀, hy₀⟩ := hlam.nonempty_idempotentSupport
  obtain ⟨x₀, -, hx₀⟩ :=
    ((upperSemicontinuous_add_continuous_coe hlam.upperSemicontinuous hh).upperSemicontinuousOn
      Set.univ).exists_isMaxOn ⟨y₀, Set.mem_univ y₀⟩ isCompact_univ
  refine ⟨x₀, ?_, hx₀⟩
  rw [mem_idempotentSupport]
  intro hbot
  have hle : lam y₀ + (h y₀ : WithBot ℝ) ≤ ⊥ := by
    simpa [hbot] using hx₀ (Set.mem_univ y₀)
  rcases WithBot.add_eq_bot.mp (le_bot_iff.mp hle) with hy₀_bot | hh_bot
  · exact hy₀ hy₀_bot
  · exact WithBot.coe_ne_bot hh_bot

/-- Max-plus integral functional $\bigoplus_{x \in X} \lambda(x) \odot h(x) =
\sup_{x \in X} (\lambda(x) + h(x))$ valued in `WithBot ℝ`. -/
noncomputable def idempotentFunctional {X : Type*} [TopologicalSpace X]
    (lam : X → WithBot ℝ) (h : C(X, ℝ)) : WithBot ℝ :=
  sSup (Set.range fun x ↦ lam x + (h x : WithBot ℝ))

lemma idempotentFunctional_def {X : Type*} [TopologicalSpace X]
    (lam : X → WithBot ℝ) (h : C(X, ℝ)) :
    idempotentFunctional lam h = sSup (Set.range fun x ↦ lam x + (h x : WithBot ℝ)) := by rfl

/-- If $\bigoplus_{x \in X} \lambda(x) = 0$ on a nonempty space $X$, then `idempotentSupport lam`
is nonempty. -/
theorem idempotentSupport_nonempty_of_sSup_eq_zero {X : Type*} [Nonempty X] {lam : X → WithBot ℝ}
    (h0 : sSup (Set.range lam) = 0) :
    (idempotentSupport lam).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hrange : Set.range lam = {⊥} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.range_nonempty lam, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : x ∉ idempotentSupport lam := by simp [hemp]
    simpa [mem_idempotentSupport] using hx
  rw [hrange, csSup_singleton] at h0
  exact WithBot.zero_ne_bot h0.symm

section CompactFunctional

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma bddAbove_range_add_coe {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (h : C(X, ℝ)) :
    BddAbove (Set.range fun x ↦ lam x + (h x : WithBot ℝ)) := by
  obtain ⟨b, hb⟩ := hlam
  let M : ℝ := b.unbotD 0
  have hbM : b ≤ (M : WithBot ℝ) := by cases b <;> simp [M]
  refine ⟨((M + ‖h‖ : ℝ) : WithBot ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  have h₁ : lam x ≤ (M : WithBot ℝ) := (hb (Set.mem_range_self x)).trans hbM
  have h₂ : (h x : WithBot ℝ) ≤ (‖h‖ : WithBot ℝ) :=
    WithBot.coe_le_coe.mpr (ContinuousMap.apply_le_norm h x)
  simpa [← WithBot.coe_add] using add_le_add h₁ h₂

/-- On a compact space, if $\lambda : X \to \mathbb{R}_{\max}$ is bounded above and has nonempty
idempotent support, then $\bigoplus_{x \in X} \lambda(x) \odot h(x) \ne \bot$ for every
$h \in C(X, \mathbb{R})$. -/
theorem idempotentFunctional_ne_bot {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hne : (idempotentSupport lam).Nonempty) (h : C(X, ℝ)) :
    idempotentFunctional lam h ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [mem_idempotentSupport] at hx₀
  lift lam x₀ to ℝ using hx₀ with r₀ hr₀
  have hlt : (⊥ : WithBot ℝ) < lam x₀ + (h x₀ : WithBot ℝ) := by
    rw [← hr₀, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
  exact (hlt.trans_le (le_csSup (bddAbove_range_add_coe hlam h) (Set.mem_range_self x₀))).ne'

private lemma idempotentFunctional_const_add_le {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (a : ℝ) (f : C(X, ℝ)) :
    idempotentFunctional lam (continuousConstAdd a f) ≤
      (a : WithBot ℝ) + idempotentFunctional lam f := by
  refine csSup_le' ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hfx : lam x + (f x : WithBot ℝ) ≤ idempotentFunctional lam f :=
    le_csSup (bddAbove_range_add_coe hlam f) (Set.mem_range_self x)
  have heq : lam x + ((continuousConstAdd a f x : ℝ) : WithBot ℝ) =
      (a : WithBot ℝ) + (lam x + (f x : WithBot ℝ)) := by
    cases lam x with
    | bot => simp
    | coe r => simp only [continuousConstAdd_apply, ← WithBot.coe_add]; congr 1; ring
  rw [heq]
  exact add_le_add_right hfx (a : WithBot ℝ)

/-- Max-plus homogeneity of `idempotentFunctional` for bounded-above $\lambda$ on a compact
space. -/
theorem idempotentFunctional_const_add {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (a : ℝ) (f : C(X, ℝ)) :
    idempotentFunctional lam (continuousConstAdd a f) =
      (a : WithBot ℝ) + idempotentFunctional lam f := by
  refine le_antisymm (idempotentFunctional_const_add_le hlam a f) ?_
  have hneg := idempotentFunctional_const_add_le hlam (-a) (continuousConstAdd a f)
  have hcancel : continuousConstAdd (-a) (continuousConstAdd a f) = f := by
    rw [← continuousConstAdd_add, neg_add_cancel, continuousConstAdd_zero]
  rw [hcancel] at hneg
  calc
    (a : WithBot ℝ) + idempotentFunctional lam f
      ≤ (a : WithBot ℝ) + ((-a : ℝ) + idempotentFunctional lam (continuousConstAdd a f)) :=
        add_le_add_right hneg (a : WithBot ℝ)
    _ = idempotentFunctional lam (continuousConstAdd a f) := by
      rw [← add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, zero_add]

/-- Max-plus additivity of `idempotentFunctional` for bounded-above $\lambda$ on a compact space. -/
theorem idempotentFunctional_sup {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (f g : C(X, ℝ)) :
    idempotentFunctional lam (f ⊔ g) =
      max (idempotentFunctional lam f) (idempotentFunctional lam g) := by
  refine le_antisymm (csSup_le' ?_) (max_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    simp only [ContinuousMap.sup_apply]
    rcases max_choice (f x) (g x) with hfg | hfg
    · rw [hfg]
      exact (le_csSup (bddAbove_range_add_coe hlam f) (Set.mem_range_self x)).trans
        (le_max_left _ _)
    · rw [hfg]
      exact (le_csSup (bddAbove_range_add_coe hlam g) (Set.mem_range_self x)).trans
        (le_max_right _ _)
  · refine csSup_le' ?_
    rintro _ ⟨x, rfl⟩
    have hx : lam x + (f x : WithBot ℝ) ≤ lam x + ((f ⊔ g) x : WithBot ℝ) :=
      add_le_add_right (WithBot.coe_le_coe.mpr (le_max_left (f x) (g x))) (lam x)
    exact hx.trans (le_csSup (bddAbove_range_add_coe hlam (f ⊔ g)) (Set.mem_range_self x))
  · refine csSup_le' ?_
    rintro _ ⟨x, rfl⟩
    have hx : lam x + (g x : WithBot ℝ) ≤ lam x + ((f ⊔ g) x : WithBot ℝ) :=
      add_le_add_right (WithBot.coe_le_coe.mpr (le_max_right (f x) (g x))) (lam x)
    exact hx.trans (le_csSup (bddAbove_range_add_coe hlam (f ⊔ g)) (Set.mem_range_self x))

/-- Idempotent measure $h \mapsto \bigoplus_{x \in X} \lambda(x) \odot h(x)$ induced by a
bounded-above function $\lambda : X \to \mathbb{R}_{\max}$ with nonempty idempotent support on a
compact space $X$. -/
noncomputable def idempotentMeasureOfBounded
    (lam : X → WithBot ℝ) (hlam : BddAbove (Set.range lam))
    (hne : (idempotentSupport lam).Nonempty) : IdempotentMeasure X where
  toFun h := (idempotentFunctional lam h).unbot (idempotentFunctional_ne_bot hlam hne h)
  map_const_add' a f := by
    apply WithBot.coe_inj.mp
    rw [WithBot.coe_add, WithBot.coe_unbot, WithBot.coe_unbot]
    exact idempotentFunctional_const_add hlam a f
  map_sup' f g := by
    apply WithBot.coe_inj.mp
    rw [WithBot.coe_unbot, (WithBot.coe_mono (α := ℝ)).map_max,
      WithBot.coe_unbot, WithBot.coe_unbot]
    exact idempotentFunctional_sup hlam f g

/-- Coercing `idempotentMeasureOfBounded lam hlam hne h` to `WithBot ℝ` recovers
`idempotentFunctional lam h`. -/
@[simp, grind =]
theorem coe_idempotentMeasureOfBounded_apply
    (lam : X → WithBot ℝ) (hlam : BddAbove (Set.range lam))
    (hne : (idempotentSupport lam).Nonempty) (h : C(X, ℝ)) :
    ((idempotentMeasureOfBounded lam hlam hne h : ℝ) : WithBot ℝ) = idempotentFunctional lam h :=
  WithBot.coe_unbot _ _

/-- Idempotent probability $h \mapsto \bigoplus_{x \in X} \lambda(x) \odot h(x)$ induced by a
bounded-above function $\lambda : X \to \mathbb{R}_{\max}$ normalized by
$\bigoplus_{x \in X} \lambda(x) = 0$ on a nonempty compact space $X$. -/
noncomputable def idempotentProbOfBounded [Nonempty X]
    (lam : X → WithBot ℝ) (hlam : BddAbove (Set.range lam))
    (h0 : sSup (Set.range lam) = 0) : IdempotentProb X where
  toIdempotentMeasure :=
    idempotentMeasureOfBounded lam hlam (idempotentSupport_nonempty_of_sSup_eq_zero h0)
  map_zero' := by
    apply WithBot.coe_inj.mp
    change ((idempotentMeasureOfBounded lam hlam
      (idempotentSupport_nonempty_of_sSup_eq_zero h0) 0 : ℝ) : WithBot ℝ) = 0
    rw [coe_idempotentMeasureOfBounded_apply, idempotentFunctional_def]
    simpa using h0

@[simp, grind =]
lemma toIdempotentMeasure_idempotentProbOfBounded [Nonempty X]
    (lam : X → WithBot ℝ) (hlam : BddAbove (Set.range lam)) (h0 : sSup (Set.range lam) = 0) :
    (idempotentProbOfBounded lam hlam h0).toIdempotentMeasure =
      idempotentMeasureOfBounded lam hlam (idempotentSupport_nonempty_of_sSup_eq_zero h0) := by
  rfl

/-- Coercing `idempotentProbOfBounded lam hlam h0 h` to `WithBot ℝ` recovers
`idempotentFunctional lam h`. -/
@[simp, grind =]
theorem coe_idempotentProbOfBounded_apply [Nonempty X]
    (lam : X → WithBot ℝ) (hlam : BddAbove (Set.range lam))
    (h0 : sSup (Set.range lam) = 0) (h : C(X, ℝ)) :
    ((idempotentProbOfBounded lam hlam h0 h : ℝ) : WithBot ℝ) = idempotentFunctional lam h :=
  coe_idempotentMeasureOfBounded_apply lam hlam (idempotentSupport_nonempty_of_sSup_eq_zero h0) h

/-- Maslov (idempotent) measure induced by an upper semicontinuous density
$\lambda \in U(X, \mathbb{R}_{\max})$ on a compact space $X$. -/
noncomputable def maslovMeasureOfDensity {lam : X → WithBot ℝ}
    (hlam : IsMaslovDensity lam) : IdempotentMeasure X :=
  idempotentMeasureOfBounded lam
    (bddAbove_range_withBot_of_upperSemicontinuous hlam.upperSemicontinuous)
    hlam.nonempty_idempotentSupport

lemma maslovMeasureOfDensity_def {lam : X → WithBot ℝ} (hlam : IsMaslovDensity lam) :
    maslovMeasureOfDensity hlam =
      idempotentMeasureOfBounded lam
        (bddAbove_range_withBot_of_upperSemicontinuous hlam.upperSemicontinuous)
        hlam.nonempty_idempotentSupport := by rfl

@[simp, grind =]
theorem coe_maslovMeasureOfDensity_apply {lam : X → WithBot ℝ}
    (hlam : IsMaslovDensity lam) (h : C(X, ℝ)) :
    ((maslovMeasureOfDensity hlam h : ℝ) : WithBot ℝ) = idempotentFunctional lam h :=
  coe_idempotentMeasureOfBounded_apply lam
    (bddAbove_range_withBot_of_upperSemicontinuous hlam.upperSemicontinuous)
    hlam.nonempty_idempotentSupport h

/-- Maslov (idempotent) probability induced by a normalized Maslov density
$\lambda \in U(X, \mathbb{R}_{\max})$ with $\bigoplus_{x \in X} \lambda(x) = 0$ on a nonempty
compact space $X$. -/
noncomputable def maslovProbOfDensity [Nonempty X] {lam : X → WithBot ℝ}
    (hlam : IsNormalizedMaslovDensity lam) : IdempotentProb X :=
  idempotentProbOfBounded lam
    (bddAbove_range_withBot_of_upperSemicontinuous hlam.isMaslovDensity.upperSemicontinuous)
    hlam.sSup_range_eq_zero

lemma maslovProbOfDensity_def [Nonempty X] {lam : X → WithBot ℝ}
    (hlam : IsNormalizedMaslovDensity lam) :
    maslovProbOfDensity hlam =
      idempotentProbOfBounded lam
        (bddAbove_range_withBot_of_upperSemicontinuous hlam.isMaslovDensity.upperSemicontinuous)
        hlam.sSup_range_eq_zero := by rfl

@[simp, grind =]
lemma toIdempotentMeasure_maslovProbOfDensity [Nonempty X] {lam : X → WithBot ℝ}
    (hlam : IsNormalizedMaslovDensity lam) :
    (maslovProbOfDensity hlam).toIdempotentMeasure =
      maslovMeasureOfDensity hlam.isMaslovDensity := by rfl

@[simp, grind =]
theorem coe_maslovProbOfDensity_apply [Nonempty X] {lam : X → WithBot ℝ}
    (hlam : IsNormalizedMaslovDensity lam) (h : C(X, ℝ)) :
    ((maslovProbOfDensity hlam h : ℝ) : WithBot ℝ) = idempotentFunctional lam h :=
  coe_idempotentProbOfBounded_apply lam
    (bddAbove_range_withBot_of_upperSemicontinuous hlam.isMaslovDensity.upperSemicontinuous)
    hlam.sSup_range_eq_zero h

end CompactFunctional

section DiracMaslovDensity

/-- On a $T_1$ topological space, every `diracDensity a x` is upper semicontinuous. -/
theorem upperSemicontinuous_diracDensity {X : Type*} [TopologicalSpace X] [T1Space X]
    (a : ℝ) (x : X) :
    UpperSemicontinuous (diracDensity a x) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  rcases lt_or_ge (a : WithBot ℝ) c with hac | hac
  · convert isOpen_univ
    ext y
    classical
    by_cases hy : y = x
    · subst hy; simpa using hac
    · simp [diracDensity_of_ne a hy, bot_lt_iff_ne_bot.mpr (WithBot.bot_lt_coe a |>.trans hac).ne']
  · rcases eq_bot_or_bot_lt c with rfl | hc
    · convert isOpen_empty; ext y; simp
    · convert isClosed_singleton (x := x) |>.isOpen_compl
      ext y
      classical
      by_cases hy : y = x
      · subst hy; simp [not_lt.mpr hac]
      · simp [hy, diracDensity_of_ne a hy, hc]

/-- On a $T_1$ topological space, every `diracDensity a x` belongs to $U(X, \mathbb{R}_{\max})$. -/
theorem isMaslovDensity_diracDensity {X : Type*} [TopologicalSpace X] [T1Space X]
    (a : ℝ) (x : X) :
    IsMaslovDensity (diracDensity a x) :=
  ⟨upperSemicontinuous_diracDensity a x, ⟨x, by simp⟩⟩

/-- On a $T_1$ topological space, `diracDensity 0 x` is a normalized Maslov density. -/
theorem isNormalizedMaslovDensity_diracDensity_zero {X : Type*} [TopologicalSpace X] [T1Space X]
    (x : X) :
    IsNormalizedMaslovDensity (diracDensity 0 x) := by
  refine ⟨isMaslovDensity_diracDensity 0 x, le_antisymm (csSup_le' ?_) ?_⟩
  · rintro _ ⟨y, rfl⟩
    classical
    by_cases hy : y = x
    · subst hy; simp
    · simp [diracDensity_of_ne 0 hy]
  · have hbdd : BddAbove (Set.range (diracDensity 0 x)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      classical
      by_cases hy : y = x
      · subst hy; simp
      · simp [diracDensity_of_ne 0 hy]
    simpa using le_csSup hbdd (Set.mem_range_self x)

/-- On a nonempty compact $T_1$ space, the Maslov probability associated to `diracDensity 0 x`
coincides with `diracIdempotentProb x`. -/
@[simp]
theorem maslovProbOfDensity_diracDensity_zero
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T1Space X] [Nonempty X] (x : X) :
    maslovProbOfDensity (isNormalizedMaslovDensity_diracDensity_zero x) =
      diracIdempotentProb x := by
  ext f
  apply WithBot.coe_inj.mp
  rw [coe_maslovProbOfDensity_apply, diracIdempotentProb_apply, idempotentFunctional_def]
  refine le_antisymm (csSup_le' ?_) ?_
  · rintro _ ⟨y, rfl⟩
    classical
    by_cases hy : y = x
    · subst hy; simp
    · simp [diracDensity_of_ne 0 hy]
  · simpa using le_csSup
      (bddAbove_range_add_coe
        (bddAbove_range_withBot_of_upperSemicontinuous (upperSemicontinuous_diracDensity 0 x)) f)
      (Set.mem_range_self x)

end DiracMaslovDensity

end MaslovDensity

end PaperLib.MeasureTheory
