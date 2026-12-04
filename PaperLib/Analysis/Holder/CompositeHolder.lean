module

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.Data.Fin.ColexRanking
public import PaperLib.Data.Finset.MultiIndexOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Holder.Iterated

import Batteries.Data.Fin.Fold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multivariate Hölder Ball Classes and Hierarchical Composite Hölder Functions

This module formalizes Schmidt-Hieber's (2020) multivariate Hölder ball classes
$\mathcal{C}_r^\beta(D, K)$ and hierarchical composite Hölder function classes
$\mathcal{G}(q, \mathbf{d}, \mathbf{t}, \boldsymbol{\beta}, K)$ on hyperrectangles
$D = \prod_{i=1}^r [a, b] \subseteq \mathbb{R}^r$, together with effective smoothness exponents,
minimax convergence rates, global Hölder/continuity/boundedness embeddings, and a nontrivial
two-layer quadratic ridge witness. It reuses `Real.holderOrder` from
`PaperLib.Analysis.Holder.IntervalHolder` and `MultiIndex.degreeLeFinset` /
`MultiIndex.degreeEqFinset` from `PaperLib.Data.Fin.ColexRanking` and
`PaperLib.Data.Finset.MultiIndexOrder`.

## Main declarations

- **Hyperrectangles and Hölder integer order bridge**: `CompositeHolder.boxSet`,
  `CompositeHolder.convex_boxSet`, `CompositeHolder.isCompact_boxSet`,
  `CompositeHolder.uniqueDiffOn_boxSet`, `CompositeHolder.boxSet_nonempty`,
  `CompositeHolder.norm_le_max_abs_of_mem_boxSet`, `CompositeHolder.holderOrder_natCast_add`.
- **Multi-index partial derivatives**: `CompositeHolder.multiIndexCoord`,
  `CompositeHolder.multiIndexBasis`, `CompositeHolder.multiPartialDerivWithin`,
  `CompositeHolder.multiPartialDerivWithin_zero`,
  `CompositeHolder.multiPartialDerivWithin_eq_iteratedFDeriv`.
- **Multivariate Hölder balls $\mathcal{C}_r^\beta(D, K)$**:
  `CompositeHolder.multiPartialSup`, `CompositeHolder.multiPartialHolderSeminorm`,
  `CompositeHolder.IsInHolderBall`, `CompositeHolder.isInHolderBall_def`,
  `CompositeHolder.isInHolderBall_iff_exists_bounds`, `CompositeHolder.IsInHolderBall.norm_le`,
  `CompositeHolder.IsInHolderBall.holderOnWith`,
  `CompositeHolder.isInHolderBall_of_ckHolderSpace`,
  `CompositeHolder.isInHolderBall_two_of_bounds`.
- **Hierarchical composite Hölder classes
  $\mathcal{G}(q, \mathbf{d}, \mathbf{t}, \boldsymbol{\beta}, K)$**:
  `CompositeHolder.evalCompositeLayers`, `CompositeHolder.IsCompositeHolder`,
  `CompositeHolder.isCompositeHolder_def`, `CompositeHolder.effectiveHolderExponent`,
  `CompositeHolder.compositeHolderRate`, `CompositeHolder.effectiveHolderExponent_pos`,
  `CompositeHolder.compositeHolderRate_pos`, `CompositeHolder.compositeHolderRate_le_one`,
  `CompositeHolder.IsCompositeHolder.exists_holderOnWith`,
  `CompositeHolder.IsCompositeHolder.continuousOn`, `CompositeHolder.IsCompositeHolder.bddOn`,
  `CompositeHolder.isCompositeHolder_quadraticRidge`.

## References

- J. Schmidt-Hieber, *Nonparametric regression using deep neural networks with ReLU activation
  function*, Annals of Statistics 48 (2020), no. 4, 1875–1897.
-/

public section

noncomputable section

open Filter Metric Set Topology TauCeti
open scoped NNReal ENNReal ContDiff

namespace CompositeHolder

/-! ### 1. Hyperrectangles and Hölder Integer Order Bridge -/

/-- Closed hyperrectangle `[a, b]^r ⊆ ℝ^r` in `Fin r → ℝ`. -/
def boxSet (r : ℕ) (a b : ℝ) : Set (Fin r → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc a b

/-- Definitional unfolding of `CompositeHolder.boxSet`. -/
theorem boxSet_def (r : ℕ) (a b : ℝ) :
    boxSet r a b = Set.pi Set.univ fun _ ↦ Set.Icc a b := by
  rfl

/-- Coordinatewise characterization of membership in `boxSet r a b`. -/
@[simp, grind =]
theorem mem_boxSet_iff {r : ℕ} {a b : ℝ} {x : Fin r → ℝ} :
    x ∈ boxSet r a b ↔ ∀ i : Fin r, a ≤ x i ∧ x i ≤ b := by
  simp [boxSet, Pi.le_def, forall_and]

/-- Every hyperrectangle `boxSet r a b` is convex in `Fin r → ℝ`. -/
theorem convex_boxSet (r : ℕ) (a b : ℝ) : Convex ℝ (boxSet r a b) :=
  convex_pi fun _ _ ↦ convex_Icc a b

/-- Every hyperrectangle `boxSet r a b` is compact in `Fin r → ℝ`. -/
theorem isCompact_boxSet (r : ℕ) (a b : ℝ) : IsCompact (boxSet r a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every non-degenerate hyperrectangle `boxSet r a b` (`a < b`) has `UniqueDiffOn`. -/
theorem uniqueDiffOn_boxSet (r : ℕ) {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (boxSet r a b) :=
  UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc hab

/-- Every hyperrectangle `boxSet r a b` with `a ≤ b` is nonempty. -/
theorem boxSet_nonempty (r : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (boxSet r a b).Nonempty :=
  ⟨fun _ ↦ a, fun _ _ ↦ Set.left_mem_Icc.2 hab⟩

/-- Points in `boxSet r a b` have sup-norm bounded by `max |a| |b|`. -/
theorem norm_le_max_abs_of_mem_boxSet {r : ℕ} {a b : ℝ} {x : Fin r → ℝ}
    (hx : x ∈ boxSet r a b) : ‖x‖ ≤ max |a| |b| := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  obtain ⟨hai, hbi⟩ := mem_boxSet_iff.1 hx i
  exact abs_le.2 ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hai),
    hbi.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- For `k : ℕ` and `0 < α ≤ 1`, `Real.holderOrder (k + α) = k`. -/
theorem holderOrder_natCast_add {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.holderOrder ((k : ℝ) + α) = k :=
  (Real.holderOrder_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩

/-! ### 2. Multi-Index Basis and Partial Derivatives Within a Set -/

private def multiIndexPrefixFinset {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) :
    Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ k.1 < ∑ i ∈ Finset.univ.filter (· ≤ j), γ i

private lemma multiIndexPrefixFinset_nonempty {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) :
    (multiIndexPrefixFinset γ k).Nonempty := by
  have hsum : 0 < ∑ i : Fin r, γ i := Nat.zero_lt_of_lt k.2
  have hr : 0 < r := by
    by_contra! hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
    subst r
    simp at hsum
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  refine ⟨last, Finset.mem_filter.2 ⟨Finset.mem_univ last, ?_⟩⟩
  have hfilt : Finset.univ.filter (· ≤ last) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_iff_val_le_val.2 (by dsimp [last]; omega)
  rw [hfilt]
  exact k.2

/-- Coordinate index in `Fin r` selected at slot `k` of the multi-index basis for `γ`. -/
def multiIndexCoord {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) : Fin r :=
  (multiIndexPrefixFinset γ k).min' (multiIndexPrefixFinset_nonempty γ k)

/-- Standard basis tuple `Fin (∑ i, γ i) → (Fin r → ℝ)` representing the multi-index `γ`,
where the `i`-th standard basis vector `Pi.single i 1` appears `γ i` times. -/
def multiIndexBasis {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) : Fin r → ℝ :=
  Pi.single (multiIndexCoord γ k) 1

/-- Definitional unfolding of `CompositeHolder.multiIndexBasis`. -/
theorem multiIndexBasis_def {r : ℕ} (γ : Fin r → ℕ) :
    multiIndexBasis γ = fun k ↦ Pi.single (multiIndexCoord γ k) 1 := by
  rfl

/-- Pointwise evaluation of `CompositeHolder.multiIndexBasis`. -/
@[simp, grind =]
theorem multiIndexBasis_apply {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) :
    multiIndexBasis γ k = Pi.single (multiIndexCoord γ k) 1 := by
  rfl

/-- Every vector in `multiIndexBasis γ` has unit sup-norm. -/
theorem norm_multiIndexBasis_apply {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) :
    ‖multiIndexBasis γ k‖ = 1 := by
  rw [multiIndexBasis_apply, Pi.norm_single, norm_one]

/-- The tuple `multiIndexBasis γ` has sup-norm at most `1`. -/
theorem norm_multiIndexBasis_le_one {r : ℕ} (γ : Fin r → ℕ) :
    ‖multiIndexBasis γ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (norm_multiIndexBasis_apply γ k).le

/-- Slot `k` selects coordinate `i` if and only if `k` falls into the `i`-th block of size `γ i`. -/
theorem multiIndexCoord_eq_iff {r : ℕ} (γ : Fin r → ℕ) (k : Fin (∑ i, γ i)) (i : Fin r) :
    multiIndexCoord γ k = i ↔
      (∑ j ∈ Finset.univ.filter (· < i), γ j) ≤ k.1 ∧
        k.1 < ∑ j ∈ Finset.univ.filter (· ≤ i), γ j := by
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hmem : i ∈ multiIndexPrefixFinset γ k := h ▸ Finset.min'_mem _ _
    have hhi : k.1 < ∑ j ∈ Finset.univ.filter (· ≤ i), γ j := (Finset.mem_filter.1 hmem).2
    refine ⟨?_, hhi⟩
    by_cases hlt_empty : (Finset.univ.filter (· < i)).Nonempty
    · let jmax : Fin r := (Finset.univ.filter (· < i)).max' hlt_empty
      have hjmax_lt : jmax < i := (Finset.mem_filter.1 (Finset.max'_mem _ hlt_empty)).2
      have hfilt_eq : Finset.univ.filter (· ≤ jmax) = Finset.univ.filter (· < i) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hlj ↦ hlj.trans_lt hjmax_lt, fun hli ↦ Finset.le_max' _ l (by simpa using hli)⟩
      by_contra! hk
      rw [← hfilt_eq] at hk
      have hjmax_mem : jmax ∈ multiIndexPrefixFinset γ k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ jmax, hk⟩
      have hle : i ≤ jmax := h ▸ Finset.min'_le _ jmax hjmax_mem
      exact not_lt_of_ge hle hjmax_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt_empty
      rw [hlt_empty, Finset.sum_empty]
      exact Nat.zero_le _
  · have hmem : i ∈ multiIndexPrefixFinset γ k := Finset.mem_filter.2 ⟨Finset.mem_univ i, hhi⟩
    refine le_antisymm (Finset.min'_le _ i hmem)
      (Finset.le_min' _ (multiIndexPrefixFinset_nonempty γ k) i fun j hj ↦ ?_)
    by_contra! hji
    have hsub : Finset.univ.filter (· ≤ j) ⊆ Finset.univ.filter (· < i) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans_lt hji
    have hsum_le : ∑ l ∈ Finset.univ.filter (· ≤ j), γ l ≤ ∑ l ∈ Finset.univ.filter (· < i), γ l :=
      Finset.sum_le_sum_of_subset hsub
    have hk_gt : k.1 < ∑ l ∈ Finset.univ.filter (· ≤ j), γ l := (Finset.mem_filter.1 hj).2
    omega

/-- In `multiIndexBasis γ`, the `i`-th standard basis vector appears exactly `γ i` times. -/
theorem card_multiIndexCoord_eq {r : ℕ} (γ : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter fun k ↦ multiIndexCoord γ k = i).card = γ i := by
  let A : ℕ := ∑ j ∈ Finset.univ.filter (· < i), γ j
  have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum_le : ∑ j ∈ Finset.univ.filter (· ≤ i), γ j = A + γ i := by
    rw [hsplit, Finset.sum_insert hnotmem, Nat.add_comm]
  have htotal : A + γ i ≤ ∑ j : Fin r, γ j := by
    rw [← hsum_le]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbij := Finset.card_bij (s := (Finset.univ : Finset (Fin (γ i))))
    (t := Finset.univ.filter fun k ↦ multiIndexCoord γ k = i)
    (i := fun (m : Fin (γ i)) _ ↦ (⟨A + m.1, by omega⟩ : Fin (∑ j, γ j)))
    (fun m _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, multiIndexCoord_eq_iff, hsum_le]
      exact ⟨Nat.le_add_right A m.1, Nat.add_lt_add_left m.2 A⟩)
    (fun m₁ _ m₂ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, multiIndexCoord_eq_iff, hsum_le]
        at hk
      refine ⟨⟨k.1 - A, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      omega)
  rw [Finset.card_univ, Fintype.card_fin] at hbij
  exact hbij.symm

/-- For a unit multi-index `Pi.single i 1`, every slot of `multiIndexBasis` is `Pi.single i 1`. -/
theorem multiIndexBasis_single {r : ℕ} (i : Fin r)
    (k : Fin (∑ j, (Pi.single i 1 : Fin r → ℕ) j)) :
    multiIndexBasis (Pi.single i 1 : Fin r → ℕ) k = Pi.single i 1 := by
  have hk_lt : k.1 < 1 := by simpa using k.2
  have hk0 : k.1 = 0 := by omega
  have hcoord : multiIndexCoord (Pi.single i 1 : Fin r → ℕ) k = i := by
    rw [multiIndexCoord_eq_iff, hk0]
    refine ⟨Nat.le_zero.2 (Finset.sum_eq_zero fun j hj ↦ ?_), ?_⟩
    · have hji : j ≠ i := ne_of_lt (Finset.mem_filter.1 hj).2
      simp [Pi.single_eq_of_ne hji]
    · have hmem : i ∈ Finset.univ.filter (· ≤ i) := by simp
      have hsum : ∑ j ∈ Finset.univ.filter (· ≤ i), (Pi.single i 1 : Fin r → ℕ) j = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hi
          exact (hi hmem).elim
      omega
  rw [multiIndexBasis_apply, hcoord]

private lemma iteratedFDerivWithin_eq_of_eq {n m : ℕ} (h : n = m) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (s : Set E) (x : E) (v : Fin n → E) :
    iteratedFDerivWithin ℝ n f s x v =
      iteratedFDerivWithin ℝ m f s x (fun j ↦ v (Fin.cast h.symm j)) := by
  subst h; rfl

private lemma norm_iteratedFDeriv_congr_order {n m : ℕ} (h : n = m) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ n f x‖ = ‖iteratedFDeriv ℝ m f x‖ := by
  subst h; rfl

private lemma iteratedFDeriv_congr_order {n m : ℕ} (h : n = m) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ =
      ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ := by
  subst h; rfl

/-- Multi-index partial derivative `∂^γ f(x)` within `D ⊆ ℝ^r`, defined by evaluating the
`(|γ|)`-th iterated Fréchet derivative within `D` on `multiIndexBasis γ`. -/
def multiPartialDerivWithin {r : ℕ} (D : Set (Fin r → ℝ)) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (∑ i, γ i) f D x (multiIndexBasis γ)

/-- Definitional unfolding of `CompositeHolder.multiPartialDerivWithin`. -/
theorem multiPartialDerivWithin_def {r : ℕ} (D : Set (Fin r → ℝ)) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) :
    multiPartialDerivWithin D γ f x =
      iteratedFDerivWithin ℝ (∑ i, γ i) f D x (multiIndexBasis γ) := by
  rfl

/-- At the zero multi-index `0`, `multiPartialDerivWithin D 0 f x = f x`. -/
@[simp]
theorem multiPartialDerivWithin_zero {r : ℕ} (D : Set (Fin r → ℝ)) (f : (Fin r → ℝ) → ℝ)
    (x : Fin r → ℝ) :
    multiPartialDerivWithin D 0 f x = f x := by
  rw [multiPartialDerivWithin_def,
    iteratedFDerivWithin_eq_of_eq (by simp : ∑ i : Fin r, (0 : Fin r → ℕ) i = 0)]
  exact iteratedFDerivWithin_zero_apply _

/-- At a unit multi-index `Pi.single i 1`, `multiPartialDerivWithin` equals the directional
Fréchet derivative within `D` along the `i`-th coordinate vector whenever `D` has
`UniqueDiffWithinAt` at `x`. -/
@[simp]
theorem multiPartialDerivWithin_single {r : ℕ} (D : Set (Fin r → ℝ)) (i : Fin r)
    (f : (Fin r → ℝ) → ℝ) {x : Fin r → ℝ} (hD : UniqueDiffWithinAt ℝ D x) :
    multiPartialDerivWithin D (Pi.single i 1 : Fin r → ℕ) f x =
      fderivWithin ℝ f D x (Pi.single i 1) := by
  have hsum : ∑ j : Fin r, (Pi.single i 1 : Fin r → ℕ) j = 1 := by simp
  rw [multiPartialDerivWithin_def, iteratedFDerivWithin_eq_of_eq hsum,
    iteratedFDerivWithin_one_apply hD]
  congr 1
  exact multiIndexBasis_single i _

/-- When `f` is `C^m` on `ℝ^r` and `D` has `UniqueDiffOn`, `multiPartialDerivWithin D γ f x`
agrees with the unrestricted iterated Fréchet derivative for all `|γ| ≤ m` and `x ∈ D`. -/
theorem multiPartialDerivWithin_eq_iteratedFDeriv {r m : ℕ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : ContDiff ℝ m f) (hD : UniqueDiffOn ℝ D)
    {γ : Fin r → ℕ} (hγ : ∑ i, γ i ≤ m) {x : Fin r → ℝ} (hx : x ∈ D) :
    multiPartialDerivWithin D γ f x =
      iteratedFDeriv ℝ (∑ i, γ i) f x (multiIndexBasis γ) := by
  rw [multiPartialDerivWithin_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hD ((hf.of_le (Nat.cast_le.2 hγ)).contDiffAt) hx]

/-- Functions agreeing on a set `D` have identical multi-index partial derivatives within `D`. -/
theorem multiPartialDerivWithin_congr {r : ℕ} {D : Set (Fin r → ℝ)} {f g : (Fin r → ℝ) → ℝ}
    (hfg : Set.EqOn f g D) (γ : Fin r → ℕ) {x : Fin r → ℝ} (hx : x ∈ D) :
    multiPartialDerivWithin D γ f x = multiPartialDerivWithin D γ g x := by
  rw [multiPartialDerivWithin_def, multiPartialDerivWithin_def,
    iteratedFDerivWithin_congr hfg hx (∑ i, γ i)]

private lemma hasFDerivWithinAt_multiPartial {r : ℕ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : DifferentiableOn ℝ f D) {x : Fin r → ℝ} (hx : x ∈ D) :
    ∃ L : (Fin r → ℝ) →L[ℝ] ℝ, HasFDerivWithinAt f L D x ∧
      ∀ i : Fin r, L (Pi.single i 1) =
        multiPartialDerivWithin D (Pi.single i 1 : Fin r → ℕ) f x := by
  let e := continuousMultilinearCurryFin0 ℝ (Fin r → ℝ) ℝ
  let g := iteratedFDerivWithin ℝ 0 f D
  have hg_eq : g = e.symm ∘ f := iteratedFDerivWithin_zero_eq_comp
  have hg_diff : DifferentiableWithinAt ℝ g D x := by
    rw [hg_eq]
    exact e.symm.differentiableAt.comp_differentiableWithinAt x (hf x hx)
  let L : (Fin r → ℝ) →L[ℝ] ℝ := (e : _ →L[ℝ] ℝ).comp (fderivWithin ℝ g D x)
  refine ⟨L, ?_, fun i ↦ ?_⟩
  · have hcomp : HasFDerivWithinAt ((e : _ →L[ℝ] ℝ) ∘ g) L D x :=
      (e : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt x hg_diff.hasFDerivWithinAt
    have he_id : (e : _ →L[ℝ] ℝ) ∘ g = f := by
      ext z
      simp [g, e, iteratedFDerivWithin_zero_eq_comp]
    rwa [he_id] at hcomp
  · have hsum : ∑ j : Fin r, (Pi.single i 1 : Fin r → ℕ) j = 1 := by simp
    rw [multiPartialDerivWithin_def, iteratedFDerivWithin_eq_of_eq hsum,
      iteratedFDerivWithin_succ_apply_left]
    have hcast0 : multiIndexBasis (Pi.single i 1 : Fin r → ℕ) (Fin.cast hsum.symm 0) =
        Pi.single i 1 := multiIndexBasis_single i _
    rw [hcast0]
    change ((fderivWithin ℝ g D x) (Pi.single i 1)) 0 = _
    congr 1
    exact Subsingleton.elim _ _

/-! ### 3. Multivariate Hölder Ball Classes $\mathcal{C}_r^\beta(D, K)$ -/

/-- Supremum of `|∂^γ f(x)|` over `x ∈ D` (returning `0` on empty or unbounded sets). -/
def multiPartialSup {r : ℕ} (D : Set (Fin r → ℝ)) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) : ℝ :=
  sSup ((fun x ↦ |multiPartialDerivWithin D γ f x|) '' D)

/-- Definitional unfolding of `CompositeHolder.multiPartialSup`. -/
theorem multiPartialSup_def {r : ℕ} (D : Set (Fin r → ℝ)) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) :
    multiPartialSup D γ f = sSup ((fun x ↦ |multiPartialDerivWithin D γ f x|) '' D) := by
  rfl

/-- `multiPartialSup D γ f` is always nonnegative. -/
theorem multiPartialSup_nonneg {r : ℕ} (D : Set (Fin r → ℝ)) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) :
    0 ≤ multiPartialSup D γ f := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact abs_nonneg _

/-- Supremum of the `s`-Hölder difference quotient of `∂^γ f` over distinct points `x ≠ y` in `D`
with respect to the sup-norm distance `dist x y` on `Fin r → ℝ`. -/
def multiPartialHolderSeminorm {r : ℕ} (D : Set (Fin r → ℝ)) (s : ℝ) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
    q = |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| / dist x y ^ s}

/-- Definitional unfolding of `CompositeHolder.multiPartialHolderSeminorm`. -/
theorem multiPartialHolderSeminorm_def {r : ℕ} (D : Set (Fin r → ℝ)) (s : ℝ) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) :
    multiPartialHolderSeminorm D s γ f =
      sSup {q : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
        q = |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| /
          dist x y ^ s} := by
  rfl

/-- `multiPartialHolderSeminorm D s γ f` is always nonnegative. -/
theorem multiPartialHolderSeminorm_nonneg {r : ℕ} (D : Set (Fin r → ℝ)) (s : ℝ) (γ : Fin r → ℕ)
    (f : (Fin r → ℝ) → ℝ) :
    0 ≤ multiPartialHolderSeminorm D s γ f := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, y, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg s)

/-- Schmidt-Hieber's multivariate Hölder ball $\mathcal{C}_r^\beta(D, K)$: functions
`f : (Fin r → ℝ) → ℝ` that are `ContDiffOn ℝ (Real.holderOrder β) f D` with bounded partial
derivatives of order `< β` and bounded `(β - Real.holderOrder β)`-Hölder difference quotients of
partial derivatives of order `= Real.holderOrder β` on `D`, whose `sSup` sum is at most `K`. -/
def IsInHolderBall (r : ℕ) (β K : ℝ) (D : Set (Fin r → ℝ)) (f : (Fin r → ℝ) → ℝ) : Prop :=
  0 < β ∧ 0 ≤ K ∧ ContDiffOn ℝ (Real.holderOrder β) f D ∧
  (∀ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β),
    BddAbove ((fun x ↦ |multiPartialDerivWithin D γ f x|) '' D)) ∧
  (∀ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β),
    BddAbove {q : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
      q = |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| /
        dist x y ^ (β - (Real.holderOrder β : ℝ))}) ∧
  (∑ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), multiPartialSup D γ f) +
    (∑ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β),
      multiPartialHolderSeminorm D (β - (Real.holderOrder β : ℝ)) γ f) ≤ K

/-- Definitional unfolding of `CompositeHolder.IsInHolderBall`. -/
theorem isInHolderBall_def (r : ℕ) (β K : ℝ) (D : Set (Fin r → ℝ)) (f : (Fin r → ℝ) → ℝ) :
    IsInHolderBall r β K D f ↔
      0 < β ∧ 0 ≤ K ∧ ContDiffOn ℝ (Real.holderOrder β) f D ∧
      (∀ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β),
        BddAbove ((fun x ↦ |multiPartialDerivWithin D γ f x|) '' D)) ∧
      (∀ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β),
        BddAbove {q : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
          q = |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| /
            dist x y ^ (β - (Real.holderOrder β : ℝ))}) ∧
      (∑ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), multiPartialSup D γ f) +
        (∑ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β),
          multiPartialHolderSeminorm D (β - (Real.holderOrder β : ℝ)) γ f) ≤ K := by
  rfl

/-- Equivalence of `IsInHolderBall r β K D f` with the existence of explicit nonnegative
per-multi-index uniform and Hölder bounds summing to at most `K`. -/
theorem isInHolderBall_iff_exists_bounds (r : ℕ) (β K : ℝ) (D : Set (Fin r → ℝ))
    (f : (Fin r → ℝ) → ℝ) :
    IsInHolderBall r β K D f ↔
      0 < β ∧ 0 ≤ K ∧ ContDiffOn ℝ (Real.holderOrder β) f D ∧
      ∃ (M H : (Fin r → ℕ) → ℝ),
        (∀ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β),
          0 ≤ M γ ∧ ∀ x ∈ D, |multiPartialDerivWithin D γ f x| ≤ M γ) ∧
        (∀ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β),
          0 ≤ H γ ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
            |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| ≤
              H γ * dist x y ^ (β - (Real.holderOrder β : ℝ))) ∧
        (∑ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), M γ) +
          (∑ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β), H γ) ≤ K := by
  rw [isInHolderBall_def]
  let m : ℕ := Real.holderOrder β
  let s : ℝ := β - (m : ℝ)
  refine ⟨fun ⟨hβ, hK, hcd, hbddM, hbddH, hsum⟩ ↦ ?_,
    fun ⟨hβ, hK, hcd, M, H, hM, hH, hsum⟩ ↦ ?_⟩
  · refine ⟨hβ, hK, hcd, fun γ ↦ multiPartialSup D γ f,
      fun γ ↦ multiPartialHolderSeminorm D s γ f, ?_, ?_, hsum⟩
    · intro γ hγ
      exact ⟨multiPartialSup_nonneg D γ f, fun x hx ↦ le_csSup (hbddM γ hγ) ⟨x, hx, rfl⟩⟩
    · intro γ hγ
      refine ⟨multiPartialHolderSeminorm_nonneg D s γ f, fun x hx y hy hxy ↦ ?_⟩
      have hdist : 0 < dist x y ^ s := Real.rpow_pos_of_pos (dist_pos.2 hxy) s
      exact (div_le_iff₀ hdist).1 (le_csSup (hbddH γ hγ) ⟨x, hx, y, hy, hxy, rfl⟩)
  · have hbddM : ∀ γ ∈ MultiIndex.degreeLeFinset r m,
        BddAbove ((fun x ↦ |multiPartialDerivWithin D γ f x|) '' D) := by
      intro γ hγ
      refine ⟨M γ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (hM γ hγ).2 x hx
    have hbddH : ∀ γ ∈ MultiIndex.degreeEqFinset r m,
        BddAbove {q : ℝ | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
          q = |multiPartialDerivWithin D γ f x - multiPartialDerivWithin D γ f y| /
            dist x y ^ s} := by
      intro γ hγ
      refine ⟨H γ, ?_⟩
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      have hdist : 0 < dist x y ^ s := Real.rpow_pos_of_pos (dist_pos.2 hxy) s
      exact (div_le_iff₀ hdist).2 ((hH γ hγ).2 x hx y hy hxy)
    have hsupM : ∀ γ ∈ MultiIndex.degreeLeFinset r m, multiPartialSup D γ f ≤ M γ := by
      intro γ hγ
      refine Real.sSup_le ?_ (hM γ hγ).1
      rintro _ ⟨x, hx, rfl⟩
      exact (hM γ hγ).2 x hx
    have hsupH : ∀ γ ∈ MultiIndex.degreeEqFinset r m,
        multiPartialHolderSeminorm D s γ f ≤ H γ := by
      intro γ hγ
      refine Real.sSup_le ?_ (hH γ hγ).1
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      have hdist : 0 < dist x y ^ s := Real.rpow_pos_of_pos (dist_pos.2 hxy) s
      exact (div_le_iff₀ hdist).2 ((hH γ hγ).2 x hx y hy hxy)
    refine ⟨hβ, hK, hcd, hbddM, hbddH, ?_⟩
    exact (add_le_add (Finset.sum_le_sum hsupM) (Finset.sum_le_sum hsupH)).trans hsum

/-- Positivity of the Hölder order `β` for any member of `IsInHolderBall r β K D f`. -/
theorem IsInHolderBall.pos_exponent {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) : 0 < β :=
  ((isInHolderBall_def r β K D f).1 hf).1

/-- Nonnegativity of the radius `K` for any member of `IsInHolderBall r β K D f`. -/
theorem IsInHolderBall.nonneg_radius {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) : 0 ≤ K :=
  ((isInHolderBall_def r β K D f).1 hf).2.1

/-- Differentiability regularity `ContDiffOn ℝ (Real.holderOrder β) f D` for `IsInHolderBall`. -/
theorem IsInHolderBall.contDiffOn {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) :
    ContDiffOn ℝ (Real.holderOrder β) f D :=
  ((isInHolderBall_def r β K D f).1 hf).2.2.1

/-- Monotonicity of `IsInHolderBall` with respect to the ball radius `K`. -/
theorem IsInHolderBall.mono_radius {r : ℕ} {β K K' : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) (hKK' : K ≤ K') :
    IsInHolderBall r β K' D f := by
  rw [isInHolderBall_def] at hf ⊢
  exact ⟨hf.1, hf.2.1.trans hKK', hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.trans hKK'⟩

/-- Every multi-index partial derivative of order `≤ Real.holderOrder β` is bounded on `D`
by `K` for `f ∈ IsInHolderBall r β K D f`. -/
theorem IsInHolderBall.multiPartialDerivWithin_le {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f)
    {γ : Fin r → ℕ} (hγ : γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β))
    {x : Fin r → ℝ} (hx : x ∈ D) :
    |multiPartialDerivWithin D γ f x| ≤ K := by
  obtain ⟨_, _, _, M, H, hM, hH, hsum⟩ := (isInHolderBall_iff_exists_bounds r β K D f).1 hf
  have h1 : |multiPartialDerivWithin D γ f x| ≤ M γ := (hM γ hγ).2 x hx
  have h2 : M γ ≤ ∑ γ' ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), M γ' :=
    Finset.single_le_sum (fun γ' hγ' ↦ (hM γ' hγ').1) hγ
  have h3 : 0 ≤ ∑ γ' ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β), H γ' :=
    Finset.sum_nonneg fun γ' hγ' ↦ (hH γ' hγ').1
  linarith

/-- Any function in `IsInHolderBall r β K D f` is bounded on `D` by `K`. -/
theorem IsInHolderBall.norm_le {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) {x : Fin r → ℝ} (hx : x ∈ D) :
    |f x| ≤ K := by
  have h0 : (0 : MultiIndex r) ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β) :=
    MultiIndex.zero_mem_degreeLeFinset _ _
  simpa only [multiPartialDerivWithin_zero] using hf.multiPartialDerivWithin_le h0 hx

/-- On any convex set `D`, every function in `IsInHolderBall r β K D f` is `(min β 1)`-Hölder
continuous on `D` with constant `K.toNNReal`. -/
theorem IsInHolderBall.holderOnWith {r : ℕ} {β K : ℝ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} (hf : IsInHolderBall r β K D f) (hD : Convex ℝ D) :
    HolderOnWith K.toNNReal (min β 1).toNNReal f D := by
  have hβ0 : 0 < β := hf.pos_exponent
  have hK : 0 ≤ K := hf.nonneg_radius
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hm0 : Real.holderOrder β = 0 := Real.holderOrder_of_le_one hβ1
    have hmin : (min β 1).toNNReal = β.toNNReal := by rw [min_eq_left hβ1]
    rw [hmin]
    obtain ⟨_, _, _, M, H, hM, hH, hsum⟩ := (isInHolderBall_iff_exists_bounds r β K D f).1 hf
    have h0_mem : (0 : MultiIndex r) ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β) := by
      rw [hm0, MultiIndex.degreeEqFinset_zero]
      exact Finset.mem_singleton_self 0
    have hH0_le : H 0 ≤ K := by
      have h1 : H 0 ≤ ∑ γ ∈ MultiIndex.degreeEqFinset r (Real.holderOrder β), H γ :=
        Finset.single_le_sum (fun γ hγ ↦ (hH γ hγ).1) h0_mem
      have h2 : 0 ≤ ∑ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), M γ :=
        Finset.sum_nonneg fun γ hγ ↦ (hM γ hγ).1
      linarith
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal K hK, Real.coe_toNNReal β hβ0.le]
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, abs_zero]
      exact mul_nonneg hK (Real.rpow_nonneg dist_nonneg β)
    · have hdiff := (hH 0 h0_mem).2 x hx y hy hxy
      rw [multiPartialDerivWithin_zero, multiPartialDerivWithin_zero, hm0, Nat.cast_zero,
        sub_zero] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_right hH0_le (Real.rpow_nonneg dist_nonneg β))
  · have hmin : (min β 1).toNNReal = 1 := by rw [min_eq_right hβ1.le, Real.toNNReal_one]
    rw [hmin, holderOnWith_one]
    have hm1 : 1 ≤ Real.holderOrder β := by
      have hle := Real.le_holderOrder_add_one hβ0
      have hpos : (0 : ℝ) < (Real.holderOrder β : ℝ) := by linarith
      exact_mod_cast hpos
    have hcd1 : ContDiffOn ℝ 1 f D := hf.contDiffOn.of_le (Nat.cast_le.2 hm1)
    have hdiff : DifferentiableOn ℝ f D := hcd1.differentiableOn_one
    have hex : ∀ x : Fin r → ℝ, ∃ L : (Fin r → ℝ) →L[ℝ] ℝ,
        ∀ hx : x ∈ D, HasFDerivWithinAt f L D x ∧
          ∀ i : Fin r, L (Pi.single i 1) =
            multiPartialDerivWithin D (Pi.single i 1 : Fin r → ℕ) f x := by
      classical
      intro x
      by_cases hx : x ∈ D
      · obtain ⟨L, h1, h2⟩ := hasFDerivWithinAt_multiPartial hdiff hx
        exact ⟨L, fun _ ↦ ⟨h1, h2⟩⟩
      · exact ⟨0, fun h ↦ (hx h).elim⟩
    choose L hL using hex
    refine hD.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ (hL x hx).1) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hK]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : L x v = ∑ i : Fin r, v i * L x (Pi.single i 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have habs : |L x v| ≤ (∑ i : Fin r, |L x (Pi.single i 1)|) * ‖v‖ := by
      rw [hlin, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    obtain ⟨_, _, _, M, H, hM, hH, hsum⟩ := (isInHolderBall_iff_exists_bounds r β K D f).1 hf
    have hinj : Function.Injective (fun i : Fin r ↦ (Pi.single i 1 : Fin r → ℕ)) := by
      intro i j hij
      have h0 := congr_fun hij i
      by_cases h : i = j
      · exact h
      · simp [Pi.single_eq_of_ne h] at h0
    have hsub : Finset.univ.image (fun i : Fin r ↦ (Pi.single i 1 : Fin r → ℕ)) ⊆
        MultiIndex.degreeLeFinset r (Real.holderOrder β) := by
      intro γ hγ
      rcases Finset.mem_image.1 hγ with ⟨i, _, rfl⟩
      exact MultiIndex.single_mem_degreeLeFinset i hm1
    have hsum_single : ∑ i : Fin r, |L x (Pi.single i 1)| ≤ K := by
      calc
        ∑ i : Fin r, |L x (Pi.single i 1)|
            = ∑ i : Fin r, |multiPartialDerivWithin D (Pi.single i 1 : Fin r → ℕ) f x| := by
              simp_rw [(hL x hx).2]
        _ ≤ ∑ i : Fin r, M (Pi.single i 1 : Fin r → ℕ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi_mem : (Pi.single i 1 : MultiIndex r) ∈
                  MultiIndex.degreeLeFinset r (Real.holderOrder β) :=
                MultiIndex.single_mem_degreeLeFinset i hm1
              exact (hM _ hi_mem).2 x hx
        _ = ∑ γ ∈ Finset.univ.image (fun i : Fin r ↦ (Pi.single i 1 : Fin r → ℕ)), M γ := by
              rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
        _ ≤ ∑ γ ∈ MultiIndex.degreeLeFinset r (Real.holderOrder β), M γ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ hγ _ ↦ (hM γ hγ).1
        _ ≤ K := by
              linarith [Finset.sum_nonneg (s := MultiIndex.degreeEqFinset r (Real.holderOrder β))
                fun γ hγ ↦ (hH γ hγ).1]
    rw [Real.norm_eq_abs]
    exact habs.trans (mul_le_mul_of_nonneg_right hsum_single (norm_nonneg v))

/-- Embedding of `TauCeti.CkHolderSpace m α (Fin r → ℝ) ℝ` into `IsInHolderBall r (m + α) K D`
on any `UniqueDiffOn` set `D` for `0 < m + α` and `α ≤ 1`. -/
theorem isInHolderBall_of_ckHolderSpace {r m : ℕ} {α : ℝ≥0} {D : Set (Fin r → ℝ)}
    (hD : UniqueDiffOn ℝ D) (hpos : 0 < (m : ℝ) + α) (hα : α ≤ 1)
    (f : CkHolderSpace m α (Fin r → ℝ) ℝ) :
    IsInHolderBall r ((m : ℝ) + α)
      ((((MultiIndex.degreeLeFinset r (Real.holderOrder ((m : ℝ) + α))).card +
        (MultiIndex.degreeEqFinset r (Real.holderOrder ((m : ℝ) + α))).card : ℕ) : ℝ) *
        ‖f‖) D f := by
  let β : ℝ := (m : ℝ) + α
  let k : ℕ := Real.holderOrder β
  have hkm : k ≤ m := by
    have hlt : (k : ℝ) < (m : ℝ) + 1 := by
      have h1 : (k : ℝ) < β := Real.holderOrder_lt hpos
      have h2 : (α : ℝ) ≤ 1 := by exact_mod_cast hα
      linarith
    have hnat : k < m + 1 := by exact_mod_cast hlt
    omega
  have hcd : ContDiffOn ℝ k f D := (f.contDiff.of_le (Nat.cast_le.2 hkm)).contDiffOn
  rw [isInHolderBall_iff_exists_bounds]
  refine ⟨hpos, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg f), hcd,
    fun _ ↦ ‖f‖, fun _ ↦ ‖f‖, ?_, ?_, ?_⟩
  · intro γ hγ
    refine ⟨norm_nonneg f, fun x hx ↦ ?_⟩
    have hsum_le : ∑ i, γ i ≤ m := by
      rw [← MultiIndex.degree_def]
      exact (MultiIndex.mem_degreeLeFinset_iff.1 hγ).trans hkm
    rw [multiPartialDerivWithin_eq_iteratedFDeriv f.contDiff hD hsum_le hx, ← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.unit_le_opNorm _ (norm_multiIndexBasis_le_one γ)).trans
      (f.norm_iteratedFDeriv_apply_le hsum_le x)
  · intro γ hγ
    refine ⟨norm_nonneg f, fun x hx y hy _ ↦ ?_⟩
    have hsum_eq : ∑ i, γ i = k := by
      rw [← MultiIndex.degree_def]
      exact MultiIndex.mem_degreeEqFinset_iff.1 hγ
    have hsum_le : ∑ i, γ i ≤ m := hsum_eq.le.trans hkm
    rw [multiPartialDerivWithin_eq_iteratedFDeriv f.contDiff hD hsum_le hx,
      multiPartialDerivWithin_eq_iteratedFDeriv f.contDiff hD hsum_le hy,
      ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.unit_le_opNorm _ (norm_multiIndexBasis_le_one γ)).trans ?_
    rcases (NNReal.coe_nonneg α).eq_or_lt with hα0 | hα0
    · have hm_pos : 0 < m := by
        have : (0 : ℝ) < m := by rw [← hα0] at hpos; simpa using hpos
        exact_mod_cast this
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hk_eq : k = m' := by
        dsimp [k, β]
        rw [← hα0, add_zero, Real.holderOrder_natCast]
        omega
      have hs_eq : β - (k : ℝ) = 1 := by
        dsimp [β]
        rw [← hα0, add_zero, hk_eq]
        push_cast
        ring
      have hdiff_k : Differentiable ℝ (iteratedFDeriv ℝ m' f) :=
        f.contDiff.differentiable_iteratedFDeriv (by norm_cast; omega)
      have hlip : LipschitzWith ‖f‖₊ (iteratedFDeriv ℝ m' f) := by
        rw [← lipschitzOnWith_univ]
        refine convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hdiff_k.differentiableAt)
          (fun z _ ↦ ?_)
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
        exact f.norm_iteratedFDeriv_apply_le le_rfl z
      rw [iteratedFDeriv_congr_order (hsum_eq.trans hk_eq), hs_eq, Real.rpow_one]
      simpa [dist_eq_norm] using hlip.dist_le_mul x y
    · have hk_eq : k = m := holderOrder_natCast_add hα0 hα
      have hs_eq : β - (k : ℝ) = α := by
        dsimp [β]
        rw [hk_eq]
        ring
      rw [iteratedFDeriv_congr_order (hsum_eq.trans hk_eq), hs_eq]
      have hdist := f.memHolder_iteratedFDeriv.holderWith.dist_le x y
      rw [dist_eq_norm] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_right f.nnHolderNorm_iteratedFDeriv_le
        (Real.rpow_nonneg dist_nonneg _))
  · simp [Nat.cast_add, add_mul]

/-- Embedding of `TauCeti.CkHolderSpace m α (Fin r → ℝ) ℝ` into `IsInHolderBall r (m + α) K D`
when `0 < α ≤ 1` and `UniqueDiffOn ℝ D`. -/
theorem isInHolderBall_of_ckHolderSpace_of_pos {r m : ℕ} {α : ℝ≥0} {D : Set (Fin r → ℝ)}
    (hD : UniqueDiffOn ℝ D) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (f : CkHolderSpace m α (Fin r → ℝ) ℝ) :
    IsInHolderBall r ((m : ℝ) + α)
      ((((MultiIndex.degreeLeFinset r m).card +
        (MultiIndex.degreeEqFinset r m).card : ℕ) : ℝ) * ‖f‖) D f := by
  have h := isInHolderBall_of_ckHolderSpace hD
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (NNReal.coe_pos.2 hα0)) hα1 f
  rwa [holderOrder_natCast_add (NNReal.coe_pos.2 hα0) hα1] at h

/-- Sufficient bound criterion for membership in the `C^2` Hölder ball `IsInHolderBall r 2 K D f`
on a `UniqueDiffOn` set `D`: if `f` is `C^2` on `ℝ^r`, bounded by `M₀` on `D`, with Fréchet
derivative bounded by `M₁` and `L₁`-Lipschitz on `D`, then `f ∈ IsInHolderBall r 2 K D f` for
`K = 2 ^ r * max M₀ M₁ + 2 ^ r * L₁`. -/
theorem isInHolderBall_two_of_bounds {r : ℕ} {D : Set (Fin r → ℝ)}
    {f : (Fin r → ℝ) → ℝ} {M₀ M₁ L₁ : ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiff ℝ 2 f)
    (hM₀ : 0 ≤ M₀) (hL₁ : 0 ≤ L₁)
    (hb₀ : ∀ x ∈ D, |f x| ≤ M₀)
    (hb₁ : ∀ x ∈ D, ‖fderiv ℝ f x‖ ≤ M₁)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L₁ * dist x y) :
    IsInHolderBall r 2 ((2 : ℝ) ^ r * max M₀ M₁ + (2 : ℝ) ^ r * L₁) D f := by
  have hord : Real.holderOrder 2 = 1 := by rw [← Nat.cast_two, Real.holderOrder_natCast]
  have hM : 0 ≤ max M₀ M₁ := le_max_of_le_left hM₀
  have hK : 0 ≤ (2 : ℝ) ^ r * max M₀ M₁ + (2 : ℝ) ^ r * L₁ := by positivity
  rw [isInHolderBall_iff_exists_bounds]
  refine ⟨by norm_num, hK, ?_, fun _ ↦ max M₀ M₁, fun _ ↦ L₁, ?_, ?_, ?_⟩
  · rw [hord]
    exact (hf.of_le (by norm_num)).contDiffOn
  · intro γ hγ
    refine ⟨hM, fun x hx ↦ ?_⟩
    rw [hord] at hγ
    have hγ_le : ∑ i, γ i ≤ 1 := by
      rw [← MultiIndex.degree_def]
      exact MultiIndex.mem_degreeLeFinset_iff.1 hγ
    have hsum_le2 : ∑ i, γ i ≤ 2 := hγ_le.trans (by omega)
    rw [multiPartialDerivWithin_eq_iteratedFDeriv hf hD hsum_le2 hx, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.unit_le_opNorm _ (norm_multiIndexBasis_le_one γ)).trans ?_
    have hcases : ∑ i, γ i = 0 ∨ ∑ i, γ i = 1 := by omega
    rcases hcases with h0 | h1
    · rw [norm_iteratedFDeriv_congr_order h0 f x, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hb₀ x hx).trans (le_max_left M₀ M₁)
    · rw [norm_iteratedFDeriv_congr_order h1 f x, norm_iteratedFDeriv_one]
      exact (hb₁ x hx).trans (le_max_right M₀ M₁)
  · intro γ hγ
    refine ⟨hL₁, fun x hx y hy _ ↦ ?_⟩
    rw [hord] at hγ ⊢
    have hγ_eq : ∑ i, γ i = 1 := by
      rw [← MultiIndex.degree_def]
      exact MultiIndex.mem_degreeEqFinset_iff.1 hγ
    have hsum_le2 : ∑ i, γ i ≤ 2 := hγ_eq.le.trans (by omega)
    rw [multiPartialDerivWithin_eq_iteratedFDeriv hf hD hsum_le2 hx,
      multiPartialDerivWithin_eq_iteratedFDeriv hf hD hsum_le2 hy,
      ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.unit_le_opNorm _ (norm_multiIndexBasis_le_one γ)).trans ?_
    rw [iteratedFDeriv_congr_order hγ_eq]
    have hdist1 : ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ =
        ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, ← sub_apply]
        calc
          ‖(fderiv ℝ f x - fderiv ℝ f y) (m 0)‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖m 0‖ :=
            (fderiv ℝ f x - fderiv ℝ f y).le_opNorm (m 0)
          _ = ‖fderiv ℝ f x - fderiv ℝ f y‖ * ∏ j : Fin 1, ‖m j‖ := by simp
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have hev : (fderiv ℝ f x - fderiv ℝ f y) v =
            (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y) (fun _ : Fin 1 ↦ v) := by
          simp [iteratedFDeriv_one_apply]
        rw [hev]
        calc
          ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y) (fun _ : Fin 1 ↦ v)‖
              ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ *
                ∏ _ : Fin 1, ‖v‖ :=
                (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ * ‖v‖ := by simp
    rw [hdist1]
    have hexp : (2 : ℝ) - (1 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    exact hlip x hx y hy
  · rw [hord, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hc_le : (MultiIndex.degreeLeFinset r 1).card ≤ 2 ^ r := by
      rw [MultiIndex.card_degreeLeFinset, Nat.choose_one_right]
      exact Nat.lt_two_pow_self
    have hc1 : ((MultiIndex.degreeLeFinset r 1).card : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast hc_le
    have hc2 : ((MultiIndex.degreeEqFinset r 1).card : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast
        (Finset.card_le_card (MultiIndex.degreeEqFinset_subset_degreeLeFinset le_rfl)).trans hc_le
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 hM) (mul_le_mul_of_nonneg_right hc2 hL₁)

/-! ### 4. Hierarchical Composite Hölder Classes and Effective Exponents -/

/-- Evaluates a sequence of `n` layer maps `(Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ)`
on an input vector `x : Fin (d 0) → ℝ` via `Fin.dfoldl`. -/
def evalCompositeLayers {n : ℕ} {d : Fin (n + 1) → ℕ}
    (g : (i : Fin n) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ))
    (x : Fin (d 0) → ℝ) : Fin (d (Fin.last n)) → ℝ :=
  Fin.dfoldl n (fun k ↦ Fin (d k) → ℝ) g x

/-- Definitional unfolding of `CompositeHolder.evalCompositeLayers`. -/
theorem evalCompositeLayers_def {n : ℕ} {d : Fin (n + 1) → ℕ}
    (g : (i : Fin n) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ))
    (x : Fin (d 0) → ℝ) :
    evalCompositeLayers g x = Fin.dfoldl n (fun k ↦ Fin (d k) → ℝ) g x := by
  rfl

/-- Zero-layer composition reduces to the identity map. -/
@[simp]
theorem evalCompositeLayers_zero {d : Fin 1 → ℕ}
    (g : (i : Fin 0) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ))
    (x : Fin (d 0) → ℝ) :
    evalCompositeLayers g x = x := by
  rw [evalCompositeLayers_def]
  exact Fin.dfoldl_zero (α := fun k ↦ Fin (d k) → ℝ) g x

/-- Recursive peeling of the first layer `g 0` in `evalCompositeLayers`. -/
theorem evalCompositeLayers_succ {n : ℕ} {d : Fin (n + 2) → ℕ}
    (g : (i : Fin (n + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ))
    (x : Fin (d 0) → ℝ) :
    evalCompositeLayers g x =
      evalCompositeLayers (d := d ∘ Fin.succ) (fun i ↦ g i.succ) (g 0 x) := by
  rw [evalCompositeLayers_def, evalCompositeLayers_def]
  exact Fin.dfoldl_succ (α := fun k ↦ Fin (d k) → ℝ) g x

/-- Schmidt-Hieber's hierarchical composite Hölder function class
$\mathcal{G}(q, \mathbf{d}, \mathbf{t}, \boldsymbol{\beta}, K)$: functions
`f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)` admitting a `(q + 1)`-layer
representation `g 0, ..., g q` on hyperrectangles `[a_i, b_i]^{d_i}` (`|a_i|, |b_i| ≤ K`)
where each coordinate `g i · j` depends on at most `t i` input coordinates via a function in
$\mathcal{C}_{t_i}^{\beta_i}([a_i, b_i]^{t_i}, K)$. -/
def IsCompositeHolder (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K : ℝ)
    (f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)) : Prop :=
  ∃ (a b : Fin (q + 2) → ℝ)
    (g : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ)),
    (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
    (∀ i, Set.MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
      (boxSet (d i.succ) (a i.succ) (b i.succ))) ∧
    (∀ (i : Fin (q + 1)) (j : Fin (d i.succ)),
      ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
        Function.Injective idx ∧
        IsInHolderBall (t i) (β i) K (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
        ∀ x, g i x j = h (x ∘ idx)) ∧
    Set.EqOn f (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0))

/-- Definitional unfolding of `CompositeHolder.IsCompositeHolder`. -/
theorem isCompositeHolder_def (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K : ℝ)
    (f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)) :
    IsCompositeHolder q d t β K f ↔
      ∃ (a b : Fin (q + 2) → ℝ)
        (g : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ)),
        (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
        (∀ i, Set.MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
          (boxSet (d i.succ) (a i.succ) (b i.succ))) ∧
        (∀ (i : Fin (q + 1)) (j : Fin (d i.succ)),
          ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
            Function.Injective idx ∧
            IsInHolderBall (t i) (β i) K (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
            ∀ x, g i x j = h (x ∘ idx)) ∧
        Set.EqOn f (Fin.dfoldl (q + 1) (fun k ↦ Fin (d k) → ℝ) g) (boxSet (d 0) (a 0) (b 0)) := by
  rfl

/-- Schmidt-Hieber's effective smoothness exponent at layer `i`:
$\beta_i^* = \beta_i \prod_{l > i} \min(\beta_l, 1)$. -/
def effectiveHolderExponent {q : ℕ} (β : Fin (q + 1) → ℝ) (i : Fin (q + 1)) : ℝ :=
  β i * ∏ l ∈ Finset.univ.filter (fun l ↦ i < l), min (β l) 1

/-- Definitional unfolding of `CompositeHolder.effectiveHolderExponent`. -/
theorem effectiveHolderExponent_def {q : ℕ} (β : Fin (q + 1) → ℝ) (i : Fin (q + 1)) :
    effectiveHolderExponent β i =
      β i * ∏ l ∈ Finset.univ.filter (fun l ↦ i < l), min (β l) 1 := by
  rfl

/-- At the output layer `Fin.last q`, `effectiveHolderExponent β (Fin.last q) = β (Fin.last q)`. -/
@[simp]
theorem effectiveHolderExponent_last {q : ℕ} (β : Fin (q + 1) → ℝ) :
    effectiveHolderExponent β (Fin.last q) = β (Fin.last q) := by
  have hempty : Finset.univ.filter (fun l : Fin (q + 1) ↦ Fin.last q < l) = ∅ := by
    ext l
    simp [Fin.le_last l]
  rw [effectiveHolderExponent_def, hempty, Finset.prod_empty, mul_one]

/-- Positivity of `effectiveHolderExponent β i` when all layer exponents `β j` are positive. -/
theorem effectiveHolderExponent_pos {q : ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ j, 0 < β j)
    (i : Fin (q + 1)) :
    0 < effectiveHolderExponent β i := by
  rw [effectiveHolderExponent_def]
  refine mul_pos (hβ i) (Finset.prod_pos fun l _ ↦ ?_)
  exact lt_min (hβ l) zero_lt_one

/-- Nonnegativity of `effectiveHolderExponent β i` when all layer exponents `β j` are
nonnegative. -/
theorem effectiveHolderExponent_nonneg {q : ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (i : Fin (q + 1)) :
    0 ≤ effectiveHolderExponent β i := by
  rw [effectiveHolderExponent_def]
  refine mul_nonneg (hβ i) (Finset.prod_nonneg fun l _ ↦ ?_)
  exact le_min (hβ l) zero_le_one

/-- Schmidt-Hieber's nonparametric minimax convergence rate for composite Hölder regression:
$\phi_N = \max_{i=0,\dots,q} N^{-2\beta_i^* / (2\beta_i^* + t_i)}$. -/
def compositeHolderRate (N : ℕ) (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ (N : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
      (2 * effectiveHolderExponent β i + (t i : ℝ))))

/-- Definitional unfolding of `CompositeHolder.compositeHolderRate`. -/
theorem compositeHolderRate_def (N : ℕ) (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) :
    compositeHolderRate N q t β =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (N : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ)))) := by
  rfl

/-- Positivity of `compositeHolderRate N q t β` for `1 ≤ N`. -/
theorem compositeHolderRate_pos {N : ℕ} (hN : 1 ≤ N) (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) :
    0 < compositeHolderRate N q t β := by
  rw [compositeHolderRate_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hterm : 0 < (N : ℝ) ^ (-(2 * effectiveHolderExponent β 0) /
      (2 * effectiveHolderExponent β 0 + (t 0 : ℝ))) :=
    Real.rpow_pos_of_pos hN_pos _
  exact hterm.trans_le (Finset.le_sup'
    (f := fun i ↦ (N : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
      (2 * effectiveHolderExponent β i + (t i : ℝ))))
    (Finset.mem_univ (0 : Fin (q + 1))))

/-- Upper bound `compositeHolderRate N q t β ≤ 1` for `1 ≤ N` and positive layer exponents. -/
theorem compositeHolderRate_le_one {N : ℕ} (hN : 1 ≤ N) {q : ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i) :
    compositeHolderRate N q t β ≤ 1 := by
  rw [compositeHolderRate_def]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have heff : 0 < effectiveHolderExponent β i := effectiveHolderExponent_pos hβ i
  have hden : 0 < 2 * effectiveHolderExponent β i + (t i : ℝ) := by positivity
  have hexp : -(2 * effectiveHolderExponent β i) /
      (2 * effectiveHolderExponent β i + (t i : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp

/-! ### 5. Global Hölder Regularity, Continuity, and Boundedness of Composite Functions -/

private lemma lipschitzWith_comp_coord {m n : ℕ} (idx : Fin m → Fin n) :
    LipschitzWith 1 (fun x : Fin n → ℝ ↦ x ∘ idx) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
  exact norm_le_pi_norm (x - y) (idx k)

private lemma mapsTo_comp_coord_boxSet {m n : ℕ} (idx : Fin m → Fin n) (a b : ℝ) :
    Set.MapsTo (fun x : Fin n → ℝ ↦ x ∘ idx) (boxSet n a b) (boxSet m a b) := by
  intro x hx
  rw [mem_boxSet_iff] at hx ⊢
  intro k
  exact hx (idx k)

private lemma layer_holderOnWith {d_in d_out t_i : ℕ} {β_i K a_in b_in : ℝ}
    (hβ : 0 < β_i) (hK : 0 ≤ K)
    {g : (Fin d_in → ℝ) → (Fin d_out → ℝ)}
    (hg : ∀ j : Fin d_out,
      ∃ (idx : Fin t_i → Fin d_in) (h : (Fin t_i → ℝ) → ℝ),
        Function.Injective idx ∧
        IsInHolderBall t_i β_i K (boxSet t_i a_in b_in) h ∧
        ∀ x, g x j = h (x ∘ idx)) :
    HolderOnWith K.toNNReal (min β_i 1).toNNReal g (boxSet d_in a_in b_in) := by
  have hα0 : 0 ≤ min β_i 1 := le_min hβ.le zero_le_one
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal K hK, Real.coe_toNNReal (min β_i 1) hα0]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (Real.rpow_nonneg dist_nonneg _))).2 fun j ↦ ?_
  obtain ⟨idx, h, _, hh, hgx⟩ := hg j
  have hcomp : HolderOnWith K.toNNReal (min β_i 1).toNNReal
      (fun z : Fin d_in → ℝ ↦ h (z ∘ idx)) (boxSet d_in a_in b_in) := by
    have h1 := (hh.holderOnWith (convex_boxSet t_i a_in b_in)).comp
      ((lipschitzWith_comp_coord idx).holderWith.holderOnWith (boxSet d_in a_in b_in))
      (mapsTo_comp_coord_boxSet idx a_in b_in)
    rw [NNReal.one_rpow, mul_one, mul_one] at h1
    exact h1
  have hdist := hcomp.dist_le hx hy
  rw [Real.dist_eq, Real.coe_toNNReal K hK, Real.coe_toNNReal (min β_i 1) hα0,
    ← hgx x, ← hgx y] at hdist
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hdist

private lemma evalCompositeLayers_mapsTo {n : ℕ} {d : Fin (n + 1) → ℕ} {a b : Fin (n + 1) → ℝ}
    {g : (i : Fin n) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ)}
    (hmaps : ∀ i, Set.MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
      (boxSet (d i.succ) (a i.succ) (b i.succ))) :
    Set.MapsTo (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0))
      (boxSet (d (Fin.last n)) (a (Fin.last n)) (b (Fin.last n))) := by
  induction n with
  | zero =>
    intro x hx
    simpa [evalCompositeLayers_zero] using hx
  | succ n ih =>
    intro x hx
    rw [evalCompositeLayers_succ]
    exact ih (d := d ∘ Fin.succ) (a := a ∘ Fin.succ) (b := b ∘ Fin.succ)
      (g := fun i ↦ g i.succ) (fun i ↦ hmaps i.succ) (hmaps 0 hx)

private lemma evalCompositeLayers_exists_holderOnWith {n : ℕ} {d : Fin (n + 1) → ℕ}
    {t : Fin n → ℕ} {β : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) {a b : Fin (n + 1) → ℝ}
    {g : (i : Fin n) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ)}
    (hmaps : ∀ i, Set.MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
      (boxSet (d i.succ) (a i.succ) (b i.succ)))
    (hcoord : ∀ (i : Fin n) (j : Fin (d i.succ)),
      ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
        Function.Injective idx ∧
        IsInHolderBall (t i) (β i) K (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
        ∀ x, g i x j = h (x ∘ idx))
    (hβ : ∀ i, 0 < β i) :
    ∃ C : ℝ≥0,
      HolderOnWith C (∏ i : Fin n, min (β i) 1).toNNReal
        (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have hexp : (∏ i : Fin 0, min (β i) 1).toNNReal = 1 := by simp
    rw [hexp]
    intro x hx y hy
    simp [evalCompositeLayers_zero, ENNReal.rpow_one]
  | succ n ih =>
    obtain ⟨C', hC'⟩ := ih (d := d ∘ Fin.succ) (t := t ∘ Fin.succ) (β := β ∘ Fin.succ)
      (a := a ∘ Fin.succ) (b := b ∘ Fin.succ) (g := fun i ↦ g i.succ)
      (fun i ↦ hmaps i.succ) (fun i ↦ hcoord i.succ) (fun i ↦ hβ i.succ)
    have h0 : HolderOnWith K.toNNReal (min (β 0) 1).toNNReal
        (g 0) (boxSet (d 0) (a 0) (b 0)) :=
      layer_holderOnWith (hβ 0) hK (hcoord 0)
    have hcomp := hC'.comp h0 (hmaps 0)
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, min (β i.succ) 1 :=
      Finset.prod_nonneg fun i _ ↦ le_min (hβ i.succ).le zero_le_one
    have hexp : (∏ i : Fin n, min (β i.succ) 1).toNNReal * (min (β 0) 1).toNNReal =
        (∏ i : Fin (n + 1), min (β i) 1).toNNReal := by
      rw [← Real.toNNReal_mul hprod_nonneg, Fin.prod_univ_succ, mul_comm]
    refine ⟨C' * K.toNNReal ^ ((∏ i : Fin n, min (β i.succ) 1).toNNReal : ℝ), ?_⟩
    intro x hx y hy
    rw [evalCompositeLayers_succ, evalCompositeLayers_succ, ← hexp]
    exact hcomp x hx y hy

/-- Every function in `IsCompositeHolder q d t β K` (with positive layer exponents `β i > 0`)
is Hölder continuous on its input box `boxSet (d 0) (a 0) (b 0)` with exponent
`∏ i : Fin (q + 1), min (β i) 1`. -/
theorem IsCompositeHolder.exists_holderOnWith {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K : ℝ}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolder q d t β K f) (hβ : ∀ i, 0 < β i) :
    ∃ (a b : Fin (q + 2) → ℝ) (C : ℝ≥0),
      (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      HolderOnWith C (∏ i : Fin (q + 1), min (β i) 1).toNNReal f
        (boxSet (d 0) (a 0) (b 0)) := by
  obtain ⟨a, b, g, hab, hmaps, hcoord, heq⟩ := hf
  have hK : 0 ≤ K := (abs_nonneg (a 0)).trans (hab 0).2.1
  obtain ⟨C, hC⟩ := evalCompositeLayers_exists_holderOnWith hK hmaps hcoord hβ
  refine ⟨a, b, C, hab, fun x hx y hy ↦ ?_⟩
  rw [heq hx, heq hy]
  exact hC x hx y hy

/-- Every function in `IsCompositeHolder q d t β K` (with positive layer exponents `β i > 0`)
is continuous on its input box `boxSet (d 0) (a 0) (b 0)`. -/
theorem IsCompositeHolder.continuousOn {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K : ℝ}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolder q d t β K f) (hβ : ∀ i, 0 < β i) :
    ∃ a b : Fin (q + 2) → ℝ,
      (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      ContinuousOn f (boxSet (d 0) (a 0) (b 0)) := by
  obtain ⟨a, b, C, hab, hC⟩ := hf.exists_holderOnWith hβ
  have hexp_pos : 0 < (∏ i : Fin (q + 1), min (β i) 1).toNNReal :=
    Real.toNNReal_pos.2 (Finset.prod_pos fun i _ ↦ lt_min (hβ i) zero_lt_one)
  exact ⟨a, b, hab, hC.continuousOn hexp_pos⟩

/-- Every function in `IsCompositeHolder q d t β K` is uniformly bounded in sup-norm by `K`
on its input box `boxSet (d 0) (a 0) (b 0)`. -/
theorem IsCompositeHolder.exists_norm_le {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K : ℝ}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolder q d t β K f) :
    ∃ a b : Fin (q + 2) → ℝ,
      (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      ∀ x ∈ boxSet (d 0) (a 0) (b 0), ‖f x‖ ≤ K := by
  obtain ⟨a, b, g, hab, hmaps, _, heq⟩ := hf
  refine ⟨a, b, hab, fun x hx ↦ ?_⟩
  rw [heq hx]
  have hmem := evalCompositeLayers_mapsTo hmaps hx
  exact (norm_le_max_abs_of_mem_boxSet hmem).trans
    (max_le (hab (Fin.last (q + 1))).2.1 (hab (Fin.last (q + 1))).2.2)

/-- Every function in `IsCompositeHolder q d t β K` has a bounded image on its input box
`boxSet (d 0) (a 0) (b 0)`. -/
theorem IsCompositeHolder.bddOn {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K : ℝ}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolder q d t β K f) :
    ∃ a b : Fin (q + 2) → ℝ,
      (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      Bornology.IsBounded (f '' boxSet (d 0) (a 0) (b 0)) := by
  obtain ⟨a, b, hab, hnorm⟩ := hf.exists_norm_le
  refine ⟨a, b, hab, isBounded_iff_forall_norm_le.2 ⟨K, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hnorm x hx

/-! ### 6. Non-Vacuity Witness: Two-Layer Quadratic Ridge Function -/

private def ridgeLinearLayer (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (x 0 + x 1) / 4

private def ridgeSquareLayer (y : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (y 0) ^ 2

private lemma ridgeLinear_isInHolderBall :
    IsInHolderBall 2 2 8 (boxSet 2 (-1) 1) (fun u : Fin 2 → ℝ ↦ (u 0 + u 1) / 4) := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
      ((1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hL_eq : (fun u : Fin 2 → ℝ ↦ (u 0 + u 1) / 4) = L := by
    ext u
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hcd : ContDiff ℝ 2 (fun u : Fin 2 → ℝ ↦ (u 0 + u 1) / 4) := by
    rw [hL_eq]
    exact L.contDiff
  have hfderiv : ∀ u : Fin 2 → ℝ,
      fderiv ℝ (fun w : Fin 2 → ℝ ↦ (w 0 + w 1) / 4) u = L := by
    intro u
    rw [hL_eq]
    exact L.fderiv
  have hb₀ : ∀ u ∈ boxSet 2 (-1) 1, |(u 0 + u 1) / 4| ≤ 1 / 2 := by
    intro u hu
    obtain ⟨h0l, h0u⟩ := mem_boxSet_iff.1 hu 0
    obtain ⟨h1l, h1u⟩ := mem_boxSet_iff.1 hu 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hb₁ : ∀ u ∈ boxSet 2 (-1) 1,
      ‖fderiv ℝ (fun w : Fin 2 → ℝ ↦ (w 0 + w 1) / 4) u‖ ≤ 1 / 2 := by
    intro u _
    rw [hfderiv u]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hv0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
    have htri : |(1 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1| ≤
        (1 / 4 : ℝ) * |v 0| + (1 / 4 : ℝ) * |v 1| := by
      calc
        |(1 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1|
            ≤ |(1 / 4 : ℝ) * v 0| + |(1 / 4 : ℝ) * v 1| := abs_add_le _ _
        _ = (1 / 4 : ℝ) * |v 0| + (1 / 4 : ℝ) * |v 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hlip : ∀ u ∈ boxSet 2 (-1) 1, ∀ v ∈ boxSet 2 (-1) 1,
      ‖fderiv ℝ (fun w : Fin 2 → ℝ ↦ (w 0 + w 1) / 4) u -
        fderiv ℝ (fun w : Fin 2 → ℝ ↦ (w 0 + w 1) / 4) v‖ ≤ 0 * dist u v := by
    intro u _ v _
    rw [hfderiv u, hfderiv v, sub_self, norm_zero, zero_mul]
  exact (isInHolderBall_two_of_bounds (uniqueDiffOn_boxSet 2 (by norm_num)) hcd
    (by norm_num) le_rfl hb₀ hb₁ hlip).mono_radius (by norm_num)

private lemma ridgeSquare_isInHolderBall :
    IsInHolderBall 1 2 8 (boxSet 1 (-1) 1) (fun v : Fin 1 → ℝ ↦ (v 0) ^ 2) := by
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have h_eq : (fun v : Fin 1 → ℝ ↦ (v 0) ^ 2) = fun v ↦ p₀ v * p₀ v := by
    ext v
    simp [p₀, sq]
  have hcd : ContDiff ℝ 2 (fun v : Fin 1 → ℝ ↦ (v 0) ^ 2) := by
    rw [h_eq]
    exact ContDiff.mul p₀.contDiff p₀.contDiff
  have hfderiv : ∀ v : Fin 1 → ℝ,
      fderiv ℝ (fun w : Fin 1 → ℝ ↦ (w 0) ^ 2) v = (2 * v 0) • p₀ := by
    intro v
    have hhas : HasFDerivAt (fun w : Fin 1 → ℝ ↦ p₀ w * p₀ w) (p₀ v • p₀ + p₀ v • p₀) v :=
      p₀.hasFDerivAt.mul p₀.hasFDerivAt
    have hsmul : p₀ v • p₀ + p₀ v • p₀ = (2 * v 0) • p₀ := by
      ext w
      simp only [p₀, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [h_eq, hhas.fderiv, hsmul]
  have hb₀ : ∀ v ∈ boxSet 1 (-1) 1, |(v 0) ^ 2| ≤ 1 := by
    intro v hv
    obtain ⟨h0l, h0u⟩ := mem_boxSet_iff.1 hv 0
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hb₁ : ∀ v ∈ boxSet 1 (-1) 1,
      ‖fderiv ℝ (fun w : Fin 1 → ℝ ↦ (w 0) ^ 2) v‖ ≤ 2 := by
    intro v hv
    obtain ⟨h0l, h0u⟩ := mem_boxSet_iff.1 hv 0
    rw [hfderiv v]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
    simp only [p₀, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs]
    have hu0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have hv0 : |v 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc
      |2 * v 0 * u 0| = 2 * |v 0| * |u 0| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * 1 * ‖u‖ := by gcongr
      _ = 2 * ‖u‖ := by ring
  have hlip : ∀ v ∈ boxSet 1 (-1) 1, ∀ w ∈ boxSet 1 (-1) 1,
      ‖fderiv ℝ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) v -
        fderiv ℝ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) w‖ ≤ 2 * dist v w := by
    intro v _ w _
    rw [hfderiv v, hfderiv w]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two dist_nonneg) fun u ↦ ?_
    simp only [p₀, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hu0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have hcoord : |v 0 - w 0| ≤ dist v w := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (v - w) 0
    calc
      |2 * v 0 * u 0 - 2 * w 0 * u 0| = 2 * |v 0 - w 0| * |u 0| := by
        rw [show 2 * v 0 * u 0 - 2 * w 0 * u 0 = 2 * (v 0 - w 0) * u 0 by ring, abs_mul,
          abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * dist v w * ‖u‖ := by gcongr
  exact (isInHolderBall_two_of_bounds (uniqueDiffOn_boxSet 1 (by norm_num)) hcd
    zero_le_one zero_le_two hb₀ hb₁ hlip).mono_radius (by norm_num)

/-- Non-vacuity witness: the two-layer quadratic ridge function
`(x₀, x₁) ↦ ((x₀ + x₁) / 4)^2` belongs to the hierarchical composite Hölder class
`IsCompositeHolder 1 ![2, 1, 1] ![2, 1] ![2, 2] 8`. -/
theorem isCompositeHolder_quadraticRidge :
    IsCompositeHolder 1 ![2, 1, 1] ![2, 1] ![2, 2] 8
      (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ ((x 0 + x 1) / 4) ^ 2) := by
  let a : Fin 3 → ℝ := fun _ ↦ -1
  let b : Fin 3 → ℝ := fun _ ↦ 1
  let g : (i : Fin 2) → (Fin ((![2, 1, 1] : Fin 3 → ℕ) i.castSucc) → ℝ) →
      (Fin ((![2, 1, 1] : Fin 3 → ℕ) i.succ) → ℝ)
    | ⟨0, _⟩ => ridgeLinearLayer
    | ⟨1, _⟩ => ridgeSquareLayer
  refine ⟨a, b, g, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [a, b]
    norm_num
  · intro i
    rcases i with ⟨_ | _ | n, hn⟩
    · intro x hx
      rw [mem_boxSet_iff]
      intro _
      obtain ⟨h0l, h0u⟩ := mem_boxSet_iff.1 hx (0 : Fin 2)
      obtain ⟨h1l, h1u⟩ := mem_boxSet_iff.1 hx (1 : Fin 2)
      dsimp [g, ridgeLinearLayer, a, b]
      constructor <;> linarith
    · intro y hy
      rw [mem_boxSet_iff]
      intro _
      obtain ⟨h0l, h0u⟩ := mem_boxSet_iff.1 hy (0 : Fin 1)
      dsimp [g, ridgeSquareLayer, a, b]
      constructor <;> nlinarith
    · omega
  · intro i
    rcases i with ⟨_ | _ | n, hn⟩
    · intro _
      refine ⟨id, fun u : Fin 2 → ℝ ↦ (u 0 + u 1) / 4, Function.injective_id, ?_, fun x ↦ rfl⟩
      simpa [a, b] using ridgeLinear_isInHolderBall
    · intro _
      refine ⟨id, fun v : Fin 1 → ℝ ↦ (v 0) ^ 2, Function.injective_id, ?_, fun y ↦ rfl⟩
      simpa [a, b] using ridgeSquare_isInHolderBall
    · omega
  · intro x _
    rw [evalCompositeLayers_succ, evalCompositeLayers_succ, evalCompositeLayers_zero]
    rfl

end CompositeHolder
