module

public import PaperLib.Combinatorics.Discrepancy.GaussianSlab

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Symmetric Polar Bodies, Coordinate Steiner Symmetrization, and Volume-Product Bounds

This module develops the geometric and measure-theoretic prerequisites for the
Gluskin--Giannopoulos--Rothvoss convex-body fractional partial coloring theorem:

1. **Polar bodies, coordinate sign-flips, and coordinate sections** (`Discrepancy.polarBody`,
   `Discrepancy.flipCoord`, `Discrepancy.coordZeroExtend`, `Discrepancy.coordSection`):
   closedness, convexity, $0$-symmetry, compactness when the primal $0$-symmetric body has positive
   Lebesgue volume, and stability of coordinate sections under convexity, compactness, and
   $0$-symmetry.
2. **Coordinate Steiner symmetrization and volume-product bound** (`Discrepancy.coordSteiner`,
   `Discrepancy.volume_real_le_two_pow_mul_volume_real_coordSection`,
   `Discrepancy.volume_real_mul_volume_real_polarBody_le_pi`,
   `Discrepancy.volume_real_mul_volume_real_polarBody_le`):
   algebraic coordinate Steiner symmetrization, preservation of convexity, compactness,
   $0$-symmetry, and Lebesgue volume, the Meyer--Pajor / Campi--Gronchi monotonicity of polar
   volume, the coordinate-section volume lower bound $\mathrm{vol}(K) \le 2^m \mathrm{vol}(K_J)$,
   and the Ball--Pajor Prékopa--Leindler proof of $\mathrm{vol}(L)\,\mathrm{vol}(L^\circ) \le
   (2 \pi e / d)^d \le (16 e / d)^d$.

## Main declarations

* `Discrepancy.polarBody`, `Discrepancy.polarBody_def`, `Discrepancy.mem_polarBody_iff`,
  `Discrepancy.isCompact_polarBody`: polar body $K^\circ$ and its compactness.
* `Discrepancy.coordSteiner`, `Discrepancy.volume_coordSteiner`,
  `Discrepancy.volume_polarBody_le_coordSteiner`: coordinate Steiner symmetrization and polar
  monotonicity.
* `Discrepancy.coordZeroExtend`, `Discrepancy.coordSection`,
  `Discrepancy.volume_real_le_two_pow_mul_volume_real_coordSection`,
  `Discrepancy.pow_le_volume_real_coordSection`: coordinate sections and their volume lower
  bounds.
* `Discrepancy.volume_real_mul_volume_real_polarBody_le_pi`,
  `Discrepancy.volume_real_mul_volume_real_polarBody_le`,
  `Discrepancy.volume_real_mul_volume_real_polarBody_fintype_le`: symmetric polar volume-product
  upper bounds.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Pointwise ENNReal

namespace Discrepancy

section PolarAndSteiner

/-- The polar body $K^\circ = \{w \in \mathbb{R}^\iota \mid \forall z \in K,\,
\sum_i w_i z_i \le 1\}$ of a subset $K \subseteq \mathbb{R}^\iota$ on a finite index type
$\iota$. -/
def polarBody {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {w : ι → ℝ | ∀ z ∈ K, ∑ i, w i * z i ≤ 1}

/-- Explicit definitional formula for `Discrepancy.polarBody`. -/
theorem polarBody_def {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    polarBody K = {w : ι → ℝ | ∀ z ∈ K, ∑ i, w i * z i ≤ 1} := rfl

/-- Membership characterization for `Discrepancy.polarBody`. -/
theorem mem_polarBody_iff {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {w : ι → ℝ} :
    w ∈ polarBody K ↔ ∀ z ∈ K, ∑ i, w i * z i ≤ 1 := Iff.rfl

/-- The origin belongs to `polarBody K` for every subset $K \subseteq \mathbb{R}^\iota$. -/
theorem zero_mem_polarBody {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    (0 : ι → ℝ) ∈ polarBody K := by intro z _; simp

/-- Inclusion is contravariant under `polarBody`. -/
theorem polarBody_anti {ι : Type*} [Fintype ι] {K₁ K₂ : Set (ι → ℝ)} (h : K₁ ⊆ K₂) :
    polarBody K₂ ⊆ polarBody K₁ := fun _ hw z hz ↦ hw z (h hz)

/-- For every subset $K \subseteq \mathbb{R}^\iota$, `polarBody K` is convex. -/
theorem convex_polarBody {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    Convex ℝ (polarBody K) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab z hz
  have hlin : ∑ i, (a * w₁ i + b * w₂ i) * z i =
      a * (∑ i, w₁ i * z i) + b * (∑ i, w₂ i * z i) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]; nlinarith [hw₁ z hz, hw₂ z hz]

/-- For every subset $K \subseteq \mathbb{R}^\iota$, `polarBody K` is closed. -/
theorem isClosed_polarBody {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ z ∈ K, {w : ι → ℝ | ∑ i, w i * z i ≤ 1} := by ext w; simp [polarBody]
  rw [heq]; refine isClosed_biInter fun z _ ↦ isClosed_le ?_ continuous_const; fun_prop

/-- If $K \subseteq \mathbb{R}^\iota$ is $0$-symmetric, then `polarBody K` is $0$-symmetric. -/
theorem isZeroSymmetric_polarBody {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsZeroSymmetric K) : IsZeroSymmetric (polarBody K) := by
  intro w hw z hz
  have hneg : ∑ i, (-w) i * z i = ∑ i, w i * (-z) i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg]; exact hw (-z) (hK z hz)

/-- If $L \subseteq \mathbb{R}^\iota$ is $0$-symmetric and has strictly positive Lebesgue volume,
then `polarBody L` is compact. -/
theorem isCompact_polarBody {ι : Type*} [Fintype ι] {L : Set (ι → ℝ)}
    (hL_symm : IsZeroSymmetric L) (hvol : 0 < volume.real L) : IsCompact (polarBody L) := by
  classical
  have hvol_ne : volume L ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hvol
  have hspan_top : Submodule.span ℝ L = ⊤ := by
    by_contra hne
    exact hvol_ne (measure_mono_null Submodule.subset_span
      (Measure.addHaar_submodule volume (Submodule.span ℝ L) hne))
  have hbound : ∀ i : ι, ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ polarBody L, |w i| ≤ B := fun i ↦ by
    let ei : ι → ℝ := Pi.single i (1 : ℝ)
    have hmem : ei ∈ Submodule.span ℝ L := by rw [hspan_top]; exact Submodule.mem_top
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hmem
    refine ⟨∑ z ∈ c.support, |c z|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun w hw ↦ ?_⟩
    have hw_abs : ∀ z ∈ L, |∑ k, w k * z k| ≤ 1 := fun z hz ↦ abs_le.mpr ⟨by
      have h := hw (-z) (hL_symm z hz)
      have heq : ∑ k, w k * (-z) k = -(∑ k, w k * z k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.neg_apply]; ring
      linarith, hw z hz⟩
    have hwi : w i = ∑ k, w k * ei k := by
      have hterm : ∀ k : ι, w k * ei k = if k = i then w i else 0 :=
        fun k ↦ by by_cases hki : k = i <;> simp [ei, hki]
      simp [hterm]
    have hlin : ∑ k, w k * ei k = ∑ z ∈ c.support, c z * (∑ k, w k * z k) := by
      have heq_ei : (ei : ι → ℝ) = ∑ z ∈ c.support, c z • z := hc_sum.symm
      rw [heq_ei]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ k, w k * ∑ z ∈ c.support, c z * z k
          = ∑ k, ∑ z ∈ c.support, c z * (w k * z k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
        _ = ∑ z ∈ c.support, c z * ∑ k, w k * z k := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hwi, hlin]
    calc |∑ z ∈ c.support, c z * ∑ k, w k * z k|
        ≤ ∑ z ∈ c.support, |c z * ∑ k, w k * z k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ c.support, |c z| * |∑ k, w k * z k| :=
          Finset.sum_congr rfl fun z _ ↦ abs_mul _ _
      _ ≤ ∑ z ∈ c.support, |c z| * 1 := Finset.sum_le_sum fun z hz ↦
          mul_le_mul_of_nonneg_left (hw_abs z (hc_supp hz)) (abs_nonneg _)
      _ = ∑ z ∈ c.support, |c z| := by simp
  choose B _ hB using hbound
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -B) (b := B)) (isClosed_polarBody L) ?_
  exact fun w hw ↦ ⟨fun i ↦ (abs_le.mp (hB i w hw)).1, fun i ↦ (abs_le.mp (hB i w hw)).2⟩

/-- Coordinate sign-flip at index $j$, sending $x$ to `Function.update x j (-x j)`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (j : ι) (x : ι → ℝ) : ι → ℝ :=
  Function.update x j (-x j)

/-- Explicit definitional formula for `Discrepancy.flipCoord`. -/
theorem flipCoord_def {ι : Type*} [DecidableEq ι] (j : ι) (x : ι → ℝ) :
    flipCoord j x = Function.update x j (-x j) := rfl

/-- Evaluation of `Discrepancy.flipCoord` at the flipped coordinate $j$. -/
@[simp, grind =]
theorem flipCoord_apply_same {ι : Type*} [DecidableEq ι] (j : ι) (x : ι → ℝ) :
    flipCoord j x j = -x j := by simp [flipCoord]

/-- Evaluation of `Discrepancy.flipCoord` at any coordinate $i \ne j$. -/
@[simp, grind =]
theorem flipCoord_apply_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j) (x : ι → ℝ) :
    flipCoord j x i = x i := by simp [flipCoord, h]

/-- Involution identity for `Discrepancy.flipCoord`. -/
@[simp]
theorem flipCoord_flipCoord {ι : Type*} [DecidableEq ι] (j : ι) (x : ι → ℝ) :
    flipCoord j (flipCoord j x) = x := by ext i; by_cases hij : i = j <;> simp [hij]

/-- If $A \subseteq \mathbb{R}^\iota$ is closed under `flipCoord j`, then so is `polarBody A`. -/
theorem flipCoord_mem_polarBody {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ι}
    {A : Set (ι → ℝ)} (hA : ∀ z ∈ A, flipCoord j z ∈ A) {w : ι → ℝ} (hw : w ∈ polarBody A) :
    flipCoord j w ∈ polarBody A := by
  intro z hz
  have hsum : ∑ i, flipCoord j w i * z i = ∑ i, w i * flipCoord j z i :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp only [flipCoord_apply_same]; ring
      · simp [hij]
  rw [hsum]; exact hw (flipCoord j z) (hA z hz)

/-- Algebraic coordinate Steiner symmetrization of $A \subseteq \mathbb{R}^\iota$ along coordinate
$j$, replacing each fiber along the $j$-th axis by the set of half-differences $(y_j - z_j) / 2$.
When $A$ is compact and convex, every nonempty fiber is a closed interval $[a, b]$ and this
algebraic formula coincides with measure-theoretic Steiner symmetrization, mapping the fiber to
$[-(b - a) / 2, (b - a) / 2]$. -/
def coordSteiner {ι : Type*} (j : ι) (A : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y z : ι → ℝ, y ∈ A ∧ z ∈ A ∧
    (∀ i, i ≠ j → y i = x i ∧ z i = x i) ∧ x j = (y j - z j) / 2}

/-- Explicit definitional formula for `Discrepancy.coordSteiner`. -/
theorem coordSteiner_def {ι : Type*} (j : ι) (A : Set (ι → ℝ)) :
    coordSteiner j A = {x : ι → ℝ | ∃ y z : ι → ℝ, y ∈ A ∧ z ∈ A ∧
      (∀ i, i ≠ j → y i = x i ∧ z i = x i) ∧ x j = (y j - z j) / 2} := rfl

/-- Membership characterization for `Discrepancy.coordSteiner`. -/
theorem mem_coordSteiner_iff {ι : Type*} {j : ι} {A : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ coordSteiner j A ↔ ∃ y z : ι → ℝ, y ∈ A ∧ z ∈ A ∧
      (∀ i, i ≠ j → y i = x i ∧ z i = x i) ∧ x j = (y j - z j) / 2 := Iff.rfl

/-- `Function.update` characterization of membership in `coordSteiner j A`. -/
theorem mem_coordSteiner_iff_update {ι : Type*} [DecidableEq ι] {j : ι} {A : Set (ι → ℝ)}
    {x : ι → ℝ} :
    x ∈ coordSteiner j A ↔ ∃ u v : ℝ,
      Function.update x j u ∈ A ∧ Function.update x j v ∈ A ∧ x j = (u - v) / 2 := by
  constructor
  · rintro ⟨y, z, hy, hz, hne, hxj⟩
    refine ⟨y j, z j, ?_, ?_, hxj⟩
    · convert hy using 1; ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, (hne i hij).1]
    · convert hz using 1; ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, (hne i hij).2]
  · rintro ⟨u, v, hu, hv, hxj⟩
    exact ⟨Function.update x j u, Function.update x j v, hu, hv,
      fun i hij ↦ by simp [hij], by simp [hxj]⟩

/-- Coordinate Steiner symmetrization preserves convexity. -/
theorem convex_coordSteiner {ι : Type*} (j : ι) {A : Set (ι → ℝ)} (hA : Convex ℝ A) :
    Convex ℝ (coordSteiner j A) := by
  rintro x₁ ⟨y₁, z₁, hy₁, hz₁, hne₁, hx₁⟩ x₂ ⟨y₂, z₂, hy₂, hz₂, hne₂, hx₂⟩ a b ha hb hab
  refine ⟨a • y₁ + b • y₂, a • z₁ + b • z₂, hA hy₁ hy₂ ha hb hab, hA hz₁ hz₂ ha hb hab,
    fun i hij ↦ by simp [(hne₁ i hij).1, (hne₂ i hij).1, (hne₁ i hij).2, (hne₂ i hij).2], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₁, hx₂]; ring

/-- Coordinate Steiner symmetrization preserves compactness. -/
theorem isCompact_coordSteiner {ι : Type*} (j : ι) {A : Set (ι → ℝ)} (hA : IsCompact A) :
    IsCompact (coordSteiner j A) := by
  classical
  let D : Set ((ι → ℝ) × (ι → ℝ)) := {p | ∀ i, i ≠ j → p.1 i = p.2 i}
  have hD_closed : IsClosed D := by
    have heq : D = ⋂ (i : ι) (_ : i ≠ j), {p : (ι → ℝ) × (ι → ℝ) | p.1 i = p.2 i} := by
      ext p; simp [D]
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i).comp continuous_snd)
  let Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) :=
    fun p i ↦ if i = j then (p.1 j - p.2 j) / 2 else p.1 i
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
    by_cases hij : i = j
    · simp only [Φ, hij, ↓reduceIte]
      exact (((continuous_apply j).comp continuous_fst).sub
        ((continuous_apply j).comp continuous_snd)).div_const 2
    · simp only [Φ, hij, ↓reduceIte]; exact (continuous_apply i).comp continuous_fst
  have himg : Φ '' ((A ×ˢ A) ∩ D) = coordSteiner j A := by
    ext x; constructor
    · rintro ⟨⟨y, z⟩, ⟨⟨hy, hz⟩, hD⟩, rfl⟩
      exact ⟨y, z, hy, hz, fun i hij ↦ ⟨by simp [Φ, hij], by
        have hzy : z i = y i := (hD i hij).symm
        simp [Φ, hij, hzy]⟩, by simp [Φ]⟩
    · rintro ⟨y, z, hy, hz, hne, hxj⟩
      refine ⟨(y, z), ⟨⟨hy, hz⟩, fun i hij ↦ (hne i hij).1.trans (hne i hij).2.symm⟩, ?_⟩
      ext i; by_cases hij : i = j
      · subst hij; simp [Φ, hxj]
      · simp [Φ, hij, (hne i hij).1]
  rw [← himg]; exact ((hA.prod hA).inter_right hD_closed).image hΦ_cont

/-- Coordinate Steiner symmetrization preserves $0$-symmetry. -/
theorem isZeroSymmetric_coordSteiner {ι : Type*} (j : ι) {A : Set (ι → ℝ)}
    (hA : IsZeroSymmetric A) : IsZeroSymmetric (coordSteiner j A) := by
  rintro x ⟨y, z, hy, hz, hne, hxj⟩
  refine ⟨-y, -z, hA y hy, hA z hz, fun i hij ↦ by simp [(hne i hij).1, (hne i hij).2], ?_⟩
  simp only [Pi.neg_apply, hxj]; ring

/-- Every set of the form `coordSteiner j A` is invariant under `flipCoord j`. -/
theorem flipCoord_mem_coordSteiner_self {ι : Type*} [DecidableEq ι] (j : ι) (A : Set (ι → ℝ))
    {x : ι → ℝ} (hx : x ∈ coordSteiner j A) : flipCoord j x ∈ coordSteiner j A := by
  rcases hx with ⟨y, z, hy, hz, hne, hxj⟩
  refine ⟨z, y, hz, hy, fun i hij ↦ by simp [hij, (hne i hij).1, (hne i hij).2], ?_⟩
  simp only [flipCoord_apply_same, hxj]; ring

/-- Coordinate Steiner symmetrization at $j$ preserves existing `flipCoord k` invariance. -/
theorem flipCoord_mem_coordSteiner_of_mem {ι : Type*} [DecidableEq ι] {j k : ι} {A : Set (ι → ℝ)}
    (hA : ∀ w ∈ A, flipCoord k w ∈ A) {x : ι → ℝ} (hx : x ∈ coordSteiner j A) :
    flipCoord k x ∈ coordSteiner j A := by
  by_cases hkj : k = j
  · subst hkj; exact flipCoord_mem_coordSteiner_self k A hx
  · rcases hx with ⟨y, z, hy, hz, hne, hxj⟩
    refine ⟨flipCoord k y, flipCoord k z, hA y hy, hA z hz, fun i hij ↦ ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik; simp [(hne i hij).1, (hne i hij).2]
      · simp [hik, (hne i hij).1, (hne i hij).2]
    · simp [Ne.symm hkj, hxj]

/-- Zero-extension of a vector $w : J \to \mathbb{R}$ on a finite subset $J \subseteq \iota$. -/
def coordZeroExtend {ι : Type*} [DecidableEq ι] (J : Finset ι) (w : J → ℝ) : ι → ℝ :=
  fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0

/-- Explicit definitional formula for `Discrepancy.coordZeroExtend`. -/
theorem coordZeroExtend_def {ι : Type*} [DecidableEq ι] (J : Finset ι) (w : J → ℝ) :
    coordZeroExtend J w = fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0 := rfl

/-- Evaluation of `Discrepancy.coordZeroExtend` on coordinates inside $J$. -/
@[simp, grind =]
theorem coordZeroExtend_apply_of_mem {ι : Type*} [DecidableEq ι] {J : Finset ι} (w : J → ℝ)
    {i : ι} (hi : i ∈ J) : coordZeroExtend J w i = w ⟨i, hi⟩ := by simp [coordZeroExtend, hi]

/-- Evaluation of `Discrepancy.coordZeroExtend` on coordinates outside $J$. -/
@[simp, grind =]
theorem coordZeroExtend_apply_of_notMem {ι : Type*} [DecidableEq ι] {J : Finset ι} (w : J → ℝ)
    {i : ι} (hi : i ∉ J) : coordZeroExtend J w i = 0 := by simp [coordZeroExtend, hi]

/-- The coordinate subspace section $K_J = \{w : J \to \mathbb{R} \mid
\mathrm{coordZeroExtend}_J(w) \in K\}$. -/
def coordSection {ι : Type*} [DecidableEq ι] (J : Finset ι) (K : Set (ι → ℝ)) : Set (J → ℝ) :=
  coordZeroExtend J ⁻¹' K

/-- Explicit definitional formula for `Discrepancy.coordSection`. -/
theorem coordSection_def {ι : Type*} [DecidableEq ι] (J : Finset ι) (K : Set (ι → ℝ)) :
    coordSection J K = coordZeroExtend J ⁻¹' K := rfl

/-- Membership characterization for `Discrepancy.coordSection`. -/
@[simp, grind =]
theorem mem_coordSection_iff {ι : Type*} [DecidableEq ι] {J : Finset ι} {K : Set (ι → ℝ)}
    {w : J → ℝ} : w ∈ coordSection J K ↔ coordZeroExtend J w ∈ K := Iff.rfl

/-- Coordinate sections preserve convexity. -/
theorem convex_coordSection {ι : Type*} [DecidableEq ι] (J : Finset ι) {K : Set (ι → ℝ)}
    (hK : Convex ℝ K) : Convex ℝ (coordSection J K) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_coordSection_iff] at hw₁ hw₂ ⊢
  have hlin : coordZeroExtend J (a • w₁ + b • w₂) =
      a • coordZeroExtend J w₁ + b • coordZeroExtend J w₂ := by
    ext i; by_cases hi : i ∈ J <;> simp [hi]
  rw [hlin]; exact hK hw₁ hw₂ ha hb hab

/-- Coordinate sections preserve $0$-symmetry. -/
theorem isZeroSymmetric_coordSection {ι : Type*} [DecidableEq ι] (J : Finset ι) {K : Set (ι → ℝ)}
    (hK : IsZeroSymmetric K) : IsZeroSymmetric (coordSection J K) :=
  hK.preimage fun w ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi]

/-- If $K \subseteq [-1, 1]^\iota$, then `coordSection J K ⊆ [-1, 1]^J`. -/
theorem coordSection_subset_Icc {ι : Type*} [DecidableEq ι] (J : Finset ι) {K : Set (ι → ℝ)}
    (hK : K ⊆ Set.Icc (-1 : ι → ℝ) 1) : coordSection J K ⊆ Set.Icc (-1 : J → ℝ) 1 := by
  intro w hw; rw [mem_coordSection_iff] at hw
  have hmem := Set.mem_Icc.mp (hK hw)
  exact Set.mem_Icc.mpr ⟨fun k ↦ by simpa [k.2] using hmem.1 k.1,
    fun k ↦ by simpa [k.2] using hmem.2 k.1⟩

/-- If $K \subseteq \mathbb{R}^\iota$ is compact and $K \subseteq [-1, 1]^\iota$, then
`coordSection J K` is compact. -/
theorem isCompact_coordSection {ι : Type*} [DecidableEq ι] (J : Finset ι) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hsub : K ⊆ Set.Icc (-1 : ι → ℝ) 1) : IsCompact (coordSection J K) := by
  have hcont : Continuous (coordZeroExtend J) := continuous_pi fun i ↦ by
    by_cases hi : i ∈ J
    · simp only [coordZeroExtend, hi, ↓reduceDIte]; exact continuous_apply (⟨i, hi⟩ : J)
    · simp only [coordZeroExtend, hi, ↓reduceDIte]; exact continuous_const
  exact IsCompact.of_isClosed_subset isCompact_Icc (hK.isClosed.preimage hcont)
    (coordSection_subset_Icc J hsub)

end PolarAndSteiner

section PolarVolumeProduct

private lemma piCongrLeft_preimage_coordSteiner {ι κ : Type*} (e : ι ≃ κ) (j : ι)
    (A : Set (ι → ℝ)) :
    (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm ⁻¹' coordSteiner j A =
      coordSteiner (e j) ((MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm ⁻¹' A) := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e
  have hφ_symm : ∀ (w : κ → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm w i = w (e i); simp
  have hφ_app : ∀ (x : ι → ℝ) (k : κ), φ x k = x (e.symm k) := fun x k ↦ by
    change Equiv.piCongrLeft (fun _ : κ ↦ ℝ) e x k = x (e.symm k)
    simp [Equiv.piCongrLeft_apply_eq_cast]
  ext x; simp only [mem_preimage, mem_coordSteiner_iff]; constructor
  · rintro ⟨y, z, hy, hz, hne, hxj⟩
    refine ⟨φ y, φ z, by simpa [φ] using hy, by simpa [φ] using hz, fun k hk ↦ ?_, ?_⟩
    · have h := hne (e.symm k) fun h ↦ hk (by simpa using congrArg e h)
      rw [hφ_symm] at h; simp [hφ_app, h.1, h.2]
    · rw [hφ_symm] at hxj; simp [hφ_app, hxj]
  · rintro ⟨y, z, hy, hz, hne, hxj⟩
    refine ⟨φ.symm y, φ.symm z, hy, hz, fun i hij ↦ ?_, ?_⟩
    · change φ.symm y i = φ.symm x i ∧ φ.symm z i = φ.symm x i
      simpa [hφ_symm] using hne (e i) (e.injective.ne hij)
    · change φ.symm x j = (φ.symm y j - φ.symm z j) / 2
      simpa [hφ_symm] using hxj

private lemma piCongrLeft_preimage_polarBody {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Set (ι → ℝ)) :
    (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm ⁻¹' polarBody A =
      polarBody ((MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm ⁻¹' A) := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e
  have hφ_symm : ∀ (w : κ → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm w i = w (e i); simp
  ext w; simp only [mem_preimage, mem_polarBody_iff]; constructor
  · intro hw y hy
    have h1 := hw (φ.symm y) hy
    have hsum : ∑ i, φ.symm w i * φ.symm y i = ∑ k, w k * y k := by
      simp only [hφ_symm]; exact e.sum_comp (fun k ↦ w k * y k)
    rw [hsum] at h1; exact h1
  · intro hw z hz
    have h1 := hw (φ z) (by simpa [φ] using hz)
    have hsum : ∑ i, φ.symm w i * z i = ∑ k, w k * φ z k := by
      rw [← e.sum_comp (fun k ↦ w k * φ z k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hφz : φ z (e i) = z i := by
        change Equiv.piCongrLeft (fun _ : κ ↦ ℝ) e z (e i) = z i; simp
      rw [hφ_symm, hφz]
    rw [← hsum] at h1; exact h1

private lemma piCongrLeft_isCompact {ι κ : Type*} (e : ι ≃ κ) {A : Set (ι → ℝ)}
    (hA : IsCompact A) :
    IsCompact ((MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm ⁻¹' A) := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e
  have hφ_symm : ∀ (w : κ → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : κ ↦ ℝ) e).symm w i = w (e i); simp
  have himg : φ.symm ⁻¹' A = (fun x : ι → ℝ ↦ fun k ↦ x (e.symm k)) '' A := by
    ext y; constructor
    · intro hy; exact ⟨φ.symm y, hy, by ext k; simp [hφ_symm]⟩
    · rintro ⟨x, hx, rfl⟩
      change φ.symm (fun k ↦ x (e.symm k)) ∈ A
      have heq : φ.symm (fun k ↦ x (e.symm k)) = x := by ext i; simp [hφ_symm]
      rwa [heq]
  rw [himg]; exact hA.image (by fun_prop)

/-- For any compact $0$-symmetric convex body $K \subseteq [-1, 1]^{\mathrm{Fin}\, m}$ and subset
$J \subseteq \mathrm{Fin}\, m$, $\mathrm{vol}(K) \le 2^m \mathrm{vol}(K_J)$. -/
theorem volume_real_le_two_pow_mul_volume_real_coordSection {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_symm : IsZeroSymmetric K)
    (hK_sub : K ⊆ Set.Icc (-1 : Fin m → ℝ) 1) (J : Finset (Fin m)) :
    volume.real K ≤ (2 : ℝ) ^ m * volume.real (coordSection J K) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ J)
  have he_mp : MeasurePreserving e volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (· ∈ J)
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hKJ_comp : IsCompact (coordSection J K) := isCompact_coordSection J hK_comp hK_sub
  have hvol_K : volume K = ∫⁻ y : {i : Fin m // i ∉ J} → ℝ,
      volume {w : J → ℝ | e.symm (w, y) ∈ K} := by
    rw [← he_mp.symm.measure_preimage hK_meas.nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hK_meas)]; rfl
  let Q' : Set ({i : Fin m // i ∉ J} → ℝ) := Set.Icc (-1) 1
  have hfiber_out : ∀ y ∉ Q', volume {w : J → ℝ | e.symm (w, y) ∈ K} = 0 := fun y hy ↦ by
    have hemp : {w : J → ℝ | e.symm (w, y) ∈ K} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hmem; apply hy
      have hsub := Set.mem_Icc.mp (hK_sub hmem)
      exact Set.mem_Icc.mpr ⟨fun k ↦ by simpa [e, k.2] using hsub.1 k.1,
        fun k ↦ by simpa [e, k.2] using hsub.2 k.1⟩
    rw [hemp, measure_empty]
  have hfiber_le : ∀ y, volume {w : J → ℝ | e.symm (w, y) ∈ K} ≤
      ENNReal.ofReal ((2 : ℝ) ^ J.card) * volume (coordSection J K) := fun y ↦ by
    rcases Set.eq_empty_or_nonempty {w : J → ℝ | e.symm (w, y) ∈ K} with hemp | ⟨z, hz⟩
    · simp [hemp]
    · have hsub_sec : {w : J → ℝ | e.symm (w, y) ∈ K} ⊆
          z +ᵥ ((2 : ℝ) • coordSection J K) := fun w hw ↦ by
        have hmid : (1 / 2 : ℝ) • e.symm (w, y) + (1 / 2 : ℝ) • (-e.symm (z, y)) ∈ K :=
          hK_conv hw (hK_symm _ hz) (by positivity) (by positivity) (by norm_num)
        have hzero : (1 / 2 : ℝ) • e.symm (w, y) + (1 / 2 : ℝ) • (-e.symm (z, y)) =
            coordZeroExtend J ((1 / 2 : ℝ) • (w - z)) := by
          ext i; by_cases hi : i ∈ J
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
              coordZeroExtend_apply_of_mem _ hi, Pi.sub_apply]
            have hw_i : e.symm (w, y) i = w ⟨i, hi⟩ := by simp [e, hi]
            have hz_i : e.symm (z, y) i = z ⟨i, hi⟩ := by simp [e, hi]
            rw [hw_i, hz_i]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
              coordZeroExtend_apply_of_notMem _ hi]
            have hw_i : e.symm (w, y) i = y ⟨i, hi⟩ := by simp [e, hi]
            have hz_i : e.symm (z, y) i = y ⟨i, hi⟩ := by simp [e, hi]
            rw [hw_i, hz_i]; ring
        rw [hzero] at hmid
        refine ⟨(2 : ℝ) • ((1 / 2 : ℝ) • (w - z)), smul_mem_smul_set hmid, ?_⟩
        ext k; simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      calc volume {w : J → ℝ | e.symm (w, y) ∈ K}
          ≤ volume (z +ᵥ ((2 : ℝ) • coordSection J K)) := measure_mono hsub_sec
        _ = volume ((2 : ℝ) • coordSection J K) := by simp
        _ = ENNReal.ofReal ((2 : ℝ) ^ J.card) * volume (coordSection J K) := by
            rw [Measure.addHaar_smul_of_nonneg volume (by positivity : (0 : ℝ) ≤ 2)]; simp
  have hvol_le : volume K ≤ ENNReal.ofReal ((2 : ℝ) ^ m) * volume (coordSection J K) := by
    rw [hvol_K]
    have hind : (∫⁻ y, volume {w : J → ℝ | e.symm (w, y) ∈ K}) =
        ∫⁻ y in Q', volume {w : J → ℝ | e.symm (w, y) ∈ K} := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Q'
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hfiber_out y hy]
    rw [hind]
    calc (∫⁻ y in Q', volume {w : J → ℝ | e.symm (w, y) ∈ K})
        ≤ ∫⁻ _y in Q', ENNReal.ofReal ((2 : ℝ) ^ J.card) * volume (coordSection J K) :=
          lintegral_mono hfiber_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ J.card) * volume (coordSection J K) * volume Q' := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal ((2 : ℝ) ^ m) * volume (coordSection J K) := by
          have hQ'_vol : volume Q' = ENNReal.ofReal ((2 : ℝ) ^ (m - J.card)) := by
            rw [volume_Icc_pi]
            have hcard : Fintype.card {i : Fin m // i ∉ J} = m - J.card := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
            have hcongr : (∏ i : {i : Fin m // i ∉ J},
                ENNReal.ofReal ((1 : {i : Fin m // i ∉ J} → ℝ) i - (-1 : _ → ℝ) i)) =
                ∏ _i : {i : Fin m // i ∉ J}, ENNReal.ofReal (2 : ℝ) :=
              Finset.prod_congr rfl fun _ _ ↦ by norm_num
            rw [hcongr, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by positivity),
              hcard]
          rw [hQ'_vol]
          have hcard_le : J.card ≤ m := by simpa using Finset.card_le_univ J
          have hpow : ENNReal.ofReal ((2 : ℝ) ^ J.card) *
              ENNReal.ofReal ((2 : ℝ) ^ (m - J.card)) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← pow_add, Nat.add_sub_of_le hcard_le]
          calc ENNReal.ofReal ((2 : ℝ) ^ J.card) * volume (coordSection J K) *
                ENNReal.ofReal ((2 : ℝ) ^ (m - J.card))
              = (ENNReal.ofReal ((2 : ℝ) ^ J.card) *
                  ENNReal.ofReal ((2 : ℝ) ^ (m - J.card))) * volume (coordSection J K) := by ring
            _ = ENNReal.ofReal ((2 : ℝ) ^ m) * volume (coordSection J K) := by rw [hpow]
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ m) * volume (coordSection J K) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKJ_comp.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa [measureReal_def] using hreal

/-- When $0 < c_0 \le 2$, $c_0^m \le \mathrm{vol}(K)$, and $m \le 2 |J|$, the coordinate section
`coordSection J K` has volume at least $((c_0 / 2)^2)^{|J|}$. -/
theorem pow_le_volume_real_coordSection {m : ℕ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 2)
    {K : Set (Fin m → ℝ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_symm : IsZeroSymmetric K) (hK_sub : K ⊆ Set.Icc (-1 : Fin m → ℝ) 1)
    (hvol : c₀ ^ m ≤ volume.real K) {J : Finset (Fin m)} (hJ : m ≤ 2 * J.card) :
    ((c₀ / 2) ^ 2) ^ J.card ≤ volume.real (coordSection J K) := by
  have hsec := volume_real_le_two_pow_mul_volume_real_coordSection hK_conv hK_comp hK_symm hK_sub J
  have hdiv : (c₀ / 2) ^ m ≤ volume.real (coordSection J K) := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith [hvol, hsec]
  have hpow : ((c₀ / 2) ^ 2) ^ J.card ≤ (c₀ / 2) ^ m := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one (by positivity) (by linarith) hJ
  exact hpow.trans hdiv

private lemma one_dim_steiner_eq_Icc {S : Set ℝ} (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hS_ne : S.Nonempty) :
    {t : ℝ | ∃ u ∈ S, ∃ v ∈ S, t = (u - v) / 2} =
      Set.Icc (-(sSup S - sInf S) / 2) ((sSup S - sInf S) / 2) := by
  set a := sInf S; set b := sSup S
  have hS_eq : S = Set.Icc a b := by
    ext u; exact ⟨fun hu ↦ ⟨csInf_le hS_comp.bddBelow hu, le_csSup hS_comp.bddAbove hu⟩,
      fun hu ↦ hS_conv.ordConnected.out (hS_comp.sInf_mem hS_ne) (hS_comp.sSup_mem hS_ne) hu⟩
  rw [hS_eq]; ext t; simp only [mem_ofPred_eq, mem_Icc]; constructor
  · rintro ⟨u, ⟨hau, hub⟩, v, ⟨hav, hvb⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨ht₁, ht₂⟩
    exact ⟨(a + b) / 2 + t, ⟨by linarith, by linarith⟩,
      (a + b) / 2 - t, ⟨by linarith, by linarith⟩, by ring⟩

private lemma continuous_insertNth_prod {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ @Fin.insertNth n (fun _ ↦ ℝ) j p.1 p.2) :=
  continuous_pi fun i ↦ @Fin.succAboveCases n
    (fun i ↦ Continuous fun p : ℝ × (Fin n → ℝ) ↦ @Fin.insertNth n (fun _ ↦ ℝ) j p.1 p.2 i) j
    (by simp only [Fin.insertNth_apply_same]; fun_prop)
    (fun k ↦ by simp only [Fin.insertNth_apply_succAbove]; fun_prop) i

private lemma volume_coordSteiner_fin {n : ℕ} (j : Fin (n + 1)) {A : Set (Fin (n + 1) → ℝ)}
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) :
    volume (coordSteiner j A) = volume A := by
  let ins : ℝ → (Fin n → ℝ) → (Fin (n + 1) → ℝ) := @Fin.insertNth n (fun _ ↦ ℝ) j
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have he_mp : MeasurePreserving e volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hA'_meas : MeasurableSet (coordSteiner j A) :=
    (isCompact_coordSteiner j hA_comp).measurableSet
  rw [← he_mp.symm.measure_preimage hA'_meas.nullMeasurableSet,
    ← he_mp.symm.measure_preimage hA_comp.measurableSet.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hA'_meas),
    Measure.prod_apply_symm (e.symm.measurable hA_comp.measurableSet)]
  refine lintegral_congr fun x' ↦ ?_
  let S : Set ℝ := {u : ℝ | ins u x' ∈ A}
  have he_symm : ∀ (t : ℝ), e.symm (t, x') = ins t x' := fun t ↦ by simp [e, ins]
  have hpre_A : (fun u : ℝ ↦ (u, x')) ⁻¹' (e.symm ⁻¹' A) = S := by ext u; simp [S, he_symm]
  have hupd : ∀ (t r : ℝ), Function.update (ins t x') j r = ins r x' := fun t r ↦ by
    ext i; exact @Fin.succAboveCases n (fun i ↦ Function.update (ins t x') j r i = ins r x' i) j
      (by simp [ins]) (fun k ↦ by simp [ins, Fin.succAbove_ne j k]) i
  have hpre_A' : (fun t : ℝ ↦ (t, x')) ⁻¹' (e.symm ⁻¹' coordSteiner j A) =
      {t : ℝ | ∃ u ∈ S, ∃ v ∈ S, t = (u - v) / 2} := by
    ext t; simp only [mem_preimage, he_symm, mem_coordSteiner_iff_update, mem_ofPred_eq, S]
    refine exists_congr fun u ↦ ?_; constructor
    · rintro ⟨v, hu, hv, htj⟩
      rw [hupd t u] at hu; rw [hupd t v] at hv
      exact ⟨hu, v, hv, by simpa [ins] using htj⟩
    · rintro ⟨hu, v, hv, htj⟩
      exact ⟨v, by rwa [hupd t u], by rwa [hupd t v], by simp [ins, htj]⟩
  rw [hpre_A, hpre_A']
  rcases S.eq_empty_or_nonempty with hemp | hne
  · have hemp' : {t : ℝ | ∃ u ∈ S, ∃ v ∈ S, t = (u - v) / 2} = ∅ := by ext t; simp [hemp]
    rw [hemp', hemp]
  · have hS_conv : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
      have hlin : ins (a * u₁ + b * u₂) x' = a • ins u₁ x' + b • ins u₂ x' := by
        ext i; refine @Fin.succAboveCases n
          (fun i ↦ ins (a * u₁ + b * u₂) x' i = (a • ins u₁ x' + b • ins u₂ x') i) j
          (by simp [ins]) (fun k ↦ by
            simp only [ins, Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            calc x' k = 1 * x' k := (one_mul _).symm
              _ = (a + b) * x' k := by rw [hab]
              _ = a * x' k + b * x' k := add_mul a b (x' k)) i
      change ins (a • u₁ + b • u₂) x' ∈ A
      simpa only [smul_eq_mul, hlin] using hA_conv hu₁ hu₂ ha hb hab
    have hS_comp : IsCompact S := by
      have hcont : Continuous (fun u : ℝ ↦ ins u x') :=
        (continuous_insertNth_prod j).comp (continuous_id.prodMk continuous_const)
      have hsub : S ⊆ (fun x : Fin (n + 1) → ℝ ↦ x j) '' A :=
        fun u hu ↦ ⟨ins u x', hu, by simp [ins]⟩
      exact IsCompact.of_isClosed_subset (hA_comp.image (continuous_apply j))
        (hA_comp.isClosed.preimage hcont) hsub
    have hvol_S : volume S = ENNReal.ofReal (sSup S - sInf S) := by
      have hS_Icc : S = Set.Icc (sInf S) (sSup S) := by
        ext u; exact ⟨fun hu ↦ ⟨csInf_le hS_comp.bddBelow hu, le_csSup hS_comp.bddAbove hu⟩,
          fun hu ↦ hS_conv.ordConnected.out (hS_comp.sInf_mem hne) (hS_comp.sSup_mem hne) hu⟩
      conv_lhs => rw [hS_Icc, Real.volume_Icc]
    rw [one_dim_steiner_eq_Icc hS_conv hS_comp hne, hvol_S, Real.volume_Icc]; congr 1; ring

/-- Coordinate Steiner symmetrization preserves Lebesgue Borel measure for every compact convex
body $A \subseteq \mathbb{R}^\iota$. -/
theorem volume_coordSteiner {ι : Type*} [Fintype ι] (j : ι) {A : Set (ι → ℝ)}
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) : volume (coordSteiner j A) = volume A := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let e : ι ≃ Fin (n + 1) := (Fintype.equivFin ι).trans (finCongr hn)
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e
  have hφ_mp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e
  have hφ_symm : ∀ (w : Fin (n + 1) → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e).symm w i = w (e i); simp
  let A' : Set (Fin (n + 1) → ℝ) := φ.symm ⁻¹' A
  have hA'_conv : Convex ℝ A' := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hlin : φ.symm (a • x₁ + b • x₂) = a • φ.symm x₁ + b • φ.symm x₂ := by
      ext i; simp [hφ_symm]
    change φ.symm (a • x₁ + b • x₂) ∈ A; rw [hlin]; exact hA_conv hx₁ hx₂ ha hb hab
  have hA_st_meas : MeasurableSet (coordSteiner j A) :=
    (isCompact_coordSteiner j hA_comp).measurableSet
  rw [← hφ_mp.symm.measure_preimage hA_st_meas.nullMeasurableSet,
    ← hφ_mp.symm.measure_preimage hA_comp.measurableSet.nullMeasurableSet,
    piCongrLeft_preimage_coordSteiner e j A]
  exact volume_coordSteiner_fin (e j) hA'_conv (piCongrLeft_isCompact e hA_comp)

/-- Real-valued Lebesgue volume is preserved by coordinate Steiner symmetrization. -/
theorem volume_real_coordSteiner {ι : Type*} [Fintype ι] (j : ι) {A : Set (ι → ℝ)}
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) :
    volume.real (coordSteiner j A) = volume.real A := by
  simp [measureReal_def, volume_coordSteiner j hA_conv hA_comp]

private lemma volume_polarBody_le_coordSteiner_fin {n : ℕ} (j : Fin (n + 1))
    {A : Set (Fin (n + 1) → ℝ)} (hA_symm : IsZeroSymmetric A) :
    volume (polarBody A) ≤ volume (polarBody (coordSteiner j A)) := by
  let ins : ℝ → (Fin n → ℝ) → (Fin (n + 1) → ℝ) := @Fin.insertNth n (fun _ ↦ ℝ) j
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have he_mp : MeasurePreserving e volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hP_meas : MeasurableSet (polarBody A) := (isClosed_polarBody A).measurableSet
  have hP'_meas : MeasurableSet (polarBody (coordSteiner j A)) :=
    (isClosed_polarBody (coordSteiner j A)).measurableSet
  rw [← he_mp.symm.measure_preimage hP_meas.nullMeasurableSet,
    ← he_mp.symm.measure_preimage hP'_meas.nullMeasurableSet,
    Measure.prod_apply (e.symm.measurable hP_meas),
    Measure.prod_apply (e.symm.measurable hP'_meas)]
  refine lintegral_mono fun s ↦ ?_
  let G : Set (Fin n → ℝ) := Prod.mk s ⁻¹' (e.symm ⁻¹' polarBody A)
  let G' : Set (Fin n → ℝ) := Prod.mk s ⁻¹' (e.symm ⁻¹' polarBody (coordSteiner j A))
  have hcont_slice : Continuous (fun w' : Fin n → ℝ ↦ ins s w') :=
    (continuous_insertNth_prod j).comp (continuous_const.prodMk continuous_id)
  have hG_eq : G = (fun w' : Fin n → ℝ ↦ ins s w') ⁻¹' polarBody A := by ext w'; simp [G, e, ins]
  have hG'_eq : G' = (fun w' : Fin n → ℝ ↦ ins s w') ⁻¹' polarBody (coordSteiner j A) := by
    ext w'; simp [G', e, ins]
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]; exact ((isClosed_polarBody A).preimage hcont_slice).measurableSet
  have hGneg_meas : MeasurableSet (-G) := hG_meas.neg
  have hG'_meas : MeasurableSet G' := by
    rw [hG'_eq]; exact ((isClosed_polarBody (coordSteiner j A)).preimage hcont_slice).measurableSet
  have hmid : ∀ w₁ ∈ G, ∀ w₂ ∈ -G, (1 - (1 / 2 : ℝ)) • w₁ + (1 / 2 : ℝ) • w₂ ∈ G' := by
    intro w₁ hw₁ w₂ hw₂; rw [hG_eq] at hw₁
    have hw₂' : ins s (-w₂) ∈ polarBody A := by
      have hm := mem_neg.mp hw₂; rwa [hG_eq] at hm
    rw [hG'_eq]; rintro x ⟨y, z, hy, hz, hne, hxj⟩
    have h1 : ∑ i, ins s w₁ i * y i ≤ 1 := hw₁ y hy
    have h2 : ∑ i, ins s (-w₂) i * (-z) i ≤ 1 := hw₂' (-z) (hA_symm z hz)
    have hsplit : ∀ (w' : Fin n → ℝ) (v : Fin (n + 1) → ℝ),
        ∑ i, ins s w' i * v i = s * v j + ∑ k : Fin n, w' k * v (j.succAbove k) := fun w' v ↦ by
      rw [Fin.sum_univ_succAbove _ j]; simp [ins]
    change ∑ i, ins s ((1 - (1 / 2 : ℝ)) • w₁ + (1 / 2 : ℝ) • w₂) i * x i ≤ 1
    rw [hsplit] at h1 h2 ⊢
    have hsum1 : ∑ k : Fin n, w₁ k * y (j.succAbove k) =
        ∑ k : Fin n, w₁ k * x (j.succAbove k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [(hne _ (Fin.succAbove_ne j k)).1]
    have hsum2 : ∑ k : Fin n, (-w₂) k * (-z) (j.succAbove k) =
        ∑ k : Fin n, w₂ k * x (j.succAbove k) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [(hne _ (Fin.succAbove_ne j k)).2]
    rw [hsum1] at h1; rw [hsum2, Pi.neg_apply] at h2
    have hsum_mid : ∑ k : Fin n,
        ((1 - (1 / 2 : ℝ)) • w₁ + (1 / 2 : ℝ) • w₂) k * x (j.succAbove k) =
        (1 / 2 : ℝ) * (∑ k : Fin n, w₁ k * x (j.succAbove k)) +
        (1 / 2 : ℝ) * (∑ k : Fin n, w₂ k * x (j.succAbove k)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_mid, hxj]; linarith
  have hPL := (Measure.hasPrekopaLeindler_def volume (1 / 2 : ℝ)).mp
    (TauCeti.hasPrekopaLeindler_volume_pi (Fin n) (by norm_num) (by norm_num))
    (measurable_one.indicator hG_meas) (measurable_one.indicator hGneg_meas)
    (measurable_one.indicator hG'_meas)
    (fun w₁ w₂ ↦ by
      by_cases hw₁ : w₁ ∈ G
      · by_cases hw₂ : w₂ ∈ -G
        · have hz := hmid w₁ hw₁ w₂ hw₂
          rw [indicator_of_mem hw₁, indicator_of_mem hw₂, indicator_of_mem hz]; simp
        · rw [indicator_of_notMem hw₂, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            mul_zero]; exact bot_le
      · rw [indicator_of_notMem hw₁, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2),
          zero_mul]; exact bot_le)
  simp only [lintegral_indicator_one hG_meas, lintegral_indicator_one hGneg_meas,
    lintegral_indicator_one hG'_meas, Measure.measure_neg] at hPL
  rwa [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    sub_add_cancel, ENNReal.rpow_one] at hPL

/-- Meyer--Pajor / Campi--Gronchi polar Steiner inequality: coordinate Steiner symmetrization does
not decrease the volume of the polar body. -/
theorem volume_polarBody_le_coordSteiner {ι : Type*} [Fintype ι] (j : ι) {A : Set (ι → ℝ)}
    (hA_symm : IsZeroSymmetric A) :
    volume (polarBody A) ≤ volume (polarBody (coordSteiner j A)) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let e : ι ≃ Fin (n + 1) := (Fintype.equivFin ι).trans (finCongr hn)
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e
  have hφ_mp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e
  have hφ_symm : ∀ (w : Fin (n + 1) → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e).symm w i = w (e i); simp
  rw [← hφ_mp.symm.measure_preimage (isClosed_polarBody A).measurableSet.nullMeasurableSet,
    ← hφ_mp.symm.measure_preimage
      (isClosed_polarBody (coordSteiner j A)).measurableSet.nullMeasurableSet,
    piCongrLeft_preimage_polarBody e A, piCongrLeft_preimage_polarBody e (coordSteiner j A),
    piCongrLeft_preimage_coordSteiner e j A]
  refine volume_polarBody_le_coordSteiner_fin (e j) (hA_symm.preimage fun y ↦ ?_)
  ext i; change φ.symm (-y) i = -(φ.symm y i); rw [hφ_symm, hφ_symm, Pi.neg_apply]

/-- Real-valued Meyer--Pajor / Campi--Gronchi polar Steiner inequality. -/
theorem volume_real_polarBody_le_coordSteiner {ι : Type*} [Fintype ι] (j : ι) {A : Set (ι → ℝ)}
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) (hA_symm : IsZeroSymmetric A)
    (hvol : 0 < volume.real A) :
    volume.real (polarBody A) ≤ volume.real (polarBody (coordSteiner j A)) := by
  have hvol' : 0 < volume.real (coordSteiner j A) := by
    rwa [volume_real_coordSteiner j hA_conv hA_comp]
  have hcomp' : IsCompact (polarBody (coordSteiner j A)) :=
    isCompact_polarBody (isZeroSymmetric_coordSteiner j hA_symm) hvol'
  exact ENNReal.toReal_mono hcomp'.measure_lt_top.ne (volume_polarBody_le_coordSteiner j hA_symm)

private def posOrthant (d : ℕ) : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, 0 < x i}

private lemma measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) := by
  have heq : posOrthant d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp [posOrthant]
  rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

private lemma lintegral_real_even_eq_two_mul_Ioi {ψ : ℝ → ℝ≥0∞}
    (heven : ∀ t : ℝ, ψ (-t) = ψ t) :
    (∫⁻ t : ℝ, ψ t) = 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ψ t := by
  have hsplit : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
    ext t; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]; rintro t ht (rfl | ht')
    · exact lt_irrefl 0 (mem_Iio.mp ht)
    · exact lt_asymm (mem_Iio.mp ht) (mem_Ioi.mp ht')
  have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_left]; rintro t rfl ht'; exact lt_irrefl (0 : ℝ) ht'
  have hzero : (∫⁻ t in ({0} : Set ℝ), ψ t) = 0 := by
    rw [Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
  have hneg_eq : (∫⁻ t in Set.Iio (0 : ℝ), ψ t) = ∫⁻ t in Set.Ioi (0 : ℝ), ψ t := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self (fun t ↦ (Set.Iio (0 : ℝ)).indicator ψ t)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · have hnt : -t ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr ht
      simp [ht, hnt, heven t]
    · have hnt : -t ∉ Set.Iio (0 : ℝ) := by simp [ht]
      simp [ht, hnt]
  calc (∫⁻ t : ℝ, ψ t) = ∫⁻ t in Set.univ, ψ t := Measure.restrict_univ.symm ▸ rfl
    _ = ∫⁻ t in Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0), ψ t := by rw [hsplit]
    _ = (∫⁻ t in Set.Iio (0 : ℝ), ψ t) + ∫⁻ t in ({0} : Set ℝ) ∪ Set.Ioi 0, ψ t :=
        lintegral_union ((measurableSet_singleton (0 : ℝ)).union measurableSet_Ioi) hdisj1
    _ = (∫⁻ t in Set.Iio (0 : ℝ), ψ t) +
          ((∫⁻ t in ({0} : Set ℝ), ψ t) + ∫⁻ t in Set.Ioi (0 : ℝ), ψ t) := by
        rw [lintegral_union measurableSet_Ioi hdisj2]
    _ = 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ψ t := by rw [hzero, zero_add, hneg_eq, two_mul]

private lemma volume_eq_two_pow_mul_posOrthant :
    ∀ {d : ℕ} {A : Set (Fin d → ℝ)}, MeasurableSet A →
      (∀ (j : Fin d), ∀ x ∈ A, flipCoord j x ∈ A) →
      volume A = (2 : ℝ≥0∞) ^ d * volume (A ∩ posOrthant d)
  | 0, A, _, _ => by
      have hpos : posOrthant 0 = Set.univ := by ext x; simp [posOrthant]
      simp [hpos]
  | n + 1, A, hA_meas, hA_flip => by
      let ins0 : ℝ → (Fin n → ℝ) → (Fin (n + 1) → ℝ) := @Fin.insertNth n (fun _ ↦ ℝ) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have he_mp : MeasurePreserving e volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hAP_meas : MeasurableSet (A ∩ posOrthant (n + 1)) :=
        hA_meas.inter (measurableSet_posOrthant (n + 1))
      rw [← he_mp.symm.measure_preimage hA_meas.nullMeasurableSet,
        ← he_mp.symm.measure_preimage hAP_meas.nullMeasurableSet,
        Measure.prod_apply (e.symm.measurable hA_meas),
        Measure.prod_apply (e.symm.measurable hAP_meas)]
      let slice : ℝ → Set (Fin n → ℝ) := fun t ↦ Prod.mk t ⁻¹' (e.symm ⁻¹' A)
      have hslice_eq : ∀ t x', x' ∈ slice t ↔ ins0 t x' ∈ A := fun t x' ↦ by simp [slice, e, ins0]
      have hslice_meas : ∀ t, MeasurableSet (slice t) := fun t ↦
        (e.symm.measurable hA_meas).preimage (measurable_const.prodMk measurable_id)
      have hslice_flip : ∀ t (k : Fin n), ∀ x' ∈ slice t, flipCoord k x' ∈ slice t := by
        intro t k x' hx'; rw [hslice_eq] at hx' ⊢
        have hfk : ins0 t (flipCoord k x') = flipCoord k.succ (ins0 t x') := by
          ext i; refine Fin.cases ?_ (fun r ↦ ?_) i
          · symm; simpa [ins0] using flipCoord_apply_of_ne (Fin.succ_ne_zero k).symm (ins0 t x')
          · by_cases hrk : r = k
            · subst hrk; simp [ins0]
            · simp [ins0, hrk]
        rw [hfk]; exact hA_flip k.succ _ hx'
      have hslice_ih : ∀ t, volume (slice t) =
          (2 : ℝ≥0∞) ^ n * volume (slice t ∩ posOrthant n) :=
        fun t ↦ volume_eq_two_pow_mul_posOrthant (hslice_meas t) (hslice_flip t)
      have hslice_even : ∀ t, volume (slice (-t)) = volume (slice t) := fun t ↦ by
        congr 1; ext x'; rw [hslice_eq, hslice_eq]
        have hf0 : ins0 (-t) x' = flipCoord 0 (ins0 t x') := by
          ext i; refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [ins0]
        constructor
        · intro h; have h' := hA_flip 0 _ h; rwa [hf0, flipCoord_flipCoord] at h'
        · intro h; rw [hf0]; exact hA_flip 0 _ h
      rw [lintegral_real_even_eq_two_mul_Ioi hslice_even]
      have hIoi : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' (e.symm ⁻¹' (A ∩ posOrthant (n + 1))))) =
          ∫⁻ t in Set.Ioi (0 : ℝ), volume (slice t ∩ posOrthant n) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : 0 < t
        · simp only [ht, mem_Ioi, indicator_of_mem]; congr 1; ext x'
          have hmemA : e.symm (t, x') ∈ A ↔ x' ∈ slice t := Iff.rfl
          have hmemP : e.symm (t, x') ∈ posOrthant (n + 1) ↔ x' ∈ posOrthant n := by
            simp only [posOrthant, mem_ofPred_eq]
            refine ⟨fun h k ↦ by simpa [e] using h k.succ, fun h i ↦
              Fin.cases (by simpa [e] using ht) (fun k ↦ by simpa [e] using h k) i⟩
          exact ⟨fun h ↦ ⟨hmemA.mp h.1, hmemP.mp h.2⟩, fun h ↦ ⟨hmemA.mpr h.1, hmemP.mpr h.2⟩⟩
        · simp only [ht, mem_Ioi, not_false_eq_true, indicator_of_notMem]
          have hemp : Prod.mk t ⁻¹' (e.symm ⁻¹' (A ∩ posOrthant (n + 1))) = ∅ := by
            ext x'; simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro _ hpos; exact ht (by simpa [e] using hpos 0)
          rw [hemp, measure_empty]
      rw [hIoi]
      have hpull : (∫⁻ t in Set.Ioi (0 : ℝ), volume (slice t)) =
          (2 : ℝ≥0∞) ^ n * ∫⁻ t in Set.Ioi (0 : ℝ), volume (slice t ∩ posOrthant n) := by
        calc (∫⁻ t in Set.Ioi (0 : ℝ), volume (slice t))
            = ∫⁻ t in Set.Ioi (0 : ℝ), (2 : ℝ≥0∞) ^ n * volume (slice t ∩ posOrthant n) :=
              lintegral_congr hslice_ih
          _ = (2 : ℝ≥0∞) ^ n * ∫⁻ t in Set.Ioi (0 : ℝ), volume (slice t ∩ posOrthant n) :=
              lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      rw [hpull, pow_succ', mul_assoc]

private lemma lintegral_Ioi_zero_eq_lintegral_exp (g : ℝ → ℝ≥0∞) :
    (∫⁻ w in Set.Ioi (0 : ℝ), g w) =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * g (Real.exp u) := by
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g,
    Measure.restrict_univ]
  exact lintegral_congr fun u ↦ by rw [abs_of_pos (Real.exp_pos u)]

private lemma continuous_expVec (d : ℕ) :
    Continuous (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ Real.exp (u i)) :=
  continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)

private lemma lintegral_posOrthant_eq_lintegral_exp :
    ∀ {d : ℕ} {G : (Fin d → ℝ) → ℝ≥0∞}, Measurable G →
      (∫⁻ w in posOrthant d, G w) =
        ∫⁻ u : Fin d → ℝ,
          (∏ i : Fin d, ENNReal.ofReal (Real.exp (u i))) * G (fun i ↦ Real.exp (u i))
  | 0, G, _ => by
      have hpos : posOrthant 0 = Set.univ := by ext x; simp [posOrthant]
      rw [hpos, Measure.restrict_univ]
      exact lintegral_congr fun u ↦ by
        have heq : (fun i : Fin 0 ↦ Real.exp (u i)) = u := Subsingleton.elim _ _
        simp [heq]
  | n + 1, G, hG => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have he_mp : MeasurePreserving e.symm (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]
        exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      have hlhs : (∫⁻ w in posOrthant (n + 1), G w) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ w' in posOrthant n, G (e.symm (t, w')) := by
        rw [← lintegral_indicator (measurableSet_posOrthant (n + 1)),
          ← he_mp.lintegral_comp (hG.indicator (measurableSet_posOrthant (n + 1))),
          lintegral_prod (fun a ↦ (posOrthant (n + 1)).indicator G (e.symm a))
            ((hG.indicator (measurableSet_posOrthant (n + 1))).comp
              e.symm.measurable).aemeasurable,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : 0 < t
        · simp only [ht, mem_Ioi, indicator_of_mem]
          rw [← lintegral_indicator (measurableSet_posOrthant n)]
          refine lintegral_congr fun w' ↦ ?_
          have hiff : e.symm (t, w') ∈ posOrthant (n + 1) ↔ w' ∈ posOrthant n := by
            simp only [posOrthant, mem_ofPred_eq]
            refine ⟨fun h k ↦ by simpa [e] using h k.succ, fun h i ↦
              Fin.cases (by simpa [e] using ht) (fun k ↦ by simpa [e] using h k) i⟩
          by_cases hw' : w' ∈ posOrthant n
          · simp [hw', hiff.mpr hw']
          · simp [hw', mt hiff.mp hw']
        · simp only [ht, mem_Ioi, not_false_eq_true, indicator_of_notMem]
          have h0 : ∀ w', (posOrthant (n + 1)).indicator G (e.symm (t, w')) = 0 := fun w' ↦ by
            have hnot : e.symm (t, w') ∉ posOrthant (n + 1) := fun h ↦ ht (by simpa [e] using h 0)
            simp [hnot]
          simp [h0]
      rw [hlhs, lintegral_Ioi_zero_eq_lintegral_exp]
      let H : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun u ↦
        (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (u i))) * G (fun i ↦ Real.exp (u i))
      have hH_meas : Measurable H :=
        (Finset.measurable_prod _ fun i _ ↦
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_pi_apply i))).mul (hG.comp (continuous_expVec (n + 1)).measurable)
      rw [← he_mp.lintegral_comp hH_meas,
        lintegral_prod (fun a ↦ H (e.symm a)) (hH_meas.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun u₀ ↦ ?_
      have hslice_meas : Measurable (fun w' : Fin n → ℝ ↦ G (e.symm (Real.exp u₀, w'))) :=
        hG.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_posOrthant_eq_lintegral_exp hslice_meas, ← lintegral_const_mul _ (by
        refine (Finset.measurable_prod _ fun k _ ↦
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_pi_apply k))).mul (hslice_meas.comp (continuous_expVec n).measurable))]
      refine lintegral_congr fun u' ↦ ?_
      have hexp_eq : e.symm (Real.exp u₀, fun k ↦ Real.exp (u' k)) =
          fun i ↦ Real.exp (e.symm (u₀, u') i) := by
        ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [e]
      have hprod_eq : ENNReal.ofReal (Real.exp u₀) *
          ∏ k : Fin n, ENNReal.ofReal (Real.exp (u' k)) =
          ∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (e.symm (u₀, u') i)) := by
        rw [Fin.prod_univ_succ]; simp [e]
      dsimp [H]; rw [hexp_eq, ← mul_assoc, hprod_eq]

private lemma lintegral_posOrthant_prod_gaussian {d : ℕ} (hd : 1 ≤ d) :
    (∫⁻ w in posOrthant d,
      ∏ i : Fin d, ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * (w i) ^ 2))) =
      ENNReal.ofReal ((√(π / ((d : ℝ) / 2)) / 2) ^ d) := by
  let b : ℝ := (d : ℝ) / 2
  have hb : 0 < b := by positivity
  let ψ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-b * t ^ 2)
  have hψ_int : Integrable ψ := (integrable_exp_neg_mul_sq hb).indicator measurableSet_Ioi
  have hψ_val : ∫ t : ℝ, ψ t = √(π / b) / 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_gaussian_Ioi b]
  have hprod_int : Integrable (fun w : Fin d → ℝ ↦ ∏ i, ψ (w i)) :=
    Integrable.fin_nat_prod fun _ ↦ hψ_int
  have hprod_eq : (fun w : Fin d → ℝ ↦ ENNReal.ofReal (∏ i, ψ (w i))) =
      (posOrthant d).indicator
        (fun w ↦ ∏ i : Fin d, ENNReal.ofReal (Real.exp (-b * (w i) ^ 2))) := by
    ext w
    by_cases hw : w ∈ posOrthant d
    · rw [indicator_of_mem hw]
      have hprod_psi : ∏ i, ψ (w i) = ∏ i, Real.exp (-b * (w i) ^ 2) :=
        Finset.prod_congr rfl fun i _ ↦ by dsimp [ψ]; rw [indicator_of_mem (hw i)]
      rw [hprod_psi, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
    · rw [indicator_of_notMem hw]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, ¬ (0 < w i₀) := by simpa [posOrthant] using hw
      have h0 : ∏ i, ψ (w i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp [ψ]; rw [indicator_of_notMem hi₀])
      rw [h0, ENNReal.ofReal_zero]
  have heq_int : (∫⁻ w in posOrthant d,
        ∏ i : Fin d, ENNReal.ofReal (Real.exp (-b * (w i) ^ 2))) =
      ∫⁻ w : Fin d → ℝ, ENNReal.ofReal (∏ i, ψ (w i)) := by
    rw [← lintegral_indicator (measurableSet_posOrthant d), ← hprod_eq]
  rw [heq_int, ← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun w ↦ Finset.prod_nonneg fun i _ ↦
      indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _),
    integral_fin_nat_prod_volume_eq_prod (fun _ ↦ ψ), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hψ_val]

/-- Sharp Prékopa--Leindler / Ball--Pajor upper bound on the volume product of a compact
$0$-symmetric convex body $L \subseteq \mathbb{R}^d$ ($d \ge 1$) of positive volume:
$\mathrm{vol}(L)\,\mathrm{vol}(L^\circ) \le (2 \pi e / d)^d$. -/
theorem volume_real_mul_volume_real_polarBody_le_pi {d : ℕ} (hd : 1 ≤ d) {L : Set (Fin d → ℝ)}
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hL_symm : IsZeroSymmetric L)
    (hL_vol : 0 < volume.real L) :
    volume.real L * volume.real (polarBody L) ≤ (2 * π * Real.exp 1 / (d : ℝ)) ^ d := by
  have hfold : ∀ (l : List (Fin d)),
      ∃ U : Set (Fin d → ℝ), Convex ℝ U ∧ IsCompact U ∧ IsZeroSymmetric U ∧
        volume.real U = volume.real L ∧
        volume.real (polarBody L) ≤ volume.real (polarBody U) ∧
        ∀ j ∈ l, ∀ x ∈ U, flipCoord j x ∈ U := fun l ↦ by
    induction l with
    | nil => exact ⟨L, hL_conv, hL_comp, hL_symm, rfl, le_rfl,
        fun _ hj ↦ False.elim (List.not_mem_nil hj)⟩
    | cons j rest ih =>
        obtain ⟨U₀, hU₀_conv, hU₀_comp, hU₀_symm, hU₀_vol, hU₀_pol, hU₀_flip⟩ := ih
        have hU₀_pos : 0 < volume.real U₀ := hU₀_vol.symm ▸ hL_vol
        refine ⟨coordSteiner j U₀, convex_coordSteiner j hU₀_conv,
          isCompact_coordSteiner j hU₀_comp, isZeroSymmetric_coordSteiner j hU₀_symm,
          (volume_real_coordSteiner j hU₀_conv hU₀_comp).trans hU₀_vol,
          hU₀_pol.trans
            (volume_real_polarBody_le_coordSteiner j hU₀_conv hU₀_comp hU₀_symm hU₀_pos),
          fun k hk x hx ↦ ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk_rest
        · exact flipCoord_mem_coordSteiner_self k U₀ hx
        · exact flipCoord_mem_coordSteiner_of_mem (hU₀_flip k hk_rest) hx
  obtain ⟨U, _, hU_comp, hU_symm, hU_vol, hU_pol, hU_flip_list⟩ := hfold (List.finRange d)
  have hU_flip : ∀ j : Fin d, ∀ x ∈ U, flipCoord j x ∈ U :=
    fun j ↦ hU_flip_list j (List.mem_finRange j)
  have hP_comp : IsCompact (polarBody U) := isCompact_polarBody hU_symm (hU_vol.symm ▸ hL_vol)
  have hP_flip : ∀ j : Fin d, ∀ w ∈ polarBody U, flipCoord j w ∈ polarBody U :=
    fun j w hw ↦ flipCoord_mem_polarBody (hU_flip j) hw
  let Upos : Set (Fin d → ℝ) := U ∩ posOrthant d
  let Ppos : Set (Fin d → ℝ) := polarBody U ∩ posOrthant d
  have hUpos_meas : MeasurableSet Upos := hU_comp.measurableSet.inter (measurableSet_posOrthant d)
  have hPpos_meas : MeasurableSet Ppos := hP_comp.measurableSet.inter (measurableSet_posOrthant d)
  have hU_orth : volume.real U = (2 : ℝ) ^ d * volume.real Upos := by
    have hv : volume U = (2 : ℝ≥0∞) ^ d * volume Upos :=
      volume_eq_two_pow_mul_posOrthant hU_comp.measurableSet hU_flip
    simp [measureReal_def, hv, ENNReal.toReal_mul]
  have hP_orth : volume.real (polarBody U) = (2 : ℝ) ^ d * volume.real Ppos := by
    have hv : volume (polarBody U) = (2 : ℝ≥0∞) ^ d * volume Ppos :=
      volume_eq_two_pow_mul_posOrthant hP_comp.measurableSet hP_flip
    simp [measureReal_def, hv, ENNReal.toReal_mul]
  let expVec : (Fin d → ℝ) → (Fin d → ℝ) := fun u i ↦ Real.exp (u i)
  have hexpVec_meas : Measurable expVec := (continuous_expVec d).measurable
  let jac : (Fin d → ℝ) → ℝ≥0∞ := fun u ↦ ∏ i : Fin d, ENNReal.ofReal (Real.exp (u i))
  have hjac_meas : Measurable jac := Finset.measurable_prod _ fun i _ ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_pi_apply i))
  let f : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ jac x * Upos.indicator 1 (expVec x)
  let g : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ jac y * Ppos.indicator 1 (expVec y)
  let G_gauss : (Fin d → ℝ) → ℝ≥0∞ :=
    fun w ↦ ∏ i : Fin d, ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * (w i) ^ 2))
  have hG_gauss_meas : Measurable G_gauss := Finset.measurable_prod _ fun i _ ↦
    ENNReal.measurable_ofReal.comp <| Real.continuous_exp.measurable.comp <|
      continuous_const.mul ((continuous_apply i).pow 2) |>.measurable
  let h : (Fin d → ℝ) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp ((d : ℝ) / 2)) * (jac z * G_gauss (expVec z))
  have hf_int : (∫⁻ x, f x) = volume Upos := by
    rw [← lintegral_posOrthant_eq_lintegral_exp (measurable_one.indicator hUpos_meas),
      lintegral_indicator_one hUpos_meas, Measure.restrict_apply hUpos_meas,
      inter_eq_self_of_subset_left inter_subset_right]
  have hg_int : (∫⁻ y, g y) = volume Ppos := by
    rw [← lintegral_posOrthant_eq_lintegral_exp (measurable_one.indicator hPpos_meas),
      lintegral_indicator_one hPpos_meas, Measure.restrict_apply hPpos_meas,
      inter_eq_self_of_subset_left inter_subset_right]
  have hh_int : (∫⁻ z, h z) =
      ENNReal.ofReal (Real.exp ((d : ℝ) / 2) * (√(π / ((d : ℝ) / 2)) / 2) ^ d) := by
    have hmul_meas : Measurable (fun z : Fin d → ℝ ↦ jac z * G_gauss (expVec z)) :=
      hjac_meas.mul (hG_gauss_meas.comp hexpVec_meas)
    change (∫⁻ z, ENNReal.ofReal (Real.exp ((d : ℝ) / 2)) * (jac z * G_gauss (expVec z))) = _
    rw [lintegral_const_mul _ hmul_meas,
      ← lintegral_posOrthant_eq_lintegral_exp hG_gauss_meas,
      lintegral_posOrthant_prod_gaussian hd, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hPL := (Measure.hasPrekopaLeindler_def volume (1 / 2 : ℝ)).mp
    (TauCeti.hasPrekopaLeindler_volume_pi (Fin d) (by norm_num) (by norm_num))
    (hjac_meas.mul ((measurable_one.indicator hUpos_meas).comp hexpVec_meas))
    (hjac_meas.mul ((measurable_one.indicator hPpos_meas).comp hexpVec_meas))
    (measurable_const.mul (hjac_meas.mul (hG_gauss_meas.comp hexpVec_meas)))
    (fun x y ↦ by
      by_cases hx : expVec x ∈ Upos
      · by_cases hy : expVec y ∈ Ppos
        · have hpol_ineq :
              ∑ i : Fin d, (Real.exp (((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) i)) ^ 2 ≤ 1 := by
            have h1 := hy.1 (expVec x) hx.1
            convert h1 using 1
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp only [expVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq, ← Real.exp_add]
              congr 1; ring
          have hjac_eq : ∀ u : Fin d → ℝ, jac u = ENNReal.ofReal (Real.exp (∑ i, u i)) := fun u ↦ by
            simp only [jac, Real.exp_sum]
            exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm
          have hG_eq : ∀ z : Fin d → ℝ, G_gauss (expVec z) =
              ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * ∑ i, (Real.exp (z i)) ^ 2)) := fun z ↦ by
            simp only [G_gauss, expVec, Finset.mul_sum, Real.exp_sum]
            exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm
          change (f x) ^ (1 - 1 / 2) * (g y) ^ (1 / 2) ≤ h ((1 - 1 / 2) • x + (1 / 2) • y)
          simp only [f, g, h, hx, hy, indicator_of_mem, Pi.one_apply, mul_one, hjac_eq, hG_eq]
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hmid_sum : (∑ i, x i) * (1 - 1 / 2) + (∑ i, y i) * (1 / 2) =
              ∑ i, ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) i := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hmid_sum]
          have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
          nlinarith
        · change (f x) ^ (1 - 1 / 2) * (g y) ^ (1 / 2) ≤ _
          dsimp only [g]; rw [indicator_of_notMem hy, mul_zero,
            ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]; exact bot_le
      · change (f x) ^ (1 - 1 / 2) * (g y) ^ (1 / 2) ≤ _
        dsimp only [f]; rw [indicator_of_notMem hx, mul_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2), zero_mul]; exact bot_le)
  change (∫⁻ x, f x) ^ (1 - 1 / 2) * (∫⁻ y, g y) ^ (1 / 2) ≤ ∫⁻ z, h z at hPL
  rw [hf_int, hg_int, hh_int] at hPL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPL
  have hrhs_nonneg : 0 ≤ Real.exp ((d : ℝ) / 2) * (√(π / ((d : ℝ) / 2)) / 2) ^ d := by positivity
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hrhs_nonneg, ← measureReal_def] at hreal
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
  have hsq : volume.real Upos * volume.real Ppos ≤
      (Real.exp ((d : ℝ) / 2) * (√(π / ((d : ℝ) / 2)) / 2) ^ d) ^ 2 := by
    have hmul_sq : (√(volume.real Upos) * √(volume.real Ppos)) ^ 2 =
        volume.real Upos * volume.real Ppos := by
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
    rw [← hmul_sq]; exact pow_le_pow_left₀ (by positivity) hreal 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrhs_eq : (4 : ℝ) ^ d * (Real.exp ((d : ℝ) / 2) * (√(π / ((d : ℝ) / 2)) / 2) ^ d) ^ 2 =
      (2 * π * Real.exp 1 / (d : ℝ)) ^ d := by
    rw [mul_pow, ← Real.exp_nat_mul _ 2]
    have hexp_d : (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) * 1 := by push_cast; ring
    rw [hexp_d, Real.exp_nat_mul 1 d, ← pow_mul, mul_comm d 2, pow_mul]
    have hgauss_sq : (√(π / ((d : ℝ) / 2)) / 2) ^ 2 = π / (2 * (d : ℝ)) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [hgauss_sq, ← mul_pow, ← mul_pow]; congr 1; field_simp; norm_num
  calc volume.real L * volume.real (polarBody L)
      ≤ volume.real U * volume.real (polarBody U) := by
        rw [← hU_vol]; exact mul_le_mul_of_nonneg_left hU_pol measureReal_nonneg
    _ = (4 : ℝ) ^ d * (volume.real Upos * volume.real Ppos) := by
        rw [hU_orth, hP_orth]
        have h4 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ d * volume.real Upos * ((2 : ℝ) ^ d * volume.real Ppos)
            = ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * (volume.real Upos * volume.real Ppos) := by ring
          _ = (4 : ℝ) ^ d * (volume.real Upos * volume.real Ppos) := by rw [h4]
    _ ≤ (4 : ℝ) ^ d * (Real.exp ((d : ℝ) / 2) * (√(π / ((d : ℝ) / 2)) / 2) ^ d) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * π * Real.exp 1 / (d : ℝ)) ^ d := hrhs_eq

/-- Elementary rational-multiple form of the symmetric polar volume-product bound: for $d \ge 1$
and compact $0$-symmetric convex $L \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(L)$,
$\mathrm{vol}(L)\,\mathrm{vol}(L^\circ) \le (16 e / d)^d$. -/
theorem volume_real_mul_volume_real_polarBody_le {d : ℕ} (hd : 1 ≤ d) {L : Set (Fin d → ℝ)}
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hL_symm : IsZeroSymmetric L)
    (hL_vol : 0 < volume.real L) :
    volume.real L * volume.real (polarBody L) ≤ (16 * Real.exp 1 / (d : ℝ)) ^ d := by
  refine (volume_real_mul_volume_real_polarBody_le_pi hd hL_conv hL_comp hL_symm hL_vol).trans ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hd_pos.le) d
  nlinarith [Real.pi_le_four, Real.exp_pos 1]

/-- Arbitrary nonempty finite-index version of the symmetric polar volume-product bound on
$\iota \to \mathbb{R}$. -/
theorem volume_real_mul_volume_real_polarBody_fintype_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : Set (ι → ℝ)} (hL_conv : Convex ℝ L) (hL_comp : IsCompact L)
    (hL_symm : IsZeroSymmetric L) (hL_vol : 0 < volume.real L) :
    volume.real L * volume.real (polarBody L) ≤
      (16 * Real.exp 1 / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let d := Fintype.card ι; let e : ι ≃ Fin d := Fintype.equivFin ι
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e
  have hφ_mp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) e
  have hφ_symm : ∀ (w : Fin d → ℝ) (i : ι), φ.symm w i = w (e i) := fun w i ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e).symm w i = w (e i); simp
  let L' : Set (Fin d → ℝ) := φ.symm ⁻¹' L
  have hL'_conv : Convex ℝ L' := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hlin : φ.symm (a • x₁ + b • x₂) = a • φ.symm x₁ + b • φ.symm x₂ := by
      ext i; simp [hφ_symm]
    change φ.symm (a • x₁ + b • x₂) ∈ L; rw [hlin]; exact hL_conv hx₁ hx₂ ha hb hab
  have hL'_symm : IsZeroSymmetric L' := hL_symm.preimage fun y ↦ by
    ext i; change φ.symm (-y) i = -(φ.symm y i); rw [hφ_symm, hφ_symm, Pi.neg_apply]
  have hL'_vol : volume.real L' = volume.real L := by
    rw [measureReal_def, measureReal_def,
      hφ_mp.symm.measure_preimage hL_comp.measurableSet.nullMeasurableSet]
  have hpol_vol : volume.real (polarBody L') = volume.real (polarBody L) := by
    rw [← piCongrLeft_preimage_polarBody e L, measureReal_def, measureReal_def,
      hφ_mp.symm.measure_preimage (isClosed_polarBody L).measurableSet.nullMeasurableSet]
  rw [← hL'_vol, ← hpol_vol]
  exact volume_real_mul_volume_real_polarBody_le Fintype.card_pos hL'_conv
    (piCongrLeft_isCompact e hL_comp) hL'_symm (hL'_vol.symm ▸ hL_vol)

end PolarVolumeProduct

end Discrepancy
