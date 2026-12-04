module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Cyclic Total Variation and Periodic Quadrature on the Unit Circle

This module develops cyclic total variation on the unit additive circle
`UnitAddCircle = AddCircle (1 : ℝ)` ($\mathbb{R} / \mathbb{Z}$) together with the periodic
uniform-grid quadrature bound:

1. **Cyclic total variation (`UnitAddCircle.cyclicVariation`)**: defined for any map
   `g : UnitAddCircle → E` into an extended weak metric space by
   `eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Set.Icc 0 1)`, so that the periodic wrap
   between $0$ and $1$ is included automatically. We prove unit-interval shift invariance
   (`eVariationOn_Icc_add_one_eq`), circle translation and reflection invariance
   (`cyclicVariation_add_left`, `cyclicVariation_comp_neg`), exact integer-dilation scaling
   (`cyclicVariation_nsmul`, `cyclicVariation_zsmul`), algebraic bounds (`cyclicVariation_add_le`,
   `cyclicVariation_mul_le`, `cyclicVariation_mul_shift_zsmul_le`), exact indicator formulas for
   half-open arcs and singletons (`cyclicVariation_indicator_arcIco`,
   `cyclicVariation_indicator_singleton`), and finite cyclic variation for finite unions of arcs and
   $\{0, 1\}$-valued maps with finitely many discontinuities.
2. **Integrability, grid measure, and cyclic quadrature**: functions of bounded cyclic variation are
   integrable with respect to the normalized Haar measure `AddCircle.haarAddCircle`
   (`BoundedCyclicVariation.integrable`), and for every $N \ge 1$ the uniform-grid quadrature error
   against the normalized counting measure `UnitAddCircle.cyclicGridMeasure` satisfies
   $$\left|\int_{\mathbb{T}} g\,d\mu - \frac{1}{N} \sum_{k=0}^{N-1} g(k/N)\right|
     \le \frac{\mathrm{Var}_{\mathrm{cyc}}(g)}{2N}$$
   (`UnitAddCircle.abs_integral_sub_riemannSum_le`), together with its affine product corollary for
   $x \mapsto f(y + a x) f(y + b x)$
   (`UnitAddCircle.abs_integral_mul_shift_zsmul_sub_riemannSum_le`).
3. **Exact benchmarks and sharpness witnesses**: exact attainment of the $1 / (2N)$ bound,
   arc-indicator failure of the unwrapped $[0, 1)$ variation, and sharpness of the $|f| \le 1$
   product normalization.

## Main declarations

- `UnitAddCircle.cyclicVariation`, `UnitAddCircle.BoundedCyclicVariation`: cyclic variation and its
  finiteness predicate on `UnitAddCircle`.
- `UnitAddCircle.eVariationOn_Icc_add_one_eq`, `UnitAddCircle.cyclicVariation_add_left`,
  `UnitAddCircle.cyclicVariation_comp_neg`, `UnitAddCircle.cyclicVariation_nsmul`,
  `UnitAddCircle.cyclicVariation_zsmul`: periodicity, translation, reflection, and dilation laws.
- `UnitAddCircle.cyclicVariation_add_le`, `UnitAddCircle.cyclicVariation_mul_le`,
  `UnitAddCircle.cyclicVariation_mul_shift_zsmul_le`: algebraic and product variation bounds.
- `UnitAddCircle.cyclicVariation_indicator_arcIco`,
  `UnitAddCircle.cyclicVariation_indicator_singleton`,
  `UnitAddCircle.cyclicVariation_indicator_biUnion_Ico_le`,
  `UnitAddCircle.cyclicVariation_le_two_mul_ncard_discontinuities`: arc, singleton, finite-union,
  and finite-discontinuity bounds.
- `UnitAddCircle.cyclicGridMeasure`, `UnitAddCircle.BoundedCyclicVariation.integrable`,
  `UnitAddCircle.abs_integral_sub_riemannSum_le`,
  `UnitAddCircle.abs_integral_mul_shift_zsmul_sub_riemannSum_le`: Haar integrability, uniform grid
  measure, and periodic quadrature bounds.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Topology

namespace UnitAddCircle

/-! ### 1. Cyclic Total Variation and Basic Bounds -/

section BasicDefs

variable {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- Cyclic total variation of `g : UnitAddCircle → E`, defined as the total variation of its
1-periodic lift $t \mapsto g([t])$ over $[0, 1]$ so the wrap-around between $0$ and $1$ is
counted. -/
noncomputable def cyclicVariation (g : UnitAddCircle → E) : ℝ≥0∞ :=
  eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc 0 1)

theorem cyclicVariation_def (g : UnitAddCircle → E) :
    cyclicVariation g = eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc 0 1) :=
  rfl

/-- Predicate stating that `g : UnitAddCircle → E` has finite cyclic total variation. -/
def BoundedCyclicVariation (g : UnitAddCircle → E) : Prop :=
  cyclicVariation g ≠ ∞

theorem boundedCyclicVariation_def (g : UnitAddCircle → E) :
    BoundedCyclicVariation g = (cyclicVariation g ≠ ∞) :=
  rfl

theorem boundedCyclicVariation_iff (g : UnitAddCircle → E) :
    BoundedCyclicVariation g ↔
      BoundedVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc 0 1) :=
  Iff.rfl

theorem BoundedCyclicVariation.ne_top {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g) :
    cyclicVariation g ≠ ∞ :=
  hg

theorem BoundedCyclicVariation.lt_top {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g) :
    cyclicVariation g < ∞ :=
  lt_top_iff_ne_top.mpr hg

@[simp]
theorem cyclicVariation_const (c : E) :
    cyclicVariation (fun _ : UnitAddCircle ↦ c) = 0 :=
  eVariationOn.constant_on fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2

theorem boundedCyclicVariation_const (c : E) :
    BoundedCyclicVariation (fun _ : UnitAddCircle ↦ c) := by
  simp [BoundedCyclicVariation]

theorem edist_le_cyclicVariation (g : UnitAddCircle → E) (x y : UnitAddCircle) :
    edist (g x) (g y) ≤ cyclicVariation g := by
  obtain ⟨tx, htx, rfl⟩ := by
    simpa [mem_image] using (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm.subset (mem_univ x)
  obtain ⟨ty, hty, rfl⟩ := by
    simpa [mem_image] using (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm.subset (mem_univ y)
  exact eVariationOn.edist_le (fun t : ℝ ↦ g (t : UnitAddCircle)) htx hty

theorem BoundedCyclicVariation.dist_le {F : Type*} [PseudoMetricSpace F]
    {g : UnitAddCircle → F} (hg : BoundedCyclicVariation g) (x y : UnitAddCircle) :
    dist (g x) (g y) ≤ (cyclicVariation g).toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hg,
    ← edist_dist]
  exact edist_le_cyclicVariation g x y

theorem BoundedCyclicVariation.abs_sub_le {g : UnitAddCircle → ℝ}
    (hg : BoundedCyclicVariation g) (x y : UnitAddCircle) :
    |g x - g y| ≤ (cyclicVariation g).toReal := by
  simpa only [Real.dist_eq] using hg.dist_le x y

theorem BoundedCyclicVariation.abs_le {g : UnitAddCircle → ℝ}
    (hg : BoundedCyclicVariation g) (x : UnitAddCircle) :
    |g x| ≤ |g 0| + (cyclicVariation g).toReal := by
  calc
    |g x| = |(g x - g 0) + g 0| := by ring_nf
    _ ≤ |g x - g 0| + |g 0| := abs_add_le _ _
    _ ≤ (cyclicVariation g).toReal + |g 0| := by gcongr; exact hg.abs_sub_le x 0
    _ = |g 0| + (cyclicVariation g).toReal := add_comm _ _

theorem cyclicVariation_eq_zero_iff (g : UnitAddCircle → E) :
    cyclicVariation g = 0 ↔ ∀ x y : UnitAddCircle, edist (g x) (g y) = 0 := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · rw [← nonpos_iff_eq_zero, ← h]
    exact edist_le_cyclicVariation g x y
  · rw [cyclicVariation_def, eVariationOn.eq_zero_iff]
    exact fun s _ t _ ↦ h s t

theorem cyclicVariation_eq_zero_iff_const {F : Type*} [TopologicalSpace F] [WeakEMetricSpace F]
    (g : UnitAddCircle → F) :
    cyclicVariation g = 0 ↔ ∃ c : F, ∀ x : UnitAddCircle, g x = c := by
  rw [cyclicVariation_eq_zero_iff]
  refine ⟨fun h ↦ ⟨g 0, fun x ↦ eq_of_edist_eq_zero (h x 0)⟩, fun ⟨c, hc⟩ x y ↦ ?_⟩
  rw [hc x, hc y, edist_self]

/-- Cyclic variation over $[0, 1]$ is at most twice the variation over $[0, 1)$. -/
theorem cyclicVariation_le_two_mul_Ico (g : UnitAddCircle → E) :
    cyclicVariation g ≤ 2 * eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Ico 0 1) := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  change eVariationOn G (Icc 0 1) ≤ 2 * eVariationOn G (Ico 0 1)
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  dsimp only
  by_cases hlast : u n < 1
  · exact (eVariationOn.sum_le_of_monotoneOn_Iic (s := Ico (0 : ℝ) 1) (hu.monotoneOn _)
      fun i hi ↦ ⟨(hus i).1, (hu hi).trans_lt hlast⟩).trans
      (le_mul_of_one_le_left bot_le one_le_two)
  · push Not at hlast
    have hun : u n = 1 := le_antisymm (hus n).2 hlast
    let S := (Finset.range (n + 1)).filter (fun i ↦ u i < 1)
    by_cases hS : S.Nonempty
    · let k := S.max' hS
      have hk_mem : k ∈ S := Finset.max'_mem S hS
      have hk_lt : u k < 1 := (Finset.mem_filter.mp hk_mem).2
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
      have hkn : k < n := lt_of_le_of_ne hk_le (fun h ↦ hk_lt.ne (h ▸ hun))
      have htail : ∀ j, k + 1 ≤ j → j ≤ n → u j = 1 := fun j hkj hjn ↦ by
        have hnot : j ∉ S := fun hj ↦ (Finset.le_max' S j hj).not_gt (Nat.lt_of_succ_le hkj)
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        exact le_antisymm (hus j).2 (hnot (Nat.lt_succ_of_le hjn))
      have hsplit : ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i)) =
          (∑ i ∈ Finset.range k, edist (G (u (i + 1))) (G (u i))) +
            edist (G (u (k + 1))) (G (u k)) +
            ∑ i ∈ Finset.Ico (k + 1) n, edist (G (u (i + 1))) (G (u i)) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) hkn,
          Finset.sum_Ico_succ_top (Nat.zero_le k), ← Finset.range_eq_Ico]
      have hzero : ∑ i ∈ Finset.Ico (k + 1) n, edist (G (u (i + 1))) (G (u i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          rw [htail (i + 1) (by omega) hi.2, htail i hi.1 hi.2.le, edist_self]
      have hstep1 : ∑ i ∈ Finset.range k, edist (G (u (i + 1))) (G (u i)) ≤
          eVariationOn G (Ico 0 1) :=
        eVariationOn.sum_le_of_monotoneOn_Iic (s := Ico (0 : ℝ) 1) (hu.monotoneOn _) fun i hi ↦
          ⟨(hus i).1, (hu hi).trans_lt hk_lt⟩
      have hG10 : G 1 = G 0 := by
        have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
          simp [AddCircle.coe_period]
        simp only [G, h10]
      have hstep2 : edist (G (u (k + 1))) (G (u k)) ≤ eVariationOn G (Ico 0 1) := by
        rw [htail (k + 1) le_rfl hkn, hG10]
        exact eVariationOn.edist_le G (left_mem_Ico.mpr zero_lt_one) ⟨(hus k).1, hk_lt⟩
      rw [hsplit, hzero, add_zero]
      exact (add_le_add hstep1 hstep2).trans_eq (two_mul _).symm
    · have hall : ∀ i ≤ n, u i = 1 := fun i hi ↦ by
        have hnot : i ∉ S := fun hm ↦ hS ⟨i, hm⟩
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        exact le_antisymm (hus i).2 (hnot (Nat.lt_succ_of_le hi))
      have hzero : ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : i < n := Finset.mem_range.mp hi
          rw [hall (i + 1) hi', hall i hi'.le, edist_self]
      rw [hzero]
      exact bot_le

theorem boundedCyclicVariation_of_Ico {g : UnitAddCircle → E}
    (hg : BoundedVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Ico 0 1)) :
    BoundedCyclicVariation g :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hg) (cyclicVariation_le_two_mul_Ico g)

end BasicDefs

/-! ### 2. Periodicity, Translation, Reflection, and Integer Dilation -/

section SymmetriesAndDilation

variable {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]

private lemma coe_add_one (t : ℝ) :
    ((t + 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) :=
  AddCircle.coe_add_period 1 t

private lemma coe_add_int (t : ℝ) (k : ℤ) :
    ((t + (k : ℝ) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  rw [AddCircle.coe_add, ← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

private lemma image_add_Icc (a b c : ℝ) :
    (fun t : ℝ ↦ t + c) '' Icc a b = Icc (a + c) (b + c) := by
  ext x; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨t, ⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨x - c, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma eVariationOn_Icc_add_one_of_mem_Icc (g : UnitAddCircle → E) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc a (a + 1)) = cyclicVariation g := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  have h1 : eVariationOn G (Icc 0 a) + eVariationOn G (Icc a 1) = eVariationOn G (Icc 0 1) := by
    simpa using eVariationOn.Icc_add_Icc G (s := univ) ha0 ha1 (mem_univ a)
  have h2 : eVariationOn G (Icc a (a + 1)) =
      eVariationOn G (Icc a 1) + eVariationOn G (Icc 1 (a + 1)) := by
    simpa using (eVariationOn.Icc_add_Icc G (s := univ) ha1 (by linarith) (mem_univ 1)).symm
  have hshift : eVariationOn G (Icc 1 (a + 1)) = eVariationOn G (Icc 0 a) := by
    have himg : (fun t : ℝ ↦ t + 1) '' Icc 0 a = Icc 1 (a + 1) := by
      rw [image_add_Icc, zero_add]
    have hcomp : eVariationOn (G ∘ (fun t : ℝ ↦ t + 1)) (Icc 0 a) =
        eVariationOn G (Icc 1 (a + 1)) := by
      rw [← himg]; exact eVariationOn.comp_eq_of_monotoneOn G _ (fun _ _ _ _ h ↦ by gcongr)
    rw [← hcomp]
    exact eVariationOn.congr fun t _ ↦ by simp only [Function.comp_apply, G, coe_add_one]
  rw [cyclicVariation_def, h2, hshift, add_comm, h1]

/-- For every real anchor $a \in \mathbb{R}$, the total variation of $t \mapsto g([t])$ on
$[a, a + 1]$ coincides with `cyclicVariation g`. -/
theorem eVariationOn_Icc_add_one_eq (g : UnitAddCircle → E) (a : ℝ) :
    eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc a (a + 1)) = cyclicVariation g := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  let r : ℝ := Int.fract a
  let k : ℤ := ⌊a⌋
  have ha_eq : r + k = a := by dsimp only [r, k]; linarith [Int.floor_add_fract a]
  have himg : (fun t : ℝ ↦ t + (k : ℝ)) '' Icc r (r + 1) = Icc a (a + 1) := by
    rw [image_add_Icc, ha_eq, add_right_comm, ha_eq]
  have hcomp : eVariationOn (G ∘ (fun t : ℝ ↦ t + (k : ℝ))) (Icc r (r + 1)) =
      eVariationOn G (Icc a (a + 1)) := by
    rw [← himg]; exact eVariationOn.comp_eq_of_monotoneOn G _ (fun _ _ _ _ h ↦ by gcongr)
  have hcongr : eVariationOn (G ∘ (fun t : ℝ ↦ t + (k : ℝ))) (Icc r (r + 1)) =
      eVariationOn G (Icc r (r + 1)) :=
    eVariationOn.congr fun t _ ↦ by simp only [Function.comp_apply, G, coe_add_int]
  rw [← hcomp, hcongr]
  exact eVariationOn_Icc_add_one_of_mem_Icc g (Int.fract_nonneg a) (Int.fract_lt_one a).le

/-- Left circle translation preserves `cyclicVariation`. -/
@[simp]
theorem cyclicVariation_add_left (g : UnitAddCircle → E) (y : UnitAddCircle) :
    cyclicVariation (fun x ↦ g (y + x)) = cyclicVariation g := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  have himg : (fun t : ℝ ↦ t + y₀) '' Icc 0 1 = Icc y₀ (y₀ + 1) := by
    rw [image_add_Icc, zero_add, add_comm 1 y₀]
  have hcomp : eVariationOn (G ∘ (fun t : ℝ ↦ t + y₀)) (Icc 0 1) =
      eVariationOn G (Icc y₀ (y₀ + 1)) := by
    rw [← himg]; exact eVariationOn.comp_eq_of_monotoneOn G _ (fun _ _ _ _ h ↦ by gcongr)
  have hcongr : cyclicVariation (fun x ↦ g ((y₀ : UnitAddCircle) + x)) =
      eVariationOn (G ∘ (fun t : ℝ ↦ t + y₀)) (Icc 0 1) :=
    eVariationOn.congr fun t _ ↦ by
      simp only [Function.comp_apply, G, AddCircle.coe_add]
      rw [add_comm (y₀ : UnitAddCircle)]
  rw [hcongr, hcomp]
  exact eVariationOn_Icc_add_one_eq g y₀

@[simp]
theorem cyclicVariation_add_right (g : UnitAddCircle → E) (y : UnitAddCircle) :
    cyclicVariation (fun x ↦ g (x + y)) = cyclicVariation g := by
  simpa only [add_comm _ y] using cyclicVariation_add_left g y

/-- Additive-action translation preserves `cyclicVariation`. -/
theorem cyclicVariation_vadd (g : UnitAddCircle → E) (y : UnitAddCircle) :
    cyclicVariation (fun x ↦ g (y +ᵥ x)) = cyclicVariation g := by
  simpa only [vadd_eq_add] using cyclicVariation_add_left g y

/-- Reflection $x \mapsto -x$ preserves `cyclicVariation`. -/
@[simp]
theorem cyclicVariation_comp_neg (g : UnitAddCircle → E) :
    cyclicVariation (fun x ↦ g (-x)) = cyclicVariation g := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  have himg : (fun t : ℝ ↦ -t) '' Icc 0 1 = Icc (-1 : ℝ) (-1 + 1) := by
    ext x; simp only [mem_image, mem_Icc, neg_add_cancel]
    exact ⟨fun ⟨t, ⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hcomp : eVariationOn (G ∘ (fun t : ℝ ↦ -t)) (Icc 0 1) =
      eVariationOn G (Icc (-1 : ℝ) (-1 + 1)) := by
    rw [← himg]; exact eVariationOn.comp_eq_of_antitoneOn G _ (fun _ _ _ _ h ↦ neg_le_neg h)
  have hcongr : cyclicVariation (fun x ↦ g (-x)) =
      eVariationOn (G ∘ (fun t : ℝ ↦ -t)) (Icc 0 1) :=
    eVariationOn.congr fun t _ ↦ by simp only [Function.comp_apply, G, AddCircle.coe_neg]
  rw [hcongr, hcomp]
  exact eVariationOn_Icc_add_one_eq g (-1)

@[simp]
theorem cyclicVariation_sub_right (g : UnitAddCircle → E) (y : UnitAddCircle) :
    cyclicVariation (fun x ↦ g (x - y)) = cyclicVariation g := by
  simpa only [sub_eq_add_neg] using cyclicVariation_add_right g (-y)

@[simp]
theorem cyclicVariation_sub_left (g : UnitAddCircle → E) (y : UnitAddCircle) :
    cyclicVariation (fun x ↦ g (y - x)) = cyclicVariation g := by
  have h1 : (fun x : UnitAddCircle ↦ g (y - x)) = fun x ↦ g (y + -x) := by
    funext x; rw [sub_eq_add_neg]
  rw [h1]
  exact (cyclicVariation_comp_neg (fun z ↦ g (y + z))).trans (cyclicVariation_add_left g y)

/-- Over $[0, n]$ ($n \in \mathbb{N}$), the total variation of $t \mapsto g([t])$ equals
$n \cdot \mathrm{Var}_{\mathrm{cyc}}(g)$. -/
theorem eVariationOn_Icc_zero_natCast (g : UnitAddCircle → E) (n : ℕ) :
    eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Icc 0 (n : ℝ)) =
      (n : ℝ≥0∞) * cyclicVariation g := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  have hsum := eVariationOn.sum' G (I := fun k : ℕ ↦ (k : ℝ))
    (fun _ _ h ↦ Nat.cast_le.mpr h) (n := n)
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  calc
    ∑ k ∈ Finset.range n, eVariationOn G (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))
        = ∑ _k ∈ Finset.range n, cyclicVariation g := Finset.sum_congr rfl fun k _ ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using eVariationOn_Icc_add_one_eq g (k : ℝ)
    _ = (n : ℝ≥0∞) * cyclicVariation g := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact scaling of cyclic variation under natural-number dilation $x \mapsto n \cdot x$. -/
theorem cyclicVariation_nsmul (g : UnitAddCircle → E) (n : ℕ) :
    cyclicVariation (fun x ↦ g (n • x)) = (n : ℝ≥0∞) * cyclicVariation g := by
  let G : ℝ → E := fun t ↦ g (t : UnitAddCircle)
  have himg : (fun t : ℝ ↦ (n : ℝ) * t) '' Icc 0 1 = Icc 0 (n : ℝ) := by
    ext x; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_, fun ⟨hx0, hxn⟩ ↦ ?_⟩
    · rw [← htx]
      exact ⟨mul_nonneg (Nat.cast_nonneg n) ht0, mul_le_of_le_one_right (Nat.cast_nonneg n) ht1⟩
    · rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; simp only [Nat.cast_zero] at hx0 hxn ⊢; linarith
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact ⟨x / n, ⟨div_nonneg hx0 hn_pos.le, (div_le_one hn_pos).mpr hxn⟩,
          mul_div_cancel₀ x hn_pos.ne'⟩
  have hcomp : eVariationOn (G ∘ (fun t : ℝ ↦ (n : ℝ) * t)) (Icc 0 1) =
      eVariationOn G (Icc 0 (n : ℝ)) := by
    rw [← himg]
    exact eVariationOn.comp_eq_of_monotoneOn G _ fun _ _ _ _ h ↦
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hcongr : cyclicVariation (fun x ↦ g (n • x)) =
      eVariationOn (G ∘ (fun t : ℝ ↦ (n : ℝ) * t)) (Icc 0 1) :=
    eVariationOn.congr fun t _ ↦ by
      simp only [Function.comp_apply, G]; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [hcongr, hcomp]
  exact eVariationOn_Icc_zero_natCast g n

/-- Exact scaling of cyclic variation under integer dilation $x \mapsto a \cdot x$. -/
theorem cyclicVariation_zsmul (g : UnitAddCircle → E) (a : ℤ) :
    cyclicVariation (fun x ↦ g (a • x)) = (a.natAbs : ℝ≥0∞) * cyclicVariation g := by
  rcases Int.natAbs_eq a with ha | ha
  · have hfun : (fun x : UnitAddCircle ↦ g (a • x)) = fun x ↦ g (a.natAbs • x) := by
      funext x; conv_lhs => rw [ha, natCast_zsmul]
    rw [hfun, cyclicVariation_nsmul]
  · have hfun : (fun x : UnitAddCircle ↦ g (a • x)) = fun x ↦ g (-(a.natAbs • x)) := by
      funext x; conv_lhs => rw [ha, neg_zsmul, natCast_zsmul]
    rw [hfun]
    have hcomp : (fun x : UnitAddCircle ↦ g (-(a.natAbs • x))) =
        fun x ↦ (fun z ↦ g (-z)) (a.natAbs • x) := rfl
    rw [hcomp, cyclicVariation_nsmul (fun z ↦ g (-z)) a.natAbs, cyclicVariation_comp_neg]

/-- Exact scaling of cyclic variation under affine maps $x \mapsto y + a \cdot x$. -/
theorem cyclicVariation_add_zsmul (g : UnitAddCircle → E) (y : UnitAddCircle) (a : ℤ) :
    cyclicVariation (fun x ↦ g (y + a • x)) = (a.natAbs : ℝ≥0∞) * cyclicVariation g :=
  (cyclicVariation_zsmul (fun z ↦ g (y + z)) a).trans
    (congrArg ((a.natAbs : ℝ≥0∞) * ·) (cyclicVariation_add_left g y))

theorem cyclicVariation_add_nsmul (g : UnitAddCircle → E) (y : UnitAddCircle) (a : ℕ) :
    cyclicVariation (fun x ↦ g (y + a • x)) = (a : ℝ≥0∞) * cyclicVariation g := by
  simpa only [Int.natAbs_natCast, natCast_zsmul] using cyclicVariation_add_zsmul g y (a : ℤ)

theorem boundedCyclicVariation_add_left_iff (g : UnitAddCircle → E) (y : UnitAddCircle) :
    BoundedCyclicVariation (fun x ↦ g (y + x)) ↔ BoundedCyclicVariation g := by
  simp [BoundedCyclicVariation]

theorem boundedCyclicVariation_comp_neg_iff (g : UnitAddCircle → E) :
    BoundedCyclicVariation (fun x ↦ g (-x)) ↔ BoundedCyclicVariation g := by
  simp [BoundedCyclicVariation]

theorem BoundedCyclicVariation.nsmul {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g)
    (n : ℕ) : BoundedCyclicVariation (fun x ↦ g (n • x)) := by
  rw [boundedCyclicVariation_def, cyclicVariation_nsmul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hg

theorem BoundedCyclicVariation.zsmul {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g)
    (a : ℤ) : BoundedCyclicVariation (fun x ↦ g (a • x)) := by
  rw [boundedCyclicVariation_def, cyclicVariation_zsmul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top a.natAbs) hg

theorem BoundedCyclicVariation.add_zsmul {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g)
    (y : UnitAddCircle) (a : ℤ) : BoundedCyclicVariation (fun x ↦ g (y + a • x)) := by
  rw [boundedCyclicVariation_def, cyclicVariation_add_zsmul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top a.natAbs) hg

theorem BoundedCyclicVariation.add_nsmul {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g)
    (y : UnitAddCircle) (a : ℕ) : BoundedCyclicVariation (fun x ↦ g (y + a • x)) := by
  simpa only [natCast_zsmul] using hg.add_zsmul y (a : ℤ)

end SymmetriesAndDilation

/-! ### 3. Algebraic Bounds, Products, and Lipschitz Postcomposition -/

section AlgebraAndProducts

theorem _root_.LipschitzOnWith.comp_cyclicVariation_le {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {h : E → F} {C : ℝ≥0} {t : Set E}
    (hh : LipschitzOnWith C h t) {g : UnitAddCircle → E} (hg : MapsTo g univ t) :
    cyclicVariation (h ∘ g) ≤ C * cyclicVariation g :=
  hh.comp_eVariationOn_le fun _s _ ↦ hg (mem_univ _)

theorem _root_.LipschitzWith.comp_cyclicVariation_le {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {h : E → F} {C : ℝ≥0}
    (hh : LipschitzWith C h) (g : UnitAddCircle → E) :
    cyclicVariation (h ∘ g) ≤ C * cyclicVariation g :=
  hh.lipschitzOnWith.comp_cyclicVariation_le (mapsTo_univ _ _)

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

theorem cyclicVariation_add_le (g₁ g₂ : UnitAddCircle → E) :
    cyclicVariation (g₁ + g₂) ≤ cyclicVariation g₁ + cyclicVariation g₂ :=
  eVariationOn.add_le

@[simp]
theorem cyclicVariation_neg (g : UnitAddCircle → E) :
    cyclicVariation (-g) = cyclicVariation g :=
  eVariationOn.neg

theorem cyclicVariation_sub_le (g₁ g₂ : UnitAddCircle → E) :
    cyclicVariation (g₁ - g₂) ≤ cyclicVariation g₁ + cyclicVariation g₂ :=
  eVariationOn.sub_le

theorem cyclicVariation_sum_le {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle → E) :
    cyclicVariation (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cyclicVariation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cyclicVariation_const (0 : E)).le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cyclicVariation_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add le_rfl ih)

theorem BoundedCyclicVariation.add {g₁ g₂ : UnitAddCircle → E}
    (h₁ : BoundedCyclicVariation g₁) (h₂ : BoundedCyclicVariation g₂) :
    BoundedCyclicVariation (g₁ + g₂) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (cyclicVariation_add_le g₁ g₂)

theorem BoundedCyclicVariation.neg {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g) :
    BoundedCyclicVariation (-g) := by
  simpa only [boundedCyclicVariation_def, cyclicVariation_neg] using hg

theorem BoundedCyclicVariation.sub {g₁ g₂ : UnitAddCircle → E}
    (h₁ : BoundedCyclicVariation g₁) (h₂ : BoundedCyclicVariation g₂) :
    BoundedCyclicVariation (g₁ - g₂) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (cyclicVariation_sub_le g₁ g₂)

theorem BoundedCyclicVariation.sum {ι : Type*} (s : Finset ι) {f : ι → UnitAddCircle → E}
    (hf : ∀ i ∈ s, BoundedCyclicVariation (f i)) :
    BoundedCyclicVariation (∑ i ∈ s, f i) :=
  ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr (fun i hi ↦ (hf i hi).lt_top)).ne
    (cyclicVariation_sum_le s f)

end Seminormed

theorem cyclicVariation_const_mul (c : ℝ) (g : UnitAddCircle → ℝ) :
    cyclicVariation (fun x ↦ c * g x) = ENNReal.ofReal |c| * cyclicVariation g := by
  have hG : ∀ x y : ℝ, edist (c * g (x : UnitAddCircle)) (c * g (y : UnitAddCircle)) =
      ENNReal.ofReal |c| * edist (g (x : UnitAddCircle)) (g (y : UnitAddCircle)) := by
    intro x y
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  simp only [cyclicVariation_def, eVariationOn]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hG _ _

theorem BoundedCyclicVariation.const_mul {g : UnitAddCircle → ℝ} (hg : BoundedCyclicVariation g)
    (c : ℝ) : BoundedCyclicVariation (fun x ↦ c * g x) := by
  rw [boundedCyclicVariation_def, cyclicVariation_const_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg

theorem cyclicVariation_mul_le {u v : UnitAddCircle → ℝ} {C D : ℝ≥0∞}
    (hu : ∀ x, ‖u x‖ₑ ≤ C) (hv : ∀ x, ‖v x‖ₑ ≤ D) :
    cyclicVariation (u * v) ≤ C * cyclicVariation v + D * cyclicVariation u :=
  eVariationOn_fun_mul_le (fun t _ ↦ hu t) (fun t _ ↦ hv t)

theorem cyclicVariation_mul_le_of_abs_le {u v : UnitAddCircle → ℝ} {C D : ℝ}
    (hu : ∀ x, |u x| ≤ C) (hv : ∀ x, |v x| ≤ D) :
    cyclicVariation (u * v) ≤
      ENNReal.ofReal C * cyclicVariation v + ENNReal.ofReal D * cyclicVariation u :=
  cyclicVariation_mul_le
    (fun x ↦ by simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hu x))
    (fun x ↦ by simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hv x))

theorem cyclicVariation_mul_le_of_abs_le_one {u v : UnitAddCircle → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
    cyclicVariation (u * v) ≤ cyclicVariation u + cyclicVariation v := by
  simpa only [ENNReal.ofReal_one, one_mul, add_comm] using cyclicVariation_mul_le_of_abs_le hu hv

theorem cyclicVariation_mul_le_of_nonneg_le_one {u v : UnitAddCircle → ℝ}
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    cyclicVariation (u * v) ≤ cyclicVariation u + cyclicVariation v :=
  cyclicVariation_mul_le_of_abs_le_one
    (fun x ↦ abs_le.mpr ⟨by linarith [(hu x).1], (hu x).2⟩)
    (fun x ↦ abs_le.mpr ⟨by linarith [(hv x).1], (hv x).2⟩)

theorem BoundedCyclicVariation.mul {u v : UnitAddCircle → ℝ}
    (hu : BoundedCyclicVariation u) (hv : BoundedCyclicVariation v) :
    BoundedCyclicVariation (u * v) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu⟩)
    (cyclicVariation_mul_le_of_abs_le (fun x ↦ hu.abs_le x) (fun x ↦ hv.abs_le x))

/-- Product cyclic variation bound for $x \mapsto f(y + a x) f(y + b x)$ when $|f| \le M$. -/
theorem cyclicVariation_mul_shift_zsmul_le_of_abs_le {f : UnitAddCircle → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (y : UnitAddCircle) (a b : ℤ) :
    cyclicVariation (fun x ↦ f (y + a • x) * f (y + b • x)) ≤
      ENNReal.ofReal M * (((a.natAbs + b.natAbs : ℕ) : ℝ≥0∞) * cyclicVariation f) := by
  have hmul := cyclicVariation_mul_le_of_abs_le
    (u := fun x ↦ f (y + a • x)) (v := fun x ↦ f (y + b • x))
    (fun x ↦ hf _) (fun x ↦ hf _)
  rw [cyclicVariation_add_zsmul, cyclicVariation_add_zsmul] at hmul
  refine hmul.trans_eq ?_
  push_cast; ring

/-- Product cyclic variation bound for $x \mapsto f(y + a x) f(y + b x)$ when $|f| \le 1$. -/
theorem cyclicVariation_mul_shift_zsmul_le {f : UnitAddCircle → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (y : UnitAddCircle) (a b : ℤ) :
    cyclicVariation (fun x ↦ f (y + a • x) * f (y + b • x)) ≤
      ((a.natAbs + b.natAbs : ℕ) : ℝ≥0∞) * cyclicVariation f := by
  simpa only [ENNReal.ofReal_one, one_mul] using
    cyclicVariation_mul_shift_zsmul_le_of_abs_le hf y a b

theorem cyclicVariation_mul_shift_nsmul_le {f : UnitAddCircle → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (y : UnitAddCircle) (a b : ℕ) :
    cyclicVariation (fun x ↦ f (y + a • x) * f (y + b • x)) ≤
      ((a + b : ℕ) : ℝ≥0∞) * cyclicVariation f := by
  simpa only [Int.natAbs_natCast, natCast_zsmul] using
    cyclicVariation_mul_shift_zsmul_le hf y (a : ℤ) (b : ℤ)

theorem BoundedCyclicVariation.mul_shift_zsmul {f : UnitAddCircle → ℝ}
    (hf : BoundedCyclicVariation f) (y : UnitAddCircle) (a b : ℤ) :
    BoundedCyclicVariation (fun x ↦ f (y + a • x) * f (y + b • x)) :=
  (hf.add_zsmul y a).mul (hf.add_zsmul y b)

end AlgebraAndProducts

/-! ### 4. Half-Open Arcs, Singletons, Finite Unions, and $\{0, 1\}$-Valued Maps -/

section IndicatorsAndDiscontinuities

private lemma mem_coe_Ico_iff_of_subset {α β t : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    (t : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Ico α β ↔ t ∈ Ico α β := by
  refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ht' ↦ ⟨t, ht', rfl⟩⟩
  have hs01 : s ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨hα.trans hs.1, hs.2.trans_le hβ⟩
  have ht01 : t ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ht
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico hs01 ht01] at hst
  rwa [← hst]

/-- Exact cyclic variation of the indicator of a proper arc $[0, \beta) \subset \mathbb{T}$ with
$0 < \beta < 1$. -/
theorem cyclicVariation_indicator_arcIco_zero {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    cyclicVariation ((((↑) : ℝ → UnitAddCircle) '' Ico 0 β).indicator (fun _ ↦ (1 : ℝ))) =
      2 := by
  let S : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ico 0 β
  let G : ℝ → ℝ := fun t ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t : UnitAddCircle)
  have hmem_of_lt : ∀ t, 0 ≤ t → t < β → G t = 1 := fun t ht0 htβ ↦ by
    have hmem : (t : UnitAddCircle) ∈ S := ⟨t, ⟨ht0, htβ⟩, rfl⟩
    exact Set.indicator_of_mem hmem _
  have hnot_of_ge : ∀ t, β ≤ t → t < 1 → G t = 0 := fun t htβ ht1 ↦ by
    have hnot : (t : UnitAddCircle) ∉ S := by
      rw [mem_coe_Ico_iff_of_subset le_rfl h1.le ⟨h0.le.trans htβ, ht1⟩]
      exact fun h ↦ h.2.not_ge htβ
    dsimp only [G]; rw [Set.indicator_of_notMem hnot]
  have hG0 : G 0 = 1 := hmem_of_lt 0 le_rfl h0
  have hG1 : G 1 = 1 := by
    have h10 : ((1 : ℝ) : UnitAddCircle) = (0 : ℝ) := by simp [AddCircle.coe_period]
    change S.indicator (fun _ ↦ (1 : ℝ)) ((1 : ℝ) : UnitAddCircle) = 1
    rw [h10]; exact hG0
  have hGβ : G β = 0 := hnot_of_ge β le_rfl h1
  have hanti : AntitoneOn G (Icc 0 β) := fun x hx y hy hxy ↦ by
    rcases lt_or_eq_of_le hx.2 with hxlt | hxβ
    · rw [hmem_of_lt x hx.1 hxlt]
      rcases lt_or_eq_of_le hy.2 with hylt | hyβ
      · rw [hmem_of_lt y hy.1 hylt]
      · rw [hyβ, hGβ]; exact zero_le_one
    · rw [hxβ, le_antisymm hy.2 (hxβ ▸ hxy), hGβ]
  have hmono : MonotoneOn G (Icc β 1) := fun x hx y hy hxy ↦ by
    rcases lt_or_eq_of_le hx.2 with hxlt | hx1
    · rw [hnot_of_ge x hx.1 hxlt]
      rcases lt_or_eq_of_le hy.2 with hylt | hy1
      · rw [hnot_of_ge y hy.1 hylt]
      · rw [hy1, hG1]; exact zero_le_one
    · rw [hx1, le_antisymm hy.2 (hx1 ▸ hxy), hG1]
  have hv1 : eVariationOn G (Icc 0 β) = 1 := by
    have hneg : MonotoneOn (-G) (Icc 0 β) := fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)
    have hev := hneg.eVariationOn_eq (left_mem_Icc.mpr h0.le) (right_mem_Icc.mpr h0.le)
    simp only [inter_self, Pi.neg_apply] at hev
    rw [← eVariationOn.neg (f := G), hev, hG0, hGβ]; norm_num
  have hv2 : eVariationOn G (Icc β 1) = 1 := by
    have hev := hmono.eVariationOn_eq (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le)
    simp only [inter_self] at hev
    rw [hev, hG1, hGβ]; norm_num
  have hsplit : eVariationOn G (Icc 0 1) = eVariationOn G (Icc 0 β) + eVariationOn G (Icc β 1) := by
    simpa using (eVariationOn.Icc_add_Icc G (s := univ) h0.le h1.le (mem_univ β)).symm
  rw [cyclicVariation_def]; change eVariationOn G (Icc 0 1) = 2
  rw [hsplit, hv1, hv2, one_add_one_eq_two]

/-- Exact cyclic variation of the indicator of any proper half-open arc $[\alpha, \beta)$ with
$0 < \beta - \alpha < 1$. -/
theorem cyclicVariation_indicator_arcIco {α β : ℝ} (hαβ : α < β) (hlen : β - α < 1) :
    cyclicVariation ((((↑) : ℝ → UnitAddCircle) '' Ico α β).indicator (fun _ ↦ (1 : ℝ))) =
      2 := by
  have himg : ((↑) : ℝ → UnitAddCircle) '' Ico α β =
      (fun x : UnitAddCircle ↦ (α : UnitAddCircle) + x) ''
        (((↑) : ℝ → UnitAddCircle) '' Ico 0 (β - α)) := by
    ext x; simp only [mem_image, mem_Ico]
    refine ⟨fun ⟨t, ⟨ht1, ht2⟩, htx⟩ ↦ ?_, fun ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, hxs⟩ ↦ ?_⟩
    · refine ⟨((t - α : ℝ) : UnitAddCircle), ⟨t - α, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [← htx, ← AddCircle.coe_add, add_sub_cancel]
    · exact ⟨α + s, ⟨by linarith, by linarith⟩, by rw [← hxs, AddCircle.coe_add]⟩
  have hfun : ((((↑) : ℝ → UnitAddCircle) '' Ico α β).indicator (fun _ ↦ (1 : ℝ))) =
      fun x ↦ ((((↑) : ℝ → UnitAddCircle) '' Ico 0 (β - α)).indicator (fun _ ↦ (1 : ℝ)))
        (x - (α : UnitAddCircle)) := by
    funext x; rw [himg]
    have hx_mem : x ∈ (fun z : UnitAddCircle ↦ (α : UnitAddCircle) + z) ''
        (((↑) : ℝ → UnitAddCircle) '' Ico 0 (β - α)) ↔
        x - (α : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 (β - α) :=
      ⟨by rintro ⟨z, hz, hzx⟩; subst hzx; simpa [add_sub_cancel_left] using hz,
        fun hx ↦ ⟨x - (α : UnitAddCircle), hx, add_sub_cancel _ _⟩⟩
    by_cases h : x - (α : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 (β - α)
    · rw [Set.indicator_of_mem (hx_mem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hx_mem.mp h), Set.indicator_of_notMem h]
  rw [hfun, cyclicVariation_sub_right]
  exact cyclicVariation_indicator_arcIco_zero (sub_pos.mpr hαβ) hlen

/-- Every half-open interval image on `UnitAddCircle` has indicator cyclic variation at most $2$. -/
theorem cyclicVariation_indicator_arcIco_le (u v : ℝ) :
    cyclicVariation ((((↑) : ℝ → UnitAddCircle) '' Ico u v).indicator (fun _ ↦ (1 : ℝ))) ≤ 2 := by
  rcases le_or_gt v u with huv | huv
  · simp [Ico_eq_empty_of_le huv]
  · rcases lt_or_ge (v - u) 1 with hlen | hlen
    · exact (cyclicVariation_indicator_arcIco huv hlen).le
    · have huniv : ((↑) : ℝ → UnitAddCircle) '' Ico u v = univ :=
        eq_univ_of_univ_subset ((AddCircle.coe_image_Ico_eq (1 : ℝ) u).symm.subset.trans
          (image_mono (Ico_subset_Ico_right (by linarith))))
      simp [huniv]

/-- Exact cyclic variation of the indicator of a singleton $\{x_0\} \subset \mathbb{T}$. -/
theorem cyclicVariation_indicator_singleton (x₀ : UnitAddCircle) :
    cyclicVariation (({x₀} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ))) = 2 := by
  have hshift : (({x₀} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ))) =
      fun x ↦ (({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ)))
        (x - x₀) := by
    funext x; by_cases h : x = x₀ <;> simp [h, sub_eq_zero]
  rw [hshift, cyclicVariation_sub_right]
  let G : ℝ → ℝ := fun t ↦
    ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ)) (t : UnitAddCircle)
  have hG0 : G 0 = 1 := by simp [G]
  have hG1 : G 1 = 1 := by
    have h10 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
    simp [G, h10]
  have hG_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, G t = 0 := fun t ht ↦ by
    have hne : (t : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := fun h ↦ by
      have ht01 : t ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨ht.1.le, ht.2⟩
      have h001 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact left_mem_Ico.mpr zero_lt_one
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico ht01 h001] at h
      exact ht.1.ne' h
    exact Set.indicator_of_notMem (by simpa using hne) _
  have hGhalf : G (1 / 2) = 0 := hG_Ioo (1 / 2) (by norm_num)
  have hle : eVariationOn G (Icc 0 1) ≤ 2 := by
    have h1 : eVariationOn G (Icc 0 (1 / 2)) = 1 := by
      have hanti : AntitoneOn G (Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hxpos
        · rw [hG0]; rcases eq_or_lt_of_le hy.1 with rfl | hypos
          · rw [hG0]
          · rw [hG_Ioo y ⟨hypos, hy.2.trans_lt (by norm_num)⟩]; exact zero_le_one
        · rw [hG_Ioo x ⟨hxpos, hx.2.trans_lt (by norm_num)⟩,
            hG_Ioo y ⟨hxpos.trans_le hxy, hy.2.trans_lt (by norm_num)⟩]
      have hneg : MonotoneOn (-G) (Icc 0 (1 / 2)) :=
        fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)
      have hev := hneg.eVariationOn_eq (left_mem_Icc.mpr (by norm_num))
        (right_mem_Icc.mpr (by norm_num))
      simp only [inter_self, Pi.neg_apply] at hev
      rw [← eVariationOn.neg (f := G), hev, hG0, hGhalf]; norm_num
    have h2 : eVariationOn G (Icc (1 / 2) 1) = 1 := by
      have hmono : MonotoneOn G (Icc (1 / 2) 1) := fun x hx y hy hxy ↦ by
        rcases lt_or_eq_of_le hy.2 with hylt | hy1
        · rw [hG_Ioo y ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1 |>.trans_le hxy, hylt⟩,
            hG_Ioo x ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1, hxy.trans_lt hylt⟩]
        · rw [hy1, hG1]; rcases lt_or_eq_of_le hx.2 with hxlt | hx1
          · rw [hG_Ioo x ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1, hxlt⟩]; exact zero_le_one
          · rw [hx1, hG1]
      have hev := hmono.eVariationOn_eq (left_mem_Icc.mpr (by norm_num))
        (right_mem_Icc.mpr (by norm_num))
      simp only [inter_self] at hev
      rw [hev, hG1, hGhalf]; norm_num
    have hsplit := eVariationOn.Icc_add_Icc G (s := univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at hsplit
    rw [← hsplit, h1, h2, one_add_one_eq_two]
  have hge : 2 ≤ eVariationOn G (Icc 0 1) := by
    let u : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 / 2 else 1
    have hu : MonotoneOn u (Iic 2) := fun i hi j hj hij ↦ by
      simp only [mem_Iic] at hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [u] <;> try omega
      norm_num
    have hus : ∀ i ≤ 2, u i ∈ Icc (0 : ℝ) 1 := fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [u]; norm_num
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := G) hu hus
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hu0 : u 0 = 0 := rfl
    have hu1 : u 1 = 1 / 2 := rfl
    have hu2 : u 2 = 1 := rfl
    have h01 : edist (G (u 1)) (G (u 0)) = 1 := by rw [hu1, hu0, hG0, hGhalf]; norm_num
    have h12 : edist (G (u 2)) (G (u 1)) = 1 := by rw [hu2, hu1, hG1, hGhalf]; norm_num
    rw [h01, h12] at hsum
    simpa only [one_add_one_eq_two] using hsum
  exact le_antisymm hle hge

private lemma indicator_biUnion_eq_sum {α ι : Type*} (s : Finset ι) (A : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    (⋃ j ∈ s, A j).indicator (fun _ ↦ (1 : ℝ)) =
      ∑ j ∈ s, (A j).indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (A a) (⋃ j ∈ s, A j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj ha).symm
    funext x
    rw [Pi.add_apply, Set.indicator_union_of_disjoint hdisj_a, ih (hdisj.subset (by simp))]

/-- For a pairwise-disjoint finite family of half-open intervals on `UnitAddCircle`, the
indicator of their union has cyclic variation at most $2 |s|$. -/
theorem cyclicVariation_indicator_biUnion_Ico_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hdisj : (s : Set ι).PairwiseDisjoint
      (fun j ↦ ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j))) :
    cyclicVariation
      ((⋃ j ∈ s, ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)).indicator (fun _ ↦ (1 : ℝ))) ≤
      2 * (s.card : ℝ≥0∞) := by
  rw [indicator_biUnion_eq_sum s _ hdisj]
  calc
    cyclicVariation (∑ j ∈ s, (((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)).indicator
        (fun _ ↦ (1 : ℝ)))
        ≤ ∑ j ∈ s, cyclicVariation
            ((((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)).indicator (fun _ ↦ (1 : ℝ))) :=
      cyclicVariation_sum_le s _
    _ ≤ ∑ _j ∈ s, (2 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦
      cyclicVariation_indicator_arcIco_le (u j) (v j)
    _ = 2 * (s.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Any finite union of half-open intervals on `UnitAddCircle` has an indicator of bounded
cyclic variation. -/
theorem boundedCyclicVariation_indicator_biUnion_Ico {ι : Type*} (s : Finset ι)
    (u v : ι → ℝ) :
    BoundedCyclicVariation
      ((⋃ j ∈ s, ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)).indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedCyclicVariation_const]
  | insert a s _ ih =>
    let A : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ico (u a) (v a)
    let B : Set UnitAddCircle := ⋃ j ∈ s, ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)
    have hunion : (⋃ j ∈ insert a s, ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)) = A ∪ B := by
      ext x; simp [A, B]
    have hind : (A ∪ B).indicator (fun _ ↦ (1 : ℝ)) =
        A.indicator (fun _ ↦ (1 : ℝ)) + B.indicator (fun _ ↦ (1 : ℝ)) -
          (A.indicator (fun _ ↦ (1 : ℝ))) * (B.indicator (fun _ ↦ (1 : ℝ))) := by
      funext x; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    have hA : BoundedCyclicVariation (A.indicator (fun _ ↦ (1 : ℝ))) :=
      (lt_of_le_of_lt (cyclicVariation_indicator_arcIco_le (u a) (v a)) (by simp)).ne
    change BoundedCyclicVariation ((⋃ j ∈ insert a s,
      ((↑) : ℝ → UnitAddCircle) '' Ico (u j) (v j)).indicator (fun _ ↦ (1 : ℝ)))
    rw [hunion, hind]
    exact (hA.add ih).sub (hA.mul ih)

private lemma eq_of_continuousOn_zero_one {g : ℝ → ℝ}
    (hg01 : ∀ t, g t = 0 ∨ g t = 1) {a b : ℝ} (hcont : ContinuousOn g (uIcc a b)) :
    g a = g b := by
  by_contra hne
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (g a) (g b) := by
    rcases hg01 a with ha | ha <;> rcases hg01 b with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, uIcc_of_le zero_le_one]; constructor <;> norm_num
    · rw [ha, hb, uIcc_of_ge zero_le_one]; constructor <;> norm_num
    · exact absurd (ha.trans hb.symm) hne
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hcont hhalf
  rcases hg01 c with hc0 | hc1 <;> linarith

private lemma constant_on_Ioo_of_continuousAt {g : ℝ → ℝ}
    (hg01 : ∀ t, g t = 0 ∨ g t = 1) {a b : ℝ} (hab : a < b)
    (hcont : ∀ t ∈ Ioo a b, ContinuousAt g t) :
    ∀ t ∈ Ioo a b, g t = g ((a + b) / 2) := fun t ht ↦ by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hsub : uIcc t ((a + b) / 2) ⊆ Ioo a b := fun x hx ↦
    ⟨lt_of_lt_of_le (lt_min ht.1 hm.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ht.2 hm.2)⟩
  exact eq_of_continuousOn_zero_one hg01 fun x hx ↦ (hcont x (hsub hx)).continuousWithinAt

/-- Any $\{0, 1\}$-valued function on `UnitAddCircle` with finitely many discontinuities has
cyclic variation at most twice its number of discontinuity points. -/
theorem cyclicVariation_le_two_mul_ncard_discontinuities {f : UnitAddCircle → ℝ}
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) (hfin : {x : UnitAddCircle | ¬ ContinuousAt f x}.Finite) :
    cyclicVariation f ≤ 2 * (hfin.toFinset.card : ℝ≥0∞) := by
  classical
  let G : ℝ → ℝ := fun t ↦ f (t : UnitAddCircle)
  have hG01 : ∀ t, G t = 0 ∨ G t = 1 := fun t ↦ hf01 (t : UnitAddCircle)
  rw [cyclicVariation_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  let J := (Finset.range n).filter (fun i ↦ G (u i) ≠ G (u (i + 1)))
  have hstep : ∀ i ∈ J,
      ∃ p : UnitAddCircle × Bool, p.1 ∈ hfin.toFinset ∧
        ((p.2 = false ∧ ∃ d ∈ Ioc (u i) (u (i + 1)), (d : UnitAddCircle) = p.1) ∨
          (p.2 = true ∧ (u i : UnitAddCircle) = p.1)) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hne : G (u i) ≠ G (u (i + 1)) := (Finset.mem_filter.mp hi).2
    have hui_lt : u i < u (i + 1) := hu_mono hin.le hin (Nat.lt_succ_self i)
    by_cases hcont : ∀ t ∈ Ioo (u i) (u (i + 1)), ContinuousAt G t
    · have hconst := constant_on_Ioo_of_continuousAt hG01 hui_lt hcont
      set m := (u i + u (i + 1)) / 2
      by_cases hi_ne : G (u i) ≠ G m
      · have hnotG : ¬ ContinuousAt G (u i) := fun hca ↦ hi_ne <| tendsto_nhds_unique
          (hca.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioo (u i) (u (i + 1)), Ioo_mem_nhdsGT hui_lt, fun t ht ↦ (hconst t ht).symm⟩))
        have hnotf : ¬ ContinuousAt f (u i : UnitAddCircle) := fun hcf ↦
          hnotG (hcf.comp (AddCircle.continuous_mk' 1).continuousAt)
        exact ⟨((u i : UnitAddCircle), true), by simpa using hnotf, Or.inr ⟨rfl, rfl⟩⟩
      · push Not at hi_ne
        have hi1_ne : G (u (i + 1)) ≠ G m := fun h ↦ hne (hi_ne.trans h.symm)
        have hnotG : ¬ ContinuousAt G (u (i + 1)) := fun hca ↦ hi1_ne <| tendsto_nhds_unique
          (hca.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioo (u i) (u (i + 1)), Ioo_mem_nhdsLT hui_lt, fun t ht ↦ (hconst t ht).symm⟩))
        have hnotf : ¬ ContinuousAt f (u (i + 1) : UnitAddCircle) := fun hcf ↦
          hnotG (hcf.comp (AddCircle.continuous_mk' 1).continuousAt)
        exact ⟨((u (i + 1) : UnitAddCircle), false), by simpa using hnotf,
          Or.inl ⟨rfl, u (i + 1), right_mem_Ioc.mpr hui_lt, rfl⟩⟩
    · push Not at hcont
      obtain ⟨d, hd_mem, hd_not⟩ := hcont
      have hnotf : ¬ ContinuousAt f (d : UnitAddCircle) := fun hcf ↦
        hd_not (hcf.comp (AddCircle.continuous_mk' 1).continuousAt)
      exact ⟨((d : UnitAddCircle), false), by simpa using hnotf,
        Or.inl ⟨rfl, d, Ioo_subset_Ioc_self hd_mem, rfl⟩⟩
  choose φ hφ_mem hφ_prop using fun i (hi : i ∈ J) ↦ hstep i hi
  let Φ : ℕ → UnitAddCircle × Bool := fun i ↦ if hi : i ∈ J then φ i hi else (0, false)
  have hΦ_maps : MapsTo Φ (J : Set ℕ)
      ((hfin.toFinset ×ˢ ({false, true} : Finset Bool) : Finset _)) := by
    intro i hi
    have hi' : i ∈ J := hi
    have hΦi : Φ i = φ i hi' := by dsimp only [Φ]; split_ifs; rfl
    rw [hΦi]
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨hφ_mem i hi', by cases (φ i hi').2 <;> simp⟩
  have hΦ_inj : Set.InjOn Φ (J : Set ℕ) := by
    intro i hi j hj hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hij_lt
    · rfl
    exfalso
    have hi' : i ∈ J := hi
    have hj' : j ∈ J := hj
    have hij' : φ i hi' = φ j hj' := by simpa only [Φ, hi', hj', ↓reduceDIte] using hij
    have hin : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj').1
    have huij : u (i + 1) ≤ u j := hu_mono.monotoneOn hin hjn.le (Nat.succ_le_of_lt hij_lt)
    rcases hφ_prop i hi' with ⟨hbi, di, hdi_mem, hdi_eq⟩ | ⟨hbi, hdi_eq⟩ <;>
      rcases hφ_prop j hj' with ⟨hbj, dj, hdj_mem, hdj_eq⟩ | ⟨hbj, hdj_eq⟩
    · have hdi01 : di ∈ Ioc (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        exact ⟨(hu_mem i hin.le).1.trans_lt hdi_mem.1, hdi_mem.2.trans (hu_mem _ hin).2⟩
      have hdj01 : dj ∈ Ioc (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        exact ⟨(hu_mem j hjn.le).1.trans_lt hdj_mem.1, hdj_mem.2.trans (hu_mem _ hjn).2⟩
      have hcoe : (di : UnitAddCircle) = (dj : UnitAddCircle) := by rw [hdi_eq, hdj_eq, hij']
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ioc hdi01 hdj01] at hcoe
      linarith [hdi_mem.2, huij, hdj_mem.1]
    · exact Bool.false_ne_true (hbi.symm.trans (congrArg Prod.snd hij' |>.trans hbj))
    · exact Bool.false_ne_true (hbj.symm.trans (congrArg Prod.snd hij'.symm |>.trans hbi))
    · have hui01 : u i ∈ Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        exact ⟨(hu_mem i hin.le).1,
          (hu_mono hin.le hin (Nat.lt_succ_self i)).trans_le (hu_mem _ hin).2⟩
      have huj01 : u j ∈ Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        exact ⟨(hu_mem j hjn.le).1,
          (hu_mono hjn.le hjn (Nat.lt_succ_self j)).trans_le (hu_mem _ hjn).2⟩
      have hcoe : (u i : UnitAddCircle) = (u j : UnitAddCircle) := by rw [hdi_eq, hdj_eq, hij']
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico hui01 huj01] at hcoe
      exact (hu_mono hin.le hjn.le hij_lt).ne hcoe
  have hcard : J.card ≤ 2 * hfin.toFinset.card := by
    simpa [Finset.card_product, mul_comm] using Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  calc
    ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i))
        = ∑ i ∈ J, edist (G (u (i + 1))) (G (u i)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun i ↦ G (u i) ≠ G (u (i + 1))) (fun i ↦ edist (G (u (i + 1))) (G (u i)))).symm
      have hzero : ∑ i ∈ (Finset.range n).filter (fun i ↦ ¬ G (u i) ≠ G (u (i + 1))),
          edist (G (u (i + 1))) (G (u i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [not_not.mp (Finset.mem_filter.mp hi).2, edist_self]
      rw [hsplit, hzero, add_zero]
    _ ≤ ∑ _i ∈ J, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ by
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_one.mpr ?_
      rcases hG01 (u (i + 1)) with h1 | h1 <;> rcases hG01 (u i) with h2 | h2 <;> simp [h1, h2]
    _ = (J.card : ℝ≥0∞) := by simp
    _ ≤ ((2 * hfin.toFinset.card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = 2 * (hfin.toFinset.card : ℝ≥0∞) := by push_cast; rfl

theorem boundedCyclicVariation_of_zero_one_finite_discontinuities {f : UnitAddCircle → ℝ}
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) (hfin : {x : UnitAddCircle | ¬ ContinuousAt f x}.Finite) :
    BoundedCyclicVariation f :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (ENNReal.natCast_ne_top _))
    (cyclicVariation_le_two_mul_ncard_discontinuities hf01 hfin)

end IndicatorsAndDiscontinuities

/-! ### 5. Haar Integrability, Uniform Grid Measure, and Cyclic Quadrature -/

section QuadratureAndGridMeasure

/-- Normalized counting measure on the $N$-point rational grid $\{[k / N] : 0 \le k < N\}$ on
`UnitAddCircle`. -/
noncomputable def cyclicGridMeasure (N : ℕ) : Measure UnitAddCircle :=
  (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (((k : ℝ) / N : ℝ) : UnitAddCircle)

/-- Definitional formula for `cyclicGridMeasure`. -/
theorem cyclicGridMeasure_def (N : ℕ) :
    cyclicGridMeasure N =
      (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (((k : ℝ) / N : ℝ) : UnitAddCircle) :=
  rfl

/-- Total mass of `cyclicGridMeasure N` is $1$ whenever $N > 0$. -/
theorem cyclicGridMeasure_univ {N : ℕ} (hN : 0 < N) :
    cyclicGridMeasure N univ = 1 := by
  rw [cyclicGridMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

/-- `cyclicGridMeasure N` is a probability measure for every nonzero $N$. -/
instance isProbabilityMeasure_cyclicGridMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (cyclicGridMeasure N) :=
  ⟨cyclicGridMeasure_univ (NeZero.pos N)⟩

/-- Integration against `cyclicGridMeasure N` computes the uniform $N$-point Riemann sum. -/
theorem integral_cyclicGridMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (g : UnitAddCircle → E) :
    ∫ x, g x ∂cyclicGridMeasure N =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, g (((k : ℝ) / N : ℝ) : UnitAddCircle) := by
  rw [cyclicGridMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
  exact congrArg ((N : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun _ _ ↦ integral_dirac _ _)

/-- Periodic lift of a function of bounded cyclic variation is interval integrable everywhere. -/
theorem BoundedCyclicVariation.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ g (t : UnitAddCircle)) volume a b := by
  have hint01 : IntervalIntegrable (fun t : ℝ ↦ g (t : UnitAddCircle)) volume 0 1 :=
    BoundedVariationOn.intervalIntegrable hg (by simp)
  have hper : Function.Periodic (fun t : ℝ ↦ g (t : UnitAddCircle)) 1 := fun t ↦
    congrArg g (coe_add_one t)
  exact hper.intervalIntegrable₀ one_ne_zero hint01 a b

/-- Every function of bounded cyclic variation is integrable wrt `AddCircle.haarAddCircle`. -/
theorem BoundedCyclicVariation.integrable {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddCircle → E} (hg : BoundedCyclicVariation g) :
    Integrable g AddCircle.haarAddCircle := by
  have hion : IntegrableOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Ioc 0 (0 + 1)) volume := by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hg.intervalIntegrable 0 1)
  have hmp : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) volume
      (volume.restrict (Ioc 0 (0 + 1))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)
  have hint_vol : Integrable g (volume : Measure UnitAddCircle) := by
    have hcomp := hmp.integrable_comp_of_integrable hion
    simpa only [Function.comp_def, AddCircle.coe_equivIoc] using hcomp
  simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using hint_vol

private lemma finset_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

private lemma abs_sum_shift_sub_le (g : UnitAddCircle → ℝ) (hg : BoundedCyclicVariation g)
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ 1 / (N : ℝ)) :
    |∑ k ∈ Finset.range N, (g (((k : ℝ) / N + s : ℝ) : UnitAddCircle) -
      g (((k : ℝ) / N : ℝ) : UnitAddCircle))| ≤ (cyclicVariation g).toReal / 2 := by
  let G : ℝ → ℝ := fun t ↦ g (t : UnitAddCircle)
  let u : ℕ → ℝ := fun i ↦ if i % 2 = 0 then ((i / 2 : ℕ) : ℝ) / N else ((i / 2 : ℕ) : ℝ) / N + s
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu_even (k : ℕ) : u (2 * k) = (k : ℝ) / N := by
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [u, hmod, hdiv, ↓reduceIte]
  have hu_odd (k : ℕ) : u (2 * k + 1) = (k : ℝ) / N + s := by
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [u, hmod, hdiv, ↓reduceIte]
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun i ↦ by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [hu_even, hu_odd]; linarith
    · rw [hu_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hu_even]
      have hstep : ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + 1 / N := by push_cast; ring
      linarith
  have hu0 : u 0 = 0 := by simpa using hu_even 0
  have hu2N : u (2 * N) = 1 := by rw [hu_even, div_self hN0]
  have hu_mem : ∀ i ≤ 2 * N, u i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨hu0 ▸ hu_mono (Nat.zero_le i), hu2N ▸ hu_mono hi⟩
  have hvar := eVariationOn.sum_le_of_monotoneOn_Iic (f := G) (hu_mono.monotoneOn _) hu_mem
  have hvar_real : ∑ i ∈ Finset.range (2 * N), |G (u (i + 1)) - G (u i)| ≤
      (cyclicVariation g).toReal := by
    have htoReal := ENNReal.toReal_mono hg hvar
    rw [ENNReal.toReal_sum (fun _ _ ↦ by simp [edist_dist])] at htoReal
    simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
  rw [finset_sum_range_two_mul] at hvar_real
  have hvar_split :
      (∑ k ∈ Finset.range N, |G ((k : ℝ) / N + s) - G ((k : ℝ) / N)|) +
        ∑ k ∈ Finset.range N, |G (((k + 1 : ℕ) : ℝ) / N) - G ((k : ℝ) / N + s)| ≤
          (cyclicVariation g).toReal := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) hvar_real
    rw [hu_odd, hu_even, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hu_even]
  have hshift_eq : ∑ k ∈ Finset.range N, G (((k + 1 : ℕ) : ℝ) / N) =
      ∑ k ∈ Finset.range N, G ((k : ℝ) / N) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : G (((m.succ : ℕ) : ℝ) / m.succ) = G ((0 : ℕ) / (m.succ : ℝ)) := by
      have hm0 : (m.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [div_self hm0, Nat.cast_zero, zero_div]
      simp [G, AddCircle.coe_period]
    rw [hlast]
  let S₁ : ℝ := ∑ k ∈ Finset.range N, (G ((k : ℝ) / N + s) - G ((k : ℝ) / N))
  let S₂ : ℝ := ∑ k ∈ Finset.range N, (G ((k : ℝ) / N + s) - G (((k + 1 : ℕ) : ℝ) / N))
  have hS_eq : S₁ = S₂ := by simp only [S₁, S₂, Finset.sum_sub_distrib, hshift_eq]
  have h1 : |S₁| ≤ ∑ k ∈ Finset.range N, |G ((k : ℝ) / N + s) - G ((k : ℝ) / N)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |S₁| ≤ ∑ k ∈ Finset.range N, |G (((k + 1 : ℕ) : ℝ) / N) - G ((k : ℝ) / N + s)| := by
    rw [hS_eq]
    calc
      |S₂| ≤ ∑ k ∈ Finset.range N, |G ((k : ℝ) / N + s) - G (((k + 1 : ℕ) : ℝ) / N)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range N, |G (((k + 1 : ℕ) : ℝ) / N) - G ((k : ℝ) / N + s)| :=
        Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _
  linarith

/-- **Cyclic Quadrature Error Bound**: for any real function $g : \mathbb{T} \to \mathbb{R}$ of
bounded cyclic variation and any $N \ge 1$, the uniform $N$-point Riemann sum approximates the
normalized Haar integral within $\mathrm{Var}_{\mathrm{cyc}}(g) / (2N)$. -/
theorem abs_integral_sub_riemannSum_le {g : UnitAddCircle → ℝ}
    (hg : BoundedCyclicVariation g) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (((k : ℝ) / N : ℝ) : UnitAddCircle)| ≤
      (cyclicVariation g).toReal / (2 * (N : ℝ)) := by
  let G : ℝ → ℝ := fun t ↦ g (t : UnitAddCircle)
  have hint : ∀ a b : ℝ, IntervalIntegrable G volume a b := hg.intervalIntegrable
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhaar : ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle =
      ∫ s in (0 : ℝ)..(1 / (N : ℝ)), ∑ k ∈ Finset.range N, G ((k : ℝ) / N + s) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0 g, zero_add]
    have hsplit : ∫ t in (0 : ℝ)..1, G t =
        ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), G t := by
      simpa [hN_pos.ne'] using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N) (fun k _ ↦ hint _ _)).symm
    rw [hsplit]
    have hshift (k : ℕ) :
        ∫ t in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), G t =
          ∫ s in (0 : ℝ)..(1 / (N : ℝ)), G ((k : ℝ) / N + s) := by
      have hcomp := intervalIntegral.integral_comp_add_left G ((k : ℝ) / N)
        (a := 0) (b := 1 / (N : ℝ))
      rw [add_zero, show (k : ℝ) / N + 1 / (N : ℝ) = ((k + 1 : ℕ) : ℝ) / N by push_cast; ring]
        at hcomp
      exact hcomp.symm
    simp_rw [hshift]
    symm
    refine intervalIntegral.integral_finsetSum fun k _ ↦ ?_
    simpa only [sub_self, add_sub_cancel_left] using
      (hint ((k : ℝ) / N) ((k : ℝ) / N + 1 / (N : ℝ))).comp_add_left ((k : ℝ) / N)
  let Rsum : ℝ := ∑ k ∈ Finset.range N, G ((k : ℝ) / N)
  have hR : (N : ℝ)⁻¹ * Rsum = ∫ _s in (0 : ℝ)..(1 / (N : ℝ)), Rsum := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_div]
  have hint_shift : IntervalIntegrable
      (fun s ↦ ∑ k ∈ Finset.range N, G ((k : ℝ) / N + s)) volume 0 (1 / (N : ℝ)) := by
    have hsum := IntervalIntegrable.sum (Finset.range N) (μ := volume) (a := 0) (b := 1 / (N : ℝ))
      (f := fun k s ↦ G ((k : ℝ) / N + s)) fun k _ ↦ by
        simpa only [sub_self, add_sub_cancel_left] using
          (hint ((k : ℝ) / N) ((k : ℝ) / N + 1 / (N : ℝ))).comp_add_left ((k : ℝ) / N)
    convert hsum using 1; ext s; simp
  have hdiff :
      ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle - (N : ℝ)⁻¹ * Rsum =
        ∫ s in (0 : ℝ)..(1 / (N : ℝ)),
          ((∑ k ∈ Finset.range N, G ((k : ℝ) / N + s)) - Rsum) := by
    rw [hhaar, hR, ← intervalIntegral.integral_sub hint_shift intervalIntegrable_const]
  rw [show ∑ k ∈ Finset.range N, g (((k : ℝ) / N : ℝ) : UnitAddCircle) = Rsum from rfl, hdiff]
  have hbound : ∀ s ∈ Ι (0 : ℝ) (1 / (N : ℝ)),
      ‖(∑ k ∈ Finset.range N, G ((k : ℝ) / N + s)) - Rsum‖ ≤ (cyclicVariation g).toReal / 2 := by
    intro s hs
    rw [uIoc_of_le (div_nonneg zero_le_one hN_pos.le)] at hs
    have heq : (∑ k ∈ Finset.range N, G ((k : ℝ) / N + s)) - Rsum =
        ∑ k ∈ Finset.range N, (G ((k : ℝ) / N + s) - G ((k : ℝ) / N)) := by
      simp only [Rsum, Finset.sum_sub_distrib]
    rw [Real.norm_eq_abs, heq]
    exact abs_sum_shift_sub_le g hg hN hs.1.le hs.2
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (one_div_pos.mpr hN_pos)] at hnorm
  calc
    |∫ s in (0 : ℝ)..(1 / (N : ℝ)), ((∑ k ∈ Finset.range N, G ((k : ℝ) / N + s)) - Rsum)|
        ≤ (cyclicVariation g).toReal / 2 * (1 / (N : ℝ)) := hnorm
    _ = (cyclicVariation g).toReal / (2 * (N : ℝ)) := by ring

theorem abs_integral_sub_integral_cyclicGridMeasure_le {g : UnitAddCircle → ℝ}
    (hg : BoundedCyclicVariation g) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle -
        ∫ x : UnitAddCircle, g x ∂cyclicGridMeasure N| ≤
      (cyclicVariation g).toReal / (2 * (N : ℝ)) := by
  rw [integral_cyclicGridMeasure, smul_eq_mul]
  exact abs_integral_sub_riemannSum_le hg hN

/-- Product quadrature bound for $x \mapsto f(y + a \cdot x) f(y + b \cdot x)$ when $|f| \le 1$ and
`f` has bounded cyclic variation. -/
theorem abs_integral_mul_shift_zsmul_sub_riemannSum_le {f : UnitAddCircle → ℝ}
    (hf : BoundedCyclicVariation f) (hbd : ∀ x, |f x| ≤ 1)
    (y : UnitAddCircle) (a b : ℤ) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂AddCircle.haarAddCircle -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          f (y + a • (((k : ℝ) / N : ℝ) : UnitAddCircle)) *
            f (y + b • (((k : ℝ) / N : ℝ) : UnitAddCircle))| ≤
      ((a.natAbs : ℝ) + (b.natAbs : ℝ)) * (cyclicVariation f).toReal / (2 * (N : ℝ)) := by
  let g : UnitAddCircle → ℝ := fun x ↦ f (y + a • x) * f (y + b • x)
  have hg : BoundedCyclicVariation g := hf.mul_shift_zsmul y a b
  have hvar : cyclicVariation g ≤ ((a.natAbs + b.natAbs : ℕ) : ℝ≥0∞) * cyclicVariation f :=
    cyclicVariation_mul_shift_zsmul_le hbd y a b
  have hvar_real : (cyclicVariation g).toReal ≤
      ((a.natAbs : ℝ) + (b.natAbs : ℝ)) * (cyclicVariation f).toReal := by
    have htop : ((a.natAbs + b.natAbs : ℕ) : ℝ≥0∞) * cyclicVariation f ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf
    have hm := ENNReal.toReal_mono htop hvar
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add] at hm
  calc
    |∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (((k : ℝ) / N : ℝ) : UnitAddCircle)|
        ≤ (cyclicVariation g).toReal / (2 * (N : ℝ)) := abs_integral_sub_riemannSum_le hg hN
    _ ≤ ((a.natAbs : ℝ) + (b.natAbs : ℝ)) * (cyclicVariation f).toReal / (2 * (N : ℝ)) := by
      gcongr

theorem abs_integral_mul_shift_zsmul_sub_cyclicGridMeasure_le {f : UnitAddCircle → ℝ}
    (hf : BoundedCyclicVariation f) (hbd : ∀ x, |f x| ≤ 1)
    (y : UnitAddCircle) (a b : ℤ) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂AddCircle.haarAddCircle -
        ∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂cyclicGridMeasure N| ≤
      ((a.natAbs : ℝ) + (b.natAbs : ℝ)) * (cyclicVariation f).toReal / (2 * (N : ℝ)) := by
  rw [integral_cyclicGridMeasure, smul_eq_mul]
  exact abs_integral_mul_shift_zsmul_sub_riemannSum_le hf hbd y a b hN

theorem abs_integral_mul_shift_nsmul_sub_riemannSum_le {f : UnitAddCircle → ℝ}
    (hf : BoundedCyclicVariation f) (hbd : ∀ x, |f x| ≤ 1)
    (y : UnitAddCircle) (a b : ℕ) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂AddCircle.haarAddCircle -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          f (y + a • (((k : ℝ) / N : ℝ) : UnitAddCircle)) *
            f (y + b • (((k : ℝ) / N : ℝ) : UnitAddCircle))| ≤
      ((a : ℝ) + (b : ℝ)) * (cyclicVariation f).toReal / (2 * (N : ℝ)) := by
  simpa only [Int.natAbs_natCast, natCast_zsmul] using
    abs_integral_mul_shift_zsmul_sub_riemannSum_le hf hbd y (a : ℤ) (b : ℤ) hN

theorem abs_integral_mul_shift_nsmul_sub_cyclicGridMeasure_le_of_zero_one
    {f : UnitAddCircle → ℝ} (hf01 : ∀ x, f x = 0 ∨ f x = 1)
    (hfin : {x : UnitAddCircle | ¬ ContinuousAt f x}.Finite)
    (y : UnitAddCircle) (a b : ℕ) {N : ℕ} (hN : 0 < N) :
    |∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂AddCircle.haarAddCircle -
        ∫ x : UnitAddCircle, f (y + a • x) * f (y + b • x) ∂cyclicGridMeasure N| ≤
      ((a : ℝ) + (b : ℝ)) * (cyclicVariation f).toReal / (2 * (N : ℝ)) := by
  have hbv := boundedCyclicVariation_of_zero_one_finite_discontinuities hf01 hfin
  have hbd : ∀ x, |f x| ≤ 1 := fun x ↦ by rcases hf01 x with h | h <;> simp [h]
  rw [integral_cyclicGridMeasure, smul_eq_mul]
  exact abs_integral_mul_shift_nsmul_sub_riemannSum_le hbv hbd y a b hN

end QuadratureAndGridMeasure

/-! ### 6. Exact Benchmarks and Sharpness Witnesses -/

section Witnesses

private lemma integral_haarAddCircle_indicator_zero :
    ∫ x : UnitAddCircle,
      ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ)) x
      ∂AddCircle.haarAddCircle = 0 := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0
      (({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ))), zero_add]
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
      ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ))
        (t : UnitAddCircle) = 0 := fun t ht ↦ by
    have hne : (t : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := fun h ↦ by
      have ht01 : t ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨ht.1.le, ht.2⟩
      have h001 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact left_mem_Ico.mpr zero_lt_one
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico ht01 h001] at h
      exact ht.1.ne' h
    exact Set.indicator_of_notMem (by simpa using hne) _
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr, intervalIntegral.integral_zero]

/-- **Positive exact-equality witness**: the Dirac-supported indicator $g = \mathbf{1}_{\{0\}}$ has
$\mathrm{Var}_{\mathrm{cyc}}(g) = 2$ and attains exact equality in the $N = 1$ quadrature bound. -/
theorem cyclicVariation_witness_equality_one :
    let g : UnitAddCircle → ℝ := ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ 1)
    cyclicVariation g = 2 ∧
      |∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle -
          (1 : ℝ)⁻¹ * ∑ k ∈ Finset.range 1, g (((k : ℝ) / (1 : ℕ) : ℝ) : UnitAddCircle)| =
        (cyclicVariation g).toReal / (2 * ((1 : ℕ) : ℝ)) := by
  intro g
  refine ⟨cyclicVariation_indicator_singleton 0, ?_⟩
  rw [integral_haarAddCircle_indicator_zero, cyclicVariation_indicator_singleton 0]
  simp [g]

/-- **Positive arc witness and sharpness of $[0, 1]$ vs $[0, 1)$**: the half-open arc indicator
$g = \mathbf{1}_{[0, 1/4)}$ has $\mathrm{Var}_{\mathrm{cyc}}(g) = 2$ while its unwrapped
variation on $[0, 1)$ is strictly smaller ($1 < 2$), and at $N = 1$ the quadrature error
$3 / 4$ exceeds $1 / 2$. -/
theorem cyclicVariation_witness_arc_strict_Ico :
    let g : UnitAddCircle → ℝ :=
      (((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    cyclicVariation g = 2 ∧
      eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Ico 0 1) = 1 ∧
      ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle = 1 / 4 ∧
      (eVariationOn (fun t : ℝ ↦ g (t : UnitAddCircle)) (Ico 0 1)).toReal / (2 * ((1 : ℕ) : ℝ)) <
        |∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle -
          (1 : ℝ)⁻¹ * ∑ k ∈ Finset.range 1, g (((k : ℝ) / (1 : ℕ) : ℝ) : UnitAddCircle)| := by
  intro g
  let S : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 4 : ℝ)
  let G : ℝ → ℝ := fun t ↦ g (t : UnitAddCircle)
  have hvar : cyclicVariation g = 2 :=
    cyclicVariation_indicator_arcIco_zero (by norm_num) (by norm_num)
  have hlt1 : ∀ t, 0 ≤ t → t < 1 / 4 → G t = 1 := fun t ht0 ht4 ↦ by
    have hmem : (t : UnitAddCircle) ∈ S := ⟨t, ⟨ht0, ht4⟩, rfl⟩
    exact Set.indicator_of_mem hmem _
  have hge1 : ∀ t, 1 / 4 ≤ t → t < 1 → G t = 0 := fun t ht4 ht1 ↦ by
    have hnot : (t : UnitAddCircle) ∉ S := by
      rw [mem_coe_Ico_iff_of_subset le_rfl (by norm_num) ⟨by linarith, ht1⟩]
      exact fun h ↦ h.2.not_ge ht4
    dsimp only [G, g]; rw [Set.indicator_of_notMem hnot]
  have hanti : AntitoneOn G (Ico 0 1) := fun x hx y hy hxy ↦ by
    rcases lt_or_ge x (1 / 4) with hxlt | hxge
    · rw [hlt1 x hx.1 hxlt]; rcases lt_or_ge y (1 / 4) with hylt | hyge
      · rw [hlt1 y hy.1 hylt]
      · rw [hge1 y hyge hy.2]; exact zero_le_one
    · rw [hge1 x hxge hx.2, hge1 y (hxge.trans hxy) hy.2]
  have hIco : eVariationOn G (Ico 0 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      have hsub : ∀ i, 0 ≤ G (u i) - G (u (i + 1)) := fun i ↦
        sub_nonneg.mpr (hanti (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
      calc
        ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i))
            = ∑ i ∈ Finset.range n, ENNReal.ofReal (G (u i) - G (u (i + 1))) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (hsub i)]
        _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (G (u i) - G (u (i + 1)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hsub i]
        _ = ENNReal.ofReal (G (u 0) - G (u n)) := by
          rw [Finset.sum_range_sub' (fun i ↦ G (u i)) n]
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr <| by
          have h0 : G (u 0) ≤ 1 := by
            rcases lt_or_ge (u 0) (1 / 4) with h | h
            · rw [hlt1 (u 0) (hus 0).1 h]
            · rw [hge1 (u 0) h (hus 0).2]; exact zero_le_one
          have hn : 0 ≤ G (u n) := by
            rcases lt_or_ge (u n) (1 / 4) with h | h
            · rw [hlt1 (u n) (hus n).1 h]; exact zero_le_one
            · rw [hge1 (u n) h (hus n).2]
          linarith
    · have h0 := eVariationOn.edist_le G (left_mem_Ico.mpr zero_lt_one)
        (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)
      rw [hlt1 0 le_rfl (by norm_num), hge1 (1 / 2) (by norm_num) (by norm_num)] at h0
      simpa using h0
  have hint : ∫ x : UnitAddCircle, g x ∂AddCircle.haarAddCircle = 1 / 4 := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0 g, zero_add]
    have hbv : BoundedCyclicVariation g := by rw [boundedCyclicVariation_def, hvar]; simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbv.intervalIntegrable 0 (1 / 4))
      (hbv.intervalIntegrable (1 / 4) 1)]
    have hi1 : ∫ t in (0 : ℝ)..(1 / 4), G t = 1 / 4 := by
      have hc : ∫ t in (0 : ℝ)..(1 / 4), G t = ∫ _t in (0 : ℝ)..(1 / 4), (1 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ hlt1 t ht.1.le ht.2
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hi2 : ∫ t in (1 / 4 : ℝ)..1, G t = 0 := by
      have hc : ∫ t in (1 / 4 : ℝ)..1, G t = ∫ _t in (1 / 4 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ hge1 t ht.1.le ht.2
      rw [hc, intervalIntegral.integral_zero]
    dsimp only [G] at hi1 hi2
    rw [hi1, hi2, add_zero]
  refine ⟨hvar, hIco, hint, ?_⟩
  have hg0 : g (((0 : ℝ) / (1 : ℕ) : ℝ) : UnitAddCircle) = 1 := by
    simpa only [Nat.cast_one, zero_div] using hlt1 0 le_rfl (by norm_num)
  rw [hIco, hint]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, hg0, ENNReal.toReal_one]
  norm_num

/-- **Exact product-quadrature equality witness**: at $y = 0$, $a = 0$, $b = 1$, $N = 1$, the
indicator $f = \mathbf{1}_{\{0\}}$ attains equality in
`abs_integral_mul_shift_nsmul_sub_cyclicGridMeasure_le_of_zero_one`. -/
theorem cyclicVariation_witness_product_equality :
    let f : UnitAddCircle → ℝ := ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ 1)
    |∫ x : UnitAddCircle, f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x) ∂AddCircle.haarAddCircle -
        ∫ x : UnitAddCircle, f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x) ∂cyclicGridMeasure 1| =
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (cyclicVariation f).toReal / (2 * ((1 : ℕ) : ℝ)) := by
  intro f
  have hprod : (fun x : UnitAddCircle ↦ f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x)) = f := by
    funext x; simp [f]
  rw [hprod, integral_cyclicGridMeasure, integral_haarAddCircle_indicator_zero,
    cyclicVariation_indicator_singleton 0]
  simp

/-- **Sharpness of $|f| \le 1$**: scaling $f = 2\,\mathbf{1}_{\{0\}}$ preserves
`BoundedCyclicVariation` with $\mathrm{Var}_{\mathrm{cyc}}(f) = 4$, yet the product quadrature
error at $y = 0, a = 0, b = 1, N = 1$ exceeds $(a + b)\,\mathrm{Var}_{\mathrm{cyc}}(f)/(2N) = 2$. -/
theorem cyclicVariation_witness_product_bound_sharpness :
    let f : UnitAddCircle → ℝ := ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ 2)
    BoundedCyclicVariation f ∧
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (cyclicVariation f).toReal / (2 * ((1 : ℕ) : ℝ)) <
        |∫ x : UnitAddCircle, f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x) ∂AddCircle.haarAddCircle -
          ∫ x : UnitAddCircle, f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x)
            ∂cyclicGridMeasure 1| := by
  intro f
  have hf_eq : f = fun x ↦ 2 * ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator
      (fun _ ↦ (1 : ℝ)) x := by
    funext x; by_cases hx : x = 0 <;> simp [f, hx]
  have hvar : cyclicVariation f = 4 := by
    rw [hf_eq, cyclicVariation_const_mul, cyclicVariation_indicator_singleton 0]; norm_num
  have hbv : BoundedCyclicVariation f := by rw [boundedCyclicVariation_def, hvar]; simp
  refine ⟨hbv, ?_⟩
  have hprod : (fun x : UnitAddCircle ↦ f (0 + (0 : ℕ) • x) * f (0 + (1 : ℕ) • x)) =
      fun x ↦ 4 * ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ)) x := by
    funext x; by_cases hx : x = 0 <;> simp [f, hx]; norm_num
  rw [hprod, integral_cyclicGridMeasure, integral_const_mul,
    integral_haarAddCircle_indicator_zero, hvar]
  simp

end Witnesses

end UnitAddCircle
