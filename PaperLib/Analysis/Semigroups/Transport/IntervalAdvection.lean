module

public import PaperLib.Analysis.Semigroups.Transport.IntervalRescale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Analysis.Semigroups.Generator.Basic

import PaperLib.Analysis.Semigroups.Transport.Generator
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Generator Characterization and Integration by Parts for Interval Advection

Exact Sobolev and absolutely continuous generator characterization, integration-by-parts
identities, dissipativity energy formula, and boundary-condition sharpness witnesses for the
truncated rightward advection contraction $C_0$-semigroup
`PaperLib.MeasureTheory.advectionSemigroup` on `IntervalL2 a b` ($L^2(a, b)$, $a < b$) with
positive advection speed $r > 0$.

Transporting the generator characterization of `leftTranslationSemigroup` from `UnitIntervalL2`
via positive time-rescaling and unitary conjugation by
`PaperLib.MeasureTheory.intervalRescaleEquiv`, we identify the exact domain of the generator
$A_{a, b, r}$ with the inflow Sobolev space of classes admitting an absolutely continuous
representative $f$ on $[a, b]$ with $f(a) = 0$ and $f' \in L^2(a, b)$, show that
$A_{a, b, r} u = -r f'$, establish two-sided and weak-form integration by parts together with
$\langle u, A_{a, b, r} u \rangle = -(r / 2) f(b)^2 \le 0$, and construct sharpness witnesses at
both endpoints.

## Main declarations

* `PaperLib.MeasureTheory.advection_representative_eqOn_Icc`,
  `PaperLib.MeasureTheory.mem_advection_domain_iff`,
  `PaperLib.MeasureTheory.advection_generator_eq_neg_smul_deriv`,
  `PaperLib.MeasureTheory.coeFn_advection_generator_eq_neg_mul_deriv`: uniqueness of continuous
  representatives on $[a, b]$, exact generator domain, and differential action $A u = -r f'$.
* `PaperLib.MeasureTheory.integral_mul_deriv_add_deriv_mul_eq_sub`,
  `PaperLib.MeasureTheory.inner_advection_generator_self`,
  `PaperLib.MeasureTheory.inner_advection_generator_self_nonpos`,
  `PaperLib.MeasureTheory.integral_advection_generator_mul`,
  `PaperLib.MeasureTheory.integral_advection_generator_mul_of_right_eq_zero`: two-sided and
  weak-form integration by parts and exact dissipativity energy identities.
* `PaperLib.MeasureTheory.subLeftL2`, `PaperLib.MeasureTheory.coeFn_subLeftL2`,
  `PaperLib.MeasureTheory.subLeftL2_mem_advection_domain`,
  `PaperLib.MeasureTheory.coeFn_advection_generator_subLeftL2`,
  `PaperLib.MeasureTheory.inner_advection_generator_subLeftL2_self`,
  `PaperLib.MeasureTheory.inner_advection_generator_subLeftL2_self_neg`,
  `PaperLib.MeasureTheory.rightSubL2`, `PaperLib.MeasureTheory.coeFn_rightSubL2`,
  `PaperLib.MeasureTheory.rightSubL2_notMem_advection_domain`,
  `PaperLib.MeasureTheory.dirichlet_ssubset_advection_domain`: non-vacuity and boundary-condition
  sharpness witnesses.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, `doi:10.1007/b97696`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, `doi:10.1007/978-0-387-70914-7`.
* G. Lumer and R. S. Phillips, "Dissipative operators in a Banach space",
  *Pacific J. Math.* 11(2) (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
-/

public section

noncomputable section

open _root_.MeasureTheory
open Filter TauCeti.Semigroups PaperLib.Semigroups
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Exact generator characterization of `advectionSemigroup` -/

section AdvectionGenerator

private def affineToUnit (a b : ℝ) (m : ℝ) : ℝ := (m - a) / (b - a)

private def affineFromUnit (a b : ℝ) (θ : ℝ) : ℝ := a + (b - a) * θ

private lemma affineFromUnit_affineToUnit {a b : ℝ} (hab : a < b) (m : ℝ) :
    affineFromUnit a b (affineToUnit a b m) = m := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineToUnit, affineFromUnit]
  rw [mul_div_cancel₀ _ hba, add_sub_cancel]

private lemma ae_comp_affineToUnit {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), p θ) :
    ∀ᵐ m ∂volume.restrict (Set.Ioc a b), p (affineToUnit a b m) :=
  (measurePreserving_sub_div_Ioc hab).quasiMeasurePreserving.ae (Measure.ae_smul_measure hp _)

private lemma ae_comp_affineFromUnit {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), p m) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), p (affineFromUnit a b θ) :=
  (measurePreserving_add_mul_Ioc hab).quasiMeasurePreserving.ae (Measure.ae_smul_measure hp _)

private lemma mem_uIoc_affineToUnit {a b u v m : ℝ} (hab : a < b)
    (hm : m ∈ Set.uIoc (affineFromUnit a b u) (affineFromUnit a b v)) :
    affineToUnit a b m ∈ Set.uIoc u v := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [Set.mem_uIoc, affineFromUnit] at hm
  simp only [Set.mem_uIoc, affineToUnit]
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨(lt_div_iff₀ hba).mpr (by linarith), (div_le_iff₀ hba).mpr (by linarith)⟩
  · right; exact ⟨(lt_div_iff₀ hba).mpr (by linarith), (div_le_iff₀ hba).mpr (by linarith)⟩

private lemma mem_uIoc_affineFromUnit {a b u v θ : ℝ} (hab : a < b)
    (hθ : θ ∈ Set.uIoc (affineToUnit a b u) (affineToUnit a b v)) :
    affineFromUnit a b θ ∈ Set.uIoc u v := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [Set.mem_uIoc, affineToUnit] at hθ
  simp only [Set.mem_uIoc, affineFromUnit]
  rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith [(div_lt_iff₀ hba).mp h1], by linarith [(le_div_iff₀ hba).mp h2]⟩
  · right; exact ⟨by linarith [(div_lt_iff₀ hba).mp h1], by linarith [(le_div_iff₀ hba).mp h2]⟩

private lemma absolutelyContinuousOnInterval_comp_affineFromUnit {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun θ ↦ f (affineFromUnit a b θ)) 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ / (b - a), div_pos hδ hba, fun (n, I) hI hlen ↦ ?_⟩
  let J : ℕ → ℝ × ℝ := fun i ↦ (affineFromUnit a b (I i).1, affineFromUnit a b (I i).2)
  have hJ_mem : (n, J) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ Set.disjoint_left.mpr fun m hm₁ hm₂ ↦
      Set.disjoint_left.mp (hI.2 hi hj hij)
        (mem_uIoc_affineToUnit hab hm₁) (mem_uIoc_affineToUnit hab hm₂)⟩
    obtain ⟨h1, h2⟩ := hI.1 i hi
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h1 h2
    rw [Set.uIcc_of_le hab.le]
    exact ⟨⟨by dsimp [J, affineFromUnit]; nlinarith [h1.1],
            by dsimp [J, affineFromUnit]; nlinarith [h1.2]⟩,
           ⟨by dsimp [J, affineFromUnit]; nlinarith [h2.1],
            by dsimp [J, affineFromUnit]; nlinarith [h2.2]⟩⟩
  have hJ_len : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 < δ := by
    have hsum : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 =
        (b - a) * ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [J, affineFromUnit, Real.dist_eq]
      rw [show a + (b - a) * (I i).1 - (a + (b - a) * (I i).2) =
          (b - a) * ((I i).1 - (I i).2) by ring, abs_mul, abs_of_pos hba]
    rw [hsum, ← lt_div_iff₀' hba]; exact hlen
  exact h (n, J) hJ_mem hJ_len

private lemma absolutelyContinuousOnInterval_comp_affineToUnit {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
    AbsolutelyContinuousOnInterval (fun m ↦ g (affineToUnit a b m)) a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ * (b - a), mul_pos hδ hba, fun (n, I) hI hlen ↦ ?_⟩
  let J : ℕ → ℝ × ℝ := fun i ↦ (affineToUnit a b (I i).1, affineToUnit a b (I i).2)
  have hJ_mem : (n, J) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ Set.disjoint_left.mpr fun θ hθ₁ hθ₂ ↦
      Set.disjoint_left.mp (hI.2 hi hj hij)
        (mem_uIoc_affineFromUnit hab hθ₁) (mem_uIoc_affineFromUnit hab hθ₂)⟩
    obtain ⟨h1, h2⟩ := hI.1 i hi
    rw [Set.uIcc_of_le hab.le] at h1 h2
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ⟨⟨div_nonneg (sub_nonneg.mpr h1.1) hba.le,
            (div_le_one hba).mpr (sub_le_sub_right h1.2 a)⟩,
           ⟨div_nonneg (sub_nonneg.mpr h2.1) hba.le,
            (div_le_one hba).mpr (sub_le_sub_right h2.2 a)⟩⟩
  have hJ_len : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 < δ := by
    have hsum : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 =
        (b - a)⁻¹ * ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [J, affineToUnit, Real.dist_eq]
      rw [← sub_div, sub_sub_sub_cancel_right, div_eq_inv_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hba)]
    rw [hsum, inv_mul_lt_iff₀ hba, mul_comm]; exact hlen
  exact h (n, J) hJ_mem hJ_len

private lemma deriv_comp_affineFromUnit {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    deriv (fun θ ↦ f (affineFromUnit a b θ)) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ (b - a) * deriv f (affineFromUnit a b θ) := by
  have hdiff : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), DifferentiableAt ℝ f m := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hf.ae_differentiableAt] with m hm hmem
    exact hm (Set.uIcc_of_le hab.le ▸ Set.Ioc_subset_Icc_self hmem)
  filter_upwards [ae_comp_affineFromUnit hab hdiff] with θ hθ
  have haff : HasDerivAt (fun x : ℝ ↦ a + (b - a) * x) (b - a) θ := by
    simpa only [mul_one] using (((hasDerivAt_id' θ).const_mul (b - a)).const_add a)
  exact (hθ.hasDerivAt.comp θ haff).deriv.trans (mul_comm _ _)

private lemma deriv_comp_affineToUnit {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 1) :
    deriv (fun m ↦ g (affineToUnit a b m)) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun m ↦ (b - a)⁻¹ * deriv g (affineToUnit a b m) := by
  have hdiff : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), DifferentiableAt ℝ g θ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hg.ae_differentiableAt] with θ hθ hmem
    exact hθ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioc_subset_Icc_self hmem)
  filter_upwards [ae_comp_affineToUnit hab hdiff] with m hm
  have haff : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (b - a)⁻¹ m := by
    simpa only [one_div] using (((hasDerivAt_id' m).sub_const a).div_const (b - a))
  exact (hm.hasDerivAt.comp m haff).deriv.trans (mul_comm _ _)

private lemma memLp_comp_affineFromUnit_iff {a b : ℝ} (hab : a < b) (h : ℝ → ℝ) :
    MemLp (fun θ ↦ h (affineFromUnit a b θ)) 2 (volume.restrict (Set.Ioc 0 1)) ↔
      MemLp h 2 (volume.restrict (Set.Ioc a b)) := by
  constructor
  · intro h1
    have h2 : MemLp (fun m ↦ h (affineFromUnit a b (affineToUnit a b m))) 2
        (volume.restrict (Set.Ioc a b)) :=
      (h1.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
        (measurePreserving_sub_div_Ioc hab)
    exact h2.ae_eq (.of_forall fun m ↦ congrArg h (affineFromUnit_affineToUnit hab m))
  · intro h1
    exact (h1.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (measurePreserving_add_mul_Ioc hab)

private lemma advectionSemigroup_toStronglyContinuousSemigroup {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) :
    (advectionSemigroup hab hr).toStronglyContinuousSemigroup =
      (leftTranslationSemigroup.toStronglyContinuousSemigroup.rescale
        (r / (b - a)).toNNReal).similar
        (intervalRescaleEquiv hab).toContinuousLinearEquiv := by
  rw [advectionSemigroup_def, ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup,
    ContractionSemigroup.rescale_toStronglyContinuousSemigroup]

private lemma deriv_scaled_affineFromUnit {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    deriv (fun θ ↦ Real.sqrt (b - a) * f (affineFromUnit a b θ)) =ᵐ[
        volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ (Real.sqrt (b - a) * (b - a)) * deriv f (affineFromUnit a b θ) := by
  have hsmul : deriv (fun θ ↦ Real.sqrt (b - a) * f (affineFromUnit a b θ)) =
      fun θ ↦ Real.sqrt (b - a) * deriv (fun x ↦ f (affineFromUnit a b x)) θ := by
    ext θ; exact deriv_const_mul_field (Real.sqrt (b - a))
  rw [hsmul]
  filter_upwards [deriv_comp_affineFromUnit hab hf] with θ hθ
  rw [hθ]; ring

/-- Uniqueness of continuous representatives on `[a, b]`: if `f₁` and `f₂` are continuous on
`[a, b]` and both agree with `u` a.e. on `(a, b]`, then `f₁` and `f₂` coincide on `[a, b]`. -/
theorem advection_representative_eqOn_Icc {a b : ℝ} (hab : a < b) {u f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    (hu₁ : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f₁ m)
    (hu₂ : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f₂ m) :
    Set.EqOn f₁ f₂ (Set.Icc a b) := by
  have hfg : f₁ =ᵐ[volume.restrict (Set.Icc a b)] f₂ := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [hu₁, hu₂] with m h1 h2
    exact h1.symm.trans h2
  exact volume.eqOn_Icc_of_ae_eq hab.ne hfg hf₁ hf₂

/-- **Exact Sobolev/AC characterization of the generator domain of `advectionSemigroup`**:
`u` lies in `D(A)` iff `u` admits an absolutely continuous representative `f` on `[a, b]`
with inflow boundary condition `f a = 0` and `deriv f ∈ L²(a, b)`. -/
theorem mem_advection_domain_iff {a b r : ℝ} (hab : a < b) (hr : 0 < r) (u : IntervalL2 a b) :
    u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain ↔
      ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f a b ∧ f a = 0 ∧
        (∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m) ∧
        MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hba
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  have hc : 0 < c := Real.toNNReal_pos.mpr (div_pos hr hba)
  rw [advectionSemigroup_toStronglyContinuousSemigroup hab hr,
    StronglyContinuousSemigroup.mem_similar_domain_iff,
    StronglyContinuousSemigroup.mem_rescale_domain_iff_of_pos _ hc,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, mem_leftTranslation_domain_iff]
  constructor
  · rintro ⟨g, hg_ac, hg0, hug, hdg⟩
    let f : ℝ → ℝ := fun m ↦ (Real.sqrt (b - a))⁻¹ * g (affineToUnit a b m)
    refine ⟨f, (absolutelyContinuousOnInterval_comp_affineToUnit hab hg_ac).const_mul _,
      ?_, ?_, ?_⟩
    · simp [f, affineToUnit, hg0]
    · filter_upwards [ae_comp_affineToUnit hab (coeFn_intervalRescaleEquiv_symm hab u),
        ae_comp_affineToUnit hab hug] with m h1 h2
      have hsimp : a + (b - a) * affineToUnit a b m = m := affineFromUnit_affineToUnit hab m
      rw [hsimp] at h1
      have h3 : Real.sqrt (b - a) * u m = g (affineToUnit a b m) := h1.symm.trans h2
      simp only [f, ← h3, ← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul]
    · have hdf : deriv f =ᵐ[volume.restrict (Set.Ioc a b)]
          fun m ↦ ((Real.sqrt (b - a))⁻¹ * (b - a)⁻¹) * deriv g (affineToUnit a b m) := by
        have hsmul : deriv f =
            fun m ↦ (Real.sqrt (b - a))⁻¹ * deriv (fun x ↦ g (affineToUnit a b x)) m := by
          ext m; exact deriv_const_mul_field (Real.sqrt (b - a))⁻¹
        rw [hsmul]
        filter_upwards [deriv_comp_affineToUnit hab hg_ac] with m hm
        rw [hm]; ring
      have hdg_comp : MemLp (fun m ↦ deriv g (affineToUnit a b m)) 2
          (volume.restrict (Set.Ioc a b)) :=
        (hdg.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
          (measurePreserving_sub_div_Ioc hab)
      exact (hdg_comp.const_mul _).ae_eq hdf.symm
  · rintro ⟨f, hf_ac, hfa, huf, hdf⟩
    let g : ℝ → ℝ := fun θ ↦ Real.sqrt (b - a) * f (affineFromUnit a b θ)
    refine ⟨g, (absolutelyContinuousOnInterval_comp_affineFromUnit hab hf_ac).const_mul _,
      ?_, ?_, ?_⟩
    · simp [g, affineFromUnit, hfa]
    · filter_upwards [coeFn_intervalRescaleEquiv_symm hab u,
        ae_comp_affineFromUnit hab huf] with θ h1 h2
      rw [h1]
      exact congrArg (Real.sqrt (b - a) * ·) h2
    · exact (((memLp_comp_affineFromUnit_iff hab (deriv f)).mpr hdf).const_mul _).ae_eq
        (deriv_scaled_affineFromUnit hab hf_ac).symm

/-- **Exact generator formula for `advectionSemigroup`**: for `u ∈ D(A)` with absolutely
continuous representative `f` on `[a, b]` satisfying `f a = 0`, `u =ᵐ f`, and
`deriv f ∈ L²(a, b)`, one has `A u = -r • deriv f` in `IntervalL2 a b`. -/
theorem advection_generator_eq_neg_smul_deriv {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (huf : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)))
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain) :
    (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸ hu⟩ =
      -r • hdf.toLp (deriv f) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hba
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  have hc_coe : (c : ℝ) = r / (b - a) := Real.coe_toNNReal _ (div_nonneg hr.le hba.le)
  have hc : 0 < c := Real.toNNReal_pos.mpr (div_pos hr hba)
  let S₀ := leftTranslationSemigroup.toStronglyContinuousSemigroup
  let e := (intervalRescaleEquiv hab).toContinuousLinearEquiv
  have hS : (advectionSemigroup hab hr).toStronglyContinuousSemigroup =
      (S₀.rescale c).similar e :=
    advectionSemigroup_toStronglyContinuousSemigroup hab hr
  have hu' : u ∈ ((S₀.rescale c).similar e).domain := hS ▸ hu
  have hsymm_dom : e.symm u ∈ (S₀.rescale c).domain :=
    (StronglyContinuousSemigroup.mem_similar_domain_iff _ e u).mp hu'
  have hsymm_dom0 : e.symm u ∈ S₀.domain :=
    (S₀.mem_rescale_domain_iff_of_pos hc (e.symm u)).mp hsymm_dom
  have hgen_eq :
      (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
        ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
          hu⟩ =
      e ((c : ℝ) • S₀.generator ⟨e.symm u, S₀.generator_domain.symm ▸ hsymm_dom0⟩) := by
    have h1 : (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
        ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
          hu⟩ =
        ((S₀.rescale c).similar e).generator
          ⟨u, ((S₀.rescale c).similar e).generator_domain.symm ▸ hu'⟩ :=
      LinearPMap.congr_fun (congrArg StronglyContinuousSemigroup.generator hS) _ _
    rw [h1, StronglyContinuousSemigroup.similar_generator_apply (S₀.rescale c) e hu']
    congr 1
    have hresc := LinearPMap.congr_fun (S₀.rescale_generator_of_pos hc)
      ((S₀.rescale c).generator_domain.symm ▸ hsymm_dom)
      (by rw [LinearPMap.smul_domain, S₀.generator_domain]; exact hsymm_dom0)
    exact hresc.trans (LinearPMap.smul_apply _ _ _)
  rw [hgen_eq]
  let g : ℝ → ℝ := fun θ ↦ Real.sqrt (b - a) * f (affineFromUnit a b θ)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    (absolutelyContinuousOnInterval_comp_affineFromUnit hab hf).const_mul _
  have hg0 : g 0 = 0 := by simp [g, affineFromUnit, hfa]
  have hug : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), (e.symm u : ℝ → ℝ) θ = g θ := by
    filter_upwards [coeFn_intervalRescaleEquiv_symm hab u,
      ae_comp_affineFromUnit hab huf] with θ h1 h2
    simpa [e, g] using h1.trans (congrArg (Real.sqrt (b - a) * ·) h2)
  have hdg_ae := deriv_scaled_affineFromUnit hab hf
  have hdg : MemLp (deriv g) 2 (volume.restrict (Set.Ioc 0 1)) :=
    (((memLp_comp_affineFromUnit_iff hab (deriv f)).mpr hdf).const_mul _).ae_eq hdg_ae.symm
  rw [leftTranslation_generator_eq_neg_deriv hg_ac hg0 hug hdg hsymm_dom0]
  apply Lp.ext
  have he_smul : (e ((c : ℝ) • -hdg.toLp (deriv g)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun m ↦ -((c : ℝ) * ((Real.sqrt (b - a))⁻¹ * deriv g (affineToUnit a b m))) := by
    rw [map_smul, map_neg]
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-(e (hdg.toLp (deriv g)))),
      Lp.coeFn_neg (e (hdg.toLp (deriv g))),
      coeFn_intervalRescaleEquiv hab (hdg.toLp (deriv g)),
      ae_comp_affineToUnit hab (MemLp.coeFn_toLp hdg)] with m h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h2
    rw [h1, h2]
    change (c : ℝ) * -((intervalRescaleEquiv hab (hdg.toLp (deriv g)) : ℝ → ℝ) m) = _
    rw [h3]
    change (c : ℝ) * -((Real.sqrt (b - a))⁻¹ *
      (hdg.toLp (deriv g) : ℝ → ℝ) (affineToUnit a b m)) = _
    rw [h4]; ring
  filter_upwards [he_smul, ae_comp_affineToUnit hab hdg_ae,
    Lp.coeFn_smul (-r) (hdf.toLp (deriv f)), MemLp.coeFn_toLp hdf] with m h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  rw [h1, h2, h3, h4, affineFromUnit_affineToUnit hab m, hc_coe]
  field_simp [hba.ne', hsqrt.ne']

/-- Pointwise a.e. formula for the generator of `advectionSemigroup`:
`(A u) m = -(r * deriv f m)`. -/
theorem coeFn_advection_generator_eq_neg_mul_deriv {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (huf : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)))
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain) :
    ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸ hu⟩ :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)] fun m ↦ -(r * deriv f m) := by
  rw [advection_generator_eq_neg_smul_deriv hab hr hf hfa huf hdf hu]
  filter_upwards [Lp.coeFn_smul (-r) (hdf.toLp (deriv f)), MemLp.coeFn_toLp hdf] with m h1 h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, h2]; ring

end AdvectionGenerator

/-! ### 2. Integration by parts and dissipativity energy identity -/

section IntegrationByParts

/-- Two-sided integration by parts for absolutely continuous functions on `[a, b]`:
`∫ m in a..b, (f m * deriv g m + deriv f m * g m) = f b * g b - f a * g a`. -/
theorem integral_mul_deriv_add_deriv_mul_eq_sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ m in a..b, (f m * deriv g m + deriv f m * g m) = f b * g b - f a * g a := by
  simpa only [add_comm] using hf.integral_deriv_mul_eq_sub hg

/-- **Dissipativity energy identity** for the truncated advection generator:
for `u ∈ D(A)` with absolutely continuous representative `f` (`f a = 0`),
`⟪u, A u⟫ = -(r / 2) * (f b) ^ 2`. -/
theorem inner_advection_generator_self {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (huf : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)))
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain) :
    ⟪u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸ hu⟩⟫ =
      -(r / 2) * (f b) ^ 2 := by
  have hinner :
      ⟪u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
        ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
          hu⟩⟫ =
      -(r / 2) * ∫ m in a..b, (f m * deriv f m + deriv f m * f m) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [huf, coeFn_advection_generator_eq_neg_mul_deriv hab hr hf hfa huf hdf hu]
      with m h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [hinner, integral_mul_deriv_add_deriv_mul_eq_sub hf hf, hfa]
  ring

/-- Dissipativity of the truncated advection generator: `⟪u, A u⟫ ≤ 0` for all `u ∈ D(A)`. -/
theorem inner_advection_generator_self_nonpos {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b}
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain) :
    ⟪u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸ hu⟩⟫ ≤
      0 := by
  obtain ⟨f, hf, hfa, huf, hdf⟩ := (mem_advection_domain_iff hab hr u).mp hu
  rw [inner_advection_generator_self hab hr hf hfa huf hdf hu]
  nlinarith [sq_nonneg (f b)]

/-- **Weak-form integration by parts** for the truncated advection generator:
for `u ∈ D(A)` with absolutely continuous representative `f` (`f a = 0`) and any absolutely
continuous test function `v` on `[a, b]`,
`∫ m in Set.Ioc a b, (A u) m * v m =
  -(r * f b * v b) + r * ∫ m in Set.Ioc a b, u m * deriv v m`. -/
theorem integral_advection_generator_mul {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b} {f v : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (huf : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)))
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    ∫ m in Set.Ioc a b,
        ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
          ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
            hu⟩ : ℝ → ℝ) m * v m =
      -(r * f b * v b) + r * ∫ m in Set.Ioc a b, (u : ℝ → ℝ) m * deriv v m := by
  have hLHS :
      ∫ m in Set.Ioc a b,
        ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
          ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
            hu⟩ : ℝ → ℝ) m * v m =
      -r * ∫ m in a..b, deriv f m * v m := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_advection_generator_eq_neg_mul_deriv hab hr hf hfa huf hdf hu] with m hm
    rw [hm]; ring
  have hRHS : ∫ m in Set.Ioc a b, (u : ℝ → ℝ) m * deriv v m = ∫ m in a..b, f m * deriv v m := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    filter_upwards [huf] with m hm; rw [hm]
  have hibp := hf.integral_mul_deriv_eq_deriv_mul hv
  rw [hfa, zero_mul, sub_zero] at hibp
  rw [hLHS, hRHS, hibp]
  ring

/-- Weak-form integration by parts when the test function vanishes at the right endpoint `b`:
`∫ m in Set.Ioc a b, (A u) m * v m = r * ∫ m in Set.Ioc a b, u m * deriv v m`. -/
theorem integral_advection_generator_mul_of_right_eq_zero {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {u : IntervalL2 a b} {f v : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (huf : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b)))
    (hu : u ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain)
    (hv : AbsolutelyContinuousOnInterval v a b) (hvb : v b = 0) :
    ∫ m in Set.Ioc a b,
        ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
          ⟨u, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
            hu⟩ : ℝ → ℝ) m * v m =
      r * ∫ m in Set.Ioc a b, (u : ℝ → ℝ) m * deriv v m := by
  rw [integral_advection_generator_mul hab hr hf hfa huf hdf hu hv, hvb, mul_zero, neg_zero,
    zero_add]

end IntegrationByParts

/-! ### 3. Non-vacuity and boundary-condition sharpness witnesses -/

section Witnesses

private lemma memLp_of_ac {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  have hc : ContinuousOn f (Set.Icc a b) := Set.uIcc_of_le hab.le ▸ hf.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
  exact hC m (Set.Ioc_subset_Icc_self hm)

/-- Concrete witness `m ↦ m - a` in `IntervalL2 a b`, vanishing at the inflow endpoint `a`. -/
def subLeftL2 {a b : ℝ} (hab : a < b) : IntervalL2 a b :=
  (memLp_of_ac hab
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval).toLp
    (fun m : ℝ ↦ m - a)

/-- Pointwise a.e. representation of `subLeftL2`. -/
theorem coeFn_subLeftL2 {a b : ℝ} (hab : a < b) :
    (subLeftL2 hab : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)] fun m ↦ m - a := by
  rw [subLeftL2]
  exact MemLp.coeFn_toLp
    (memLp_of_ac hab (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval)

private lemma deriv_sub_left (a : ℝ) : deriv (fun m : ℝ ↦ m - a) = fun _ ↦ (1 : ℝ) := by
  ext m; exact ((hasDerivAt_id m).sub_const a).deriv

/-- `subLeftL2 hab` belongs to the generator domain of `advectionSemigroup hab hr`. -/
theorem subLeftL2_mem_advection_domain {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    subLeftL2 hab ∈ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain := by
  rw [mem_advection_domain_iff hab hr]
  exact ⟨fun m ↦ m - a,
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval,
    sub_self a, coeFn_subLeftL2 hab, deriv_sub_left a ▸ memLp_const (1 : ℝ)⟩

/-- Pointwise a.e. generator action on `subLeftL2 hab`: `(A (subLeftL2 hab)) m = -r`. -/
theorem coeFn_advection_generator_subLeftL2 {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨subLeftL2 hab,
        (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
        subLeftL2_mem_advection_domain hab hr⟩ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun _ ↦ -r := by
  filter_upwards [coeFn_advection_generator_eq_neg_mul_deriv (f := fun m ↦ m - a) hab hr
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    (sub_self a) (coeFn_subLeftL2 hab) (deriv_sub_left a ▸ memLp_const (1 : ℝ))
    (subLeftL2_mem_advection_domain hab hr)] with m hm
  rw [hm, congrFun (deriv_sub_left a) m, mul_one]

/-- Exact energy identity on `subLeftL2 hab`: `⟪u, A u⟫ = -(r / 2) * (b - a) ^ 2`. -/
theorem inner_advection_generator_subLeftL2_self {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ⟪subLeftL2 hab, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨subLeftL2 hab,
        (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
        subLeftL2_mem_advection_domain hab hr⟩⟫ =
      -(r / 2) * (b - a) ^ 2 :=
  inner_advection_generator_self hab hr
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    (sub_self a) (coeFn_subLeftL2 hab) (deriv_sub_left a ▸ memLp_const (1 : ℝ))
    (subLeftL2_mem_advection_domain hab hr)

/-- Strict dissipativity witness: `⟪subLeftL2 hab, A (subLeftL2 hab)⟫ < 0`. -/
theorem inner_advection_generator_subLeftL2_self_neg {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ⟪subLeftL2 hab, (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator
      ⟨subLeftL2 hab,
        (advectionSemigroup hab hr).toStronglyContinuousSemigroup.generator_domain.symm ▸
        subLeftL2_mem_advection_domain hab hr⟩⟫ < 0 := by
  rw [inner_advection_generator_subLeftL2_self hab hr]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]

/-- Sharpness witness `m ↦ b - m` in `IntervalL2 a b`, vanishing at `b` but nonzero at `a`. -/
def rightSubL2 {a b : ℝ} (hab : a < b) : IntervalL2 a b :=
  (memLp_of_ac hab
    (contDiff_const.sub contDiff_id).contDiffOn.absolutelyContinuousOnInterval).toLp
    (fun m : ℝ ↦ b - m)

/-- Pointwise a.e. representation of `rightSubL2`. -/
theorem coeFn_rightSubL2 {a b : ℝ} (hab : a < b) :
    (rightSubL2 hab : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)] fun m ↦ b - m := by
  rw [rightSubL2]
  exact MemLp.coeFn_toLp
    (memLp_of_ac hab (contDiff_const.sub contDiff_id).contDiffOn.absolutelyContinuousOnInterval)

/-- Boundary-condition sharpness witness: `rightSubL2 hab` does not belong to the generator
domain of `advectionSemigroup hab hr` because its continuous representative satisfies
`b - a ≠ 0` at the inflow endpoint `a`. -/
theorem rightSubL2_notMem_advection_domain {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    rightSubL2 hab ∉ (advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain := by
  intro hu
  obtain ⟨f, hf, hfa, huf, -⟩ := (mem_advection_domain_iff hab hr (rightSubL2 hab)).mp hu
  have ha := advection_representative_eqOn_Icc (f₁ := fun m ↦ b - m) hab
    (continuous_const.sub continuous_id).continuousOn (Set.uIcc_of_le hab.le ▸ hf.continuousOn)
    (coeFn_rightSubL2 hab) huf (⟨le_rfl, hab.le⟩ : a ∈ Set.Icc a b)
  dsimp only at ha
  linarith

/-- Strict inclusion of the two-sided Dirichlet $H_0^1(a, b)$ set inside the generator domain
of `advectionSemigroup hab hr`. -/
theorem dirichlet_ssubset_advection_domain {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    {u : IntervalL2 a b | ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f a b ∧
      f a = 0 ∧ f b = 0 ∧ (∀ᵐ m ∂volume.restrict (Set.Ioc a b), u m = f m) ∧
      MemLp (deriv f) 2 (volume.restrict (Set.Ioc a b))} ⊂
      ((advectionSemigroup hab hr).toStronglyContinuousSemigroup.domain :
        Set (IntervalL2 a b)) := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨fun u ⟨f, hf, hfa, _, huf, hdf⟩ ↦
    (mem_advection_domain_iff hab hr u).mpr ⟨f, hf, hfa, huf, hdf⟩, fun hsub ↦ ?_⟩
  obtain ⟨f, hf, -, hfb, huf, -⟩ := hsub (subLeftL2_mem_advection_domain hab hr)
  have hb := advection_representative_eqOn_Icc (f₂ := fun m ↦ m - a) hab
    (Set.uIcc_of_le hab.le ▸ hf.continuousOn) (continuous_id.sub continuous_const).continuousOn
    huf (coeFn_subLeftL2 hab) (⟨hab.le, le_rfl⟩ : b ∈ Set.Icc a b)
  dsimp only at hb
  linarith

end Witnesses

end PaperLib.MeasureTheory

end
