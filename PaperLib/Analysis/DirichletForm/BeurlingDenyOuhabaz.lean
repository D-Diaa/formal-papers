/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.SymmetricFormConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Constructions

/-!
# Beurling–Deny Criteria, Sub-Markovian Forms, and Ouhabaz Domination

Order-theoretic criteria on $L^2(\mu)$ for closed symmetric nonnegative forms over an arbitrary
measure space $(\alpha, \mu)$:
1. **First Beurling–Deny criterion**: positivity of the contraction semigroup is equivalent to
   form-domain stability and contraction under `u ↦ |u|` (and under `u ↦ u ⊔ 0`).
2. **Second Beurling–Deny criterion and Dirichlet forms**: for a positive semigroup, unit-interval
   contractivity (`0 ≤ f ≤ 1` a.e. implies `0 ≤ S(t)f ≤ 1` a.e.) is equivalent to form-domain
   stability and contraction under `u ↦ min u 1` on nonnegative elements of the form domain, and
   implies `L^∞`-contractivity on `L^2(μ) ∩ L^∞(μ)`.
3. **Ouhabaz's semigroup domination criterion**: for two closed symmetric forms on `L^2(μ)` with
   positive semigroups `S` and `T`, `0 ≤ S(t) ≤ T(t)` for all `t ≥ 0` holds if and only if
   `D(a)` is an order ideal of `D(b)` and `b(u, v) ≤ a(u, v)` for all `0 ≤ u, v ∈ D(a)`.

## Main declarations

* `Analysis.lpUnitCap`, `Analysis.lpClamp01`: unit truncation `x ↦ min (f x) 1` and `[0, 1]`-clamp
  `x ↦ min (max (f x) 0) 1` on `Lp ℝ 2 μ`.
* `Analysis.ClosedSymmetricForm.IsPositiveSemigroup`,
  `Analysis.ClosedSymmetricForm.isPositiveSemigroup_iff_posPart`,
  `Analysis.ClosedSymmetricForm.isPositiveSemigroup_iff_abs`,
  `Analysis.ClosedSymmetricForm.resolvent_nonneg_of_isPositiveSemigroup`.
* `Analysis.ClosedSymmetricForm.IsSubMarkovian`, `Analysis.ClosedSymmetricForm.IsDirichletForm`,
  `Analysis.ClosedSymmetricForm.isSubMarkovian_iff_unitCap`,
  `Analysis.ClosedSymmetricForm.isSubMarkovian_iff_isDirichletForm`,
  `Analysis.ClosedSymmetricForm.eLpNorm_semigroup_top_le`,
  `Analysis.ClosedSymmetricForm.abs_smul_resolvent_ae_le`.
* `Analysis.IsFormIdeal`, `Analysis.ClosedSymmetricForm.resolvent_le_resolvent_iff_semigroup_le`,
  `Analysis.ClosedSymmetricForm.semigroup_le_semigroup_iff`.
* `Analysis.isDirichletForm_zeroSymmetricForm`,
  `Analysis.isDirichletForm_innerProductSymmetricForm`,
  `Analysis.semigroup_innerProduct_le_zeroSymmetricForm`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section Truncations

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise upper truncation `x ↦ min (f x) 1` of `f ∈ Lp ℝ 2 μ` remains in `MemLp · 2 μ`. -/
theorem memLp_min_one (f : Lp ℝ 2 μ) : MemLp (fun x ↦ min (f x) 1) 2 μ :=
  (Lp.memLp f).abs.of_le ((Lp.aestronglyMeasurable f).inf aestronglyMeasurable_const) <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Pi.abs_apply, Real.norm_eq_abs, abs_abs]
      rcases le_or_gt (f x) 1 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h.le, abs_of_pos zero_lt_one, abs_of_pos (zero_lt_one.trans h)]; exact h.le

/-- Pointwise upper truncation `u ∧ 1` (`x ↦ min (f x) 1`) on `Lp ℝ 2 μ`. Well-defined on every
measure space `(α, μ)` without finiteness assumptions since `|min (f x) 1| ≤ |f x|`. -/
def lpUnitCap (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := (memLp_min_one f).toLp (fun x ↦ min (f x) 1)

theorem lpUnitCap_def (f : Lp ℝ 2 μ) :
    lpUnitCap f = (memLp_min_one f).toLp (fun x ↦ min (f x) 1) := by rfl

theorem coeFn_lpUnitCap (f : Lp ℝ 2 μ) : ⇑(lpUnitCap f) =ᵐ[μ] fun x ↦ min (f x) 1 :=
  (memLp_min_one f).coeFn_toLp

/-- Two-sided `[0, 1]` truncation `x ↦ min (max (f x) 0) 1` on `Lp ℝ 2 μ`, equal to
`lpUnitCap (f ⊔ 0)`. -/
def lpClamp01 (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := lpUnitCap (f ⊔ 0)

theorem lpClamp01_def (f : Lp ℝ 2 μ) : lpClamp01 f = lpUnitCap (f ⊔ 0) := by rfl

theorem coeFn_lpClamp01 (f : Lp ℝ 2 μ) : ⇑(lpClamp01 f) =ᵐ[μ] fun x ↦ min (max (f x) 0) 1 := by
  rw [lpClamp01_def]
  filter_upwards [coeFn_lpUnitCap (f ⊔ 0), Lp.coeFn_sup f 0, Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h0
  rw [h1, h2, Pi.sup_apply, h0, Pi.zero_apply]

@[simp] theorem lpClamp01_of_nonneg {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : lpClamp01 f = lpUnitCap f := by
  rw [lpClamp01_def, sup_eq_left.mpr hf]

private lemma lp_norm_abs {p : ℝ≥0∞} (f : Lp ℝ p μ) : ‖|f|‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable |f|) (Lp.aestronglyMeasurable f) ?_)
  filter_upwards [Lp.coeFn_abs f] with x hx
  rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

private lemma l2_inner_eq_integral (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma l2_inner_nonneg_of_nonneg {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ ⟪f, g⟫_ℝ := by
  rw [l2_inner_eq_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with x hfx hgx
  rw [Pi.zero_apply] at hfx hgx
  exact mul_nonneg hfx hgx

private lemma lp_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : 0 ≤ c • f :=
  (Lp.coeFn_nonneg _).mp <| by
    filter_upwards [Lp.coeFn_smul c f, (Lp.coeFn_nonneg f).mpr hf] with x hsm hx
    rw [Pi.zero_apply] at hx ⊢
    rw [hsm, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hx

private lemma zero_mem_nonnegCone : (0 : Lp ℝ 2 μ) ∈ {f : Lp ℝ 2 μ | 0 ≤ f} :=
  Set.mem_ofPred.mpr le_rfl

private lemma nonnegCone_isClosed : IsClosed {f : Lp ℝ 2 μ | 0 ≤ f} :=
  isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 μ ↦ (0 : Lp ℝ 2 μ)) continuous_id

private lemma nonnegCone_convex : Convex ℝ {f : Lp ℝ 2 μ | 0 ≤ f} :=
  fun _ hf _ hg _ _ hc₁ hc₂ _ ↦ Set.mem_ofPred.mpr <|
    add_nonneg (lp_smul_nonneg hc₁ (Set.mem_ofPred.mp hf))
      (lp_smul_nonneg hc₂ (Set.mem_ofPred.mp hg))

private lemma realConvexProj_nonnegCone (u : Lp ℝ 2 μ) :
    realConvexProj ⟨0, zero_mem_nonnegCone⟩ nonnegCone_isClosed nonnegCone_convex u = u ⊔ 0 := by
  symm
  refine (eq_realConvexProj_iff ⟨0, zero_mem_nonnegCone⟩ nonnegCone_isClosed nonnegCone_convex).mpr
    ⟨Set.mem_ofPred.mpr le_sup_right, fun w hw ↦ ?_⟩
  rw [l2_inner_eq_integral]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub u (u ⊔ 0), Lp.coeFn_sub w (u ⊔ 0), Lp.coeFn_sup u 0,
    Lp.coeFn_zero ℝ 2 μ, (Lp.coeFn_nonneg w).mpr hw] with x hu hw' hsup h0 hwx
  rw [Pi.zero_apply] at hwx
  rw [hu, hw', Pi.sub_apply, Pi.sub_apply, hsup, Pi.sup_apply, h0, Pi.zero_apply]
  rcases le_or_gt (u x) 0 with hle | hgt
  · rw [max_eq_right hle, sub_zero, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hle hwx
  · rw [max_eq_left hgt.le, sub_self, zero_mul]

private def unitIntervalSet (μ : Measure α) : Set (Lp ℝ 2 μ) :=
  {f : Lp ℝ 2 μ | 0 ≤ f ∧ ∀ᵐ x ∂μ, f x ≤ 1}

private lemma zero_mem_unitIntervalSet : (0 : Lp ℝ 2 μ) ∈ unitIntervalSet μ :=
  ⟨le_rfl, (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by rw [hx, Pi.zero_apply]; exact zero_le_one⟩

private lemma isClosed_unitIntervalSet : IsClosed (unitIntervalSet μ) := by
  refine IsSeqClosed.isClosed fun f f₀ hf htend ↦ ⟨nonnegCone_isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun n ↦ (hf n).1), ?_⟩
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun k ↦ (hf (φ k)).2, hφ] with x hle hx
  exact le_of_tendsto' hx hle

private lemma convex_unitIntervalSet : Convex ℝ (unitIntervalSet μ) := by
  rintro f ⟨hf0, hf1⟩ g ⟨hg0, hg1⟩ a b ha hb hab
  refine ⟨add_nonneg (lp_smul_nonneg ha hf0) (lp_smul_nonneg hb hg0), ?_⟩
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g, hf1, hg1]
    with x hadd ha' hb' hfx hgx
  rw [hadd, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * f x + b * g x ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hgx hb)
    _ = 1 := by linarith

private lemma lpClamp01_mem_unitIntervalSet (u : Lp ℝ 2 μ) : lpClamp01 u ∈ unitIntervalSet μ := by
  refine ⟨(Lp.coeFn_nonneg _).mp ?_, ?_⟩
  · filter_upwards [coeFn_lpClamp01 u] with x hc
    rw [Pi.zero_apply, hc]; exact le_min (le_max_right _ _) zero_le_one
  · filter_upwards [coeFn_lpClamp01 u] with x hc; rw [hc]; exact min_le_right _ _

private lemma realConvexProj_unitIntervalSet (u : Lp ℝ 2 μ) :
    realConvexProj ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
      convex_unitIntervalSet u = lpClamp01 u := by
  symm
  refine (eq_realConvexProj_iff ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
    convex_unitIntervalSet).mpr ⟨lpClamp01_mem_unitIntervalSet u, fun w ⟨hw0, hw1⟩ ↦ ?_⟩
  rw [l2_inner_eq_integral]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub u (lpClamp01 u), Lp.coeFn_sub w (lpClamp01 u), coeFn_lpClamp01 u,
    (Lp.coeFn_nonneg w).mpr hw0, hw1] with x hu hw' hc hwx0 hwx1
  rw [Pi.zero_apply] at hwx0
  rw [Pi.zero_apply, hu, hw', Pi.sub_apply, Pi.sub_apply, hc]
  rcases lt_or_ge (u x) 0 with hneg | hnn
  · rw [max_eq_right hneg.le, min_eq_left zero_le_one, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le hwx0
  · rw [max_eq_left hnn]
    rcases le_or_gt (u x) 1 with hle1 | hgt1
    · rw [min_eq_left hle1, sub_self, zero_mul]
    · rw [min_eq_right hgt1.le]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

end Truncations

namespace ClosedSymmetricForm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ### First and Second Beurling–Deny criteria -/

/-- The contraction semigroup of `a` on `L^2(μ)` is **positive** (order-preserving) if it maps
the nonnegative cone `{f ≥ 0}` into itself at every time `t ≥ 0`. -/
def IsPositiveSemigroup (a : ClosedSymmetricForm (Lp ℝ 2 μ)) : Prop :=
  ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → 0 ≤ a.semigroup t f

theorem isPositiveSemigroup_def (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsPositiveSemigroup ↔ ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → 0 ≤ a.semigroup t f := Iff.rfl

private lemma lp_pos_neg_decomp (u : Lp ℝ 2 μ) :
    u = u ⊔ 0 - ((-u) ⊔ 0) ∧ |u| = u ⊔ 0 + ((-u) ⊔ 0) := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_sub (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
      Lp.coeFn_neg u, Lp.coeFn_zero ℝ 2 μ] with x hsub hp hn hneg h0
    rw [hsub, Pi.sub_apply, hp, hn, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
      Pi.zero_apply]
    rcases le_or_gt (u x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]; ring
  · filter_upwards [Lp.coeFn_abs u, Lp.coeFn_add (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0,
      Lp.coeFn_sup (-u) 0, Lp.coeFn_neg u, Lp.coeFn_zero ℝ 2 μ] with x habs hadd hp hn hneg h0
    rw [habs, hadd, Pi.add_apply, hp, hn, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
      Pi.zero_apply]
    rcases le_or_gt (u x) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [abs_of_pos h, max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]; ring

/-- Positive-part form of the First Beurling–Deny criterion: `a.semigroup` is positive iff
`u ⊔ 0 ∈ a.domain` and `a(u ⊔ 0, (-u) ⊔ 0) ≤ 0` for all `u ∈ a.domain`. -/
theorem isPositiveSemigroup_iff_posPart (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsPositiveSemigroup ↔
      ∀ u : a.domain, ∃ (hp : (u : Lp ℝ 2 μ) ⊔ 0 ∈ a.domain)
        (hn : (-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ a.domain),
        a.form ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩ ⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩ ≤ 0 := by
  have houh := a.mapsTo_semigroup_iff_form_nonneg ⟨0, zero_mem_nonnegCone⟩ nonnegCone_isClosed
    nonnegCone_convex
  refine (Iff.rfl : a.IsPositiveSemigroup ↔
    ∀ t : ℝ≥0, MapsTo (a.semigroup t) {f | 0 ≤ f} {f | 0 ≤ f}).trans (houh.trans ⟨fun h u ↦ ?_,
      fun h u ↦ ?_⟩)
  · obtain ⟨hPu, hPu_nn⟩ := h u
    obtain ⟨hPnu, _⟩ := h (-u)
    have hpu_eq := realConvexProj_nonnegCone (u : Lp ℝ 2 μ)
    have hpnu_eq := realConvexProj_nonnegCone (-(u : Lp ℝ 2 μ))
    have hp : (u : Lp ℝ 2 μ) ⊔ 0 ∈ a.domain := hpu_eq ▸ hPu
    have hn : (-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ a.domain := hpnu_eq ▸ hPnu
    have hmk_p : (⟨realConvexProj ⟨0, zero_mem_nonnegCone⟩ nonnegCone_isClosed nonnegCone_convex
        (u : Lp ℝ 2 μ), hPu⟩ : a.domain) = ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩ := Subtype.ext hpu_eq
    have hdiff : u - ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩ = -⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩ :=
      Subtype.ext (by
        change (u : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ) ⊔ 0 = -((-(u : Lp ℝ 2 μ)) ⊔ 0)
        calc (u : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ) ⊔ 0
            = ((u : Lp ℝ 2 μ) ⊔ 0 - (-(u : Lp ℝ 2 μ)) ⊔ 0) - (u : Lp ℝ 2 μ) ⊔ 0 :=
              congrArg (· - _) (lp_pos_neg_decomp (u : Lp ℝ 2 μ)).1
          _ = -((-(u : Lp ℝ 2 μ)) ⊔ 0) := by abel)
    rw [hmk_p, hdiff, map_neg] at hPu_nn
    exact ⟨hp, hn, by linarith⟩
  · obtain ⟨hp, hn, hle⟩ := h u
    have hpu_eq := realConvexProj_nonnegCone (u : Lp ℝ 2 μ)
    refine ⟨hpu_eq.symm ▸ hp, ?_⟩
    have hmk_p : (⟨realConvexProj ⟨0, zero_mem_nonnegCone⟩ nonnegCone_isClosed nonnegCone_convex
        (u : Lp ℝ 2 μ), hpu_eq.symm ▸ hp⟩ : a.domain) = ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩ :=
      Subtype.ext hpu_eq
    have hdiff : u - ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩ = -⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩ :=
      Subtype.ext (by
        change (u : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ) ⊔ 0 = -((-(u : Lp ℝ 2 μ)) ⊔ 0)
        calc (u : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ) ⊔ 0
            = ((u : Lp ℝ 2 μ) ⊔ 0 - (-(u : Lp ℝ 2 μ)) ⊔ 0) - (u : Lp ℝ 2 μ) ⊔ 0 :=
              congrArg (· - _) (lp_pos_neg_decomp (u : Lp ℝ 2 μ)).1
          _ = -((-(u : Lp ℝ 2 μ)) ⊔ 0) := by abel)
    rw [hmk_p, hdiff, map_neg]; linarith

/-- **First Beurling–Deny criterion**: the semigroup associated with a closed symmetric nonnegative
form `a` on `L^2(μ)` is positive iff `u ∈ a.domain` implies `|u| ∈ a.domain` and
`a(|u|, |u|) ≤ a(u, u)`. -/
theorem isPositiveSemigroup_iff_abs (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsPositiveSemigroup ↔
      ∀ u : a.domain, ∃ habs : |(u : Lp ℝ 2 μ)| ∈ a.domain,
        a.form ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ≤ a.form u u := by
  rw [a.isPositiveSemigroup_iff_posPart]
  constructor
  · intro h u
    obtain ⟨hp, hn, hle⟩ := h u
    obtain ⟨hu_eq, habs_eq⟩ := lp_pos_neg_decomp (u : Lp ℝ 2 μ)
    let up : a.domain := ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩
    let un : a.domain := ⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩
    have habs_mem : |(u : Lp ℝ 2 μ)| ∈ a.domain := habs_eq ▸ a.domain.add_mem hp hn
    refine ⟨habs_mem, ?_⟩
    have hmk_abs : (⟨|(u : Lp ℝ 2 μ)|, habs_mem⟩ : a.domain) = up + un := Subtype.ext habs_eq
    have hmk_u : u = up - un := Subtype.ext hu_eq
    rw [hmk_abs, hmk_u]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, a.symm un up]
    linarith
  · intro h u
    obtain ⟨habs, hle⟩ := h u
    obtain ⟨hu_eq, habs_eq⟩ := lp_pos_neg_decomp (u : Lp ℝ 2 μ)
    have hp_eq : (u : Lp ℝ 2 μ) ⊔ 0 = (2⁻¹ : ℝ) • ((u : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ)|) := by
      have hsum : (u : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ)| = (2 : ℝ) • ((u : Lp ℝ 2 μ) ⊔ 0) := by
        calc (u : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ)|
            = ((u : Lp ℝ 2 μ) ⊔ 0 - (-(u : Lp ℝ 2 μ)) ⊔ 0) +
                ((u : Lp ℝ 2 μ) ⊔ 0 + (-(u : Lp ℝ 2 μ)) ⊔ 0) := congrArg₂ (· + ·) hu_eq habs_eq
          _ = (2 : ℝ) • ((u : Lp ℝ 2 μ) ⊔ 0) := by rw [two_smul]; abel
      rw [hsum, smul_smul]; norm_num
    have hn_eq : (-(u : Lp ℝ 2 μ)) ⊔ 0 = (2⁻¹ : ℝ) • (|(u : Lp ℝ 2 μ)| - (u : Lp ℝ 2 μ)) := by
      have hdiff : |(u : Lp ℝ 2 μ)| - (u : Lp ℝ 2 μ) = (2 : ℝ) • ((-(u : Lp ℝ 2 μ)) ⊔ 0) := by
        calc |(u : Lp ℝ 2 μ)| - (u : Lp ℝ 2 μ)
            = ((u : Lp ℝ 2 μ) ⊔ 0 + (-(u : Lp ℝ 2 μ)) ⊔ 0) -
                ((u : Lp ℝ 2 μ) ⊔ 0 - (-(u : Lp ℝ 2 μ)) ⊔ 0) := congrArg₂ (· - ·) habs_eq hu_eq
          _ = (2 : ℝ) • ((-(u : Lp ℝ 2 μ)) ⊔ 0) := by rw [two_smul]; abel
      rw [hdiff, smul_smul]; norm_num
    have hp : (u : Lp ℝ 2 μ) ⊔ 0 ∈ a.domain :=
      hp_eq ▸ a.domain.smul_mem 2⁻¹ (a.domain.add_mem u.2 habs)
    have hn : (-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ a.domain :=
      hn_eq ▸ a.domain.smul_mem 2⁻¹ (a.domain.sub_mem habs u.2)
    refine ⟨hp, hn, ?_⟩
    let up : a.domain := ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩
    let un : a.domain := ⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩
    have hmk_abs : (⟨|(u : Lp ℝ 2 μ)|, habs⟩ : a.domain) = up + un := Subtype.ext habs_eq
    have hmk_u : u = up - un := Subtype.ext hu_eq
    rw [hmk_abs, hmk_u] at hle
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, a.symm un up] at hle
    linarith

/-- Resolvent positivity from `IsPositiveSemigroup`: for `λ > 0` and `0 ≤ f`, `0 ≤ R_λ f`. -/
theorem resolvent_nonneg_of_isPositiveSemigroup {a : ClosedSymmetricForm (Lp ℝ 2 μ)}
    (hpos : a.IsPositiveSemigroup) {lam : ℝ} (hlam : 0 < lam) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    0 ≤ a.resolvent hlam f := by
  let K : ConvexCone ℝ (Lp ℝ 2 μ) :=
    { carrier := {g | 0 ≤ g}
      smul_mem' := fun c hc _ hg ↦ Set.mem_ofPred.mpr (lp_smul_nonneg hc.le (Set.mem_ofPred.mp hg))
      add_mem' := fun _ hg₁ _ hg₂ ↦
        Set.mem_ofPred.mpr (add_nonneg (Set.mem_ofPred.mp hg₁) (Set.mem_ofPred.mp hg₂)) }
  have hS : ∀ t : ℝ≥0, MapsTo (a.semigroup t) K K := fun t g hg ↦ hpos t g hg
  have hres := (a.semigroup.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
    a.semigroup.hasGrowthBound nonnegCone_isClosed).mp hS lam (by simpa using hlam) hf
  rwa [a.semigroup_generator_eq, a.resolvent_neg_operator_eq hlam] at hres

/-- A closed symmetric nonnegative form `a` on `L^2(μ)` is **sub-Markovian** if its semigroup is
positive and maps `{0 ≤ f ≤ 1}` into `{0 ≤ g ≤ 1}` at every time `t ≥ 0`. -/
def IsSubMarkovian (a : ClosedSymmetricForm (Lp ℝ 2 μ)) : Prop :=
  a.IsPositiveSemigroup ∧
    ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → (∀ᵐ x ∂μ, f x ≤ 1) →
      0 ≤ a.semigroup t f ∧ ∀ᵐ x ∂μ, a.semigroup t f x ≤ 1

theorem isSubMarkovian_def (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsSubMarkovian ↔ a.IsPositiveSemigroup ∧
      ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → (∀ᵐ x ∂μ, f x ≤ 1) →
        0 ≤ a.semigroup t f ∧ ∀ᵐ x ∂μ, a.semigroup t f x ≤ 1 := Iff.rfl

/-- A **Dirichlet form** on `L^2(μ)` is a closed symmetric nonnegative form satisfying both
Beurling–Deny criteria: contraction under `u ↦ |u|` and under `u ↦ u ∧ 1` (for `u ≥ 0`). -/
def IsDirichletForm (a : ClosedSymmetricForm (Lp ℝ 2 μ)) : Prop :=
  (∀ u : a.domain, ∃ habs : |(u : Lp ℝ 2 μ)| ∈ a.domain,
    a.form ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ≤ a.form u u) ∧
  (∀ u : a.domain, 0 ≤ (u : Lp ℝ 2 μ) → ∃ h1 : lpUnitCap (u : Lp ℝ 2 μ) ∈ a.domain,
    a.form ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ≤ a.form u u)

theorem isDirichletForm_def (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsDirichletForm ↔
      (∀ u : a.domain, ∃ habs : |(u : Lp ℝ 2 μ)| ∈ a.domain,
        a.form ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ⟨|(u : Lp ℝ 2 μ)|, habs⟩ ≤ a.form u u) ∧
      (∀ u : a.domain, 0 ≤ (u : Lp ℝ 2 μ) → ∃ h1 : lpUnitCap (u : Lp ℝ 2 μ) ∈ a.domain,
        a.form ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ≤ a.form u u) :=
  Iff.rfl

private lemma form_le_zero_of_disjoint_nonneg {a : ClosedSymmetricForm (Lp ℝ 2 μ)}
    (hpos : a.IsPositiveSemigroup) (v w : a.domain)
    (habs_eq : |(v : Lp ℝ 2 μ) - (w : Lp ℝ 2 μ)| = (v : Lp ℝ 2 μ) + (w : Lp ℝ 2 μ)) :
    a.form v w ≤ 0 := by
  obtain ⟨habs, hle⟩ := (a.isPositiveSemigroup_iff_abs.mp hpos) (v - w)
  have hmk : (⟨|((v - w : a.domain) : Lp ℝ 2 μ)|, habs⟩ : a.domain) = v + w :=
    Subtype.ext habs_eq
  rw [hmk] at hle
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, a.symm w v] at hle
  linarith

/-- **Second Beurling–Deny criterion**: assuming `a.semigroup` is positive, unit-interval
contractivity (`0 ≤ f ≤ 1` implies `0 ≤ S(t)f ≤ 1`) holds iff for every `u ∈ a.domain` with
`0 ≤ u`, `lpUnitCap u ∈ a.domain` and `a(lpUnitCap u, lpUnitCap u) ≤ a(u, u)`. -/
theorem isSubMarkovian_iff_unitCap {a : ClosedSymmetricForm (Lp ℝ 2 μ)}
    (hpos : a.IsPositiveSemigroup) :
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → (∀ᵐ x ∂μ, f x ≤ 1) →
      0 ≤ a.semigroup t f ∧ ∀ᵐ x ∂μ, a.semigroup t f x ≤ 1) ↔
    ∀ u : a.domain, 0 ≤ (u : Lp ℝ 2 μ) → ∃ h1 : lpUnitCap (u : Lp ℝ 2 μ) ∈ a.domain,
      a.form ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ⟨lpUnitCap (u : Lp ℝ 2 μ), h1⟩ ≤ a.form u u := by
  have houh := a.mapsTo_semigroup_iff_form_nonneg ⟨0, zero_mem_unitIntervalSet⟩
    isClosed_unitIntervalSet convex_unitIntervalSet
  have hmaps_iff : (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → (∀ᵐ x ∂μ, f x ≤ 1) →
      0 ≤ a.semigroup t f ∧ ∀ᵐ x ∂μ, a.semigroup t f x ≤ 1) ↔
      ∀ t : ℝ≥0, MapsTo (a.semigroup t) (unitIntervalSet μ) (unitIntervalSet μ) :=
    ⟨fun h t _ ⟨hf0, hf1⟩ ↦ h t _ hf0 hf1, fun h t f hf0 hf1 ↦ h t ⟨hf0, hf1⟩⟩
  rw [hmaps_iff, houh]
  constructor
  · intro h u hu0
    obtain ⟨hP, hP_nn⟩ := h u
    have hcap_u : realConvexProj ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
        convex_unitIntervalSet (u : Lp ℝ 2 μ) = lpUnitCap (u : Lp ℝ 2 μ) :=
      (realConvexProj_unitIntervalSet (u : Lp ℝ 2 μ)).trans (lpClamp01_of_nonneg hu0)
    have hP' : lpUnitCap (u : Lp ℝ 2 μ) ∈ a.domain := hcap_u ▸ hP
    refine ⟨hP', ?_⟩
    set w : a.domain := ⟨lpUnitCap (u : Lp ℝ 2 μ), hP'⟩
    have hw_eq : (⟨realConvexProj ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
        convex_unitIntervalSet (u : Lp ℝ 2 μ), hP⟩ : a.domain) = w := Subtype.ext hcap_u
    rw [hw_eq] at hP_nn
    have hsplit : a.form u u = a.form w w + 2 * a.form w (u - w) + a.form (u - w) (u - w) := by
      have huw : u = w + (u - w) := by abel
      conv_lhs => rw [huw]
      simp only [map_add, LinearMap.add_apply, a.symm (u - w) w]; ring
    linarith [a.nonneg (u - w)]
  · intro h u
    obtain ⟨hp, hn, _⟩ := (a.isPositiveSemigroup_iff_posPart.mp hpos) u
    let up : a.domain := ⟨(u : Lp ℝ 2 μ) ⊔ 0, hp⟩
    let un : a.domain := ⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, hn⟩
    obtain ⟨h1, _⟩ := h up le_sup_right
    have hcl_u : realConvexProj ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
        convex_unitIntervalSet (u : Lp ℝ 2 μ) = lpUnitCap (up : Lp ℝ 2 μ) :=
      realConvexProj_unitIntervalSet (u : Lp ℝ 2 μ)
    refine ⟨hcl_u.symm ▸ h1, ?_⟩
    let w : a.domain := ⟨lpUnitCap (up : Lp ℝ 2 μ), h1⟩
    have hw_up : 0 ≤ a.form w (up - w) := by
      by_contra hneg; push Not at hneg
      set d : a.domain := up - w
      set ε : ℝ := min 1 (-a.form w d / (a.form d d + 1))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by linarith [a.nonneg d]))
      let v_eps : a.domain := w + ε • d
      have hv_coe : (v_eps : Lp ℝ 2 μ) = (w : Lp ℝ 2 μ) + ε • (d : Lp ℝ 2 μ) := rfl
      have hveps_nn : 0 ≤ (v_eps : Lp ℝ 2 μ) := by
        rw [← Lp.coeFn_nonneg]
        filter_upwards [Lp.coeFn_add (w : Lp ℝ 2 μ) (ε • (d : Lp ℝ 2 μ)),
          Lp.coeFn_smul ε (d : Lp ℝ 2 μ), Lp.coeFn_sub (up : Lp ℝ 2 μ) (w : Lp ℝ 2 μ),
          coeFn_lpUnitCap (up : Lp ℝ 2 μ), (Lp.coeFn_nonneg (up : Lp ℝ 2 μ)).mpr le_sup_right]
          with x hadd hsm hsub hcap hup0
        rw [Pi.zero_apply] at hup0 ⊢
        rw [hv_coe, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, Submodule.coe_sub, hsub,
          Pi.sub_apply, hcap]
        rcases le_or_gt ((up : Lp ℝ 2 μ) x) 1 with hle1 | hgt1
        · rw [min_eq_left hle1]; linarith
        · rw [min_eq_right hgt1.le]; nlinarith
      have hcap_eq : lpUnitCap (v_eps : Lp ℝ 2 μ) = (w : Lp ℝ 2 μ) := Lp.ext (by
        filter_upwards [coeFn_lpUnitCap (v_eps : Lp ℝ 2 μ),
          Lp.coeFn_add (w : Lp ℝ 2 μ) (ε • (d : Lp ℝ 2 μ)), Lp.coeFn_smul ε (d : Lp ℝ 2 μ),
          Lp.coeFn_sub (up : Lp ℝ 2 μ) (w : Lp ℝ 2 μ), coeFn_lpUnitCap (up : Lp ℝ 2 μ)]
          with x hcap1 hadd hsm hsub hcap2
        rw [hcap1, hv_coe, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_sub, hsub, Pi.sub_apply, hcap2]
        rcases le_or_gt ((up : Lp ℝ 2 μ) x) 1 with hle1 | hgt1
        · rw [min_eq_left hle1, sub_self, mul_zero, add_zero, min_eq_left hle1]
        · rw [min_eq_right hgt1.le, min_eq_right (by nlinarith)])
      obtain ⟨h1_eps, hle_eps⟩ := h v_eps hveps_nn
      have hmk_w : (⟨lpUnitCap (v_eps : Lp ℝ 2 μ), h1_eps⟩ : a.domain) = w := Subtype.ext hcap_eq
      rw [hmk_w] at hle_eps
      have hexp : a.form v_eps v_eps =
          a.form w w + 2 * ε * a.form w d + ε ^ 2 * a.form d d := by
        dsimp only [v_eps]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          a.symm d w]; ring
      rw [hexp] at hle_eps
      have hstep : 0 ≤ 2 * a.form w d + ε * a.form d d := by
        have hmul : 0 ≤ ε * (2 * a.form w d + ε * a.form d d) := by linarith
        exact nonneg_of_mul_nonneg_right hmul hε_pos
      have hε_bound : ε * (a.form d d + 1) ≤ -a.form w d := by
        have hm : ε ≤ -a.form w d / (a.form d d + 1) := min_le_right _ _
        rwa [le_div_iff₀ (by linarith [a.nonneg d])] at hm
      linarith [hε_pos]
    have hw_un : a.form w un ≤ 0 := a.form_le_zero_of_disjoint_nonneg hpos w un <| Lp.ext <| by
      filter_upwards [Lp.coeFn_abs ((w : Lp ℝ 2 μ) - (un : Lp ℝ 2 μ)),
        Lp.coeFn_sub (w : Lp ℝ 2 μ) (un : Lp ℝ 2 μ), Lp.coeFn_add (w : Lp ℝ 2 μ) (un : Lp ℝ 2 μ),
        coeFn_lpUnitCap (up : Lp ℝ 2 μ), Lp.coeFn_sup (u : Lp ℝ 2 μ) 0,
        Lp.coeFn_sup (-(u : Lp ℝ 2 μ)) 0, Lp.coeFn_neg (u : Lp ℝ 2 μ), Lp.coeFn_zero ℝ 2 μ]
        with x habs hsub hadd hcap hp' hn' hneg h0
      rw [habs, hsub, hadd, Pi.sub_apply, Pi.add_apply, hcap, hp', hn', Pi.sup_apply, Pi.sup_apply,
        hneg, Pi.neg_apply, h0, Pi.zero_apply]
      rcases le_or_gt ((u : Lp ℝ 2 μ) x) 0 with hle0 | hgt0
      · rw [max_eq_right hle0, min_eq_left zero_le_one, zero_sub, zero_add,
          abs_neg, abs_of_nonneg (le_max_right _ _)]
      · rw [max_eq_left hgt0.le, max_eq_right (neg_nonpos.mpr hgt0.le), sub_zero, add_zero,
          abs_of_nonneg (le_min hgt0.le zero_le_one)]
    have hw_eq : (⟨realConvexProj ⟨0, zero_mem_unitIntervalSet⟩ isClosed_unitIntervalSet
        convex_unitIntervalSet (u : Lp ℝ 2 μ), hcl_u.symm ▸ h1⟩ : a.domain) = w :=
      Subtype.ext hcl_u
    have hmk : u - w = (up - w) - un := Subtype.ext (by
      change (u : Lp ℝ 2 μ) - lpUnitCap (up : Lp ℝ 2 μ) =
        ((up : Lp ℝ 2 μ) - lpUnitCap (up : Lp ℝ 2 μ)) - (un : Lp ℝ 2 μ)
      have hu_eq := (lp_pos_neg_decomp (u : Lp ℝ 2 μ)).1
      conv_lhs => rw [hu_eq]
      abel)
    rw [hw_eq, hmk, map_sub]
    linarith

/-- Equivalence between `IsSubMarkovian` and `IsDirichletForm`. -/
theorem isSubMarkovian_iff_isDirichletForm (a : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    a.IsSubMarkovian ↔ a.IsDirichletForm := by
  rw [isSubMarkovian_def, isDirichletForm_def]
  exact ⟨fun ⟨hpos, hsub⟩ ↦ ⟨a.isPositiveSemigroup_iff_abs.mp hpos,
      (a.isSubMarkovian_iff_unitCap hpos).mp hsub⟩,
    fun ⟨habs, hcap⟩ ↦
      let hpos := a.isPositiveSemigroup_iff_abs.mpr habs
      ⟨hpos, (a.isSubMarkovian_iff_unitCap hpos).mpr hcap⟩⟩

theorem abs_semigroup_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hpos : a.IsPositiveSemigroup)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) : |a.semigroup t f| ≤ a.semigroup t |f| := by
  have h1 : 0 ≤ a.semigroup t (|f| - f) := hpos t (|f| - f) <| (Lp.coeFn_nonneg _).mp <| by
    filter_upwards [Lp.coeFn_sub |f| f, Lp.coeFn_abs f] with x hs ha
    rw [Pi.zero_apply, hs, Pi.sub_apply, ha]; linarith [le_abs_self (f x)]
  have h2 : 0 ≤ a.semigroup t (|f| + f) := hpos t (|f| + f) <| (Lp.coeFn_nonneg _).mp <| by
    filter_upwards [Lp.coeFn_add |f| f, Lp.coeFn_abs f] with x ha' ha
    rw [Pi.zero_apply, ha', Pi.add_apply, ha]; linarith [neg_abs_le (f x)]
  rw [map_sub] at h1; rw [map_add] at h2
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_abs (a.semigroup t f),
    (Lp.coeFn_nonneg _).mpr h1, Lp.coeFn_sub (a.semigroup t |f|) (a.semigroup t f),
    (Lp.coeFn_nonneg _).mpr h2, Lp.coeFn_add (a.semigroup t |f|) (a.semigroup t f)]
    with x habs h1x hsub h2x hadd
  rw [Pi.zero_apply, hsub, Pi.sub_apply] at h1x
  rw [Pi.zero_apply, hadd, Pi.add_apply] at h2x
  rw [habs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `L^∞` bound: if `|f| ≤ M` a.e. (`0 ≤ M`) and `a` is sub-Markovian, then
`|a.semigroup t f| ≤ M` a.e. -/
theorem abs_semigroup_ae_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    (t : ℝ≥0) {f : Lp ℝ 2 μ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ x ∂μ, |f x| ≤ M) :
    ∀ᵐ x ∂μ, |a.semigroup t f x| ≤ M := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [hf, Lp.coeFn_zero ℝ 2 μ] with x hx h0
      rw [h0, Pi.zero_apply]; exact abs_nonpos_iff.mp hx
    rw [hf0, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x h0; rw [h0, Pi.zero_apply, abs_zero]
  · have hg0 : 0 ≤ M⁻¹ • |f| := lp_smul_nonneg (inv_nonneg.mpr hMpos.le) (abs_nonneg f)
    have hg1 : ∀ᵐ x ∂μ, (M⁻¹ • |f|) x ≤ 1 := by
      filter_upwards [Lp.coeFn_smul M⁻¹ |f|, Lp.coeFn_abs f, hf] with x hsm ha hfx
      rw [hsm, Pi.smul_apply, ha, smul_eq_mul, inv_mul_le_iff₀ hMpos, mul_one]; exact hfx
    have hT := (hsub.2 t (M⁻¹ • |f|) hg0 hg1).2
    filter_upwards [(Lp.coeFn_le _ _).mpr (a.abs_semigroup_le hsub.1 t f),
      Lp.coeFn_abs (a.semigroup t f), Lp.coeFn_smul M⁻¹ (a.semigroup t |f|),
      (map_smul (a.semigroup t) M⁻¹ |f|) ▸ hT] with x hle habs hsm hTx
    rw [habs] at hle; rw [hsm, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hMpos, mul_one] at hTx
    exact hle.trans hTx

/-- `L^∞` contractivity of a sub-Markovian semigroup:
`eLpNorm (a.semigroup t f) ∞ μ ≤ eLpNorm f ∞ μ` for all `f ∈ L^2(μ)` and `t ≥ 0`. -/
theorem eLpNorm_semigroup_top_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) : eLpNorm (a.semigroup t f) ∞ μ ≤ eLpNorm f ∞ μ := by
  by_cases htop : eLpNorm f ∞ μ = ⊤
  · rw [htop]; exact le_top
  set M : ℝ := (eLpNorm f ∞ μ).toReal
  have hfM : ∀ᵐ x ∂μ, |f x| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hx
    have h := ENNReal.toReal_mono htop hx
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hTM := a.abs_semigroup_ae_le hsub t ENNReal.toReal_nonneg hfM
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hTM] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal hx).trans_eq (ENNReal.ofReal_toReal htop)

/-- Normalized resolvent `L^∞` bound: for `λ > 0` and `|f| ≤ M` a.e. (`0 ≤ M`), a sub-Markovian
form satisfies `|λ R_λ f| ≤ M` a.e. -/
theorem abs_smul_resolvent_ae_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    {lam : ℝ} (hlam : 0 < lam) {f : Lp ℝ 2 μ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ M) : ∀ᵐ x ∂μ, |(lam • a.resolvent hlam f) x| ≤ M := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [hf, Lp.coeFn_zero ℝ 2 μ] with x hx h0
      rw [h0, Pi.zero_apply]; exact abs_nonpos_iff.mp hx
    rw [hf0, map_zero, smul_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x h0; rw [h0, Pi.zero_apply, abs_zero]
  · have hmaps := (a.mapsTo_semigroup_iff_mapsTo_smul_resolvent isClosed_unitIntervalSet
      convex_unitIntervalSet).mp (fun t _ ⟨hg0, hg1⟩ ↦ hsub.2 t _ hg0 hg1) lam hlam
    have hp_mem : M⁻¹ • (f ⊔ 0) ∈ unitIntervalSet μ :=
      ⟨lp_smul_nonneg (inv_nonneg.mpr hMpos.le) le_sup_right, by
        filter_upwards [Lp.coeFn_smul M⁻¹ (f ⊔ 0), Lp.coeFn_sup f 0, Lp.coeFn_zero ℝ 2 μ, hf]
          with x hsm hsup h0 hfx
        rw [hsm, Pi.smul_apply, hsup, Pi.sup_apply, h0, Pi.zero_apply, smul_eq_mul,
          inv_mul_le_iff₀ hMpos, mul_one]
        exact max_le (le_of_abs_le hfx) hMpos.le⟩
    have hn_mem : M⁻¹ • ((-f) ⊔ 0) ∈ unitIntervalSet μ :=
      ⟨lp_smul_nonneg (inv_nonneg.mpr hMpos.le) le_sup_right, by
        filter_upwards [Lp.coeFn_smul M⁻¹ ((-f) ⊔ 0), Lp.coeFn_sup (-f) 0, Lp.coeFn_neg f,
          Lp.coeFn_zero ℝ 2 μ, hf] with x hsm hsup hneg h0 hfx
        rw [hsm, Pi.smul_apply, hsup, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply,
          smul_eq_mul, inv_mul_le_iff₀ hMpos, mul_one]
        exact max_le (by linarith [(abs_le.mp hfx).1]) hMpos.le⟩
    obtain ⟨hp0, hp1⟩ := hmaps hp_mem
    obtain ⟨hn0, hn1⟩ := hmaps hn_mem
    set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := lam • a.resolvent hlam
    have hdecomp := (lp_pos_neg_decomp f).1
    have hlin : T f = M • T (M⁻¹ • (f ⊔ 0)) - M • T (M⁻¹ • ((-f) ⊔ 0)) := by
      rw [map_smul, map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul,
        one_smul, ← map_sub, ← hdecomp]
    change ∀ᵐ x ∂μ, |(T f) x| ≤ M
    rw [hlin]
    filter_upwards [Lp.coeFn_sub (M • T (M⁻¹ • (f ⊔ 0))) (M • T (M⁻¹ • ((-f) ⊔ 0))),
      Lp.coeFn_smul M (T (M⁻¹ • (f ⊔ 0))), Lp.coeFn_smul M (T (M⁻¹ • ((-f) ⊔ 0))),
      (Lp.coeFn_nonneg _).mpr hp0, hp1, (Lp.coeFn_nonneg _).mpr hn0, hn1]
      with x hsub' hsm1 hsm2 ha0 ha1 hb0 hb1
    rw [Pi.zero_apply] at ha0 hb0
    rw [hsub', Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end ClosedSymmetricForm

/-! ### Ouhabaz's semigroup domination criterion -/

section Domination

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `a.domain` is an **order ideal** of `b.domain` in `L^2(μ)` if `u ∈ a.domain` implies
`|u| ∈ b.domain`, and `0 ≤ u ≤ v` with `v ∈ a.domain` and `u ∈ b.domain` implies `u ∈ a.domain`. -/
def IsFormIdeal (a b : ClosedSymmetricForm (Lp ℝ 2 μ)) : Prop :=
  (∀ u : a.domain, |(u : Lp ℝ 2 μ)| ∈ b.domain) ∧
  (∀ u v : Lp ℝ 2 μ, 0 ≤ u → u ≤ v → v ∈ a.domain → u ∈ b.domain → u ∈ a.domain)

theorem isFormIdeal_def (a b : ClosedSymmetricForm (Lp ℝ 2 μ)) :
    IsFormIdeal a b ↔
      (∀ u : a.domain, |(u : Lp ℝ 2 μ)| ∈ b.domain) ∧
      (∀ u v : Lp ℝ 2 μ, 0 ≤ u → u ≤ v → v ∈ a.domain → u ∈ b.domain → u ∈ a.domain) := Iff.rfl

namespace ClosedSymmetricForm

/-- Equivalence between semigroup domination `0 ≤ S^a(t) ≤ S^b(t)` (`∀ t ≥ 0`) and resolvent
domination `0 ≤ R_λ^a ≤ R_λ^b` (`∀ λ > 0`) for forms with positive semigroups. -/
theorem resolvent_le_resolvent_iff_semigroup_le
    {a b : ClosedSymmetricForm (Lp ℝ 2 μ)}
    (ha : a.IsPositiveSemigroup) (hb : b.IsPositiveSemigroup) :
    (∀ (lam : ℝ) (hlam : 0 < lam) (f : Lp ℝ 2 μ), 0 ≤ f →
      a.resolvent hlam f ≤ b.resolvent hlam f) ↔
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → a.semigroup t f ≤ b.semigroup t f) := by
  let Sprod := TauCeti.Semigroups.ContractionSemigroup.prod a.semigroup b.semigroup
  let K : ConvexCone ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
    { carrier := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}
      smul_mem' := fun c hc _ ⟨h1, h2⟩ ↦ Set.mem_ofPred.mpr
        ⟨lp_smul_nonneg hc.le h1, by
          rw [← sub_nonneg, Prod.smul_snd, Prod.smul_fst, ← smul_sub]
          exact lp_smul_nonneg hc.le (sub_nonneg.mpr h2)⟩
      add_mem' := fun _ ⟨h1, h2⟩ _ ⟨g1, g2⟩ ↦
        Set.mem_ofPred.mpr ⟨add_nonneg h1 g1, add_le_add h2 g2⟩ }
  have hKc : IsClosed (K : Set (Lp ℝ 2 μ × Lp ℝ 2 μ)) := by
    change IsClosed ({p : Lp ℝ 2 μ × Lp ℝ 2 μ | 0 ≤ p.1} ∩ {p | p.1 ≤ p.2})
    exact (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 μ × Lp ℝ 2 μ ↦ (0 : Lp ℝ 2 μ))
      continuous_fst).inter (isClosed_le continuous_fst continuous_snd)
  have hcone := Sprod.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
    Sprod.hasGrowthBound hKc
  simp only [max_self] at hcone
  have hS_app (t : ℝ≥0) (p : Lp ℝ 2 μ × Lp ℝ 2 μ) :
      Sprod t p = (a.semigroup t p.1, b.semigroup t p.2) := by
    rw [TauCeti.Semigroups.ContractionSemigroup.prod_def, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply]
  have hS_iff : (∀ t : ℝ≥0, MapsTo (Sprod t) K K) ↔
      ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → a.semigroup t f ≤ b.semigroup t f := by
    refine ⟨fun h t f hf ↦ ?_, fun h t ⟨f₁, f₂⟩ ⟨hf₁, hf₁₂⟩ ↦ ?_⟩
    · have hm := h t (x := (f, f)) ⟨hf, le_rfl⟩
      rw [hS_app] at hm; exact hm.2
    · rw [hS_app]
      refine ⟨ha t f₁ hf₁, (h t f₁ hf₁).trans ?_⟩
      rw [← sub_nonneg, ← map_sub]; exact hb t (f₂ - f₁) (sub_nonneg.mpr hf₁₂)
  have hR_iff : (∀ mu : ℝ, 0 < mu →
      MapsTo (LinearPMap.resolvent Sprod.toStronglyContinuousSemigroup.generator mu) K K) ↔
      ∀ (lam : ℝ) (hlam : 0 < lam) (f : Lp ℝ 2 μ), 0 ≤ f →
        a.resolvent hlam f ≤ b.resolvent hlam f := by
    have hres_prod (lam : ℝ) (hlam : 0 < lam) (p : Lp ℝ 2 μ × Lp ℝ 2 μ) :
        LinearPMap.resolvent Sprod.toStronglyContinuousSemigroup.generator lam p =
          (a.resolvent hlam p.1, b.resolvent hlam p.2) := by
      have h1 := Sprod.generator_resolvent_eq hlam
      rw [h1]
      have hreal (t : ℝ) : Sprod.toStronglyContinuousSemigroup.realOperator t p =
          (a.semigroup.toStronglyContinuousSemigroup.realOperator t p.1,
           b.semigroup.toStronglyContinuousSemigroup.realOperator t p.2) := by
        rw [TauCeti.Semigroups.ContractionSemigroup.prod_toStronglyContinuousSemigroup,
          TauCeti.Semigroups.StronglyContinuousSemigroup.prod_realOperator_apply]
      have h2 : Sprod.resolvent lam hlam p =
          (a.semigroup.resolvent lam hlam p.1, b.semigroup.resolvent lam hlam p.2) := by
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [TauCeti.Semigroups.ContractionSemigroup.resolvent_apply,
            TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
          have hc := (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)).integral_comp_comm
            (Sprod.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
              Sprod.hasGrowthBound lam hlam p).integrable
          exact hc.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            change (ContinuousLinearMap.fst ℝ _ _) (Real.exp _ • _) = _
            rw [map_smul, hreal t]; rfl)
        · dsimp only
          rw [TauCeti.Semigroups.ContractionSemigroup.resolvent_apply,
            TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
          have hc := (ContinuousLinearMap.snd ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)).integral_comp_comm
            (Sprod.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
              Sprod.hasGrowthBound lam hlam p).integrable
          exact hc.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            change (ContinuousLinearMap.snd ℝ _ _) (Real.exp _ • _) = _
            rw [map_smul, hreal t]; rfl)
      rw [h2, a.semigroup_resolvent_eq hlam, b.semigroup_resolvent_eq hlam]
    refine ⟨fun h lam hlam f hf ↦ ?_, fun h lam hlam ⟨f₁, f₂⟩ ⟨hf₁, hf₁₂⟩ ↦ ?_⟩
    · have hm := h lam hlam (x := (f, f)) ⟨hf, le_rfl⟩
      rw [hres_prod lam hlam] at hm; exact hm.2
    · rw [hres_prod lam hlam]
      refine ⟨a.resolvent_nonneg_of_isPositiveSemigroup ha hlam hf₁, (h lam hlam f₁ hf₁).trans ?_⟩
      rw [← sub_nonneg, ← map_sub]
      exact b.resolvent_nonneg_of_isPositiveSemigroup hb hlam (sub_nonneg.mpr hf₁₂)
  exact hR_iff.symm.trans (hcone.symm.trans hS_iff)

/-- **Ouhabaz's domination criterion**: for two closed symmetric nonnegative forms `a, b` on
`L^2(μ)` whose associated semigroups are positive, `a.semigroup t f ≤ b.semigroup t f` for all
`t ≥ 0` and `0 ≤ f` holds iff `IsFormIdeal a b` and `b(u, v) ≤ a(u, v)` for all
`0 ≤ u, v ∈ a.domain`. -/
theorem semigroup_le_semigroup_iff {a b : ClosedSymmetricForm (Lp ℝ 2 μ)}
    (ha : a.IsPositiveSemigroup) (hb : b.IsPositiveSemigroup) :
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → a.semigroup t f ≤ b.semigroup t f) ↔
      IsFormIdeal a b ∧
        ∀ (u v : a.domain), 0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
          ∀ (hu : (u : Lp ℝ 2 μ) ∈ b.domain) (hv : (v : Lp ℝ 2 μ) ∈ b.domain),
            b.form ⟨u, hu⟩ ⟨v, hv⟩ ≤ a.form u v := by
  rw [← a.resolvent_le_resolvent_iff_semigroup_le ha hb]
  constructor
  · intro hR
    have hideal_a (u : a.domain) : |(u : Lp ℝ 2 μ)| ∈ b.domain := by
      obtain ⟨habs, _⟩ := (a.isPositiveSemigroup_iff_abs.mp ha) u
      set x : a.domain := ⟨|(u : Lp ℝ 2 μ)|, habs⟩
      have hx0 : 0 ≤ (x : Lp ℝ 2 μ) := abs_nonneg _
      refine b.mem_domain_of_bdd_resolvent_quotient ⟨a.form x x, fun lam hlam ↦ ?_⟩
      have hle : ⟪a.resolvent hlam x, (x : Lp ℝ 2 μ)⟫_ℝ ≤
          ⟪b.resolvent hlam x, (x : Lp ℝ 2 μ)⟫_ℝ := by
        rw [← sub_nonneg, ← inner_sub_left]
        exact l2_inner_nonneg_of_nonneg (sub_nonneg.mpr (hR lam hlam x hx0)) hx0
      have hquot := a.mul_inner_sub_smul_resolvent_le hlam x
      rw [inner_sub_left, real_inner_smul_left, mul_sub] at hquot ⊢
      have hlam_le := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle hlam.le) hlam.le
      change lam * ⟪(x : Lp ℝ 2 μ), (x : Lp ℝ 2 μ)⟫_ℝ -
        lam * (lam * ⟪b.resolvent hlam (x : Lp ℝ 2 μ), (x : Lp ℝ 2 μ)⟫_ℝ) ≤ a.form x x
      linarith
    have hideal_b : ∀ u v : Lp ℝ 2 μ, 0 ≤ u → u ≤ v → v ∈ a.domain → u ∈ b.domain →
        u ∈ a.domain := by
      intro u v hu0 huv hva hub
      have hv0 : 0 ≤ v := hu0.trans huv
      have hvb : v ∈ b.domain := by
        have h := hideal_a ⟨v, hva⟩; rwa [abs_of_nonneg hv0] at h
      refine a.mem_domain_of_bdd_resolvent_quotient
        ⟨b.form ⟨u, hub⟩ ⟨u, hub⟩ + a.form ⟨v, hva⟩ ⟨v, hva⟩, fun lam hlam ↦ ?_⟩
      set Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := b.resolvent hlam - a.resolvent hlam
      have hQ_pos (g : Lp ℝ 2 μ) (hg : 0 ≤ g) : 0 ≤ Q g := sub_nonneg.mpr (hR lam hlam g hg)
      have hQ_symm (f g : Lp ℝ 2 μ) : ⟪Q f, g⟫_ℝ = ⟪f, Q g⟫_ℝ := by
        simp only [Q, FunLike.coe_sub, Pi.sub_apply, inner_sub_left, inner_sub_right,
          b.resolvent_symm hlam, a.resolvent_symm hlam]
      have hQuv : ⟪Q u, u⟫_ℝ ≤ ⟪Q v, v⟫_ℝ := by
        have h1 : ⟪Q u, u⟫_ℝ ≤ ⟪Q u, v⟫_ℝ := by
          rw [← sub_nonneg, ← inner_sub_right]
          exact l2_inner_nonneg_of_nonneg (hQ_pos u hu0) (sub_nonneg.mpr huv)
        have h2 : ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ := hQ_symm u v
        have h3 : ⟪u, Q v⟫_ℝ ≤ ⟪Q v, v⟫_ℝ := by
          rw [real_inner_comm v (Q v), ← sub_nonneg, ← inner_sub_left]
          exact l2_inner_nonneg_of_nonneg (sub_nonneg.mpr huv) (hQ_pos v hv0)
        exact h1.trans (h2.trans_le h3)
      have hbu := b.mul_inner_sub_smul_resolvent_le hlam ⟨u, hub⟩
      have hav := a.mul_inner_sub_smul_resolvent_le hlam ⟨v, hva⟩
      have hbv_nn : 0 ≤ lam * ⟪v - lam • b.resolvent hlam v, v⟫_ℝ := by
        have hn : ‖lam • b.resolvent hlam v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]; exact b.mul_norm_resolvent_le hlam v
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
        have hcs := real_inner_le_norm (lam • b.resolvent hlam v) v
        have hsq : 0 ≤ ‖v‖ ^ 2 - ⟪lam • b.resolvent hlam v, v⟫_ℝ := by
          nlinarith [norm_nonneg v]
        exact mul_nonneg hlam.le hsq
      have hid (w : Lp ℝ 2 μ) :
          ⟪w - lam • a.resolvent hlam w, w⟫_ℝ =
            ⟪w - lam • b.resolvent hlam w, w⟫_ℝ + lam * ⟪Q w, w⟫_ℝ := by
        simp only [Q, FunLike.coe_sub, Pi.sub_apply, inner_sub_left,
          real_inner_smul_left]; ring
      rw [hid u]; rw [hid v] at hav
      have hlam2 : lam * (lam * ⟪Q u, u⟫_ℝ) ≤ lam * (lam * ⟪Q v, v⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQuv hlam.le) hlam.le
      linarith
    refine ⟨⟨hideal_a, hideal_b⟩, fun u v hu0 hv0 hub hvb ↦ ?_⟩
    have hta := a.tendsto_form_smul_resolvent u v
    have htb := b.tendsto_form_smul_resolvent ⟨u, hub⟩ ⟨v, hvb⟩
    refine le_of_tendsto_of_tendsto htb hta ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
    dsimp only
    split_ifs with h'; swap; · exact absurd hlam h'
    rw [b.form_smul_resolvent_eq h' (u : Lp ℝ 2 μ) ⟨v, hvb⟩,
      a.form_smul_resolvent_eq h' (u : Lp ℝ 2 μ) v]
    refine mul_le_mul_of_nonneg_left ?_ h'.le
    dsimp only
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hle : ⟪a.resolvent h' u, (v : Lp ℝ 2 μ)⟫_ℝ ≤ ⟪b.resolvent h' u, (v : Lp ℝ 2 μ)⟫_ℝ := by
      rw [← sub_nonneg, ← inner_sub_left]
      exact l2_inner_nonneg_of_nonneg (sub_nonneg.mpr (hR lam h' u hu0)) hv0
    have hm := mul_le_mul_of_nonneg_left hle h'.le
    linarith
  · rintro ⟨⟨hideal_a, hideal_b⟩, hform⟩ lam hlam f hf
    set u_a : a.domain := ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
    set w_b : b.domain := ⟨b.resolvent hlam f, b.resolvent_mem_domain hlam f⟩
    have hua_nn : 0 ≤ (u_a : Lp ℝ 2 μ) := a.resolvent_nonneg_of_isPositiveSemigroup ha hlam hf
    have hwb_nn : 0 ≤ (w_b : Lp ℝ 2 μ) := b.resolvent_nonneg_of_isPositiveSemigroup hb hlam hf
    have hua_b : (u_a : Lp ℝ 2 μ) ∈ b.domain := by
      have h := hideal_a u_a; rwa [abs_of_nonneg hua_nn] at h
    set diff : b.domain := ⟨u_a, hua_b⟩ - w_b
    obtain ⟨hφ_b, hψ_b, hφψ_le⟩ := (b.isPositiveSemigroup_iff_posPart.mp hb) diff
    set φ : Lp ℝ 2 μ := (diff : Lp ℝ 2 μ) ⊔ 0
    have hφ_le_ua : φ ≤ (u_a : Lp ℝ 2 μ) := sup_le (sub_le_self _ hwb_nn) hua_nn
    have hφ_a : φ ∈ a.domain := hideal_b φ u_a le_sup_right hφ_le_ua u_a.2 hφ_b
    have hvar_a := a.form_resolvent_add_smul_inner hlam f ⟨φ, hφ_a⟩
    have hvar_b := b.form_resolvent_add_smul_inner hlam f ⟨φ, hφ_b⟩
    have hba_le : b.form ⟨u_a, hua_b⟩ ⟨φ, hφ_b⟩ ≤ a.form u_a ⟨φ, hφ_a⟩ :=
      hform u_a ⟨φ, hφ_a⟩ hua_nn le_sup_right hua_b hφ_b
    have hsub_le : b.form diff ⟨φ, hφ_b⟩ + lam * ⟪(diff : Lp ℝ 2 μ), φ⟫_ℝ ≤ 0 := by
      change b.form (⟨u_a, hua_b⟩ - w_b) ⟨φ, hφ_b⟩ + _ ≤ 0
      rw [map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left]; linarith
    obtain ⟨hdecomp, _⟩ := lp_pos_neg_decomp (diff : Lp ℝ 2 μ)
    set ψ_dom : b.domain := ⟨(-(diff : Lp ℝ 2 μ)) ⊔ 0, hψ_b⟩
    have hdiff_eq : diff = ⟨φ, hφ_b⟩ - ψ_dom := Subtype.ext hdecomp
    have hb_nn : 0 ≤ b.form diff ⟨φ, hφ_b⟩ := by
      rw [hdiff_eq, map_sub, LinearMap.sub_apply, b.symm ψ_dom ⟨φ, hφ_b⟩]
      linarith [b.nonneg ⟨φ, hφ_b⟩]
    have hinner_orth : ⟪(ψ_dom : Lp ℝ 2 μ), φ⟫_ℝ = 0 := by
      rw [l2_inner_eq_integral]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_sup (-(diff : Lp ℝ 2 μ)) 0, Lp.coeFn_sup (diff : Lp ℝ 2 μ) 0,
        Lp.coeFn_neg (diff : Lp ℝ 2 μ), Lp.coeFn_zero ℝ 2 μ] with x h1 h2 hneg h0
      change ((-(diff : Lp ℝ 2 μ)) ⊔ 0) x * ((diff : Lp ℝ 2 μ) ⊔ 0) x = 0
      rw [h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
      rcases le_or_gt ((diff : Lp ℝ 2 μ) x) 0 with hle | hgt
      · rw [max_eq_right hle, mul_zero]
      · rw [max_eq_right (neg_nonpos.mpr hgt.le), zero_mul]
    have hinner_eq : ⟪(diff : Lp ℝ 2 μ), φ⟫_ℝ = ‖φ‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [inner_sub_left, hinner_orth, sub_zero, real_inner_self_eq_norm_sq]
    rw [hinner_eq] at hsub_le
    have hnorm0 : ‖φ‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hlam
    have hφ0 : φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
    have hle_diff : (diff : Lp ℝ 2 μ) ≤ 0 := by
      have hle : (diff : Lp ℝ 2 μ) ≤ φ := le_sup_left; rwa [hφ0] at hle
    exact sub_nonpos.mp hle_diff

end ClosedSymmetricForm

end Domination

/-! ### Concrete Dirichlet-form and domination witnesses -/

section Witnesses

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Every element of `H` belongs to `(zeroSymmetricForm H).domain`. -/
theorem mem_zeroSymmetricForm_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : x ∈ (zeroSymmetricForm H).domain := by
  rw [zeroSymmetricForm_domain]; trivial

/-- Every element of `H` belongs to `(innerProductSymmetricForm H).domain`. -/
theorem mem_innerProductSymmetricForm_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    x ∈ (innerProductSymmetricForm H).domain := by
  rw [innerProductSymmetricForm_domain]; trivial

/-- The zero symmetric form on `L^2(μ)` is a Dirichlet form (hence sub-Markovian). -/
theorem isDirichletForm_zeroSymmetricForm :
    (zeroSymmetricForm (Lp ℝ 2 μ)).IsDirichletForm :=
  ⟨fun _ ↦ ⟨mem_zeroSymmetricForm_domain _, by simp⟩,
   fun _ _ ↦ ⟨mem_zeroSymmetricForm_domain _, by simp⟩⟩

/-- The ambient inner-product symmetric form on `L^2(μ)` is a Dirichlet form (hence
sub-Markovian). -/
theorem isDirichletForm_innerProductSymmetricForm :
    (innerProductSymmetricForm (Lp ℝ 2 μ)).IsDirichletForm := by
  refine ⟨fun u ↦ ⟨mem_innerProductSymmetricForm_domain _, ?_⟩,
    fun u hu ↦ ⟨mem_innerProductSymmetricForm_domain _, ?_⟩⟩
  · simp only [innerProductSymmetricForm_apply, real_inner_self_eq_norm_sq]
    rw [lp_norm_abs (u : Lp ℝ 2 μ)]
  · simp only [innerProductSymmetricForm_apply, real_inner_self_eq_norm_sq]
    have hle : ‖lpUnitCap (u : Lp ℝ 2 μ)‖ ≤ ‖(u : Lp ℝ 2 μ)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [coeFn_lpUnitCap (u : Lp ℝ 2 μ), (Lp.coeFn_nonneg _).mpr hu] with x hc hx0
      rw [Pi.zero_apply] at hx0
      rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min hx0 zero_le_one),
        abs_of_nonneg hx0]
      exact min_le_left _ _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- By Ouhabaz's domination criterion, the semigroup `e^{-t}` of `innerProductSymmetricForm` on
`L^2(μ)` is dominated by the identity semigroup of `zeroSymmetricForm`. -/
theorem semigroup_innerProduct_le_zeroSymmetricForm (t : ℝ≥0) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    (innerProductSymmetricForm (Lp ℝ 2 μ)).semigroup t f ≤
      (zeroSymmetricForm (Lp ℝ 2 μ)).semigroup t f := by
  have ha := ((innerProductSymmetricForm (Lp ℝ 2 μ)).isSubMarkovian_iff_isDirichletForm.mpr
    (isDirichletForm_innerProductSymmetricForm μ)).1
  have hb := ((zeroSymmetricForm (Lp ℝ 2 μ)).isSubMarkovian_iff_isDirichletForm.mpr
    (isDirichletForm_zeroSymmetricForm μ)).1
  refine ((ClosedSymmetricForm.semigroup_le_semigroup_iff ha hb).mpr
    ⟨⟨fun _ ↦ mem_zeroSymmetricForm_domain _,
      fun _ _ _ _ _ _ ↦ mem_innerProductSymmetricForm_domain _⟩,
     fun u v hu0 hv0 _ _ ↦ ?_⟩) t f hf
  simp only [zeroSymmetricForm_apply, innerProductSymmetricForm_apply]
  exact l2_inner_nonneg_of_nonneg hu0 hv0

end Witnesses

end Analysis

end
