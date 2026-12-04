module

public import PaperLib.NumericalAnalysis.WeakGalerkin.LocalPoly
public import PaperLib.NumericalAnalysis.WeakGalerkin.Mesh
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cellwise Higher-Order Sobolev Spaces, Seminorms, and Polynomial Inverse Bounds

Foundational tools for higher-order Sobolev spaces $W^{m,p}(\Omega)$ and $W^{m,2}(K)$ on
polytopal cells `K` of a Weak Galerkin partition (`WeakGalerkin.PolytopalPartition`):

1. **Order-lowering maps and Sobolev seminorms**: `wkpLowerTo`
   ($W^{m,p}(\Omega) \to W^{j,p}(\Omega)$ for `j ≤ m`), `wkpSeminorm`, algebraic and restriction
   monotonicity properties, and cellwise $L^2$-seminorm additivity (`sum_cell_wkpSeminorm_sq_eq`).
2. **Smooth polynomial injection into $W^{m,2}(K)$ and inverse bounds**: `polyToCellWkp`,
   compatibility with `wkpLowerTo` and `polyToCellLp`, vanishing of the $m$-th seminorm on
   polynomials of degree `< m` (`wkpSeminorm_polyToCellWkp_eq_zero`), and uniform scaled $L^2$
   iterated-gradient polynomial inverse bounds (`exists_poly_iterated_grad_l2_inverse_const`).

## Main declarations

* `WeakGalerkin.wkpLowerTo`, `WeakGalerkin.wkpLowerTo_self`, `WeakGalerkin.wkpLowerTo_lt`,
  `WeakGalerkin.value_wkpLowerTo`, `WeakGalerkin.wkpLowerTo_zero`,
  `WeakGalerkin.wkpLowerTo_one_eq_firstOrder`, `WeakGalerkin.wkpLowerTo_trans`,
  `WeakGalerkin.wkpLowerTo_add`, `WeakGalerkin.wkpLowerTo_smul`, `WeakGalerkin.wkpLowerTo_sub`,
  `WeakGalerkin.wkpLowerTo_restrictL`
* `WeakGalerkin.wkpSeminorm`, `WeakGalerkin.wkpSeminorm_zero`, `WeakGalerkin.wkpSeminorm_one`,
  `WeakGalerkin.wkpSeminorm_succ`, `WeakGalerkin.wkpSeminorm_nonneg`,
  `WeakGalerkin.wkpSeminorm_add_le`, `WeakGalerkin.wkpSeminorm_smul`,
  `WeakGalerkin.wkpSeminorm_sub_le`, `WeakGalerkin.wkpSeminorm_restrictL_le`,
  `WeakGalerkin.sum_cell_wkpSeminorm_sq_eq`
* `WeakGalerkin.polyToCellWkp`, `WeakGalerkin.value_polyToCellWkp_ae`,
  `WeakGalerkin.value_polyToCellWkp_eq_polyToCellLp`, `WeakGalerkin.wkpLowerTo_polyToCellWkp`,
  `WeakGalerkin.polyToCellWkp_mono`, `WeakGalerkin.wkpSeminorm_polyToCellWkp_eq_zero`,
  `WeakGalerkin.exists_poly_iterated_grad_l2_inverse_const`

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace WeakGalerkin

/-! ### 1. Order-Lowering Maps and Sobolev Seminorms -/

section WkpSeminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Iterated order-lowering map `W^{m,p}(\Omega) \to W^{j,p}(\Omega)` for `j ≤ m`. -/
def wkpLowerTo : ∀ {m j : ℕ}, j ≤ m → Wkp mu Omega p m → Wkp mu Omega p j
  | 0, j, hjm, u => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
    exact u
  | m + 1, j, hjm, u =>
    if h : j = m + 1 then h ▸ u
    else wkpLowerTo (Nat.lt_succ_iff.mp (lt_of_le_of_ne hjm h)) (Wkp.lowerOrder m u)

@[simp] theorem wkpLowerTo_self {m : ℕ} (h : m ≤ m) (u : Wkp mu Omega p m) :
    wkpLowerTo h u = u := by
  cases m with
  | zero => rfl
  | succ m => simp [wkpLowerTo]

@[simp] theorem wkpLowerTo_lt {m j : ℕ} (hjm : j < m + 1) (u : Wkp mu Omega p (m + 1)) :
    wkpLowerTo (Nat.le_of_lt hjm) u =
      wkpLowerTo (Nat.lt_succ_iff.mp hjm) (Wkp.lowerOrder m u) := by
  simp [wkpLowerTo, Nat.ne_of_lt hjm]

@[simp] theorem value_wkpLowerTo : ∀ {m j : ℕ} (hjm : j ≤ m) (u : Wkp mu Omega p m),
    Wkp.value j (wkpLowerTo hjm u) = Wkp.value m u
  | 0, j, hjm, u => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; rfl
  | m + 1, j, hjm, u => by
    by_cases h : j = m + 1
    · subst h; simp
    · rw [wkpLowerTo_lt (lt_of_le_of_ne hjm h), value_wkpLowerTo, Wkp.value_succ]

theorem wkpLowerTo_zero {m : ℕ} (h : 0 ≤ m) (u : Wkp mu Omega p m) :
    wkpLowerTo h u = Wkp.value m u := by
  rw [← Wkp.value_zero (wkpLowerTo h u), value_wkpLowerTo]

theorem wkpLowerTo_one_eq_firstOrder :
    ∀ {m : ℕ} (h : 1 ≤ m + 1) (u : Wkp mu Omega p (m + 1)),
      wkpLowerTo h u = Wkp.firstOrder m u
  | 0, h, u => by rw [wkpLowerTo_self, Wkp.firstOrder_zero]
  | m + 1, h, u => by
    rw [wkpLowerTo_lt (by omega : 1 < m + 2), wkpLowerTo_one_eq_firstOrder, Wkp.firstOrder_succ]

theorem wkpLowerTo_trans {m k j : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (u : Wkp mu Omega p m) :
    wkpLowerTo hjk (wkpLowerTo hkm u) = wkpLowerTo (hjk.trans hkm) u :=
  Wkp.ext j (by simp [value_wkpLowerTo])

@[simp] theorem wkpLowerTo_add {m j : ℕ} (hjm : j ≤ m) (u v : Wkp mu Omega p m) :
    wkpLowerTo hjm (u + v) = wkpLowerTo hjm u + wkpLowerTo hjm v :=
  Wkp.ext j (by simp [value_wkpLowerTo, Wkp.value_add])

@[simp] theorem wkpLowerTo_smul {m j : ℕ} (hjm : j ≤ m) (c : ℝ) (u : Wkp mu Omega p m) :
    wkpLowerTo hjm (c • u) = c • wkpLowerTo hjm u :=
  Wkp.ext j (by simp [value_wkpLowerTo, Wkp.value_smul])

@[simp] theorem wkpLowerTo_sub {m j : ℕ} (hjm : j ≤ m) (u v : Wkp mu Omega p m) :
    wkpLowerTo hjm (u - v) = wkpLowerTo hjm u - wkpLowerTo hjm v := by
  rw [sub_eq_add_neg, wkpLowerTo_add, ← neg_one_smul ℝ v, wkpLowerTo_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem wkpLowerTo_restrictL {U : Opens E} (hU : U ≤ Omega) :
    ∀ {m j : ℕ} (hjm : j ≤ m) (u : Wkp mu Omega p m),
      Wkp.restrictL hU j (wkpLowerTo hjm u) = wkpLowerTo hjm (Wkp.restrictL hU m u)
  | 0, j, hjm, u => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; rfl
  | m + 1, j, hjm, u => by
    by_cases h : j = m + 1
    · subst h; simp
    · rw [wkpLowerTo_lt (lt_of_le_of_ne hjm h), wkpLowerTo_lt (lt_of_le_of_ne hjm h),
        wkpLowerTo_restrictL hU, Wkp.lowerOrder_restrictL]

/-- The $m$-th Sobolev seminorm `|u|_{W^{m,p}(\Omega)}` (`‖u‖_{L^p}` for `m = 0` and
`‖D^m u‖_{L^p}` for `m ≥ 1`). -/
@[expose] def wkpSeminorm : ∀ (m : ℕ), Wkp mu Omega p m → ℝ
  | 0, u => ‖Wkp.value 0 u‖
  | m + 1, u => ‖Wkp.iteratedGradient m u‖

@[simp] theorem wkpSeminorm_zero (u : Wkp mu Omega p 0) :
    wkpSeminorm 0 u = ‖Wkp.value 0 u‖ := rfl

theorem wkpSeminorm_one (u : Wkp mu Omega p 1) :
    wkpSeminorm 1 u = ‖W1p.gradient u‖ := by
  simp [wkpSeminorm, Wkp.iteratedGradient_zero]

@[simp] theorem wkpSeminorm_succ (m : ℕ) (u : Wkp mu Omega p (m + 1)) :
    wkpSeminorm (m + 1) u = ‖Wkp.iteratedGradient m u‖ := rfl

theorem wkpSeminorm_nonneg (m : ℕ) (u : Wkp mu Omega p m) : 0 ≤ wkpSeminorm m u := by
  cases m <;> exact norm_nonneg _

theorem wkpSeminorm_add_le (m : ℕ) (u v : Wkp mu Omega p m) :
    wkpSeminorm m (u + v) ≤ wkpSeminorm m u + wkpSeminorm m v := by
  cases m with
  | zero =>
    simp only [wkpSeminorm_zero, ← Wkp.valueL_apply, map_add]
    exact norm_add_le _ _
  | succ m =>
    simp only [wkpSeminorm_succ, ← Wkp.iteratedGradientL_apply, map_add]
    exact norm_add_le _ _

theorem wkpSeminorm_smul (m : ℕ) (c : ℝ) (u : Wkp mu Omega p m) :
    wkpSeminorm m (c • u) = |c| * wkpSeminorm m u := by
  cases m with
  | zero =>
    simp only [wkpSeminorm_zero, ← Wkp.valueL_apply, map_smul, norm_smul, Real.norm_eq_abs]
  | succ m =>
    simp only [wkpSeminorm_succ, ← Wkp.iteratedGradientL_apply, map_smul, norm_smul,
      Real.norm_eq_abs]

theorem wkpSeminorm_sub_le (m : ℕ) (u v : Wkp mu Omega p m) :
    wkpSeminorm m (u - v) ≤ wkpSeminorm m u + wkpSeminorm m v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact (wkpSeminorm_add_le m u _).trans_eq (by rw [wkpSeminorm_smul, abs_neg, abs_one, one_mul])

theorem wkpSeminorm_restrictL_le {U : Opens E} (hU : U ≤ Omega) (m : ℕ) (u : Wkp mu Omega p m) :
    wkpSeminorm m (Wkp.restrictL hU m u) ≤ wkpSeminorm m u := by
  cases m with
  | zero =>
    simp only [wkpSeminorm_zero, Lp.norm_def]
    rw [eLpNorm_congr_ae (Wkp.value_restrictL_ae hU 0 u)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.2 hU)))
  | succ m =>
    simp only [wkpSeminorm_succ, Lp.norm_def]
    rw [eLpNorm_congr_ae (Wkp.iteratedGradient_restrictL_ae hU m u)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.2 hU)))

end WkpSeminorm

private lemma lp2_norm_sq_eq_setIntegral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {S : Set E}
    (f : Lp F 2 (μ.restrict S)) : ‖f‖ ^ 2 = ∫ x in S, ‖f x‖ ^ 2 ∂μ := by
  let g : Lp ℝ 2 (μ.restrict S) := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  have hg_norm : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp, eLpNorm_norm]
    exact Lp.aestronglyMeasurable f
  rw [← hg_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (norm_nonneg _)]

/-- Cellwise additivity of squared $W^{m,2}$ seminorms over a `PolytopalPartition`. -/
theorem sum_cell_wkpSeminorm_sq_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (m : ℕ) (u : Wkp volume Ω 2 m) :
    ∑ K : T.Cell, wkpSeminorm m (Wkp.restrictL (T.cell_le K) m u) ^ 2 =
      wkpSeminorm m u ^ 2 := by
  cases m with
  | zero =>
    simp only [wkpSeminorm_zero, lp2_norm_sq_eq_setIntegral]
    have hcell : ∀ K : T.Cell,
        ∫ x in (T.cell K : Set _), ‖Wkp.value 0 (Wkp.restrictL (T.cell_le K) 0 u) x‖ ^ 2 =
          ∫ x in (T.cell K : Set _), ‖Wkp.value 0 u x‖ ^ 2 := fun K ↦ by
      refine integral_congr_ae ?_
      filter_upwards [Wkp.value_restrictL_ae (T.cell_le K) 0 u] with x hx; rw [hx]
    simp_rw [hcell]
    exact (T.sum_setIntegral_cell_eq (Lp.memLp (Wkp.value 0 u)).norm.integrable_sq).symm
  | succ m =>
    simp only [wkpSeminorm_succ, lp2_norm_sq_eq_setIntegral]
    have hcell : ∀ K : T.Cell,
        ∫ x in (T.cell K : Set _),
          ‖Wkp.iteratedGradient m (Wkp.restrictL (T.cell_le K) (m + 1) u) x‖ ^ 2 =
          ∫ x in (T.cell K : Set _), ‖Wkp.iteratedGradient m u x‖ ^ 2 := fun K ↦ by
      refine integral_congr_ae ?_
      filter_upwards [Wkp.iteratedGradient_restrictL_ae (T.cell_le K) m u] with x hx; rw [hx]
    simp_rw [hcell]
    exact (T.sum_setIntegral_cell_eq
      (Lp.memLp (Wkp.iteratedGradient m u)).norm.integrable_sq).symm

/-! ### 2. Smooth Polynomial Injection into $W^{m,2}(K)$ and Iterated Inverse Bounds -/

section PolyCellWkp

variable {d : ℕ}

private lemma exists_poly_wkp (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} (m : ℕ) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∃ u : Wkp volume K 2 m,
      (Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))] q :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((contDiff_of_mem_polyFunSubmodule hq).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    hKbdd.isCompact_closure subset_closure (subset_univ _)

/-- Canonical linear embedding of `Module.polyFunSubmodule` into `Wkp volume K 2 m` on a bounded
open cell `K`. -/
def polyToCellWkp (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k m : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ] Wkp volume K 2 m where
  toFun q := (exists_poly_wkp K hKbdd m q.2).choose
  map_add' q₁ q₂ := by
    refine Wkp.ext m (Lp.ext ?_)
    filter_upwards [(exists_poly_wkp K hKbdd m (q₁ + q₂).2).choose_spec,
      EventuallyEq.of_eq (congrArg (⇑) (Wkp.value_add m
        (exists_poly_wkp K hKbdd m q₁.2).choose (exists_poly_wkp K hKbdd m q₂.2).choose)),
      Lp.coeFn_add (Wkp.value m (exists_poly_wkp K hKbdd m q₁.2).choose)
        (Wkp.value m (exists_poly_wkp K hKbdd m q₂.2).choose),
      (exists_poly_wkp K hKbdd m q₁.2).choose_spec,
      (exists_poly_wkp K hKbdd m q₂.2).choose_spec] with x h12 hv hadd h1 h2
    rw [h12, hv, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c q := by
    refine Wkp.ext m (Lp.ext ?_)
    filter_upwards [(exists_poly_wkp K hKbdd m (c • q).2).choose_spec,
      EventuallyEq.of_eq (congrArg (⇑)
        (Wkp.value_smul m c (exists_poly_wkp K hKbdd m q.2).choose)),
      Lp.coeFn_smul c (Wkp.value m (exists_poly_wkp K hKbdd m q.2).choose),
      (exists_poly_wkp K hKbdd m q.2).choose_spec] with x hc hv hsm h1
    rw [hc, RingHom.id_apply, hv, hsm, Pi.smul_apply, smul_eq_mul, h1]; rfl

theorem value_polyToCellWkp_ae (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k m : ℕ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (Wkp.value m (polyToCellWkp K hKbdd k m q) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))] q.1 := by
  dsimp only [polyToCellWkp, LinearMap.coe_mk, AddHom.coe_mk]
  exact (exists_poly_wkp K hKbdd m q.2).choose_spec

theorem value_polyToCellWkp_eq_polyToCellLp (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k m : ℕ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    Wkp.value m (polyToCellWkp K hKbdd k m q) = polyToCellLp K hKbdd k q :=
  Lp.ext ((value_polyToCellWkp_ae K hKbdd k m q).trans
    (coeFn_polyToCellLp_ae K hKbdd k q).symm)

@[simp] theorem wkpLowerTo_polyToCellWkp (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {m j : ℕ} (hjm : j ≤ m) (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    wkpLowerTo hjm (polyToCellWkp K hKbdd k m q) = polyToCellWkp K hKbdd k j q :=
  Wkp.ext j (by
    rw [value_wkpLowerTo, value_polyToCellWkp_eq_polyToCellLp, value_polyToCellWkp_eq_polyToCellLp])

theorem polyToCellWkp_mono (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (m : ℕ) (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k₁) :
    polyToCellWkp K hKbdd k₁ m q =
      polyToCellWkp K hKbdd k₂ m ⟨q.1, Module.polyFunSubmodule_mono hk q.2⟩ :=
  Wkp.ext m (Lp.ext ((value_polyToCellWkp_ae K hKbdd k₁ m q).trans
    (value_polyToCellWkp_ae K hKbdd k₂ m ⟨q.1, Module.polyFunSubmodule_mono hk q.2⟩).symm))

private lemma iteratedFDeriv_apply_fderiv_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (m : Fin s → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y w) x m = iteratedFDeriv ℝ s (fderiv ℝ f) x m w := by
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hL := L.iteratedFDeriv_comp_left (x := x)
    ((hf.fderiv_right
      (WithTop.coe_le_coe.2 le_top : ((s + 1 : ℕ) : WithTop ℕ∞) ≤ _)).contDiffAt)
    le_rfl
  exact congrArg (fun M ↦ M m) hL

private lemma iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule :
    ∀ {k m : ℕ}, k < m → ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ},
      q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      iteratedFDeriv ℝ m q = 0
  | 0, m, hm, q, hq => by
    obtain ⟨c, rfl⟩ := mem_polyFunSubmodule_zero_iff.mp hq
    exact iteratedFDeriv_const_of_ne (by omega : m ≠ 0) c
  | k + 1, m, hm, q, hq => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    ext x v
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_apply_fderiv_eq (contDiff_of_mem_polyFunSubmodule hq) n x
        (Fin.init v) (v (Fin.last n))]
    have hd_mem : (fun y ↦ fderiv ℝ q y (v (Fin.last n))) ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
      simpa only [polyFunSubmodulePred_succ] using
        fderiv_apply_mem_polyFunSubmodulePred hq (v (Fin.last n))
    rw [iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule (by omega : k < n) hd_mem]; rfl

/-- The $m$-th Sobolev seminorm vanishes on polynomials of total degree strictly less than `m`. -/
theorem wkpSeminorm_polyToCellWkp_eq_zero (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    wkpSeminorm m (polyToCellWkp K hKbdd k m q) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [wkpSeminorm_succ, Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn n _
    ((contDiff_of_mem_polyFunSubmodule q.2).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (value_polyToCellWkp_ae K hKbdd k (n + 1) q),
    iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule hkm q.2]
  simp [lpNorm]

private lemma norm_iteratedFDeriv_succ_le_sum {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ (s + 1) f x‖ ≤
      ∑ i : Fin d, ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  rw [iteratedFDeriv_succ_apply_right]
  have hv_last : v (Fin.last s) =
      ∑ i : Fin d, (v (Fin.last s) i) • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : iteratedFDeriv ℝ s (fderiv ℝ f) x (Fin.init v) (v (Fin.last s)) =
      ∑ i : Fin d, (v (Fin.last s) i) *
        iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v) := by
    conv_lhs => rw [hv_last]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, iteratedFDeriv_apply_fderiv_eq hf s x (Fin.init v)]
  rw [hlin, Fin.prod_univ_castSucc (fun j ↦ ‖v j‖)]
  have hterm_le : ∀ i : Fin d,
      ‖(v (Fin.last s) i) *
          iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v)‖ ≤
        ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ *
          (∏ j : Fin s, ‖v j.castSucc‖) * ‖v (Fin.last s)‖ := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hcoord : |v (Fin.last s) i| ≤ ‖v (Fin.last s)‖ := PiLp.norm_apply_le (v (Fin.last s)) i
    have hinit :
        ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v)‖ ≤
        ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ *
          ∏ j : Fin s, ‖v j.castSucc‖ :=
      (iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x).le_opNorm
        (Fin.init v)
    calc |v (Fin.last s) i| *
          ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v)‖
        ≤ ‖v (Fin.last s)‖ *
            (‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ *
              ∏ j : Fin s, ‖v j.castSucc‖) :=
          mul_le_mul hcoord hinit (norm_nonneg _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ *
            (∏ j : Fin s, ‖v j.castSucc‖) * ‖v (Fin.last s)‖ := by ring
  calc ‖∑ i : Fin d, (v (Fin.last s) i) *
        iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v)‖
      ≤ ∑ i : Fin d, ‖(v (Fin.last s) i) *
          iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (Fin.init v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ *
          (∏ j : Fin s, ‖v j.castSucc‖) * ‖v (Fin.last s)‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (∑ i : Fin d,
          ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x‖) *
          ((∏ j : Fin s, ‖v j.castSucc‖) * ‖v (Fin.last s)‖) := by
        simp_rw [← Finset.sum_mul, mul_assoc]

private lemma memLp_and_eLpNorm_sum_le {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ ∧
      eLpNorm (fun x ↦ ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hle⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hfa.add hfs, (eLpNorm_add_le (by norm_num)).trans (add_le_add_right hle _)⟩

/-- **Uniform scaled $L^2$ iterated-gradient polynomial inverse inequality**: on bounded open
cells `K` satisfying `ball x₀ (ρ₀ * h_K) ⊆ K ⊆ closedBall x₀ h_K`, the $W^{s,2}(K)$ seminorm
of any degree-`≤ k` polynomial is bounded by `C_inv * h_K⁻¹ ^ s` times its $L^2(K)$ norm, with
`C_inv > 0` depending only on `d`, `k`, `s`, and `ρ₀`. -/
theorem exists_poly_iterated_grad_l2_inverse_const (d k s : ℕ) (hd : 0 < d) (ρ₀ : ℝ)
    (hρ₀ : 0 < ρ₀) :
    ∃ C_inv > 0, ∀ (K : Opens (EuclideanSpace ℝ (Fin d)))
      (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d))))
      (x₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ}, 0 < h_K →
      Metric.ball x₀ (ρ₀ * h_K) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) →
      (K : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x₀ h_K →
      ∀ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        wkpSeminorm s (polyToCellWkp K hKbdd k s q) ≤
          C_inv * h_K⁻¹ ^ s * ‖polyToCellLp K hKbdd k q‖ := by
  induction s with
  | zero =>
    refine ⟨1, zero_lt_one, fun K hKbdd _ _ _ _ _ q ↦ ?_⟩
    rw [wkpSeminorm_zero, value_polyToCellWkp_eq_polyToCellLp]; simp
  | succ s ih =>
    obtain ⟨C_s, hCs_pos, hCs⟩ := ih
    obtain ⟨C_1, hC1_pos, hC1⟩ := exists_poly_grad_l2_inverse_const d k ρ₀ hρ₀
    refine ⟨(d : ℝ) * C_s * C_1 + 1, by positivity,
      fun K hKbdd x₀ h_K hhK hball hsub q ↦ ?_⟩
    let μK := volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))
    have _ : IsFiniteMeasure μK := isFiniteMeasure_restrict.mpr hKbdd.measure_lt_top.ne
    have hmem_lp : ∀ (r : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ),
        p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
        MemLp (iteratedFDeriv ℝ r p) 2 μK := fun r p hp ↦ by
      have hcont := ((contDiff_of_mem_polyFunSubmodule hp).of_le
        (WithTop.coe_le_coe.2 le_top)).continuous_iteratedFDeriv (n := r) le_rfl
      obtain ⟨M, hM⟩ := hKbdd.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
      refine MemLp.of_bound
        (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M ?_
      filter_upwards [ae_restrict_mem K.isOpen.measurableSet] with x hx
      exact hM x (subset_closure hx)
    rw [wkpSeminorm_succ, Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn s _
      ((contDiff_of_mem_polyFunSubmodule q.2).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
      (value_polyToCellWkp_ae K hKbdd k (s + 1) q)]
    let dq : Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := fun i ↦
      ⟨fun y ↦ fderiv ℝ q.1 y (EuclideanSpace.single i 1),
       fderiv_apply_mem_polyFunSubmodule q.2 _⟩
    have hsum_mem := memLp_and_eLpNorm_sum_le Finset.univ
      (fun i x ↦ ‖iteratedFDeriv ℝ s (dq i).1 x‖)
      (fun i _ ↦ (hmem_lp s (dq i).1 (dq i).2).norm)
    have hpt : lpNorm (iteratedFDeriv ℝ (s + 1) q.1) 2 μK ≤
        lpNorm (fun x ↦ ∑ i : Fin d, ‖iteratedFDeriv ℝ s (dq i).1 x‖) 2 μK :=
      lpNorm_mono_real hsum_mem.1
        (norm_iteratedFDeriv_succ_le_sum (contDiff_of_mem_polyFunSubmodule q.2) s)
    have hsum_le : lpNorm (fun x ↦ ∑ i : Fin d, ‖iteratedFDeriv ℝ s (dq i).1 x‖) 2 μK ≤
        ∑ i : Fin d, lpNorm (iteratedFDeriv ℝ s (dq i).1) 2 μK := by
      rw [← toReal_eLpNorm]
      have h2 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.2 fun i _ ↦ (hmem_lp s (dq i).1 (dq i).2).norm.eLpNorm_ne_top)
        hsum_mem.2
      rw [ENNReal.toReal_sum fun i _ ↦ (hmem_lp s (dq i).1 (dq i).2).norm.eLpNorm_ne_top] at h2
      refine h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [toReal_eLpNorm, lpNorm_norm (hmem_lp s (dq i).1 (dq i).2).aestronglyMeasurable]
    have hterm : ∀ i : Fin d,
        lpNorm (iteratedFDeriv ℝ s (dq i).1) 2 μK ≤
          C_s * C_1 * h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ := fun i ↦ by
      have hs_eq : wkpSeminorm s (polyToCellWkp K hKbdd k s (dq i)) =
          lpNorm (iteratedFDeriv ℝ s (dq i).1) 2 μK := by
        cases s with
        | zero =>
          rw [wkpSeminorm_zero, value_polyToCellWkp_eq_polyToCellLp, Lp.norm_def, lpNorm]
          congr 1
          refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
            (hmem_lp 0 (dq i).1 (dq i).2).aestronglyMeasurable ?_
          filter_upwards [coeFn_polyToCellLp_ae K hKbdd k (dq i)] with x hx
          rw [hx, norm_iteratedFDeriv_zero]
        | succ s' =>
          rw [wkpSeminorm_succ, Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn s' _
            ((contDiff_of_mem_polyFunSubmodule (dq i).2).of_le
              (WithTop.coe_le_coe.2 le_top)).contDiffOn
            (value_polyToCellWkp_ae K hKbdd k (s' + 1) (dq i))]
      have h1_i : ‖polyToCellLp K hKbdd k (dq i)‖ ≤
          C_1 * h_K⁻¹ * ‖polyToCellLp K hKbdd k q‖ := by
        have h_inv1 := hC1 K x₀ hhK hball hsub q.1 q.2
        have hle1 : ‖polyToCellLp K hKbdd k (dq i)‖ ≤
            (∫ x in (K : Set _), ‖fderiv ℝ q.1 x‖ ^ 2).sqrt := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_polyToCellLp]
          refine Real.sqrt_le_sqrt (setIntegral_mono_on
            (memLp_of_mem_polyFunSubmodule K.isOpen.measurableSet hKbdd hKbdd.measure_lt_top.ne
              (dq i).2).integrable_sq
            ((contDiff_of_mem_polyFunSubmodule q.2).continuous_fderiv
              (by simp : (∞ : WithTop ℕ∞) ≠ 0)
              |>.norm.pow 2 |>.continuousOn.integrableOn_compact hKbdd.isCompact_closure
              |>.mono_set subset_closure)
            K.isOpen.measurableSet fun x _ ↦ ?_)
          have hnorm : |fderiv ℝ q.1 x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ q.1 x‖ := by
            have h := (fderiv ℝ q.1 x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            rwa [norm_single_one, mul_one, Real.norm_eq_abs] at h
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
        have hval_q : (∫ x in (K : Set _), (q.1 x) ^ 2).sqrt = ‖polyToCellLp K hKbdd k q‖ := by
          rw [← norm_polyToCellLp]
        rw [hval_q] at h_inv1
        exact hle1.trans h_inv1
      calc lpNorm (iteratedFDeriv ℝ s (dq i).1) 2 μK
          = wkpSeminorm s (polyToCellWkp K hKbdd k s (dq i)) := hs_eq.symm
        _ ≤ C_s * h_K⁻¹ ^ s * ‖polyToCellLp K hKbdd k (dq i)‖ :=
            hCs K hKbdd x₀ hhK hball hsub (dq i)
        _ ≤ C_s * h_K⁻¹ ^ s * (C_1 * h_K⁻¹ * ‖polyToCellLp K hKbdd k q‖) :=
            mul_le_mul_of_nonneg_left h1_i (by positivity)
        _ = C_s * C_1 * h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ := by
            rw [pow_succ]; ring
    calc lpNorm (iteratedFDeriv ℝ (s + 1) q.1) 2 μK
        ≤ ∑ i : Fin d, lpNorm (iteratedFDeriv ℝ s (dq i).1) 2 μK := hpt.trans hsum_le
      _ ≤ ∑ _ : Fin d, C_s * C_1 * h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * C_s * C_1 * h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ := by
          simp [mul_assoc]
      _ ≤ ((d : ℝ) * C_s * C_1 + 1) * h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ := by
          have hnn : 0 ≤ h_K⁻¹ ^ (s + 1) * ‖polyToCellLp K hKbdd k q‖ := by positivity
          nlinarith

end PolyCellWkp

end WeakGalerkin
end
