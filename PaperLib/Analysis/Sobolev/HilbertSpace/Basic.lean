module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.HilbertSpace.TensorHS
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.Analysis.Sobolev.WkpReflexive
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Integer-Order Hilbert--Sobolev Spaces `SobolevHk`

Constructs the canonical integer-order real Hilbert--Sobolev space $H^k(\Omega)$
(`Sobolev.SobolevHk`) on an open subset $\Omega$ of a finite-dimensional real inner product space
$E$:

* `Sobolev.Wkp.castLEL`: arbitrary-order lowering `W^{k,p}(Ω) →L[ℝ] W^{m,p}(Ω)` (`m ≤ k`).
* `Sobolev.Wkp.iteratedGradientHSL`: weak `(j+1)`-st iterated gradient valued in `L²(Ω; HS)`.
* `Sobolev.Wkp.lineDerivL`: weak directional derivative `W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`.
* `Sobolev.SobolevHk`: Hilbert--Sobolev space with `InnerProductSpace ℝ`, completeness,
  second-countability, separability, and continuous linear equivalence `toWkpCLE`/`ofWkpCLE` to
  `Wkp volume Ω 2 k`, exact isometry at orders `0` and `1`, and explicit norm comparison bounds.
* Canonical operators: `valueL`, `castLEL`, `lineDerivL`, `partialDerivL`, `laplacianL`,
  `ofContDiffOn`, `ofTestFunctionL`.
* Smooth density up to the boundary on bounded Lipschitz domains
  (`denseRange_ofTestFunctionL`, `denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain`),
  weak lower semicontinuity of the norm (`norm_le_liminf_of_tendsto_toWeakSpace`), and weak
  sequential compactness on closed balls (`exists_subseq_tendsto_toWeakSpace`).
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Topology

universe u

section GeneralWkpHelpers

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def wkpCastEqL {a b : ℕ} (h : a = b) : Wkp mu Omega p a →L[ℝ] Wkp mu Omega p b :=
  h ▸ ContinuousLinearMap.id ℝ (Wkp mu Omega p a)

/-- Continuous linear order-lowering projection `W^{k,p}(Ω) → W^{m,p}(Ω)` for `m ≤ k`. -/
def Wkp.castLEL {m : ℕ} : ∀ {k : ℕ}, m ≤ k → Wkp mu Omega p k →L[ℝ] Wkp mu Omega p m
  | 0, hmk => wkpCastEqL (Nat.le_zero.mp hmk).symm
  | k + 1, hmk =>
      if h : m = k + 1 then wkpCastEqL h.symm
      else (Wkp.castLEL (Nat.le_of_lt_succ (lt_of_le_of_ne hmk h))).comp
        (Wkp.lowerOrderL (mu := mu) (Omega := Omega) (p := p) k)

@[simp]
theorem Wkp.castLEL_refl (k : ℕ) :
    Wkp.castLEL (mu := mu) (Omega := Omega) (p := p) (le_refl k) =
      ContinuousLinearMap.id ℝ (Wkp mu Omega p k) := by
  cases k with
  | zero => rfl
  | succ _ => unfold Wkp.castLEL; simp [wkpCastEqL]

/-- Lowering from `k + 1` to `m ≤ k` factors through `Wkp.lowerOrderL k`. -/
theorem Wkp.castLEL_succ {m k : ℕ} (hmk : m ≤ k) :
    Wkp.castLEL (mu := mu) (Omega := Omega) (p := p) (Nat.le_succ_of_le hmk) =
      (Wkp.castLEL hmk).comp (Wkp.lowerOrderL k) := by
  conv_lhs => unfold Wkp.castLEL
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Functorial composition of `Wkp.castLEL` across `l ≤ m ≤ k`. -/
theorem Wkp.castLEL_comp {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) :
    (Wkp.castLEL (mu := mu) (Omega := Omega) (p := p) hlm).comp (Wkp.castLEL hmk) =
      Wkp.castLEL (hlm.trans hmk) := by
  induction k with
  | zero =>
      obtain rfl := Nat.le_zero.mp hmk; obtain rfl := Nat.le_zero.mp hlm; simp
  | succ k ih =>
      by_cases h : m = k + 1
      · subst h; rw [Wkp.castLEL_refl, ContinuousLinearMap.comp_id]
      · have hmk' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk h)
        rw [Wkp.castLEL_succ hmk', Wkp.castLEL_succ (hlm.trans hmk'),
          ← ContinuousLinearMap.comp_assoc, ih hmk']

@[simp]
theorem Wkp.value_castLEL {m k : ℕ} (hmk : m ≤ k) (u : Wkp mu Omega p k) :
    Wkp.value m (Wkp.castLEL hmk u) = Wkp.value k u := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hmk; simp
  | succ k ih =>
      by_cases h : m = k + 1
      · subst h; simp
      · have hmk' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk h)
        rw [Wkp.castLEL_succ hmk', ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply,
          ih hmk', Wkp.value_succ]

/-- Lowering the Sobolev order does not increase the `W^{k,p}` graph norm. -/
theorem Wkp.norm_castLEL_le {m k : ℕ} (hmk : m ≤ k) (u : Wkp mu Omega p k) :
    ‖Wkp.castLEL hmk u‖ ≤ ‖u‖ := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hmk; simp
  | succ k ih =>
      by_cases h : m = k + 1
      · subst h; simp
      · have hmk' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk h)
        rw [Wkp.castLEL_succ hmk', ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
        exact (ih hmk' _).trans (Wkp.norm_lowerOrder_le k u)

/-- On Euclidean space `ℝ^d`, `Wkp.castLEL` coincides with `TauCeti.PDE.wkpCastLEL`. -/
theorem Wkp.castLEL_eq_wkpCastLEL {d m k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hmk : m ≤ k) :
    Wkp.castLEL (mu := volume) (Omega := Ω) (p := 2) hmk = PDE.wkpCastLEL (Ω := Ω) hmk := by
  ext u : 1; apply Wkp.ext m; rw [Wkp.value_castLEL, PDE.value_wkpCastLEL]

end GeneralWkpHelpers

section ContractDir

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def contractDirL (v : E) :
    (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.mkContinuous
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      ‖v‖ fun A ↦ by
        calc ‖ContinuousLinearMap.adjoint A v‖
            ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖v‖ := (ContinuousLinearMap.adjoint A).le_opNorm v
          _ = ‖v‖ * ‖A‖ := by rw [LinearIsometryEquiv.norm_map, mul_comm]
  | j + 1 => LinearMap.mkContinuous
      { toFun := fun A ↦ (contractDirL v j).comp A
        map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp }
      ‖contractDirL v j‖ fun A ↦ ContinuousLinearMap.opNorm_comp_le (contractDirL v j) A

private lemma norm_contractDirL_le (v : E) : ∀ j : ℕ, ‖contractDirL v j‖ ≤ ‖v‖
  | 0 => LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  | j + 1 => (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (norm_contractDirL_le v j)

private lemma inner_contractDirL_zero (v : E) (A : E →L[ℝ] E) (h : E) :
    ⟪contractDirL v 0 A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

end ContractDir

section WkpLineDerivAndHS

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- Continuous linear projection sending `u ∈ W^{k,2}(Ω)` (`j + 1 ≤ k`) to its `(j + 1)`-st weak
iterated gradient in `Lp (IteratedGradientHS E j) 2 (volume.restrict Ω)`. -/
def Wkp.iteratedGradientHSL {j k : ℕ} (hjk : j + 1 ≤ k) :
    Wkp (volume : Measure E) Ω 2 k →L[ℝ]
      Lp (IteratedGradientHS E j) 2 (volume.restrict (Ω : Set E)) :=
  (((IteratedGradientHS.toHSCLE E j).toContinuousLinearMap).compLpL 2
    (volume.restrict (Ω : Set E))).comp
    ((Wkp.iteratedGradientL j).comp (Wkp.castLEL hjk))

/-- Definitional unfolding of `Wkp.iteratedGradientHSL`. -/
theorem Wkp.iteratedGradientHSL_def {j k : ℕ} (hjk : j + 1 ≤ k) :
    Wkp.iteratedGradientHSL (Ω := Ω) hjk =
      (((IteratedGradientHS.toHSCLE E j).toContinuousLinearMap).compLpL 2
        (volume.restrict (Ω : Set E))).comp
        ((Wkp.iteratedGradientL j).comp (Wkp.castLEL hjk)) := by rfl

private lemma wkp_iteratedGradientHSL_succ {j k : ℕ} (hjk : j + 1 ≤ k)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    Wkp.iteratedGradientHSL (Nat.le_succ_of_le hjk) u =
      Wkp.iteratedGradientHSL hjk (Wkp.lowerOrder k u) := by
  rw [Wkp.iteratedGradientHSL_def, Wkp.iteratedGradientHSL_def, Wkp.castLEL_succ hjk,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]

private lemma norm_iteratedGradient_le_iteratedGradientHSL (k : ℕ)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    ‖Wkp.iteratedGradient k u‖ ≤ ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  have hae := ((IteratedGradientHS.toHSCLE E k).toContinuousLinearMap).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ω : Set E)) (Wkp.iteratedGradient k u)
  filter_upwards [hae] with x hx
  rw [Wkp.iteratedGradientHSL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.castLEL_refl, ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply, hx,
    ContinuousLinearEquiv.coe_coe, IteratedGradientHS.toHSCLE_apply]
  exact IteratedGradientHS.norm_le_norm_toHS (Wkp.iteratedGradient k u x)

private lemma norm_iteratedGradientHSL_le_iteratedGradient (k : ℕ)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u‖ ≤
      Real.sqrt ((finrank ℝ E : ℝ) ^ k) * ‖Wkp.iteratedGradient k u‖ := by
  let L := (IteratedGradientHS.toHSCLE E k).toContinuousLinearMap
  have hLop : ‖L‖ ≤ Real.sqrt ((finrank ℝ E : ℝ) ^ k) :=
    L.opNorm_le_bound (Real.sqrt_nonneg _) fun A ↦ by
      simpa only [L, ContinuousLinearEquiv.coe_coe, IteratedGradientHS.toHSCLE_apply] using
        IteratedGradientHS.norm_toHS_le A
  have hcomp : ‖L.compLpL 2 (volume.restrict (Ω : Set E)) (Wkp.iteratedGradient k u)‖ ≤
      ‖L‖ * ‖Wkp.iteratedGradient k u‖ :=
    L.norm_compLp_le (Wkp.iteratedGradient k u)
  rw [Wkp.iteratedGradientHSL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.castLEL_refl, ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply]
  exact hcomp.trans (mul_le_mul_of_nonneg_right hLop (norm_nonneg _))

private lemma norm_iteratedGradientHSL_zero_eq (u : Wkp (volume : Measure E) Ω 2 1) :
    ‖Wkp.iteratedGradientHSL (le_refl 1) u‖ = ‖Wkp.iteratedGradient 0 u‖ :=
  le_antisymm (by simpa using norm_iteratedGradientHSL_le_iteratedGradient 0 u)
    (norm_iteratedGradient_le_iteratedGradientHSL 0 u)

private lemma exists_wkpLineDeriv_succ (v : E) :
    ∀ (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 (k + 2)),
      ∃ d : Wkp (volume : Measure E) Ω 2 (k + 1),
        HasWeakLineDerivOn volume Ω (Wkp.value (k + 2) w) (Wkp.value (k + 1) d) v ∧
        ‖d‖ ≤ ‖v‖ * ‖w‖ ∧
        Wkp.iteratedGradient k d =
          (contractDirL v k).compLpL 2 (volume.restrict (Ω : Set E))
            (Wkp.iteratedGradient (k + 1) w)
  | 0, w => by
      set w₁ := Wkp.lowerOrder 1 w
      let D := (contractDirL v 0).compLpL 2 (volume.restrict (Ω : Set E)) (Wkp.iteratedGradient 1 w)
      let val₁ := (innerSL ℝ v).compLpL 2 (volume.restrict (Ω : Set E)) (Wkp.iteratedGradient 0 w₁)
      have hd_fderiv : HasWeakFDerivOn volume Ω val₁ (fun x ↦ innerSL ℝ (D x)) := by
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
          (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
        · exact ((innerSL ℝ v).coeFn_compLpL _).symm
        · filter_upwards [(contractDirL v 0).coeFn_compLpL (Wkp.iteratedGradient 1 w)] with x hx
          ext h; rw [hx, innerSL_apply_apply, inner_contractDirL_zero,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      let d : Wkp (volume : Measure E) Ω 2 1 := W1p.mk val₁ D hd_fderiv
      have hd_line : HasWeakLineDerivOn volume Ω (Wkp.value 2 w) (Wkp.value 1 d) v := by
        rw [Wkp.value_one d, W1p.value_mk, Wkp.value_succ]
        refine ((Wkp.hasWeakFDerivOn_value w₁).hasWeakLineDerivOn v).congr_ae_deriv ?_
        filter_upwards [(innerSL ℝ v).coeFn_compLpL (Wkp.iteratedGradient 0 w₁)] with x hx
        rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
      have hval_n : ‖Wkp.lowerOrder 0 d‖ ≤ ‖v‖ * ‖w₁‖ := by
        rw [Wkp.lowerOrder_zero d, W1p.value_mk]
        exact ((innerSL ℝ v).norm_compLp_le _).trans (by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 0 w₁) (norm_nonneg v))
      have hD_n : ‖Wkp.iteratedGradient 0 d‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient 1 w‖ := by
        rw [Wkp.iteratedGradient_zero d, W1p.gradient_mk]
        exact ((contractDirL v 0).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractDirL_le v 0) (norm_nonneg _))
      have hd_n : ‖d‖ ≤ ‖v‖ * ‖w‖ := le_of_sq_le_sq (by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 d, mul_pow,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w, mul_add]
        exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hval_n 2).trans_eq (mul_pow _ _ 2))
          ((pow_le_pow_left₀ (norm_nonneg _) hD_n 2).trans_eq (mul_pow _ _ 2)))
        (mul_nonneg (norm_nonneg v) (norm_nonneg w))
      exact ⟨d, hd_line, hd_n, (Wkp.iteratedGradient_zero d).trans (W1p.gradient_mk val₁ D _)⟩
  | k + 1, w => by
      obtain ⟨d₀, hd₀, hd₀_n, hd₀_g⟩ := exists_wkpLineDeriv_succ v k (Wkp.lowerOrder (k + 2) w)
      let D := (contractDirL v (k + 1)).compLpL 2 (volume.restrict (Ω : Set E))
        (Wkp.iteratedGradient (k + 2) w)
      have hD_weak : HasWeakFDerivOn volume Ω (Wkp.iteratedGradient k d₀) D := by
        rw [hd₀_g]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) w).clm_comp
          (contractDirL v k)).congr_ae ((contractDirL v k).coeFn_compLpL _).symm).congr_ae_deriv ?_
        filter_upwards [(contractDirL v (k + 1)).coeFn_compLpL
          (Wkp.iteratedGradient (k + 2) w)] with x hx
        rw [hx]; rfl
      let d := Wkp.mk k d₀ D hD_weak
      have hD_n : ‖D‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient (k + 2) w‖ :=
        ((contractDirL v (k + 1)).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractDirL_le v (k + 1)) (norm_nonneg _))
      have hd_n : ‖d‖ ≤ ‖v‖ * ‖w‖ := le_of_sq_le_sq (by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) d,
          Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk, mul_pow,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2) w, mul_add]
        exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hd₀_n 2).trans_eq (mul_pow _ _ 2))
          ((pow_le_pow_left₀ (norm_nonneg _) hD_n 2).trans_eq (mul_pow _ _ 2)))
        (mul_nonneg (norm_nonneg v) (norm_nonneg w))
      exact ⟨d, by rw [Wkp.value_mk, Wkp.value_succ (k + 2) w]; exact hd₀, hd_n,
        Wkp.iteratedGradient_mk k d₀ D hD_weak⟩

private lemma exists_wkpLineDeriv_all (v : E) :
    ∀ (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 (k + 1)),
      ∃ d : Wkp (volume : Measure E) Ω 2 k,
        HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) w) (Wkp.value k d) v ∧ ‖d‖ ≤ ‖v‖ * ‖w‖
  | 0, w => by
      let d : Wkp (volume : Measure E) Ω 2 0 :=
        (innerSL ℝ v).compLpL 2 (volume.restrict (Ω : Set E)) (Wkp.iteratedGradient 0 w)
      refine ⟨d, ?_, ?_⟩
      · rw [Wkp.value_zero]
        refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
        filter_upwards [(innerSL ℝ v).coeFn_compLpL (Wkp.iteratedGradient 0 w)] with x hx
        rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
      · exact ((innerSL ℝ v).norm_compLp_le _).trans (by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 0 w) (norm_nonneg v))
  | k + 1, w =>
      let ⟨d, h1, h2, _⟩ := exists_wkpLineDeriv_succ v k w
      ⟨d, h1, h2⟩

/-- Continuous linear weak directional derivative `∂_v : W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`. -/
def Wkp.lineDerivL (v : E) (k : ℕ) :
    Wkp (volume : Measure E) Ω 2 (k + 1) →L[ℝ] Wkp (volume : Measure E) Ω 2 k :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (exists_wkpLineDeriv_all v k w).choose
      map_add' := fun w₁ w₂ ↦ by
        have h₁₂ := (exists_wkpLineDeriv_all v k (w₁ + w₂)).choose_spec.1
        have h₁ := (exists_wkpLineDeriv_all v k w₁).choose_spec.1
        have h₂ := (exists_wkpLineDeriv_all v k w₂).choose_spec.1
        refine Wkp.ext k (Lp.ext (h₁₂.ae_eq ?_))
        rw [Wkp.value_add, Wkp.value_add]
        exact ((h₁.add h₂).congr_ae (Lp.coeFn_add _ _).symm).congr_ae_deriv (Lp.coeFn_add _ _).symm
      map_smul' := fun c w ↦ by
        have hc := (exists_wkpLineDeriv_all v k (c • w)).choose_spec.1
        have hd := (exists_wkpLineDeriv_all v k w).choose_spec.1
        refine Wkp.ext k (Lp.ext (hc.ae_eq ?_))
        rw [Wkp.value_smul, Wkp.value_smul]
        exact ((hd.const_smul c).congr_ae (Lp.coeFn_smul c _).symm).congr_ae_deriv
          (Lp.coeFn_smul c _).symm }
    ‖v‖ fun w ↦ (exists_wkpLineDeriv_all v k w).choose_spec.2

/-- `Wkp.lineDerivL v k w` is the weak `v`-directional derivative of `Wkp.value (k + 1) w`. -/
theorem Wkp.hasWeakLineDerivOn_lineDerivL (v : E) (k : ℕ)
    (w : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) w) (Wkp.value k (Wkp.lineDerivL v k w)) v :=
  (exists_wkpLineDeriv_all v k w).choose_spec.1

/-- Operator-norm bound `‖Wkp.lineDerivL v k w‖ ≤ ‖v‖ * ‖w‖`. -/
theorem Wkp.norm_lineDerivL_le (v : E) (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    ‖Wkp.lineDerivL v k w‖ ≤ ‖v‖ * ‖w‖ :=
  (exists_wkpLineDeriv_all v k w).choose_spec.2

end WkpLineDerivAndHS

/-! ### The Integer-Order Hilbert--Sobolev Space `SobolevHk Ω k` -/

section SobolevHkCore

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The canonical integer-order real Hilbert--Sobolev space $H^k(\Omega)$, wrapping
`TauCeti.Wkp (volume : Measure E) Ω 2 k` and equipping all weak derivative tensors through order
`k` with their Hilbert--Schmidt $L^2(\Omega)$ inner products. -/
@[ext]
structure SobolevHk (Ω : Opens E) (k : ℕ) : Type u where
  /-- Wrap a `W^{k,2}(Ω)` Sobolev class as an element of `SobolevHk Ω k`. -/
  ofWkp ::
  /-- The underlying `W^{k,2}(Ω)` Sobolev class. -/
  toWkp : Wkp (volume : Measure E) Ω 2 k

variable {Ω : Opens E} {k : ℕ}

@[simp]
theorem SobolevHk.toWkp_ofWkp (w : Wkp (volume : Measure E) Ω 2 k) :
    (SobolevHk.ofWkp w).toWkp = w := by rfl

theorem SobolevHk.ofWkp_toWkp (u : SobolevHk Ω k) :
    SobolevHk.ofWkp u.toWkp = u := by rfl

theorem SobolevHk.toWkp_injective : Function.Injective (SobolevHk.toWkp (Ω := Ω) (k := k)) :=
  fun _ _ ↦ SobolevHk.ext

instance (Ω : Opens E) (k : ℕ) : Zero (SobolevHk Ω k) := ⟨⟨0⟩⟩

instance (Ω : Opens E) (k : ℕ) : Add (SobolevHk Ω k) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp⟩⟩

instance (Ω : Opens E) (k : ℕ) : Neg (SobolevHk Ω k) := ⟨fun u ↦ ⟨-u.toWkp⟩⟩

instance (Ω : Opens E) (k : ℕ) : Sub (SobolevHk Ω k) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp⟩⟩

instance {M : Type*} (Ω : Opens E) (k : ℕ) [SMul M (Wkp (volume : Measure E) Ω 2 k)] :
    SMul M (SobolevHk Ω k) := ⟨fun c u ↦ ⟨c • u.toWkp⟩⟩

/-- Additive group structure on `SobolevHk Ω k` induced from `Wkp volume Ω 2 k`. -/
instance (Ω : Opens E) (k : ℕ) : AddCommGroup (SobolevHk Ω k) :=
  SobolevHk.toWkp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `SobolevHk Ω k` induced from `Wkp volume Ω 2 k`. -/
instance (Ω : Opens E) (k : ℕ) : Module ℝ (SobolevHk Ω k) :=
  SobolevHk.toWkp_injective.module ℝ ⟨⟨SobolevHk.toWkp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem SobolevHk.toWkp_zero : (0 : SobolevHk Ω k).toWkp = 0 := by rfl

@[simp] theorem SobolevHk.toWkp_add (u v : SobolevHk Ω k) :
    (u + v).toWkp = u.toWkp + v.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_neg (u : SobolevHk Ω k) : (-u).toWkp = -u.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_sub (u v : SobolevHk Ω k) :
    (u - v).toWkp = u.toWkp - v.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_smul (c : ℝ) (u : SobolevHk Ω k) :
    (c • u).toWkp = c • u.toWkp := by rfl

@[simp] theorem SobolevHk.ofWkp_zero :
    SobolevHk.ofWkp (0 : Wkp (volume : Measure E) Ω 2 k) = 0 := by rfl

@[simp] theorem SobolevHk.ofWkp_add (u v : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (u + v) = SobolevHk.ofWkp u + SobolevHk.ofWkp v := by rfl

@[simp] theorem SobolevHk.ofWkp_neg (u : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (-u) = -SobolevHk.ofWkp u := by rfl

@[simp] theorem SobolevHk.ofWkp_sub (u v : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (u - v) = SobolevHk.ofWkp u - SobolevHk.ofWkp v := by rfl

@[simp] theorem SobolevHk.ofWkp_smul (c : ℝ) (u : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (c • u) = c • SobolevHk.ofWkp u := by
  apply SobolevHk.ext; rfl

/-- Hilbert--Sobolev inner product on `SobolevHk Ω k`, summing the `L²(Ω)` inner product of
`Wkp.value k` and, for `j ∈ Finset.range k`, the `L²(Ω; IteratedGradientHS E j)` inner product of
`Wkp.iteratedGradientHSL`. -/
instance (Ω : Opens E) (k : ℕ) : Inner ℝ (SobolevHk Ω k) where
  inner u v :=
    ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
      ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) v.toWkp⟫_ℝ

/-- `InnerProductSpace.Core` witnessing the Hilbert--Sobolev inner product on `SobolevHk Ω k`. -/
@[instance_reducible]
def SobolevHk.innerProductCore (Ω : Opens E) (k : ℕ) :
    InnerProductSpace.Core ℝ (SobolevHk Ω k) where
  inner u v :=
    ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
      ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) v.toWkp⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact congrArg₂ (· + ·) (real_inner_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  add_left u v w := by
    simp only [SobolevHk.toWkp_add, Wkp.value_add, map_add, inner_add_left, Finset.sum_add_distrib]
    abel
  smul_left u v c := by
    simp only [RCLike.conj_to_real, SobolevHk.toWkp_smul, Wkp.value_smul, map_smul,
      real_inner_smul_left, Finset.mul_sum, mul_add]
  definite u hu := by
    have hsum : 0 ≤ ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp⟫_ℝ :=
      Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    have hval0 : Wkp.value k u.toWkp = 0 :=
      inner_self_eq_zero.mp (le_antisymm (by linarith) real_inner_self_nonneg)
    refine SobolevHk.ext (Wkp.ext k ?_)
    rw [hval0, SobolevHk.toWkp_zero, ← Wkp.valueL_apply, map_zero]

/-- Hilbert--Sobolev normed group structure on `SobolevHk Ω k`. -/
instance (Ω : Opens E) (k : ℕ) : NormedAddCommGroup (SobolevHk Ω k) :=
  (SobolevHk.innerProductCore Ω k).toNormedAddCommGroup

/-- Hilbert--Sobolev real inner product space structure on `SobolevHk Ω k`. -/
instance (Ω : Opens E) (k : ℕ) : InnerProductSpace ℝ (SobolevHk Ω k) := .ofCore _

/-- Definitional expansion of the inner product on `SobolevHk Ω k`. -/
theorem SobolevHk.inner_def (u v : SobolevHk Ω k) :
    ⟪u, v⟫_ℝ =
      ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
        ∑ j ∈ (Finset.range k).attach,
          ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp,
            Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) v.toWkp⟫_ℝ := by
  rfl

/-- Expansion of `‖u‖ ^ 2` on `SobolevHk Ω k` as a sum of squared `L²(Ω)` norms. -/
theorem SobolevHk.norm_sq_eq (u : SobolevHk Ω k) :
    ‖u‖ ^ 2 = ‖Wkp.value k u.toWkp‖ ^ 2 +
      ∑ j ∈ (Finset.range k).attach,
        ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.2)) u.toWkp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevHk.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma sum_attach_range_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : ∀ j, j < k + 1 → α) :
    ∑ x ∈ (Finset.range (k + 1)).attach, f x.1 (Finset.mem_range.mp x.2) =
      (∑ x ∈ (Finset.range k).attach, f x.1 (Nat.lt_succ_of_lt (Finset.mem_range.mp x.2))) +
        f k (Nat.lt_succ_self k) := by
  have h1 : ∑ x ∈ (Finset.range (k + 1)).attach, f x.1 (Finset.mem_range.mp x.2) =
      ∑ i : Fin (k + 1), f i.1 i.2 :=
    Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_range.mp x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ x ∈ (Finset.range k).attach, f x.1 (Nat.lt_succ_of_lt (Finset.mem_range.mp x.2)) =
      ∑ i : Fin k, f i.1 (Nat.lt_succ_of_lt i.2) :=
    Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_range.mp x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [h1, h2, Fin.sum_univ_castSucc]; rfl

/-- Recursive decomposition of the `SobolevHk` inner product across order `k + 1`. -/
theorem SobolevHk.inner_succ (u v : SobolevHk Ω (k + 1)) :
    ⟪u, v⟫_ℝ =
      ⟪SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp),
        SobolevHk.ofWkp (Wkp.lowerOrder k v.toWkp)⟫_ℝ +
        ⟪Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp,
          Wkp.iteratedGradientHSL (le_refl (k + 1)) v.toWkp⟫_ℝ := by
  rw [SobolevHk.inner_def,
    sum_attach_range_succ k (fun j hj ↦
      ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt hj) u.toWkp,
        Wkp.iteratedGradientHSL (Nat.succ_le_of_lt hj) v.toWkp⟫_ℝ),
    ← add_assoc]
  congr 1
  rw [SobolevHk.inner_def, Wkp.value_succ, Wkp.value_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : j.1 + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp j.2)
  rw [wkp_iteratedGradientHSL_succ hjk u.toWkp, wkp_iteratedGradientHSL_succ hjk v.toWkp]

/-- Recursive decomposition of `‖u‖ ^ 2` across order `k + 1`. -/
theorem SobolevHk.norm_sq_succ (u : SobolevHk Ω (k + 1)) :
    ‖u‖ ^ 2 = ‖SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp)‖ ^ 2 +
      ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevHk.inner_succ u u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- At order `0`, `SobolevHk Ω 0` is isometric to `Wkp volume Ω 2 0 = L²(Ω)`. -/
theorem SobolevHk.norm_toWkp_zero (u : SobolevHk Ω 0) :
    ‖u.toWkp‖ = ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.toWkp‖ ^ 2 := by simp [SobolevHk.norm_sq_eq]
  exact le_antisymm (le_of_sq_le_sq hsq.ge (norm_nonneg u))
    (le_of_sq_le_sq hsq.le (norm_nonneg u.toWkp))

/-- At order `1`, `SobolevHk Ω 1` is isometric to `Wkp volume Ω 2 1 = W^{1,2}(Ω)`. -/
theorem SobolevHk.norm_toWkp_one (u : SobolevHk Ω 1) :
    ‖u.toWkp‖ = ‖u‖ := by
  have hsq : ‖u.toWkp‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [SobolevHk.norm_sq_succ, ← SobolevHk.norm_toWkp_zero,
      norm_iteratedGradientHSL_zero_eq u.toWkp,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u.toWkp]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg u.toWkp))

/-- **Lower norm bound**: `‖u.toWkp‖ ≤ ‖u‖` for all `u : SobolevHk Ω k`. -/
theorem SobolevHk.norm_toWkp_le : ∀ {k : ℕ} (u : SobolevHk Ω k), ‖u.toWkp‖ ≤ ‖u‖
  | 0, u => (SobolevHk.norm_toWkp_zero u).le
  | k + 1, u => le_of_sq_le_sq (by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp,
        SobolevHk.norm_sq_succ]
      exact add_le_add
        (pow_le_pow_left₀ (norm_nonneg _)
          (SobolevHk.norm_toWkp_le (SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp))) 2)
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_iteratedGradient_le_iteratedGradientHSL k u.toWkp) 2)) (norm_nonneg u)

private lemma norm_sq_le_max_dim_pow_mul_norm_toWkp_sq :
    ∀ {k : ℕ} (u : SobolevHk Ω k),
      ‖u‖ ^ 2 ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1) * ‖u.toWkp‖ ^ 2
  | 0, u => by simp [SobolevHk.norm_sq_eq]
  | k + 1, u => by
      have hd1 : (1 : ℝ) ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (le_max_left 1 (finrank ℝ E))
      have hdd : (finrank ℝ E : ℝ) ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 (finrank ℝ E))
      have hlow : ‖SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp)‖ ^ 2 ≤
          ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ k * ‖Wkp.lowerOrder k u.toWkp‖ ^ 2 :=
        (norm_sq_le_max_dim_pow_mul_norm_toWkp_sq
          (SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (Nat.sub_le k 1)) (sq_nonneg _))
      have hhigh : ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp‖ ^ 2 ≤
          ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ k * ‖Wkp.iteratedGradient k u.toWkp‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_iteratedGradientHSL_le_iteratedGradient k u.toWkp) 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hdd k) (sq_nonneg _))
      rw [SobolevHk.norm_sq_succ, Nat.add_sub_cancel,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp, mul_add]
      exact add_le_add hlow hhigh

/-- **Upper norm bound**: `‖u‖ ≤ √((max 1 (finrank ℝ E)) ^ (k - 1)) * ‖u.toWkp‖`. -/
theorem SobolevHk.norm_le_mul_norm_toWkp (u : SobolevHk Ω k) :
    ‖u‖ ≤ Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)) * ‖u.toWkp‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u.toWkp))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_sq_le_max_dim_pow_mul_norm_toWkp_sq u

/-- Explicit two-sided norm equivalence constants between `SobolevHk Ω k` and `Wkp volume Ω 2 k`. -/
theorem SobolevHk.exists_pos_norm_bounds (Ω : Opens E) (k : ℕ) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      ∀ u : SobolevHk Ω k, c₁ * ‖u.toWkp‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C₂ * ‖u.toWkp‖ := by
  refine ⟨1, Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)), zero_lt_one, ?_, fun u ↦ ?_⟩
  · exact Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      (le_max_left 1 (finrank ℝ E)))) _)
  · exact ⟨by simpa only [one_mul] using SobolevHk.norm_toWkp_le u,
      SobolevHk.norm_le_mul_norm_toWkp u⟩

/-- Continuous linear equivalence `SobolevHk Ω k ≃L[ℝ] Wkp (volume : Measure E) Ω 2 k`. -/
def SobolevHk.toWkpCLE (Ω : Opens E) (k : ℕ) :
    SobolevHk Ω k ≃L[ℝ] Wkp (volume : Measure E) Ω 2 k :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := SobolevHk.toWkp, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by rw [one_mul]; exact SobolevHk.norm_toWkp_le u)
    (LinearMap.mkContinuous
      { toFun := SobolevHk.ofWkp, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by apply SobolevHk.ext; rfl }
      (Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)))
      fun w ↦ SobolevHk.norm_le_mul_norm_toWkp (SobolevHk.ofWkp w))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Inverse continuous linear equivalence `Wkp (volume : Measure E) Ω 2 k ≃L[ℝ] SobolevHk Ω k`. -/
def SobolevHk.ofWkpCLE (Ω : Opens E) (k : ℕ) :
    Wkp (volume : Measure E) Ω 2 k ≃L[ℝ] SobolevHk Ω k :=
  (SobolevHk.toWkpCLE Ω k).symm

@[simp] theorem SobolevHk.toWkpCLE_apply (u : SobolevHk Ω k) :
    SobolevHk.toWkpCLE Ω k u = u.toWkp := by
  change (SobolevHk.toWkpCLE Ω k).toLinearEquiv u = u.toWkp; rfl

@[simp] theorem SobolevHk.toWkpCLE_symm_apply (w : Wkp (volume : Measure E) Ω 2 k) :
    (SobolevHk.toWkpCLE Ω k).symm w = SobolevHk.ofWkp w := by
  apply SobolevHk.ext; rfl

@[simp] theorem SobolevHk.ofWkpCLE_apply (w : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkpCLE Ω k w = SobolevHk.ofWkp w := by
  apply SobolevHk.ext; rfl

@[simp] theorem SobolevHk.ofWkpCLE_symm_apply (u : SobolevHk Ω k) :
    (SobolevHk.ofWkpCLE Ω k).symm u = u.toWkp := by rfl

/-- `SobolevHk Ω k` is a complete Hilbert space for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : CompleteSpace (SobolevHk Ω k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    ((SobolevHk.toWkpCLE Ω k).toContinuousLinearMap.lipschitzWith.cauchySeq_comp hu)
  exact ⟨SobolevHk.ofWkp w,
    (((SobolevHk.ofWkpCLE Ω k).continuous.tendsto w).comp hw).congr fun n ↦ by
      simp [Function.comp_apply]⟩

/-- `SobolevHk Ω k` has a second-countable topology for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : SecondCountableTopology (SobolevHk Ω k) := by
  have : SecondCountableTopology (Wkp (volume : Measure E) Ω 2 k) :=
    Wkp.secondCountableTopology (by simp) k
  exact (SobolevHk.toWkpCLE Ω k).toHomeomorph.secondCountableTopology

/-- `SobolevHk Ω k` is separable for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : SeparableSpace (SobolevHk Ω k) := inferInstance

end SobolevHkCore

section SobolevHkOperators

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E} {m k : ℕ}

/-- Continuous linear `L²(Ω)` value projection `SobolevHk Ω k →L[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
def SobolevHk.valueL : SobolevHk Ω k →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (Wkp.valueL k).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap

/-- Definitional unfolding of `SobolevHk.valueL`. -/
theorem SobolevHk.valueL_def :
    SobolevHk.valueL (Ω := Ω) (k := k) =
      (Wkp.valueL k).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap := by rfl

@[simp]
theorem SobolevHk.valueL_apply (u : SobolevHk Ω k) :
    SobolevHk.valueL u = Wkp.value k u.toWkp := by
  rw [SobolevHk.valueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevHk.toWkpCLE_apply, Wkp.valueL_apply]

/-- Two elements of `SobolevHk Ω k` are equal whenever their `L²(Ω)` value classes coincide. -/
theorem SobolevHk.ext_value {u v : SobolevHk Ω k} (h : SobolevHk.valueL u = SobolevHk.valueL v) :
    u = v := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply] at h
  exact SobolevHk.ext (Wkp.ext k h)

/-- `SobolevHk.valueL` is norm-nonincreasing (`‖valueL u‖ ≤ ‖u‖`). -/
theorem SobolevHk.norm_valueL_le (u : SobolevHk Ω k) :
    ‖SobolevHk.valueL u‖ ≤ ‖u‖ := by
  rw [SobolevHk.valueL_apply]
  exact (Wkp.norm_value_le k u.toWkp).trans (SobolevHk.norm_toWkp_le u)

/-- Continuous linear order-lowering contraction `SobolevHk Ω k →L[ℝ] SobolevHk Ω m` (`m ≤ k`). -/
def SobolevHk.castLEL (h : m ≤ k) : SobolevHk Ω k →L[ℝ] SobolevHk Ω m :=
  (SobolevHk.ofWkpCLE Ω m).toContinuousLinearMap.comp
    ((Wkp.castLEL h).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap)

/-- Definitional unfolding of `SobolevHk.castLEL`. -/
theorem SobolevHk.castLEL_def (h : m ≤ k) :
    SobolevHk.castLEL (Ω := Ω) h =
      (SobolevHk.ofWkpCLE Ω m).toContinuousLinearMap.comp
        ((Wkp.castLEL h).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap) := by rfl

@[simp]
theorem SobolevHk.toWkp_castLEL (h : m ≤ k) (u : SobolevHk Ω k) :
    (SobolevHk.castLEL h u).toWkp = Wkp.castLEL h u.toWkp := by
  rw [SobolevHk.castLEL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, SobolevHk.toWkpCLE_apply,
    SobolevHk.ofWkpCLE_apply, SobolevHk.toWkp_ofWkp]

@[simp]
theorem SobolevHk.castLEL_refl (k : ℕ) :
    SobolevHk.castLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (SobolevHk Ω k) := by
  ext u : 1; apply SobolevHk.ext; simp

/-- Functorial composition of `SobolevHk.castLEL` across `l ≤ m ≤ k`. -/
theorem SobolevHk.castLEL_comp {l : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) :
    (SobolevHk.castLEL (Ω := Ω) hlm).comp (SobolevHk.castLEL hmk) =
      SobolevHk.castLEL (hlm.trans hmk) := by
  ext u : 1; apply SobolevHk.ext
  simpa only [ContinuousLinearMap.comp_apply, SobolevHk.toWkp_castLEL] using
    congrArg (fun T : Wkp (volume : Measure E) Ω 2 k →L[ℝ] Wkp (volume : Measure E) Ω 2 l ↦
      T u.toWkp) (Wkp.castLEL_comp hlm hmk)

theorem SobolevHk.valueL_castLEL (h : m ≤ k) (u : SobolevHk Ω k) :
    SobolevHk.valueL (SobolevHk.castLEL h u) = SobolevHk.valueL u := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply, SobolevHk.toWkp_castLEL, Wkp.value_castLEL]

private lemma norm_iteratedGradientHSL_castLEL_sq {j m k : ℕ} (hjm : j + 1 ≤ m) (hmk : m ≤ k)
    (u : Wkp (volume : Measure E) Ω 2 k) :
    ‖Wkp.iteratedGradientHSL hjm (Wkp.castLEL hmk u)‖ ^ 2 =
      ‖Wkp.iteratedGradientHSL (hjm.trans hmk) u‖ ^ 2 := by
  congr 2
  rw [Wkp.iteratedGradientHSL_def, Wkp.iteratedGradientHSL_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (Wkp.castLEL hjm), Wkp.castLEL_comp]

/-- Lowering the order in `SobolevHk` is a Hilbert-norm contraction (`‖castLEL h u‖ ≤ ‖u‖`). -/
theorem SobolevHk.norm_castLEL_le (h : m ≤ k) (u : SobolevHk Ω k) :
    ‖SobolevHk.castLEL h u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [SobolevHk.norm_sq_eq, SobolevHk.norm_sq_eq, SobolevHk.toWkp_castLEL, Wkp.value_castLEL]
  refine add_le_add le_rfl ?_
  let F : {j // j ∈ Finset.range k} → ℝ := fun y ↦
    ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp y.2)) u.toWkp‖ ^ 2
  let emb : {j // j ∈ Finset.range m} ↪ {j // j ∈ Finset.range k} :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp x.2) h)⟩,
      fun _ _ hx ↦ Subtype.ext (Subtype.mk.inj hx)⟩
  calc ∑ x ∈ (Finset.range m).attach,
          ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp x.2))
            (Wkp.castLEL h u.toWkp)‖ ^ 2
      = ∑ x ∈ (Finset.range m).attach, F (emb x) :=
        Finset.sum_congr rfl fun x _ ↦
          norm_iteratedGradientHSL_castLEL_sq
            (Nat.succ_le_of_lt (Finset.mem_range.mp x.2)) h u.toWkp
    _ = ∑ y ∈ (Finset.range m).attach.map emb, F y :=
        (Finset.sum_map (Finset.range m).attach emb F).symm
    _ ≤ ∑ y ∈ (Finset.range k).attach, F y :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y _ ↦ Finset.mem_attach _ y)
          fun _ _ _ ↦ sq_nonneg _

/-- Continuous linear weak directional derivative `∂_v : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k`.
-/
def SobolevHk.lineDerivL (v : E) : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k :=
  (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
    ((Wkp.lineDerivL v k).comp (SobolevHk.toWkpCLE Ω (k + 1)).toContinuousLinearMap)

/-- Definitional unfolding of `SobolevHk.lineDerivL`. -/
theorem SobolevHk.lineDerivL_def (v : E) :
    SobolevHk.lineDerivL (Ω := Ω) (k := k) v =
      (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
        ((Wkp.lineDerivL v k).comp (SobolevHk.toWkpCLE Ω (k + 1)).toContinuousLinearMap) := by rfl

@[simp]
theorem SobolevHk.toWkp_lineDerivL (v : E) (u : SobolevHk Ω (k + 1)) :
    (SobolevHk.lineDerivL v u).toWkp = Wkp.lineDerivL v k u.toWkp := by
  rw [SobolevHk.lineDerivL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, SobolevHk.toWkpCLE_apply,
    SobolevHk.ofWkpCLE_apply, SobolevHk.toWkp_ofWkp]

/-- `SobolevHk.lineDerivL v u` represents the weak `v`-directional derivative of `u` on `Ω`. -/
theorem SobolevHk.hasWeakLineDerivOn_lineDerivL (v : E) (u : SobolevHk Ω (k + 1)) :
    HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
      (SobolevHk.valueL (SobolevHk.lineDerivL v u)) v := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply, SobolevHk.toWkp_lineDerivL]
  exact Wkp.hasWeakLineDerivOn_lineDerivL v k u.toWkp

/-- Weak directional derivatives commute with order lowering `SobolevHk.castLEL`. -/
theorem SobolevHk.castLEL_lineDerivL (h : m ≤ k) (v : E) (u : SobolevHk Ω (k + 1)) :
    SobolevHk.castLEL h (SobolevHk.lineDerivL v u) =
      SobolevHk.lineDerivL v (SobolevHk.castLEL (Nat.add_le_add_right h 1) u) := by
  apply SobolevHk.ext_value
  rw [SobolevHk.valueL_castLEL]
  have h1 := SobolevHk.hasWeakLineDerivOn_lineDerivL v u
  have h2 := SobolevHk.hasWeakLineDerivOn_lineDerivL v
    (SobolevHk.castLEL (Nat.add_le_add_right h 1) u)
  rw [SobolevHk.valueL_castLEL] at h2
  exact Lp.ext (h1.ae_eq h2)

/-- Weak directional derivatives commute in `SobolevHk`. -/
theorem SobolevHk.lineDerivL_comm (v w : E) (u : SobolevHk Ω (k + 2)) :
    SobolevHk.lineDerivL v (SobolevHk.lineDerivL w u) =
      SobolevHk.lineDerivL w (SobolevHk.lineDerivL v u) := by
  apply SobolevHk.ext_value
  have hw := SobolevHk.hasWeakLineDerivOn_lineDerivL w u
  have hvw := SobolevHk.hasWeakLineDerivOn_lineDerivL v (SobolevHk.lineDerivL w u)
  have hv := SobolevHk.hasWeakLineDerivOn_lineDerivL v u
  have hwv := SobolevHk.hasWeakLineDerivOn_lineDerivL w (SobolevHk.lineDerivL v u)
  exact Lp.ext (hw.comm hvw hv |>.ae_eq hwv)

/-- On Euclidean space `ℝ^d`, the `i`-th weak partial derivative
`∂_i : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k`. -/
def SobolevHk.partialDerivL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) :
    SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k :=
  SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `SobolevHk.partialDerivL`. -/
theorem SobolevHk.partialDerivL_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) :
    SobolevHk.partialDerivL (Ω := Ω) (k := k) i =
      SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- On Euclidean space `ℝ^d`, the weak Laplacian
`Δ : SobolevHk Ω (k + 2) →L[ℝ] SobolevHk Ω k`, defined as `∑ i, ∂_i ∘ ∂_i`. -/
def SobolevHk.laplacianL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHk Ω (k + 2) →L[ℝ] SobolevHk Ω k :=
  ∑ i : Fin d, (SobolevHk.partialDerivL i).comp (SobolevHk.partialDerivL i)

/-- Definitional unfolding of `SobolevHk.laplacianL`. -/
theorem SobolevHk.laplacianL_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHk.laplacianL (Ω := Ω) (k := k) =
      ∑ i : Fin d, (SobolevHk.partialDerivL i).comp (SobolevHk.partialDerivL i) := by rfl

@[simp]
theorem SobolevHk.laplacianL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHk Ω (k + 2)) :
    SobolevHk.laplacianL u =
      ∑ i : Fin d, SobolevHk.partialDerivL i (SobolevHk.partialDerivL i u) := by
  simp [SobolevHk.laplacianL_def]

/-- Embed a function `f` that is `C^k` on an open neighborhood `U_open` of `closure Ω` (when
`closure Ω` is compact) into `SobolevHk Ω k`. -/
def SobolevHk.ofContDiffOn {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) : SobolevHk Ω k :=
  SobolevHk.ofWkp
    (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) k hU hf hK subset_closure hcl).choose

/-- Almost everywhere on `Ω`, `valueL (ofContDiffOn ... hf)` equals `f`. -/
theorem SobolevHk.valueL_ofContDiffOn_ae {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) :
    (SobolevHk.valueL (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] f := by
  rw [SobolevHk.valueL_apply]
  exact (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) k hU hf hK subset_closure hcl).choose_spec

/-- Uniqueness characterization of `SobolevHk.ofContDiffOn` by a.e. value agreement on `Ω`. -/
theorem SobolevHk.eq_ofContDiffOn_iff {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) (u : SobolevHk Ω k) :
    u = SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf ↔
      (SobolevHk.valueL u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] f := by
  refine ⟨fun h ↦ h ▸ SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf, fun h ↦ ?_⟩
  exact SobolevHk.ext_value
    (Lp.ext (h.trans (SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf).symm))

/-- `SobolevHk.castLEL` commutes with `SobolevHk.ofContDiffOn`. -/
theorem SobolevHk.castLEL_ofContDiffOn (hmk : m ≤ k) {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) :
    SobolevHk.castLEL hmk (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl (hf.of_le (by exact_mod_cast hmk)) := by
  rw [SobolevHk.eq_ofContDiffOn_iff, SobolevHk.valueL_castLEL]
  exact SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf

/-- `SobolevHk.lineDerivL v` on `SobolevHk.ofContDiffOn` agrees with `x ↦ fderiv ℝ f x v`. -/
theorem SobolevHk.lineDerivL_ofContDiffOn (v : E) {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U_open) :
    SobolevHk.lineDerivL v (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl (f := fun x ↦ fderiv ℝ f x v)
        (((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
          (hf.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)))) := by
  let g : E → ℝ := fun x ↦ fderiv ℝ f x v
  have hg : ContDiffOn ℝ k g U_open :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)))
  refine (SobolevHk.eq_ofContDiffOn_iff hU hK hcl hg
    (SobolevHk.lineDerivL v (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf))).mpr ?_
  have hu_ae := SobolevHk.valueL_ofContDiffOn_ae (Ω := Ω) hU hK hcl hf
  have hweak_u := (SobolevHk.hasWeakLineDerivOn_lineDerivL v
    (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf)).congr_ae hu_ae
  have hfΩ : ContDiffOn ℝ 1 f (Ω : Set E) :=
    (hf.of_le (by exact_mod_cast Nat.le_add_left 1 k)).mono (subset_closure.trans hcl)
  have hdf_cont : ContinuousOn (fderiv ℝ f) (Ω : Set E) :=
    hfΩ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hweak_cl : HasWeakLineDerivOn volume Ω f g v :=
    (hasWeakFDerivOn_of_differentiableOn (hdf_cont.locallyIntegrableOn Ω.isOpen.measurableSet)
      fun x hx ↦
        (hfΩ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasWeakLineDerivOn
      v
  exact hweak_u.ae_eq hweak_cl

private def insertOuterCLM (e : E) (j : ℕ) :
    IteratedGradient E j →L[ℝ] IteratedGradient E (j + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y : IteratedGradient E j ↦ (innerSL ℝ e).smulRight y
      map_add' := fun y₁ y₂ ↦ by ext x; simp [smul_add]
      map_smul' := fun (c : ℝ) y ↦ by
        ext x
        change ⟪e, x⟫_ℝ • (c • y) = c • (⟪e, x⟫_ℝ • y)
        exact smul_comm ⟪e, x⟫_ℝ c y }

private def testFunIteratedGradientCLM :
    (j : ℕ) → 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), IteratedGradient E j)
  | 0 =>
      let b := stdOrthonormalBasis ℝ E
      ∑ i : Fin (finrank ℝ E),
        (TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))).comp
          (TestFunction.lineDerivCLM ℝ (b i))
  | j + 1 =>
      let b := stdOrthonormalBasis ℝ E
      ∑ i : Fin (finrank ℝ E),
        ((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
          (insertOuterCLM (b i) j)).comp
          (TestFunction.lineDerivCLM ℝ (b i))).comp (testFunIteratedGradientCLM j)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma testFunction_sum_apply {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (Ψ : ι → 𝓓((⊤ : Opens E), F)) (x : E) :
    (∑ i ∈ s, Ψ i) x = ∑ i ∈ s, Ψ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma testFunIteratedGradientCLM_apply :
    ∀ (j : ℕ) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E),
      testFunIteratedGradientCLM j φ x = iteratedGradientTestFunction φ j x
  | 0, φ, x => by
      let b := stdOrthonormalBasis ℝ E
      dsimp only [testFunIteratedGradientCLM]
      rw [FunLike.coe_sum, Finset.sum_apply, testFunction_sum_apply,
        iteratedGradientTestFunction_zero]
      change _ = gradient (φ : E → ℝ) x
      conv_rhs => rw [← b.sum_repr' (gradient (φ : E → ℝ) x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))).comp
            (TestFunction.lineDerivCLM ℝ (b i))) φ) x =
          ((TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓((⊤ : Opens E), ℝ)) x) • b i := by
        simp [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply]
      have hl : (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓((⊤ : Opens E), ℝ)) x =
          ⟪b i, gradient (φ : E → ℝ) x⟫_ℝ := by
        change ∂_{b i} φ x = _
        rw [TestFunction.lineDerivOp_apply_eq_fderiv, gradient, real_inner_comm,
          InnerProductSpace.toDual_symm_apply]
      rw [hterm, hl]
  | j + 1, φ, x => by
      let b := stdOrthonormalBasis ℝ E
      have hfun : (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) =
          iteratedGradientTestFunction φ j :=
        funext (testFunIteratedGradientCLM_apply j φ)
      rw [iteratedGradientTestFunction_succ, ← hfun]
      dsimp only [testFunIteratedGradientCLM]
      rw [FunLike.coe_sum, Finset.sum_apply, testFunction_sum_apply]
      ext v
      have hv : fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x v =
          ∑ i : Fin (finrank ℝ E),
            ⟪b i, v⟫_ℝ •
              fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x (b i) := by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ((((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
            (insertOuterCLM (b i) j)).comp
            (TestFunction.lineDerivCLM ℝ (b i))).comp (testFunIteratedGradientCLM j)) φ) x v =
          ⟪b i, v⟫_ℝ •
            ((TestFunction.lineDerivCLM ℝ (b i) (testFunIteratedGradientCLM j φ) :
              𝓓((⊤ : Opens E), IteratedGradient E j)) x) := by
        simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply,
          Function.comp_apply]
        rfl
      have hl : (TestFunction.lineDerivCLM ℝ (b i) (testFunIteratedGradientCLM j φ) :
            𝓓((⊤ : Opens E), IteratedGradient E j)) x =
          fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x (b i) := by
        change ∂_{b i} (testFunIteratedGradientCLM j φ) x = _
        exact TestFunction.lineDerivOp_apply_eq_fderiv (testFunIteratedGradientCLM j φ) (b i) x
      rw [hterm, hl]

private lemma continuous_wkp_ofTestFunction_top :
    ∀ k : ℕ, Continuous (Wkp.ofTestFunctionₗ (mu := (volume : Measure E))
      (Omega := (⊤ : Opens E)) (p := 2) k)
  | 0 => by
      let A : 𝓓((⊤ : Opens E), ℝ) →L[ℝ]
          Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
        TestFunction.ambientToLp 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
      have heq : (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := (⊤ : Opens E))
          (p := 2) 0 : 𝓓((⊤ : Opens E), ℝ) →
            Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) = A := by
        funext φ; apply Lp.ext
        have h1 : (Wkp.ofTestFunctionₗ (mu := (volume : Measure E))
            (Omega := (⊤ : Opens E)) (p := 2) 0 φ :
            Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) =
            testFunctionLp (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ :=
          (Wkp.value_zero _).symm.trans (Wkp.value_ofTestFunctionₗ 0 φ)
        have h2 : (testFunctionLp (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ :
            E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] (φ : E → ℝ) :=
          testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ
        have h3 : (A φ : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
            (φ : E → ℝ) :=
          TestFunction.coeFn_ambientToLp (Ω := (⊤ : Opens E)) (F := ℝ) (n := ⊤)
            (p := 2) (ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)) φ
        exact h1.symm ▸ (h2.trans h3.symm)
      exact heq ▸ A.continuous
  | k + 1 => by
      rw [Wkp.continuous_iff_lowerOrder_iteratedGradient k]
      refine ⟨?_, ?_⟩
      · have hlow : (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
            Wkp.lowerOrder k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)) =
            Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k :=
          funext (Wkp.lowerOrder_ofTestFunctionₗ k)
        exact hlow ▸ continuous_wkp_ofTestFunction_top k
      · let A : 𝓓((⊤ : Opens E), IteratedGradient E k) →L[ℝ]
            Lp (IteratedGradient E k) 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
          TestFunction.ambientToLp 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        have hhigh : (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
            Wkp.iteratedGradient k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)) =
            A.comp (testFunIteratedGradientCLM k) := by
          funext φ; apply Lp.ext
          rw [Wkp.iteratedGradient_ofTestFunctionₗ, ContinuousLinearMap.comp_apply]
          filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 k φ,
            TestFunction.coeFn_ambientToLp (n := ⊤) (p := 2)
              (ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
              (testFunIteratedGradientCLM k φ)] with x hx1 hx2
          exact hx1.trans ((testFunIteratedGradientCLM_apply k φ x).symm.trans hx2.symm)
        exact hhigh ▸ (A.comp (testFunIteratedGradientCLM k)).continuous

/-- Continuous linear map restricting whole-space smooth test functions `𝓓(⊤, ℝ)` to
`SobolevHk Ω k`. -/
def SobolevHk.ofTestFunctionL : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] SobolevHk Ω k :=
  (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
    ((Wkp.restrictL (le_top : Ω ≤ ⊤) k).comp
      ⟨Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k,
        continuous_wkp_ofTestFunction_top k⟩)

/-- Definitional unfolding of `SobolevHk.ofTestFunctionL`. -/
theorem SobolevHk.ofTestFunctionL_def (φ : 𝓓((⊤ : Opens E), ℝ)) :
    SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofWkp (Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ)) := by
  rw [SobolevHk.ofTestFunctionL]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, SobolevHk.ofWkpCLE_apply]

@[simp]
theorem SobolevHk.toWkp_ofTestFunctionL (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp =
      Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ) := by
  rw [SobolevHk.ofTestFunctionL_def, SobolevHk.toWkp_ofWkp]

/-- Almost everywhere on `Ω`, `valueL (ofTestFunctionL φ)` equals `φ`. -/
theorem SobolevHk.valueL_ofTestFunctionL_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (SobolevHk.valueL (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] (φ : E → ℝ) := by
  have h1 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) k
    (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ)
  have h2 := ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤)
    (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [SobolevHk.valueL_apply, SobolevHk.toWkp_ofTestFunctionL, hx1, Wkp.value_ofTestFunctionₗ]
  exact hx2

/-- When `closure Ω` is compact, `ofTestFunctionL φ` coincides with `ofContDiffOn` on `U = univ`.
-/
theorem SobolevHk.ofTestFunctionL_eq_ofContDiffOn (hK : IsCompact (closure (Ω : Set E)))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofContDiffOn (Ω := Ω) isOpen_univ hK (subset_univ _)
        (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn := by
  rw [SobolevHk.eq_ofContDiffOn_iff]
  exact SobolevHk.valueL_ofTestFunctionL_ae φ

/-- **Density of whole-space smooth test functions in `SobolevHk Ω k`** on bounded Lipschitz
domains `Ω ⊆ ℝ × F`. -/
theorem SobolevHk.denseRange_ofTestFunctionL {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × F))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × F)))) (k : ℕ) :
    DenseRange (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k)) := by
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Ω) (p := 2) (by simp) hΩ hb k
  have heq : (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) : 𝓓((⊤ : Opens _), ℝ) → _) =
      (SobolevHk.ofWkpCLE Ω k) ∘ fun psi ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens _)) (p := 2) k psi) := by
    funext psi; apply SobolevHk.ext; simp
  rw [heq]
  exact (SobolevHk.ofWkpCLE Ω k).surjective.denseRange.comp hdense
    (SobolevHk.ofWkpCLE Ω k).continuous

/-- **Density of whole-space smooth test functions in `SobolevHk Ω k`** on bounded Lipschitz
domains `Ω ⊆ ℝ^d` (`MeasureTheory.IsBoundedLipschitzDomain`). -/
theorem SobolevHk.denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    DenseRange (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k)) := by
  have hd : 0 < d := by
    rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
    exact (hasLipschitzBoundary_iff.mp hL).1
  let e := PDE.euclideanSplitEquiv hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hΩ', hb'⟩ := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) :=
    (preimage_image_eq _ e.injective).symm
  let Φ : Wkp volume Ω' 2 k ≃ₗᵢ[ℝ] Wkp volume Ω 2 k := PDE.wkpCompLIE e hΩΩ' k
  have hmp := PDE.measurePreserving_restrict_of_lie e hΩΩ'
  have hdense' := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Ω') (p := 2) (by simp) hΩ' hb' k
  rw [Metric.denseRange_iff]
  intro u ε hε
  let Cinv := ‖(SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap‖
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp hdense' (Φ.symm u.toWkp) (ε / (Cinv + 1))
    (div_pos hε (by positivity))
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨ψ ∘ e, ψ.contDiff.comp e.contDiff, ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph,
      subset_univ _⟩
  have hΦ_eq : Φ (Wkp.restrictL (le_top : Ω' ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)) =
      (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp := by
    apply Wkp.ext k; apply Lp.ext
    have hψ_ae : (Wkp.value k (Wkp.restrictL (le_top : Ω' ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)) : _ → ℝ) =ᵐ[
          volume.restrict (Ω' : Set _)] (ψ : _ → ℝ) := by
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω' ≤ ⊤) k
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ),
        ae_restrict_of_ae_restrict_of_subset (le_top : Ω' ≤ ⊤)
          (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 ψ)] with y hy1 hy2
      rw [hy1, Wkp.value_ofTestFunctionₗ]; exact hy2
    exact ((PDE.value_wkpCompLIE_ae e hΩΩ' k _).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp hψ_ae)).trans
      (SobolevHk.valueL_apply (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ) ▸
        SobolevHk.valueL_ofTestFunctionL_ae (Ω := Ω) (k := k) φ).symm
  refine ⟨φ, ?_⟩
  have hsub_eq : u - SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofWkpCLE Ω k (u.toWkp - (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp) := by
    apply SobolevHk.ext; simp
  rw [dist_eq_norm, hsub_eq]
  have hwkp_dist : ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ < ε / (Cinv + 1) := by
    rw [← hΦ_eq, ← Φ.apply_symm_apply u.toWkp, ← map_sub, Φ.norm_map, ← dist_eq_norm]
    exact hψ
  calc ‖SobolevHk.ofWkpCLE Ω k (u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp)‖
      ≤ Cinv * ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ :=
        (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.le_opNorm _
    _ ≤ (Cinv + 1) * ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ := by
        nlinarith [norm_nonneg (u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp)]
    _ < (Cinv + 1) * (ε / (Cinv + 1)) := mul_lt_mul_of_pos_left hwkp_dist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Weak lower semicontinuity of the Hilbert--Sobolev norm**: if `(v n)` is norm-bounded and
converges weakly in `SobolevHk Ω k` to `u`, then `‖u‖ ≤ Filter.liminf (fun n ↦ ‖v n‖) atTop`. -/
theorem SobolevHk.norm_le_liminf_of_tendsto_toWeakSpace {v : ℕ → SobolevHk Ω k}
    {u : SobolevHk Ω k} {M : ℝ} (hv_bdd : ∀ n, ‖v n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (v n))
      atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u))) :
    ‖u‖ ≤ Filter.liminf (fun n ↦ ‖v n‖) atTop := by
  have hcobdd' : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖v n‖) :=
    (Filter.isBoundedUnder_of (f := atTop) ⟨M, hv_bdd⟩).isCoboundedUnder_ge
  by_cases hu0 : u = 0
  · subst hu0; rw [norm_zero]
    exact le_liminf_of_le hcobdd' (.of_forall fun n ↦ norm_nonneg (v n))
  · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : SobolevHk Ω k := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le),
        inv_mul_cancel₀ hunorm_pos.ne']
    have hw_u : ⟪w, u⟫_ℝ = ‖u‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hunorm_pos.ne', one_mul]
    have hpair : Tendsto (fun n ↦ ⟪w, v n⟫_ℝ) atTop (𝓝 ‖u‖) := by
      have hlin : Tendsto (fun n ↦ (innerSL ℝ w) (v n)) atTop (𝓝 ((innerSL ℝ w) u)) :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ (SobolevHk Ω k)).flip
          (innerSL ℝ w)).tendsto (toWeakSpace ℝ (SobolevHk Ω k) u)).comp hweak
      simpa only [innerSL_apply_apply, hw_u] using hlin
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖u‖ - ε ≤ ‖v n‖ := by
      filter_upwards [(tendsto_order.mp hpair).1 (‖u‖ - ε) (by linarith)] with n hn
      exact hn.le.trans ((real_inner_le_norm w (v n)).trans_eq (by rw [hw_norm, one_mul]))
    linarith [le_liminf_of_le hcobdd' hev]

/-- **Hilbert weak sequential compactness on closed balls of `SobolevHk Ω k`**: every sequence
`(u n)` in `closedBall 0 M` admits a subsequence `u ∘ φ` (`StrictMono φ`) converging weakly in
`SobolevHk Ω k` (and against all Hilbert inner products) to some `u_* ∈ closedBall 0 M` satisfying
`‖u_*‖ ≤ liminf ‖u (φ n)‖`. -/
theorem SobolevHk.exists_subseq_tendsto_toWeakSpace {M : ℝ} {u : ℕ → SobolevHk Ω k}
    (hu : ∀ n, u n ∈ closedBall (0 : SobolevHk Ω k) M) :
    ∃ u_star ∈ closedBall (0 : SobolevHk Ω k) M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) ∧
      (∀ w : SobolevHk Ω k, Tendsto (fun n ↦ ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 ⟪w, u_star⟫_ℝ)) ∧
      ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop := by
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦ mem_closedBall_zero_iff.mp (hu n)
  have hbdd : IsBounded (range fun n ↦ (u n).toWkp) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩; exact (SobolevHk.norm_toWkp_le (u n)).trans (hu_norm n)⟩
  obtain ⟨w_star, φ, hφ, hweak_wkp⟩ :=
    Wkp.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) (by simp) k hbdd
  let u_star : SobolevHk Ω k := SobolevHk.ofWkp w_star
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
      atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) :=
    ((WeakSpace.map (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap).continuous.tendsto
      (toWeakSpace ℝ _ w_star)).comp hweak_wkp
  have hliminf : ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop :=
    SobolevHk.norm_le_liminf_of_tendsto_toWeakSpace (fun n ↦ hu_norm (φ n)) hweak
  have hcobdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u (φ n)‖) :=
    Filter.isBoundedUnder_of ⟨(0 : ℝ), fun n ↦ norm_nonneg (u (φ n))⟩
  have hliminf_le : Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop ≤ M :=
    liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu_norm (φ n)) hcobdd
  have hinner : ∀ w : SobolevHk Ω k,
      Tendsto (fun n ↦ ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 ⟪w, u_star⟫_ℝ) := fun w ↦ by
    have hlin : Tendsto (fun n ↦ (innerSL ℝ w) (u (φ n))) atTop (𝓝 ((innerSL ℝ w) u_star)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ (SobolevHk Ω k)).flip
        (innerSL ℝ w)).tendsto (toWeakSpace ℝ (SobolevHk Ω k) u_star)).comp hweak
    simpa only [innerSL_apply_apply] using hlin
  exact ⟨u_star, by rw [mem_closedBall_zero_iff]; exact hliminf.trans hliminf_le, φ, hφ, hweak,
    hinner, hliminf⟩

end SobolevHkOperators

end Sobolev
