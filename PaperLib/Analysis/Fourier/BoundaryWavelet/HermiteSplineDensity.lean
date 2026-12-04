module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSpline
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Dyadic $C^m$ Hermite Spline Subspaces and $L^2([0, 1])$ Density

Continuous and $L^2([0, 1])$ realizations of dyadic $C^m$ Hermite splines on `Set.Icc (0 : ℝ) 1`
with `PaperLib.MeasureTheory.unitIccComapMeasure`, exact dimension formulas for the full and
half-interval zero-jet spline chains, uniform $O(2^{-n})$ approximation of $C^{m+1}$ functions by
dyadic Hermite interpolants, and $L^2([0, 1])$ density of both chains, proved under standard Lean
axioms.

## Main declarations

- `PaperLib.MeasureTheory.dyadicHermiteSplineC`,
  `PaperLib.MeasureTheory.contDiffOn_dyadicHermiteSplineC`,
  `PaperLib.MeasureTheory.dyadicHermiteToLp`, `PaperLib.MeasureTheory.dyadicHermiteToLp_injective`:
  continuous and $L^2([0, 1])$ realizations of dyadic Hermite splines.
- `PaperLib.MeasureTheory.dyadicHermiteSubmodule`,
  `PaperLib.MeasureTheory.dyadicHermiteSubmodule_mono`,
  `PaperLib.MeasureTheory.finiteDimensional_dyadicHermiteSubmodule`,
  `PaperLib.MeasureTheory.finrank_dyadicHermiteSubmodule`,
  `PaperLib.MeasureTheory.poly_mem_dyadicHermiteSubmodule`:
  full dyadic Hermite spline chain in `Lp ℝ 2 unitIccComapMeasure`.
- `PaperLib.MeasureTheory.halfZeroL2Submodule`,
  `PaperLib.MeasureTheory.isClosed_halfZeroL2Submodule`,
  `PaperLib.MeasureTheory.dyadicHermiteHalfZeroSubmodule`,
  `PaperLib.MeasureTheory.dyadicHermiteHalfZeroSubmodule_mono`,
  `PaperLib.MeasureTheory.dyadicHermiteHalfZeroSubmodule_le_halfZeroL2Submodule`,
  `PaperLib.MeasureTheory.finiteDimensional_dyadicHermiteHalfZeroSubmodule`,
  `PaperLib.MeasureTheory.finrank_dyadicHermiteHalfZeroSubmodule`,
  `PaperLib.MeasureTheory.exists_finrank_le_dyadicHermiteHalfZeroSubmodule`:
  closed half-interval $L^2$ subspace and zero-jet dyadic Hermite spline chain.
- `PaperLib.MeasureTheory.exists_dyadicHermiteSpline_error_bound`,
  `PaperLib.MeasureTheory.tendsto_dyadicHermiteSplineC_of_contDiff`,
  `halfZeroL2Submodule_le_topologicalClosure_iSup_dyadicHermiteHalfZeroSubmodule`,
  `PaperLib.MeasureTheory.dense_iSup_dyadicHermiteSubmodule`:
  uniform $O(2^{-n})$ Hermite interpolation convergence and $L^2([0, 1])$ density theorems.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal ContDiff Polynomial InnerProductSpace

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Continuous and $L^2([0, 1])$ spline maps -/

/-- Restriction of the dyadic $C^m$ Hermite spline `dyadicHermiteSpline m n jets` to the compact
unit interval `Set.Icc (0 : ℝ) 1` as a continuous map. -/
def dyadicHermiteSplineC (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ dyadicHermiteSpline m n jets x,
    (contDiff_dyadicHermiteSpline m n jets).continuous.comp continuous_subtype_val⟩

/-- Pointwise evaluation of `dyadicHermiteSplineC`. -/
@[simp]
theorem dyadicHermiteSplineC_apply (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ)
    (x : Set.Icc (0 : ℝ) 1) :
    dyadicHermiteSplineC m n jets x = dyadicHermiteSpline m n jets x := by rfl

/-- Zero jets produce the zero continuous spline on `[0, 1]`. -/
@[simp]
theorem dyadicHermiteSplineC_zero (m n : ℕ) : dyadicHermiteSplineC m n 0 = 0 := by
  ext x
  simp [dyadicHermiteSpline_zero]

/-- Additivity of `dyadicHermiteSplineC m n` in the knot jets. -/
@[simp]
theorem dyadicHermiteSplineC_add (m n : ℕ)
    (jets₁ jets₂ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    dyadicHermiteSplineC m n (jets₁ + jets₂) =
      dyadicHermiteSplineC m n jets₁ + dyadicHermiteSplineC m n jets₂ := by
  ext x
  simp [dyadicHermiteSpline_add]

/-- Scalar homogeneity of `dyadicHermiteSplineC m n` in the knot jets. -/
@[simp]
theorem dyadicHermiteSplineC_smul (m n : ℕ) (c : ℝ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    dyadicHermiteSplineC m n (c • jets) = c • dyadicHermiteSplineC m n jets := by
  ext x
  simp [dyadicHermiteSpline_smul]

/-- The zero-extended representative of `dyadicHermiteSplineC m n jets` is `ContDiffOn ℝ m` on
`Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_dyadicHermiteSplineC (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    ContDiffOn ℝ m
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then dyadicHermiteSplineC m n jets ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1) :=
  (contDiffOn_unitIcc_dite_iff m (dyadicHermiteSplineC m n jets) fun _ ↦ rfl).2
    (contDiff_dyadicHermiteSpline m n jets).contDiffOn

/-- Linear embedding of level-`n` knot jets into `Lp ℝ 2 unitIccComapMeasure` via
`dyadicHermiteSplineC`. -/
def dyadicHermiteToLp (m n : ℕ) :
    (Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 unitIccComapMeasure where
  toFun jets := (dyadicHermiteSplineC m n jets).toLp 2 unitIccComapMeasure ℝ
  map_add' jets₁ jets₂ := by
    rw [dyadicHermiteSplineC_add, map_add]
  map_smul' c jets := by
    rw [dyadicHermiteSplineC_smul, map_smul, RingHom.id_apply]

/-- Evaluation formula for `dyadicHermiteToLp`. -/
@[simp]
theorem dyadicHermiteToLp_apply (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    dyadicHermiteToLp m n jets = (dyadicHermiteSplineC m n jets).toLp 2 unitIccComapMeasure ℝ := by
  rfl

/-- `dyadicHermiteToLp m n` is injective on knot jets. -/
theorem dyadicHermiteToLp_injective (m n : ℕ) :
    Function.Injective (dyadicHermiteToLp m n) := by
  intro jets₁ jets₂ h
  have hC : dyadicHermiteSplineC m n jets₁ = dyadicHermiteSplineC m n jets₂ :=
    ContinuousMap.toLp_injective (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ) h
  exact dyadicHermiteSpline_injective_Icc fun x hx ↦
    congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨x, hx⟩) hC

/-! ### 2. Full dyadic Hermite spline submodules -/

/-- Level-`n` dyadic $C^m$ Hermite spline subspace of `Lp ℝ 2 unitIccComapMeasure`. -/
def dyadicHermiteSubmodule (m n : ℕ) : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  LinearMap.range (dyadicHermiteToLp m n)

/-- Definitional unfolding of `dyadicHermiteSubmodule`. -/
theorem dyadicHermiteSubmodule_def (m n : ℕ) :
    dyadicHermiteSubmodule m n = LinearMap.range (dyadicHermiteToLp m n) := by rfl

/-- Membership characterization for `dyadicHermiteSubmodule`. -/
theorem mem_dyadicHermiteSubmodule_iff (m n : ℕ) (f : Lp ℝ 2 unitIccComapMeasure) :
    f ∈ dyadicHermiteSubmodule m n ↔
      ∃ jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ, dyadicHermiteToLp m n jets = f := by
  rfl

/-- The dyadic Hermite spline subspaces form an increasing chain with respect to the scale `n`. -/
theorem dyadicHermiteSubmodule_mono (m : ℕ) : Monotone (dyadicHermiteSubmodule m) := by
  intro n₁ n₂ hle f hf
  rcases (mem_dyadicHermiteSubmodule_iff m n₁ f).1 hf with ⟨jets, rfl⟩
  rcases dyadicHermiteSpline_refine hle jets with ⟨jets', hjets'⟩
  refine (mem_dyadicHermiteSubmodule_iff m n₂ _).2 ⟨jets', ?_⟩
  have hC : dyadicHermiteSplineC m n₂ jets' = dyadicHermiteSplineC m n₁ jets := by
    ext x; exact hjets' x
  simp [hC]

/-- Every level-`n` dyadic Hermite spline subspace is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_dyadicHermiteSubmodule (m n : ℕ) :
    FiniteDimensional ℝ (dyadicHermiteSubmodule m n) :=
  (LinearEquiv.ofInjective (dyadicHermiteToLp m n)
    (dyadicHermiteToLp_injective m n)).finiteDimensional

/-- Exact dimension `(2 ^ n + 1) * (m + 1)` of `dyadicHermiteSubmodule m n`. -/
theorem finrank_dyadicHermiteSubmodule (m n : ℕ) :
    Module.finrank ℝ (dyadicHermiteSubmodule m n) = (2 ^ n + 1) * (m + 1) := by
  rw [dyadicHermiteSubmodule_def,
    ← (LinearEquiv.ofInjective (dyadicHermiteToLp m n)
      (dyadicHermiteToLp_injective m n)).finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- Every real polynomial of degree at most `2 * m + 1` belongs to `dyadicHermiteSubmodule m n`. -/
theorem poly_mem_dyadicHermiteSubmodule (m n : ℕ) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * m + 1) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
        unitIccComapMeasure ℝ ∈ dyadicHermiteSubmodule m n := by
  let jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ :=
    fun k r ↦ iteratedDeriv r.1 p.eval ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
  refine (mem_dyadicHermiteSubmodule_iff m n _).2 ⟨jets, ?_⟩
  have hC : dyadicHermiteSplineC m n jets =
      ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ := by
    ext x
    exact dyadicHermiteSpline_eq_eval_of_natDegree_le hp x.2
  simp [hC]

/-! ### 3. Half-interval closed $L^2$ subspace and zero-jet spline chain -/

/-- Closed $L^2([0, 1])$ subspace of functions vanishing almost everywhere on `[1/2, 1]`. -/
def halfZeroL2Submodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) where
  carrier := {f | ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂unitIccComapMeasure, (1 / 2 : ℝ) ≤ (x : ℝ) → f x = 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIccComapMeasure] with x hx _
    exact hx
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx hx
    rw [hadd, Pi.add_apply, hfx hx, hgx hx, add_zero]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx hx
    rw [hsmul, Pi.smul_apply, hfx hx, smul_zero]

/-- Membership characterization for `halfZeroL2Submodule`. -/
theorem mem_halfZeroL2Submodule_iff (f : Lp ℝ 2 unitIccComapMeasure) :
    f ∈ halfZeroL2Submodule ↔
      ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂unitIccComapMeasure, (1 / 2 : ℝ) ≤ (x : ℝ) → f x = 0 := by
  rfl

/-- `halfZeroL2Submodule` is topologically closed in `Lp ℝ 2 unitIccComapMeasure`. -/
theorem isClosed_halfZeroL2Submodule :
    IsClosed (halfZeroL2Submodule : Set (Lp ℝ 2 unitIccComapMeasure)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu htend
  have hm : TendstoInMeasure unitIccComapMeasure
      (fun n ↦ (u n : Set.Icc (0 : ℝ) 1 → ℝ)) atTop f :=
    tendstoInMeasure_of_tendsto_Lp htend
  rcases hm.exists_seq_tendsto_ae with ⟨ns, _, hae⟩
  have hzero : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂unitIccComapMeasure,
      ∀ k : ℕ, (1 / 2 : ℝ) ≤ (x : ℝ) → u (ns k) x = 0 :=
    ae_all_iff.2 fun k ↦ hu (ns k)
  filter_upwards [hae, hzero] with x hx_lim hx_zero hx_ge
  have hconst : Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hx_zero _ hx_ge] using tendsto_const_nhds (x := (0 : ℝ))
  exact tendsto_nhds_unique hx_lim hconst

private def halfZeroJetSubmodule (m n : ℕ) :
    Submodule ℝ (Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) where
  carrier := {jets | jets ⟨0, Nat.succ_pos _⟩ = 0 ∧
    ∀ j : Fin (2 ^ n + 1), (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) → jets j = 0}
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  add_mem' {j₁ j₂} h₁ h₂ :=
    ⟨by simp only [Pi.add_apply, h₁.1, h₂.1, add_zero],
      fun j hj ↦ by simp only [Pi.add_apply, h₁.2 j hj, h₂.2 j hj, add_zero]⟩
  smul_mem' c {j₁} h₁ :=
    ⟨by simp only [Pi.smul_apply, h₁.1, smul_zero],
      fun j hj ↦ by simp only [Pi.smul_apply, h₁.2 j hj, smul_zero]⟩

private theorem two_pow_sub_one_le_iff {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (1 / 2 : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ↔ 2 ^ (n - 1) ≤ j := by
  have hhalf : ((2 ^ (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 := by
    have hn_eq : (n : ℤ) = ((n - 1 : ℕ) : ℤ) + 1 := by omega
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, hn_eq]
    have hexp : ((n - 1 : ℕ) : ℤ) + -(((n - 1 : ℕ) : ℤ) + 1) = -1 := by omega
    rw [hexp, zpow_neg_one, one_div]
  rw [← hhalf, mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)))]
  exact Nat.cast_le

private theorem dyadicHermiteSpline_eq_zero_of_half_le {m n : ℕ}
    {jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ}
    (h0 : jets ⟨0, Nat.succ_pos _⟩ = 0)
    (hhalf : ∀ j : Fin (2 ^ n + 1), (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) → jets j = 0)
    {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    dyadicHermiteSpline m n jets x = 0 := by
  have htop : jets ⟨2 ^ n, Nat.lt_succ_self _⟩ = 0 := by
    refine hhalf ⟨2 ^ n, Nat.lt_succ_self _⟩ ?_
    have h1 : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    linarith
  by_cases hx1 : 1 ≤ x
  · exact dyadicHermiteSpline_eq_zero_of_one_le htop hx1
  · have hx_lt1 : x < 1 := lt_of_not_ge hx1
    have hx_nn : 0 ≤ x := by linarith
    by_cases hn0 : n = 0
    · subst hn0
      have hx_mem : x ∈ Set.Icc ((0 : ℕ) * (2 : ℝ) ^ (-(0 : ℤ)))
          (((0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(0 : ℤ))) := by
        simpa using And.intro hx_nn hx_lt1.le
      exact dyadicHermiteSpline_eq_zero_on_interval (k := 0) (by norm_num) h0 htop hx_mem
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      set k : ℕ := Nat.floor ((2 : ℝ) ^ n * x)
      have hnn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg (by positivity) hx_nn
      have hlt_pow : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n := by
        simpa using mul_lt_mul_of_pos_left hx_lt1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
      have hk_lt : k < 2 ^ n := by
        have : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := (Nat.floor_le hnn).trans_lt (by simpa using hlt_pow)
        exact_mod_cast this
      have hk_ge : 2 ^ (n - 1) ≤ k := by
        refine Nat.le_floor ?_
        have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n * (1 / 2 : ℝ) := by
          have hn_eq : n = (n - 1) + 1 := by omega
          conv_rhs => rw [hn_eq, pow_succ]
          ring
        rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      have hx_mem : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
        refine ⟨?_, ?_⟩
        · calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
              ≤ ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) :=
                mul_le_mul_of_nonneg_right (Nat.floor_le hnn) (by positivity)
            _ = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
            _ = x := by rw [h2pow, mul_one]
        · push_cast
          calc x = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by rw [h2pow, mul_one]
            _ = ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) := by ring
            _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
                mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
      have hL : jets ⟨k, by omega⟩ = 0 :=
        hhalf ⟨k, by omega⟩ ((two_pow_sub_one_le_iff hn1 k).2 hk_ge)
      have hR : jets ⟨k + 1, by omega⟩ = 0 :=
        hhalf ⟨k + 1, by omega⟩ ((two_pow_sub_one_le_iff hn1 (k + 1)).2 (by omega))
      exact dyadicHermiteSpline_eq_zero_on_interval hk_lt hL hR hx_mem

/-- Level-`n` dyadic $C^m$ Hermite spline subspace whose knot jets vanish at `0` and at all knots
`j * 2 ^ (-n) ≥ 1 / 2`. -/
def dyadicHermiteHalfZeroSubmodule (m n : ℕ) : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  (halfZeroJetSubmodule m n).map (dyadicHermiteToLp m n)

/-- Membership characterization for `dyadicHermiteHalfZeroSubmodule`. -/
theorem mem_dyadicHermiteHalfZeroSubmodule_iff (m n : ℕ) (f : Lp ℝ 2 unitIccComapMeasure) :
    f ∈ dyadicHermiteHalfZeroSubmodule m n ↔
      ∃ jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ,
        jets ⟨0, Nat.succ_pos _⟩ = 0 ∧
        (∀ j : Fin (2 ^ n + 1),
          (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) → jets j = 0) ∧
        dyadicHermiteToLp m n jets = f := by
  simp only [dyadicHermiteHalfZeroSubmodule, Submodule.mem_map, halfZeroJetSubmodule,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, and_assoc]

/-- The half-zero dyadic Hermite spline subspaces form an increasing chain with respect to `n`. -/
theorem dyadicHermiteHalfZeroSubmodule_mono (m : ℕ) :
    Monotone (dyadicHermiteHalfZeroSubmodule m) := by
  intro n₁ n₂ hle f hf
  rcases (mem_dyadicHermiteHalfZeroSubmodule_iff m n₁ f).1 hf with ⟨jets, h0, hhalf, rfl⟩
  let jets' : Fin (2 ^ n₂ + 1) → Fin (m + 1) → ℝ :=
    fun k r ↦ iteratedDeriv r.1 (dyadicHermiteSpline m n₁ jets)
      ((k.1 : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)))
  refine (mem_dyadicHermiteHalfZeroSubmodule_iff m n₂ _).2 ⟨jets', ?_, ?_, ?_⟩
  · ext r
    have hzero := iteratedDeriv_dyadicHermiteSpline_knot m n₁ jets ⟨0, Nat.succ_pos _⟩ r
    rw [h0] at hzero
    simpa [jets'] using hzero
  · intro j hj
    ext r
    have hcd : ContDiff ℝ r.1 (dyadicHermiteSpline m n₁ jets) :=
      (contDiff_dyadicHermiteSpline m n₁ jets).of_le
        (by exact_mod_cast Nat.le_of_lt_succ r.2)
    have hcongr : iteratedDeriv r.1 (dyadicHermiteSpline m n₁ jets)
          ((j.1 : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ))) =
        iteratedDeriv r.1 (fun _ : ℝ ↦ (0 : ℝ)) ((j.1 : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ))) := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 / 2 : ℝ)) hcd.contDiffAt hj,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 / 2 : ℝ))
          contDiff_const.contDiffAt hj]
      exact iteratedDerivWithin_congr
        (fun y hy ↦ dyadicHermiteSpline_eq_zero_of_half_le h0 hhalf hy) hj
    simpa [jets', iteratedDeriv_const_zero] using hcongr
  · have hC : dyadicHermiteSplineC m n₂ jets' = dyadicHermiteSplineC m n₁ jets := by
      ext x
      exact dyadicHermiteSpline_refine_eq hle jets x
    simp [hC]

/-- Every half-zero dyadic Hermite spline belongs to `halfZeroL2Submodule`. -/
theorem dyadicHermiteHalfZeroSubmodule_le_halfZeroL2Submodule (m n : ℕ) :
    dyadicHermiteHalfZeroSubmodule m n ≤ halfZeroL2Submodule := by
  intro f hf
  rcases (mem_dyadicHermiteHalfZeroSubmodule_iff m n f).1 hf with ⟨jets, h0, hhalf, rfl⟩
  rw [mem_halfZeroL2Submodule_iff]
  filter_upwards [(dyadicHermiteSplineC m n jets).coeFn_toLp (p := 2) (μ := unitIccComapMeasure)
    (𝕜 := ℝ)] with x hx hx_ge
  rw [dyadicHermiteToLp_apply, hx, dyadicHermiteSplineC_apply]
  exact dyadicHermiteSpline_eq_zero_of_half_le h0 hhalf hx_ge

/-- Every level-`n` half-zero dyadic Hermite spline subspace is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_dyadicHermiteHalfZeroSubmodule (m n : ℕ) :
    FiniteDimensional ℝ (dyadicHermiteHalfZeroSubmodule m n) := by
  have := finiteDimensional_dyadicHermiteSubmodule m n
  exact FiniteDimensional.of_injective (Submodule.inclusion
    (show dyadicHermiteHalfZeroSubmodule m n ≤ dyadicHermiteSubmodule m n from by
      rintro f hf
      rcases (mem_dyadicHermiteHalfZeroSubmodule_iff m n f).1 hf with ⟨jets, _, _, rfl⟩
      exact ⟨jets, rfl⟩))
    (Submodule.inclusion_injective _)

private def halfZeroJetEquiv (m n : ℕ) (hn : 1 ≤ n) :
    (Fin (2 ^ (n - 1) - 1) → Fin (m + 1) → ℝ) ≃ₗ[ℝ] halfZeroJetSubmodule m n where
  toFun v :=
    ⟨fun j ↦ if h : 1 ≤ j.1 ∧ j.1 < 2 ^ (n - 1) then
        v ⟨j.1 - 1, by omega⟩
      else 0,
      ⟨by simp, fun j hj ↦ by
        have hge : 2 ^ (n - 1) ≤ j.1 := (two_pow_sub_one_le_iff hn j.1).1 hj
        have hnot : ¬ (1 ≤ j.1 ∧ j.1 < 2 ^ (n - 1)) := by omega
        simp [hnot]⟩⟩
  invFun jets i := jets.1 ⟨i.1 + 1, by
    have hpow : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
    omega⟩
  map_add' v w := by
    apply Subtype.ext; ext j r
    by_cases h : 1 ≤ j.1 ∧ j.1 < 2 ^ (n - 1) <;> simp [h]
  map_smul' c v := by
    apply Subtype.ext; ext j r
    by_cases h : 1 ≤ j.1 ∧ j.1 < 2 ^ (n - 1) <;> simp [h]
  left_inv v := by
    ext i r
    have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < 2 ^ (n - 1) := by
      have hi := i.2
      have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      omega
    simp [h1]
  right_inv jets := by
    apply Subtype.ext; ext j r
    by_cases h : 1 ≤ j.1 ∧ j.1 < 2 ^ (n - 1)
    · have hsub : j.1 - 1 + 1 = j.1 := by omega
      simp [h, hsub]
    · simp only [h, ↓reduceDIte, Pi.zero_apply]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0
        rw [hj_eq, jets.2.1]; rfl
      · have hj_ge : 2 ^ (n - 1) ≤ j.1 := by omega
        rw [jets.2.2 j ((two_pow_sub_one_le_iff hn j.1).2 hj_ge)]; rfl

/-- Exact dimension `(2 ^ (n - 1) - 1) * (m + 1)` of `dyadicHermiteHalfZeroSubmodule m n` for
`1 ≤ n`. -/
theorem finrank_dyadicHermiteHalfZeroSubmodule (m n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (dyadicHermiteHalfZeroSubmodule m n) = (2 ^ (n - 1) - 1) * (m + 1) := by
  have heq : Module.finrank ℝ (dyadicHermiteHalfZeroSubmodule m n) =
      Module.finrank ℝ (halfZeroJetSubmodule m n) := by
    rw [dyadicHermiteHalfZeroSubmodule]
    exact ((halfZeroJetSubmodule m n).equivMapOfInjective (dyadicHermiteToLp m n)
      (dyadicHermiteToLp_injective m n)).finrank_eq.symm
  rw [heq, ← (halfZeroJetEquiv m n hn).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- The half-zero dyadic Hermite spline subspaces achieve arbitrarily large finite dimension. -/
theorem exists_finrank_le_dyadicHermiteHalfZeroSubmodule (m N : ℕ) :
    ∃ K : ℕ, N ≤ Module.finrank ℝ (dyadicHermiteHalfZeroSubmodule m K) := by
  refine ⟨N + 2, ?_⟩
  rw [finrank_dyadicHermiteHalfZeroSubmodule m (N + 2) (by omega)]
  have hsub : N + 2 - 1 = N + 1 := by omega
  rw [hsub]
  have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h2 : N ≤ 2 ^ (N + 1) - 1 := by omega
  calc N ≤ 2 ^ (N + 1) - 1 := h2
    _ = (2 ^ (N + 1) - 1) * 1 := (mul_one _).symm
    _ ≤ (2 ^ (N + 1) - 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos m)

/-! ### 4. Uniform Hermite approximation and $L^2([0, 1])$ density -/

private theorem exists_dyadic_cell_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ n ∧
      x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
  have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hnat : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by push_cast; exact h2pow
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) zero_lt_one, ?_, ?_⟩
    · rw [← hnat]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (by positivity)
    · rw [Nat.sub_add_cancel Nat.one_le_two_pow, hnat]
  · set k : ℕ := Nat.floor ((2 : ℝ) ^ n * x)
    have hnn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg (by positivity) hx.1
    have hlt_pow : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n := by
      simpa using mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hk_lt : k < 2 ^ n := by
      have : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := (Nat.floor_le hnn).trans_lt (by simpa using hlt_pow)
      exact_mod_cast this
    refine ⟨k, hk_lt, ?_, ?_⟩
    · calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
          ≤ ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hnn) (by positivity)
        _ = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
        _ = x := by rw [h2pow, mul_one]
    · push_cast
      calc x = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by rw [h2pow, mul_one]
        _ = ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) := by ring
        _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)

private theorem exists_uniform_deriv_bound (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : Fin (m + 2)) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |iteratedDeriv r.1 φ x| ≤ M := by
  have hbdd (r : Fin (m + 2)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv r.1 φ x| ≤ B := by
    have hcont : Continuous (fun x ↦ |iteratedDeriv r.1 φ x|) :=
      (hφ.continuous_iteratedDeriv r.1 (by exact_mod_cast Nat.le_of_lt_succ r.2)).abs
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn with ⟨B, hB⟩
    refine ⟨max B 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hle := hB x hx
    rw [Real.norm_eq_abs, abs_abs] at hle
    exact hle.trans (le_max_left _ _)
  choose B hB_nn hB using hbdd
  refine ⟨∑ r : Fin (m + 2), B r, Finset.sum_nonneg fun r _ ↦ hB_nn r, fun r x hx ↦ ?_⟩
  exact (hB r x hx).trans (Finset.single_le_sum (fun s _ ↦ hB_nn s) (Finset.mem_univ r))

/-- Quantitative $O(2^{-n})$ uniform error bound for dyadic $C^m$ Hermite interpolation of any
$C^{m+1}$ function on `[0, 1]`. -/
theorem exists_dyadicHermiteSpline_error_bound (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |dyadicHermiteSpline m n
        (fun k r ↦ iteratedDeriv r.1 φ ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) x - φ x| ≤
        B * (2 : ℝ) ^ (-(n : ℤ)) := by
  rcases exists_hermiteUnitPoly_bound m with ⟨C, hC_nn, hC⟩
  rcases exists_uniform_deriv_bound m hφ with ⟨M, hM_nn, hM⟩
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |φ b - φ a| ≤ M * |b - a| := by
    intro a ha b hb
    have hbd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ y‖ ≤ M := fun y hy ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      exact hM ⟨1, by omega⟩ y hy
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ ↦ (hdiff y).hasDerivAt.hasDerivWithinAt) hbd ha hb
  refine ⟨C * ((m + 1 : ℕ) : ℝ) * (2 * M) + M, by positivity, fun n x hx ↦ ?_⟩
  set h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hh_pos : 0 < h := by positivity
  have hh_le_one : h ≤ 1 := by
    rw [show h = ((2 : ℝ) ^ n)⁻¹ by simp [h, zpow_neg, zpow_natCast]]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rcases exists_dyadic_cell_Icc n hx with ⟨k, hk, hxk⟩
  set a : ℝ := (k : ℝ) * h
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have h2pow : (2 : ℝ) ^ n * h = 1 := by
    simp [h, zpow_neg, zpow_natCast]
  have hnat : ((2 ^ n : ℕ) : ℝ) * h = 1 := by push_cast; exact h2pow
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← hnat]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) hh_pos.le
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← hnat]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hh_pos.le
  have hba : b - a = h := by simp [a, b]; ring
  let jφ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ :=
    fun j r ↦ iteratedDeriv r.1 φ ((j.1 : ℝ) * h)
  let jc : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ :=
    fun j r ↦ iteratedDeriv r.1 (Polynomial.C (φ a)).eval ((j.1 : ℝ) * h)
  have hconst_repro : dyadicHermiteSpline m n jc x = φ a := by
    have hrepro := dyadicHermiteSpline_eq_eval_of_natDegree_le (m := m) (n := n)
      (p := Polynomial.C (φ a)) (by simp) hx
    rw [Polynomial.eval_C] at hrepro
    exact hrepro
  have hsub_spline : dyadicHermiteSpline m n jφ x - φ a =
      dyadicHermiteSpline m n (jφ - jc) x := by
    rw [← hconst_repro, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ jc,
      dyadicHermiteSpline_add, dyadicHermiteSpline_smul]
    simp
  have ht_mem : (2 : ℝ) ^ n * x - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have h1 : (k : ℝ) ≤ (2 : ℝ) ^ n * x := by
        calc (k : ℝ) = (2 : ℝ) ^ n * a := by simp only [a]; rw [← mul_assoc, mul_comm ((2 : ℝ) ^ n),
              mul_assoc, h2pow, mul_one]
          _ ≤ (2 : ℝ) ^ n * x := mul_le_mul_of_nonneg_left hxk.1 (by positivity)
      linarith
    · have h2 : (2 : ℝ) ^ n * x ≤ (k : ℝ) + 1 := by
        calc (2 : ℝ) ^ n * x ≤ (2 : ℝ) ^ n * b := mul_le_mul_of_nonneg_left hxk.2 (by positivity)
          _ = (k : ℝ) + 1 := by simp only [b]; push_cast; rw [mul_left_comm, h2pow, mul_one]
      linarith
  have hcell := dyadicHermiteSpline_on_cell m n (jφ - jc) hk hxk
  have hterm (r : Fin (m + 1)) :
      |h ^ r.1 * (jφ - jc) ⟨k, by omega⟩ r| + |h ^ r.1 * (jφ - jc) ⟨k + 1, by omega⟩ r| ≤
        2 * M * h := by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hjc0 : ∀ j : Fin (2 ^ n + 1), jc j r = φ a := fun j ↦ by
        simp [jc, hr0, iteratedDeriv_zero, Polynomial.eval_C]
      have hjφk : jφ ⟨k, by omega⟩ r = φ a := by simp [jφ, a, hr0, iteratedDeriv_zero]
      have hjφk1 : jφ ⟨k + 1, by omega⟩ r = φ b := by simp [jφ, b, hr0, iteratedDeriv_zero]
      simp only [hr0, pow_zero, one_mul, Pi.sub_apply, hjc0, hjφk, hjφk1, sub_self, abs_zero,
        zero_add]
      have hdiff_ab := hlip a ha_mem b hb_mem
      rw [hba, abs_of_pos hh_pos] at hdiff_ab
      nlinarith [hM_nn, hh_pos]
    · have hjc_pos : ∀ j : Fin (2 ^ n + 1), jc j r = 0 := fun j ↦ by
        have hceval : (Polynomial.C (φ a)).eval = fun _ : ℝ ↦ φ a := by
          ext; exact Polynomial.eval_C
        rw [show jc j r = iteratedDeriv r.1 (fun _ : ℝ ↦ φ a) ((j.1 : ℝ) * h) by
          simp only [jc, hceval]]
        simp [iteratedDeriv_const, Nat.ne_of_gt hrpos]
      have hpow_le : h ^ r.1 ≤ h := by
        calc h ^ r.1 ≤ h ^ 1 := pow_le_pow_of_le_one hh_pos.le hh_le_one hrpos
          _ = h := pow_one h
      have hL : |jφ ⟨k, by omega⟩ r| ≤ M := hM ⟨r.1, by omega⟩ a ha_mem
      have hR : |jφ ⟨k + 1, by omega⟩ r| ≤ M := hM ⟨r.1, by omega⟩ b hb_mem
      simp only [Pi.sub_apply, hjc_pos, sub_zero, abs_mul, abs_pow, abs_of_pos hh_pos]
      have h1 : h ^ r.1 * |jφ ⟨k, by omega⟩ r| ≤ h * M :=
        mul_le_mul hpow_le hL (abs_nonneg _) hh_pos.le
      have h2 : h ^ r.1 * |jφ ⟨k + 1, by omega⟩ r| ≤ h * M :=
        mul_le_mul hpow_le hR (abs_nonneg _) hh_pos.le
      linarith
  have hspline_err : |dyadicHermiteSpline m n jφ x - φ a| ≤
      C * ((m + 1 : ℕ) : ℝ) * (2 * M) * h := by
    rw [hsub_spline, hcell]
    refine (hC _ _ _ ht_mem).trans ?_
    have hsum : ∑ r : Fin (m + 1),
        (|h ^ r.1 * (jφ - jc) ⟨k, by omega⟩ r| + |h ^ r.1 * (jφ - jc) ⟨k + 1, by omega⟩ r|) ≤
        ((m + 1 : ℕ) : ℝ) * (2 * M * h) := by
      calc ∑ r : Fin (m + 1),
            (|h ^ r.1 * (jφ - jc) ⟨k, by omega⟩ r| + |h ^ r.1 * (jφ - jc) ⟨k + 1, by omega⟩ r|)
          ≤ ∑ _r : Fin (m + 1), (2 * M * h) := Finset.sum_le_sum fun r _ ↦ hterm r
        _ = ((m + 1 : ℕ) : ℝ) * (2 * M * h) := by simp
    calc C * ∑ r : Fin (m + 1),
          (|h ^ r.1 * (jφ - jc) ⟨k, by omega⟩ r| + |h ^ r.1 * (jφ - jc) ⟨k + 1, by omega⟩ r|)
        ≤ C * (((m + 1 : ℕ) : ℝ) * (2 * M * h)) := mul_le_mul_of_nonneg_left hsum hC_nn
      _ = C * ((m + 1 : ℕ) : ℝ) * (2 * M) * h := by ring
  have hφ_err : |φ x - φ a| ≤ M * h := by
    have h1 := hlip a ha_mem x hx
    have hxa : |x - a| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.2 hxk.1)]
      linarith [hxk.2, hba]
    exact h1.trans (mul_le_mul_of_nonneg_left hxa hM_nn)
  calc |dyadicHermiteSpline m n jφ x - φ x|
      = |(dyadicHermiteSpline m n jφ x - φ a) - (φ x - φ a)| := by ring_nf
    _ ≤ |dyadicHermiteSpline m n jφ x - φ a| + |φ x - φ a| := abs_sub _ _
    _ ≤ C * ((m + 1 : ℕ) : ℝ) * (2 * M) * h + M * h := add_le_add hspline_err hφ_err
    _ = (C * ((m + 1 : ℕ) : ℝ) * (2 * M) + M) * h := by ring

/-- Uniform convergence on `[0, 1]` of the dyadic $C^m$ Hermite interpolants of any $C^{m+1}$
function `φ : ℝ → ℝ`. -/
theorem tendsto_dyadicHermiteSplineC_of_contDiff (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) :
    Tendsto
      (fun n ↦ dyadicHermiteSplineC m n
        (fun k r ↦ iteratedDeriv r.1 φ ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))))
      atTop
      (𝓝 ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ φ x, hφ.continuous.comp continuous_subtype_val⟩) := by
  rcases exists_dyadicHermiteSpline_error_bound m hφ with ⟨B, hB_nn, hB⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ B * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        B
  rcases (Metric.tendsto_atTop.1 hlim) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_le :
      ‖dyadicHermiteSplineC m n
          (fun k r ↦ iteratedDeriv r.1 φ ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) -
        ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ φ x, hφ.continuous.comp continuous_subtype_val⟩‖ ≤
        B * (1 / 2 : ℝ) ^ n := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    simpa only [ContinuousMap.sub_apply, dyadicHermiteSplineC_apply, ContinuousMap.coe_mk,
      Real.norm_eq_abs, hpow] using hB n x.1 x.2
  have hlt : B * (1 / 2 : ℝ) ^ n < ε := by
    have hspec := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    exact hspec
  exact hnorm_le.trans_lt hlt

private theorem memLp_extend_unitIcc (f : Lp ℝ 2 unitIccComapMeasure) :
    MemLp (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0) 2 volume := by
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0
  have h_emb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have haesm : AEStronglyMeasurable g volume := by
    rcases (Lp.aestronglyMeasurable f) with ⟨u, hu_sm, hu_ae⟩
    let u' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then u ⟨x, hx⟩ else 0
    have hu'_meas : Measurable u' := by
      have h1 : u' = Function.extend (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) u (fun _ ↦ 0) := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp only [u', hx, ↓reduceDIte]
          exact (Subtype.val_injective.extend_apply u (fun _ ↦ 0) ⟨x, hx⟩).symm
        · simp only [u', hx, ↓reduceDIte]
          rw [Function.extend_apply']
          rintro ⟨⟨y, hy⟩, rfl⟩
          exact hx hy
      rw [h1]
      exact h_emb.measurable_extend hu_sm.measurable measurable_const
    refine ⟨u', hu'_meas.stronglyMeasurable, ?_⟩
    change ∀ᵐ x ∂volume, g x = u' x
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ g x = u' x} = Subtype.val '' {y : Set.Icc (0 : ℝ) 1 | ¬ f y = u y} := by
      ext x
      constructor
      · intro hx
        by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
        · exact ⟨⟨x, hxI⟩,
            by simpa only [Set.mem_ofPred_eq, g, u', hxI, ↓reduceDIte] using hx, rfl⟩
        · exact absurd (by simp only [g, u', hxI, ↓reduceDIte]) hx
      · rintro ⟨⟨x, hxI⟩, hy, rfl⟩
        simpa only [Set.mem_ofPred_eq, g, u', hxI, ↓reduceDIte] using hy
    rw [hsub, ← unitIccComapMeasure_apply]
    exact ae_iff.1 hu_ae
  have hnorm_lt : eLpNorm g 2 volume < ⊤ := by
    have hf_lt : eLpNorm (f : Set.Icc (0 : ℝ) 1 → ℝ) 2 unitIccComapMeasure < ⊤ :=
      (Lp.memLp f).eLpNorm_lt_top
    have heq : eLpNorm g 2 volume = eLpNorm (f : Set.Icc (0 : ℝ) 1 → ℝ) 2 unitIccComapMeasure := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable f)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      have hsupp : (fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℝ)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℝ)) := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [hx]
        · rw [Set.indicator_of_notMem hx]
          simp only [g, hx, ↓reduceDIte, eNorm_zero]
          exact ENNReal.zero_rpow_of_pos (by norm_num)
      rw [hsupp, lintegral_indicator measurableSet_Icc]
      have hmap : Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) unitIccComapMeasure =
          volume.restrict (Set.Icc (0 : ℝ) 1) := by
        rw [unitIccComapMeasure_def, h_emb.map_comap, Subtype.range_coe]
      have hae_map : AEMeasurable (fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℝ))
          (Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) unitIccComapMeasure) := by
        rw [hmap]
        exact (haesm.eNorm.pow_const (2 : ℝ)).restrict
      rw [← hmap, lintegral_map' hae_map h_emb.measurable.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      simp only [g, x.2, ↓reduceDIte]
    rwa [heq]
  exact hnorm_lt

private theorem norm_toLp_sub_le_eLpNorm (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_memLp : MemLp φ 2 volume) (f : Lp ℝ 2 unitIccComapMeasure) :
    ‖(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ φ x,
        hφ_cont.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
        unitIccComapMeasure ℝ - f‖ ≤
      (eLpNorm (fun x : ℝ ↦ φ x -
        if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0) 2 volume).toReal := by
  let φC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ φ x, hφ_cont.comp continuous_subtype_val⟩
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0
  have hg : MemLp g 2 volume := memLp_extend_unitIcc f
  have hdiff : MemLp (fun x ↦ φ x - g x) 2 volume := hφ_memLp.sub hg
  have hsq_lhs : ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ ^ 2 =
      ∫ x in Set.Icc (0 : ℝ) 1, (φ x - g x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun x : Set.Icc (0 : ℝ) 1 ↦
        ⟪(φC.toLp 2 unitIccComapMeasure ℝ - f) x,
          (φC.toLp 2 unitIccComapMeasure ℝ - f) x⟫_ℝ) =ᵐ[unitIccComapMeasure]
        fun x ↦ (φ x - f x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (φC.toLp 2 unitIccComapMeasure ℝ) f,
        φC.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hsub hφx
      rw [hsub, Pi.sub_apply, hφx]
      simp [φC, sq]
    rw [integral_congr_ae hae]
    exact integral_unitIccComapMeasure_eq_setIntegral fun x ↦ by simp only [g, x.2, ↓reduceDIte]
  have hsq_rhs : (eLpNorm (fun x ↦ φ x - g x) 2 volume).toReal ^ 2 =
      ∫ x : ℝ, (φ x - g x) ^ 2 := by
    rw [← Lp.norm_toLp (fun x ↦ φ x - g x) hdiff, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiff.coeFn_toLp] with x hx
    simp [hx, sq]
  have hint : Integrable (fun x : ℝ ↦ (φ x - g x) ^ 2) volume := by
    simpa [sq] using hdiff.integrable_sq
  have hsq_le : ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ ^ 2 ≤
      (eLpNorm (fun x ↦ φ x - g x) 2 volume).toReal ^ 2 := by
    rw [hsq_lhs, hsq_rhs]
    exact setIntegral_le_integral hint (.of_forall fun x ↦ sq_nonneg _)
  nlinarith [norm_nonneg (φC.toLp 2 unitIccComapMeasure ℝ - f),
    ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ φ x - g x) 2 volume)]

private theorem exists_contDiff_tsupport_subset_Ioo_approx {b : ℝ} (hb_pos : 0 < b)
    (f : Lp ℝ 2 unitIccComapMeasure)
    (hf_zero : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂unitIccComapMeasure, b ≤ (x : ℝ) → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Set.Ioo (0 : ℝ) b ∧
      ∀ hcont : Continuous φ,
        ‖(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ φ x,
            hcont.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
            unitIccComapMeasure ℝ - f‖ < ε := by
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0
  have hg : MemLp g 2 volume := memLp_extend_unitIcc f
  have hg_zero_outside : ∀ᵐ x ∂volume, x ∉ Set.Ioo (0 : ℝ) b → g x = 0 := by
    have hae_b : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → b ≤ x → g x = 0 := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ (x ∈ Set.Icc (0 : ℝ) 1 → b ≤ x → g x = 0)} =
          Subtype.val '' {y : Set.Icc (0 : ℝ) 1 | ¬ (b ≤ (y : ℝ) → f y = 0)} := by
        ext x
        constructor
        · intro hx
          push Not at hx
          rcases hx with ⟨hxI, hxb, hne⟩
          exact ⟨⟨x, hxI⟩, by push Not; exact ⟨hxb, by simpa only [g, hxI, ↓reduceDIte] using hne⟩,
            rfl⟩
        · rintro ⟨⟨x, hxI⟩, hy, rfl⟩
          push Not at hy ⊢
          exact ⟨hxI, hy.1, by simpa only [g, hxI, ↓reduceDIte] using hy.2⟩
      rw [hsub, ← unitIccComapMeasure_apply]
      exact ae_iff.1 hf_zero
    have hae_ne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hae_b, hae_ne0] with x hx_b hx0 hx_not
    by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
    · have hx_pos : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
      have hxb : b ≤ x := by
        by_contra hlt
        exact hx_not ⟨hx_pos, lt_of_not_ge hlt⟩
      exact hx_b hxI hxb
    · simp only [g, hxI, ↓reduceDIte]
  let δseq : ℕ → ℝ := fun k ↦ b / (3 * ((k : ℝ) + 1))
  have hδ_pos (k : ℕ) : 0 < δseq k := by positivity
  have hδ_lt (k : ℕ) : δseq k < b / 2 := by
    have h1 : (2 : ℝ) < 3 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_div_of_pos_left hb_pos zero_lt_two h1
  let gseq : ℕ → ℝ → ℝ := fun k ↦ (Set.Ioo (δseq k) (b - δseq k)).indicator g
  have hlim_sq : Tendsto (fun k ↦ ∫ x : ℝ, (gseq k x - g x) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hlim0 : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hlim0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (g x) ^ 2) ?_ ?_ ?_ ?_
    · intro k
      have hk : MemLp (gseq k) 2 volume := hg.indicator measurableSet_Ioo.nullMeasurableSet
      exact ((hk.sub hg).aestronglyMeasurable).pow 2
    · simpa [sq] using hg.integrable_sq
    · intro k
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Set.Ioo (δseq k) (b - δseq k)
      · simp [gseq, hx, sq_nonneg]
      · simp [gseq, hx]
    · filter_upwards [hg_zero_outside] with x hx0
      by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) b
      · have hδ_lim : Tendsto δseq atTop (𝓝 (0 : ℝ)) := by
          have h1 : Tendsto (fun k : ℕ ↦ 3 * ((k : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num)
          exact tendsto_const_nhds.div_atTop h1
        have hev1 : ∀ᶠ k in atTop, δseq k < x :=
          hδ_lim.eventually (gt_mem_nhds hxIoo.1)
        have hev2 : ∀ᶠ k in atTop, δseq k < b - x :=
          hδ_lim.eventually (gt_mem_nhds (sub_pos.2 hxIoo.2))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev1, hev2] with k hk1 hk2
        have hmem : x ∈ Set.Ioo (δseq k) (b - δseq k) := ⟨hk1, by linarith⟩
        simp [gseq, hmem]
      · have hgx : g x = 0 := hx0 hxIoo
        refine tendsto_const_nhds.congr' (.of_forall fun k ↦ ?_)
        by_cases hmem : x ∈ Set.Ioo (δseq k) (b - δseq k) <;> simp [gseq, hmem, hgx]
  have hεsq : 0 < (ε / 3) ^ 2 := by positivity
  rcases (Metric.tendsto_atTop.1 hlim_sq) ((ε / 3) ^ 2) hεsq with ⟨K, hK⟩
  let δ : ℝ := δseq K
  let gδ : ℝ → ℝ := gseq K
  have hgδ_memLp : MemLp gδ 2 volume := hg.indicator measurableSet_Ioo.nullMeasurableSet
  have hdist_gδ : eLpNorm (gδ - g) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    have hdiff : MemLp (gδ - g) 2 volume := hgδ_memLp.sub hg
    have hsq_lt : ∫ x : ℝ, (gδ x - g x) ^ 2 < (ε / 3) ^ 2 := by
      have hspec := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)] at hspec
      exact hspec
    have hnorm_sq : (eLpNorm (gδ - g) 2 volume).toReal ^ 2 = ∫ x : ℝ, (gδ x - g x) ^ 2 := by
      rw [← Lp.norm_toLp (gδ - g) hdiff, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff.coeFn_toLp] with x hx
      simp [hx, sq]
    have htoReal_le : (eLpNorm (gδ - g) 2 volume).toReal ≤ ε / 3 := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (gδ - g) 2 volume), hε]
    rw [← ENNReal.ofReal_toReal hdiff.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  rcases hgδ_memLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (by positivity : 0 < ε / 3) with
    ⟨ψ, hψ_supp, hψ_smooth, hψ_err⟩
  let χ : ContDiffBump (b / 2 : ℝ) :=
    { rIn := b / 2 - δ
      rOut := b / 2 - δ / 2
      rIn_pos := sub_pos.2 (hδ_lt K)
      rIn_lt_rOut := by linarith [hδ_pos K] }
  let φ : ℝ → ℝ := fun x ↦ χ x * ψ x
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := χ.contDiff.mul hψ_smooth
  have hφ_supp : tsupport φ ⊆ Set.Ioo (0 : ℝ) b := by
    refine (tsupport_mul_subset_left (f := (χ : ℝ → ℝ)) (g := ψ)).trans ?_
    rw [χ.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have hrOut : χ.rOut = b / 2 - δ / 2 := rfl
    have hδp : 0 < δ := hδ_pos K
    exact ⟨by linarith [hrOut, hδp, hx.1], by linarith [hrOut, hδp, hx.2]⟩
  have hφ_memLp : MemLp φ 2 volume :=
    hφ_smooth.continuous.memLp_of_hasCompactSupport
      (hψ_supp.mul_left)
  have hχ_mul_gδ (x : ℝ) : χ x * gδ x = gδ x := by
    by_cases hx : x ∈ Set.Ioo δ (b - δ)
    · have hmem : x ∈ Metric.closedBall (b / 2) χ.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by dsimp [χ]; linarith [hx.1], by dsimp [χ]; linarith [hx.2]⟩
      rw [χ.one_of_mem_closedBall hmem, one_mul]
    · simp [gδ, gseq, δ, hx]
  have hφ_sub_gδ : eLpNorm (φ - gδ) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    have hle : eLpNorm (φ - gδ) 2 volume ≤ eLpNorm (gδ - ψ) 2 volume := by
      refine eLpNorm_mono_ae (hφ_memLp.sub hgδ_memLp).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hrew : (φ - gδ) x = -(χ x * (gδ - ψ) x) := by
        calc (φ - gδ) x = χ x * ψ x - gδ x := rfl
          _ = χ x * ψ x - χ x * gδ x := by rw [hχ_mul_gδ x]
          _ = -(χ x * (gδ - ψ) x) := by simp only [Pi.sub_apply]; ring
      rw [hrew, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
    exact hle.trans hψ_err
  have hφ_sub_g : eLpNorm (fun x : ℝ ↦ φ x - g x) 2 volume ≤ ENNReal.ofReal (2 * ε / 3) := by
    have hsplit : (fun x : ℝ ↦ φ x - g x) = (φ - gδ) + (gδ - g) := by ext x; simp
    rw [hsplit]
    calc eLpNorm ((φ - gδ) + (gδ - g)) 2 volume
        ≤ eLpNorm (φ - gδ) 2 volume + eLpNorm (gδ - g) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add hφ_sub_gδ hdist_gδ
      _ = ENNReal.ofReal (2 * ε / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ⟨φ, hφ_smooth, hφ_supp, fun hcont ↦ ?_⟩
  have hle := norm_toLp_sub_le_eLpNorm φ hcont hφ_memLp f
  have htoReal : (eLpNorm (fun x : ℝ ↦ φ x - g x) 2 volume).toReal ≤ 2 * ε / 3 := by
    calc (eLpNorm (fun x : ℝ ↦ φ x - g x) 2 volume).toReal
        ≤ (ENNReal.ofReal (2 * ε / 3)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_sub_g
      _ = 2 * ε / 3 := ENNReal.toReal_ofReal (by positivity)
  linarith

private theorem iteratedDeriv_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport φ) (r : ℕ) : iteratedDeriv r φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  simp [hev.iteratedDeriv_eq]

/-- $L^2([0, 1])$ density of the half-zero dyadic $C^m$ Hermite spline chain inside
`halfZeroL2Submodule`. -/
theorem halfZeroL2Submodule_le_topologicalClosure_iSup_dyadicHermiteHalfZeroSubmodule (m : ℕ) :
    halfZeroL2Submodule ≤ (⨆ K : ℕ, dyadicHermiteHalfZeroSubmodule m K).topologicalClosure := by
  intro f hf
  change f ∈ closure ((⨆ K : ℕ, dyadicHermiteHalfZeroSubmodule m K :
    Submodule ℝ (Lp ℝ 2 unitIccComapMeasure)) : Set (Lp ℝ 2 unitIccComapMeasure))
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases exists_contDiff_tsupport_subset_Ioo_approx (b := 1 / 2) (by norm_num)
      f hf (half_pos hε) with ⟨φ, hφ_smooth, hφ_supp, hφ_approx⟩
  have hφ_m1 : ContDiff ℝ (m + 1 : ℕ) φ := hφ_smooth.of_le (by simp)
  let φC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ φ x, hφ_smooth.continuous.comp continuous_subtype_val⟩
  have htend := tendsto_dyadicHermiteSplineC_of_contDiff m hφ_m1
  rcases (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε) with ⟨N, hN⟩
  let jets : Fin (2 ^ N + 1) → Fin (m + 1) → ℝ :=
    fun k r ↦ iteratedDeriv r.1 φ ((k.1 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
  have hmem_N : dyadicHermiteToLp m N jets ∈ dyadicHermiteHalfZeroSubmodule m N := by
    refine (mem_dyadicHermiteHalfZeroSubmodule_iff m N _).2 ⟨jets, ?_, ?_, rfl⟩
    · ext r
      have h0_not : (0 : ℝ) ∉ tsupport φ := fun h ↦ by
        have := hφ_supp h; norm_num at this
      simpa [jets] using iteratedDeriv_eq_zero_of_notMem_tsupport h0_not r.1
    · intro j hj
      ext r
      have hj_not : (j.1 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) ∉ tsupport φ := fun h ↦ by
        have := hφ_supp h; linarith [this.2]
      exact iteratedDeriv_eq_zero_of_notMem_tsupport hj_not r.1
  refine ⟨dyadicHermiteToLp m N jets,
    Submodule.mem_iSup_of_mem N hmem_N, ?_⟩
  have hdist1 : ‖dyadicHermiteToLp m N jets - φC.toLp 2 unitIccComapMeasure ℝ‖ < ε / 2 := by
    rw [dyadicHermiteToLp_apply, ← map_sub]
    calc ‖(dyadicHermiteSplineC m N jets - φC).toLp 2 unitIccComapMeasure ℝ‖
        ≤ ‖dyadicHermiteSplineC m N jets - φC‖ := norm_toLp_unitIccComapMeasure_le_norm _
      _ = dist (dyadicHermiteSplineC m N jets) φC := (dist_eq_norm _ _).symm
      _ < ε / 2 := hN N le_rfl
  have hdist2 : ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ < ε / 2 :=
    hφ_approx hφ_smooth.continuous
  rw [dist_eq_norm]
  calc ‖f - dyadicHermiteToLp m N jets‖
      = ‖(f - φC.toLp 2 unitIccComapMeasure ℝ) +
          (φC.toLp 2 unitIccComapMeasure ℝ - dyadicHermiteToLp m N jets)‖ := by abel_nf
    _ ≤ ‖f - φC.toLp 2 unitIccComapMeasure ℝ‖ +
          ‖φC.toLp 2 unitIccComapMeasure ℝ - dyadicHermiteToLp m N jets‖ := norm_add_le _ _
    _ = ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ +
          ‖dyadicHermiteToLp m N jets - φC.toLp 2 unitIccComapMeasure ℝ‖ := by
        rw [norm_sub_rev f (φC.toLp 2 unitIccComapMeasure ℝ),
          norm_sub_rev (φC.toLp 2 unitIccComapMeasure ℝ) (dyadicHermiteToLp m N jets)]
    _ < ε / 2 + ε / 2 := add_lt_add hdist2 hdist1
    _ = ε := add_halves ε

/-- Global $L^2([0, 1])$ density of the dyadic $C^m$ Hermite spline chain. -/
theorem dense_iSup_dyadicHermiteSubmodule (m : ℕ) :
    (⨆ n : ℕ, dyadicHermiteSubmodule m n).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  change f ∈ closure ((⨆ n : ℕ, dyadicHermiteSubmodule m n :
    Submodule ℝ (Lp ℝ 2 unitIccComapMeasure)) : Set (Lp ℝ 2 unitIccComapMeasure))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf_one : ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂unitIccComapMeasure, (1 : ℝ) ≤ (x : ℝ) → f x = 0 := by
    rw [ae_iff]
    have hsub : {x : Set.Icc (0 : ℝ) 1 | ¬ ((1 : ℝ) ≤ (x : ℝ) → f x = 0)} ⊆
        {⟨1, right_mem_Icc.2 zero_le_one⟩} := by
      intro x hx
      push Not at hx
      exact Set.mem_singleton_iff.2 (Subtype.ext (le_antisymm x.2.2 hx.1))
    refine measure_mono_null hsub ?_
    rw [unitIccComapMeasure_apply, Set.image_singleton, Real.volume_singleton]
  rcases exists_contDiff_tsupport_subset_Ioo_approx (b := 1) zero_lt_one
      f hf_one (half_pos hε) with ⟨φ, hφ_smooth, _, hφ_approx⟩
  have hφ_m1 : ContDiff ℝ (m + 1 : ℕ) φ := hφ_smooth.of_le (by simp)
  let φC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ φ x, hφ_smooth.continuous.comp continuous_subtype_val⟩
  have htend := tendsto_dyadicHermiteSplineC_of_contDiff m hφ_m1
  rcases (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε) with ⟨N, hN⟩
  let jets : Fin (2 ^ N + 1) → Fin (m + 1) → ℝ :=
    fun k r ↦ iteratedDeriv r.1 φ ((k.1 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
  refine ⟨dyadicHermiteToLp m N jets,
    Submodule.mem_iSup_of_mem N ⟨jets, rfl⟩, ?_⟩
  have hdist1 : ‖dyadicHermiteToLp m N jets - φC.toLp 2 unitIccComapMeasure ℝ‖ < ε / 2 := by
    rw [dyadicHermiteToLp_apply, ← map_sub]
    calc ‖(dyadicHermiteSplineC m N jets - φC).toLp 2 unitIccComapMeasure ℝ‖
        ≤ ‖dyadicHermiteSplineC m N jets - φC‖ := norm_toLp_unitIccComapMeasure_le_norm _
      _ = dist (dyadicHermiteSplineC m N jets) φC := (dist_eq_norm _ _).symm
      _ < ε / 2 := hN N le_rfl
  have hdist2 : ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ < ε / 2 :=
    hφ_approx hφ_smooth.continuous
  rw [dist_eq_norm]
  calc ‖f - dyadicHermiteToLp m N jets‖
      = ‖(f - φC.toLp 2 unitIccComapMeasure ℝ) +
          (φC.toLp 2 unitIccComapMeasure ℝ - dyadicHermiteToLp m N jets)‖ := by abel_nf
    _ ≤ ‖f - φC.toLp 2 unitIccComapMeasure ℝ‖ +
          ‖φC.toLp 2 unitIccComapMeasure ℝ - dyadicHermiteToLp m N jets‖ := norm_add_le _ _
    _ = ‖φC.toLp 2 unitIccComapMeasure ℝ - f‖ +
          ‖dyadicHermiteToLp m N jets - φC.toLp 2 unitIccComapMeasure ℝ‖ := by
        rw [norm_sub_rev f (φC.toLp 2 unitIccComapMeasure ℝ),
          norm_sub_rev (φC.toLp 2 unitIccComapMeasure ℝ) (dyadicHermiteToLp m N jets)]
    _ < ε / 2 + ε / 2 := add_lt_add hdist2 hdist1
    _ = ε := add_halves ε

end PaperLib.MeasureTheory
