module

public import PaperLib.Geometry.Metric.PUniformlyConvex.Barycenter

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Data.EReal.Operations

/-!
# $p$-Proximal Mappings in $p$-Uniformly Convex Metric Spaces

This module develops the theory of $p$-Moreau--Yosida envelopes and $p$-proximal mappings of
proper, lower semicontinuous, geodesically convex extended-real functionals on complete
$p$-uniformly convex metric spaces:

- Proper (`Metric.IsProperERealFun`) and geodesically convex (`Metric.IsGeodesicallyConvexFun`)
  extended-real functions `X → EReal`, with real-coercion and convex-indicator constructors.
- The $p$-Moreau--Yosida envelope (`Metric.pMoreauYosida`) and $p$-proximal point predicate
  (`Metric.IsPProximalPt`).
- Lower boundedness on closed balls (`Metric.bddBelow_on_closedBall_of_lowerSemicontinuous`), global
  affine lower bounds (`Metric.exists_affine_le_of_isProper_of_lowerSemicontinuous`), finiteness of
  the $p$-Moreau--Yosida envelope (`Metric.pMoreauYosida_ne_bot`, `Metric.pMoreauYosida_ne_top`),
  existence and uniqueness of $p$-proximal points (`Metric.existsUnique_isPProximalPt`), and the
  single-valued proximal operator `Metric.pProx`.
- Fixed-point characterization of global minimizers (`Metric.isFixedPt_pProx_iff_isMinOn`) and
  identification of the proximal mapping of a convex indicator with the Chebyshev nearest-point
  projection (`Metric.pProx_indicator_eq_pUniformProj`).
- The four-point variational inequality (`Metric.dist_pProx_rpow_le`), $1$-Lipschitz continuity
  (nonexpansiveness) of the $2$-proximal mapping on Hadamard ($\mathrm{CAT}(0)$) spaces
  (`Metric.lipschitzWith_one_pProx_two`), and concrete witnesses on $\mathbb{R}$
  (`Metric.pProx_const`, `Metric.pProx_zero_real`, `Metric.pProx_half_sq_real`,
  `Metric.pProx_zero_real_four`, `Metric.not_isGeodesicallyConvexFun_neg_sq_real`).

## Main declarations

- `Metric.IsProperERealFun`, `Metric.IsGeodesicallyConvexFun`: proper and geodesically convex
  extended-real functionals.
- `Metric.pMoreauYosida`, `Metric.IsPProximalPt`: $p$-Moreau--Yosida envelope and $p$-proximal
  point relation.
- `Metric.bddBelow_on_closedBall_of_lowerSemicontinuous`,
  `Metric.exists_affine_le_of_isProper_of_lowerSemicontinuous`: closed-ball lower bounds and global
  affine lower bounds for proper lower semicontinuous geodesically convex functionals.
- `Metric.existsUnique_isPProximalPt`, `Metric.pProx`: existence, uniqueness, and operator API for
  the $p$-proximal mapping.
- `Metric.isFixedPt_pProx_iff_isMinOn`, `Metric.pProx_indicator_eq_pUniformProj`: fixed-point
  characterization of global minimizers and specialization to metric projections.
- `Metric.dist_pProx_rpow_le`, `Metric.lipschitzWith_one_pProx_two`: four-point variational
  inequality and $\mathrm{CAT}(0)$ $1$-Lipschitz continuity.
-/

open Filter Set
open scoped Topology

namespace Metric

@[expose] public section

/-! ### Private analytic helpers -/

private lemma add_one_sub_mul_le_of_forall_Ioo {a b d : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ d) : a + b ≤ d := by
  have htend : Tendsto (fun t : ℝ ↦ a + (1 - t) * b) (𝓝[>] 0) (𝓝 (a + b)) := by
    simpa only [sub_zero, one_mul] using
      ((Continuous.tendsto (f := fun t : ℝ ↦ a + (1 - t) * b) (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds)
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact h t ht

private lemma le_of_forall_Ioo_add_rpow_sub_one {rx rz C p : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, rx ≤ rz + t ^ (p - 1) * C) : rx ≤ rz := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have htend : Tendsto (fun t : ℝ ↦ rz + t ^ (p - 1) * C) (𝓝[>] 0) (𝓝 rz) := by
    have hpow : Continuous (fun t : ℝ ↦ rz + t ^ (p - 1) * C) :=
      continuous_const.add ((Real.continuous_rpow_const hp1.le).mul continuous_const)
    simpa only [Real.zero_rpow hp1.ne', zero_mul, add_zero] using
      ((hpow.tendsto 0).mono_left nhdsWithin_le_nhds)
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact h t ht

private lemma exists_le_rpow_div_sub_mul {p α K : ℝ} (hp : 1 < p) (hα : 0 < α) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → C ≤ u ^ p / α - K * u := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set R : ℝ := (K * α) ^ (1 / (p - 1))
  have hR : 0 ≤ R := Real.rpow_nonneg (mul_nonneg hK hα.le) _
  refine ⟨-(K * R), fun u hu ↦ ?_⟩
  rcases le_or_gt u R with huR | hRu
  · have hdiv : 0 ≤ u ^ p / α := div_nonneg (Real.rpow_nonneg hu p) hα.le
    have hmul : K * u ≤ K * R := mul_le_mul_of_nonneg_left huR hK
    linarith
  · have hu_pos : 0 < u := hR.trans_lt hRu
    have hKa : K * α = R ^ (p - 1) := by
      dsimp only [R]
      rw [one_div, Real.rpow_inv_rpow (mul_nonneg hK hα.le) hp1.ne']
    have hpow_le : K * α ≤ u ^ (p - 1) := by
      rw [hKa]
      exact Real.rpow_le_rpow hR hRu.le hp1.le
    have hmul_u : K * α * u ≤ u ^ p := by
      calc K * α * u ≤ u ^ (p - 1) * u := mul_le_mul_of_nonneg_right hpow_le hu
        _ = u ^ (p - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((p - 1) + 1) := (Real.rpow_add hu_pos (p - 1) 1).symm
        _ = u ^ p := by ring_nf
    have hku : K * u ≤ u ^ p / α := (le_div_iff₀ hα).2 (by linarith)
    have hKR : 0 ≤ K * R := mul_nonneg hK hR
    linarith

/-! ### Proper and Geodesically Convex Extended-Real Functions -/

/-- An extended-real function `f : X → EReal` is *proper* if it never takes the value `⊥` and is
finite (`≠ ⊤`) at some point `x₀ : X`. -/
def IsProperERealFun {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x₀, f x₀ ≠ ⊤

/-- Definitional equality for `Metric.IsProperERealFun`. -/
theorem isProperERealFun_def {X : Type*} (f : X → EReal) :
    IsProperERealFun f = ((∀ x, f x ≠ ⊥) ∧ ∃ x₀, f x₀ ≠ ⊤) :=
  (rfl)

/-- Logical characterization of `Metric.IsProperERealFun`. -/
@[simp, grind =]
theorem isProperERealFun_iff {X : Type*} {f : X → EReal} :
    IsProperERealFun f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x₀, f x₀ ≠ ⊤ :=
  Iff.rfl

/-- A proper extended-real function never takes the value `⊥`. -/
theorem IsProperERealFun.ne_bot {X : Type*} {f : X → EReal} (hf : IsProperERealFun f) (x : X) :
    f x ≠ ⊥ :=
  hf.1 x

/-- A proper extended-real function is not `⊤` at some point. -/
theorem IsProperERealFun.exists_ne_top {X : Type*} {f : X → EReal} (hf : IsProperERealFun f) :
    ∃ x₀, f x₀ ≠ ⊤ :=
  hf.2

/-- Any real-valued function on a nonempty type is proper when coerced to `EReal`. -/
theorem isProperERealFun_of_coe {X : Type*} [Nonempty X] (f : X → ℝ) :
    IsProperERealFun (fun x ↦ (f x : EReal)) :=
  ⟨fun x ↦ EReal.coe_ne_bot (f x), let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, EReal.coe_ne_top (f x₀)⟩⟩

/-- An extended-real function equal to the convex indicator of a nonempty set `C` is proper. -/
theorem isProperERealFun_of_indicator {X : Type*} {C : Set X} [DecidablePred (· ∈ C)]
    (hC : C.Nonempty) {f : X → EReal} (hf : ∀ z, f z = if z ∈ C then (0 : EReal) else ⊤) :
    IsProperERealFun f := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hf x]
    split_ifs <;> simp
  · obtain ⟨x₀, hx₀⟩ := hC
    refine ⟨x₀, ?_⟩
    rw [hf x₀]
    split_ifs
    exact EReal.zero_ne_top

/-- An extended-real function `f : X → EReal` on a pseudometric space is *geodesically convex* if
along every constant-speed minimizing geodesic segment `γ` from `x` to `y` and every
`t ∈ [0, 1]`, `f (γ t) ≤ (1 - t) * f x + t * f y`. -/
def IsGeodesicallyConvexFun {X : Type*} [PseudoMetricSpace X] (f : X → EReal) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1,
    f (γ t) ≤ ((1 - t : ℝ) : EReal) * f x + (t : EReal) * f y

/-- Definitional equality for `Metric.IsGeodesicallyConvexFun`. -/
theorem isGeodesicallyConvexFun_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal) :
    IsGeodesicallyConvexFun f =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) ≤ ((1 - t : ℝ) : EReal) * f x + (t : EReal) * f y) :=
  (rfl)

/-- Logical characterization of `Metric.IsGeodesicallyConvexFun` in simp normal form. -/
@[simp, grind =]
theorem isGeodesicallyConvexFun_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal} :
    IsGeodesicallyConvexFun f ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) ≤ (1 - (t : EReal)) * f x + (t : EReal) * f y := by
  simp only [IsGeodesicallyConvexFun, EReal.coe_sub, EReal.coe_one]

/-- Specialization of geodesic convexity to the canonical geodesic bicombing
`Metric.pUniformGeodesic`. -/
theorem IsGeodesicallyConvexFun.apply_pUniformGeodesic {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {f : X → EReal} (hf : IsGeodesicallyConvexFun f) (x y : X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (pUniformGeodesic x y t) ≤ ((1 - t : ℝ) : EReal) * f x + (t : EReal) * f y :=
  hf (isGeodesicSegment_pUniformGeodesic x y) t ht

/-- A real-valued function satisfying geodesic convexity along every constant-speed minimizing
geodesic segment induces a geodesically convex `EReal`-valued function. -/
theorem isGeodesicallyConvexFun_of_coe {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) ≤ (1 - t) * f x + t * f y) :
    IsGeodesicallyConvexFun (fun x ↦ (f x : EReal)) := by
  intro γ x y hγ t ht
  simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hf hγ t ht

/-- The extended-real indicator function of a geodesically convex set `C` (taking `0` on `C` and
`⊤` outside `C`) is geodesically convex. -/
theorem isGeodesicallyConvexFun_of_indicator {X : Type*} [PseudoMetricSpace X] {C : Set X}
    [DecidablePred (· ∈ C)] (hC : IsGeodesicallyConvex C) {f : X → EReal}
    (hf : ∀ z, f z = if z ∈ C then (0 : EReal) else ⊤) :
    IsGeodesicallyConvexFun f := by
  intro γ x y hγ t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hγ.source]
    simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [hγ.target]
    simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  rw [hf (γ t), hf x, hf y]
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · have hγt : γ t ∈ C := isGeodesicallyConvex_iff.1 hC hγ hx hy t ht
      split_ifs
      simp
    · have hx_ite : (if x ∈ C then (0 : EReal) else ⊤) = 0 := by split_ifs; rfl
      have hy_ite : (if y ∈ C then (0 : EReal) else ⊤) = ⊤ := by split_ifs; rfl
      rw [hx_ite, hy_ite,
        EReal.coe_mul_add_coe_mul_eq_top h1t ht0 EReal.zero_ne_bot top_ne_bot (.inr rfl)]
      exact le_top
  · have hx_ite : (if x ∈ C then (0 : EReal) else ⊤) = ⊤ := by split_ifs; rfl
    have hy_bot : (if y ∈ C then (0 : EReal) else ⊤) ≠ ⊥ := by split_ifs <;> simp
    rw [hx_ite, EReal.coe_mul_add_coe_mul_eq_top h1t ht0 top_ne_bot hy_bot (.inl rfl)]
    exact le_top

/-- The extended-real indicator function of a closed set `C` (taking `0` on `C` and `⊤` outside
`C`) is lower semicontinuous. -/
theorem lowerSemicontinuous_of_indicator {X : Type*} [TopologicalSpace X] {C : Set X}
    [DecidablePred (· ∈ C)] (hC : IsClosed C) {f : X → EReal}
    (hf : ∀ z, f z = if z ∈ C then (0 : EReal) else ⊤) :
    LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have hpre : f ⁻¹' Iic y = if y < 0 then ∅ else if y = ⊤ then univ else C := by
    ext z
    rw [mem_preimage, mem_Iic, hf z]
    rcases lt_or_ge y 0 with hy0 | hy0
    · simp only [hy0, ite_true]
      split_ifs with hz
      · simp [hy0.not_ge]
      · simp [hy0.ne_top]
    · simp only [hy0.not_gt, ite_false]
      rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy_top
      · simp
      · simp only [hy_top.ne, ite_false]
        split_ifs with hz
        · simp [hz, hy0]
        · simp [hz, hy_top.not_ge]
  rw [hpre]
  split_ifs
  · exact isClosed_empty
  · exact isClosed_univ
  · exact hC

/-! ### $p$-Moreau--Yosida Envelope and $p$-Proximal Points -/

/-- The *$p$-Moreau--Yosida envelope* of `f : X → EReal` with parameter `lam` at `x : X`:
`e^p_{f, λ}(x) = inf_{y ∈ X} (f y + d(x, y)^p / (p * λ^(p - 1)))`. -/
noncomputable def pMoreauYosida (p lam : ℝ) {X : Type*} [PseudoMetricSpace X]
    (f : X → EReal) (x : X) : EReal :=
  ⨅ y : X, f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal)

/-- Definitional equality for `Metric.pMoreauYosida`. -/
theorem pMoreauYosida_def (p lam : ℝ) {X : Type*} [PseudoMetricSpace X]
    (f : X → EReal) (x : X) :
    pMoreauYosida p lam f x = ⨅ y : X, f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) :=
  (rfl)

/-- Every point `y : X` provides an upper bound for `Metric.pMoreauYosida p lam f x`. -/
theorem pMoreauYosida_le (p lam : ℝ) {X : Type*} [PseudoMetricSpace X]
    (f : X → EReal) (x y : X) :
    pMoreauYosida p lam f x ≤ f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) :=
  iInf_le _ y

/-- A point `y : X` is a *$p$-proximal point* of `f` at `x` with parameter `lam` if `y` globally
minimizes `z ↦ f z + d(x, z)^p / (p * λ^(p - 1))` on `X`. -/
def IsPProximalPt (p lam : ℝ) {X : Type*} [PseudoMetricSpace X]
    (f : X → EReal) (x y : X) : Prop :=
  ∀ z : X,
    f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) ≤
      f z + ((dist x z ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal)

/-- Definitional equality for `Metric.IsPProximalPt`. -/
theorem isPProximalPt_def (p lam : ℝ) {X : Type*} [PseudoMetricSpace X]
    (f : X → EReal) (x y : X) :
    IsPProximalPt p lam f x y =
      (∀ z : X,
        f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) ≤
          f z + ((dist x z ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal)) :=
  (rfl)

/-- Logical characterization of `Metric.IsPProximalPt`. -/
@[simp, grind =]
theorem isPProximalPt_iff {p lam : ℝ} {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x y : X} :
    IsPProximalPt p lam f x y ↔
      ∀ z : X,
        f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) ≤
          f z + ((dist x z ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) :=
  Iff.rfl

/-- A point `y` is a $p$-proximal point of `f` at `x` if and only if it attains the
$p$-Moreau--Yosida infimum `Metric.pMoreauYosida p lam f x`. -/
theorem isPProximalPt_iff_eq_pMoreauYosida {p lam : ℝ} {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x y : X} :
    IsPProximalPt p lam f x y ↔
      f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) = pMoreauYosida p lam f x :=
  ⟨fun h ↦ le_antisymm (le_iInf h) (pMoreauYosida_le p lam f x y),
    fun h z ↦ h ▸ pMoreauYosida_le p lam f x z⟩

/-! ### Lower Bounds, Existence, Uniqueness, and the $p$-Proximal Operator -/

section ProximalExists

private lemma apply_pUniformGeodesic_coe_le {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {f : X → EReal} (hconv : IsGeodesicallyConvexFun f)
    {x y : X} {rx ry : ℝ} (hx : f x = (rx : EReal)) (hy : f y = (ry : EReal))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (pUniformGeodesic x y t) ≤ (((1 - t) * rx + t * ry : ℝ) : EReal) := by
  have h := hconv.apply_pUniformGeodesic x y ht
  rwa [hx, hy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h

private lemma bddBelow_closedBall_one_of_ne_top {p c : ℝ} {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {x₀ : X} (hx₀ : f x₀ ≠ ⊤) :
    ∃ m₁ : ℝ, ∀ y ∈ closedBall x₀ 1, (m₁ : EReal) ≤ f y := by
  classical
  by_contra! hunbdd
  let S : Type _ := {u : X // u ∈ closedBall x₀ 1 ∧ f u ≠ ⊤}
  have hS_step : ∀ (k : ℕ) (u : S),
      ∃ u' : S, f u'.1 ≤ ((-(k + 1 : ℝ) : ℝ) : EReal) ∧ dist u.1 u'.1 ≤ (1 / 2 : ℝ) ^ k := by
    intro k u
    set r : ℝ := (f u.1).toReal
    have hfu_eq : f u.1 = (r : EReal) := (EReal.coe_toReal u.2.2 (hprop.ne_bot u.1)).symm
    set M : ℝ := -(2 : ℝ) ^ (k + 1) * ((k + 1 : ℝ) + |r|)
    obtain ⟨y, hy_ball, hy_lt⟩ := hunbdd M
    set ry : ℝ := (f y).toReal
    have hfy_eq : f y = (ry : EReal) := (EReal.coe_toReal hy_lt.ne_top (hprop.ne_bot y)).symm
    have hry_le : ry ≤ M := EReal.coe_le_coe_iff.1 (hfy_eq ▸ hy_lt.le)
    set t : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    set w' : X := pUniformGeodesic u.1 y t
    have hw'_ball : w' ∈ closedBall x₀ 1 :=
      (isGeodesicallyConvex_closedBall_of_isPUniformlyConvex (p := p) (c := c) x₀
        1).pUniformGeodesic_mem u.2.1 hy_ball ht
    have hconv_w' := apply_pUniformGeodesic_coe_le hconv hfu_eq hfy_eq ht
    have hr_bound : (1 - t) * r ≤ |r| :=
      (mul_le_mul_of_nonneg_left (le_abs_self r) (sub_nonneg.2 ht.2)).trans
        (mul_le_of_le_one_left (abs_nonneg r) (sub_le_self _ ht.1))
    have htry_bound : t * ry ≤ -((k + 1 : ℝ) + |r|) := by
      have hmul := mul_le_mul_of_nonneg_left hry_le ht.1
      have hid : t * M = -((k + 1 : ℝ) + |r|) := by
        dsimp only [t, M]; rw [one_div, inv_pow]; field_simp
      linarith
    have hw'_le : f w' ≤ ((-(k + 1 : ℝ) : ℝ) : EReal) :=
      hconv_w'.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hw'_top : f w' ≠ ⊤ := (hw'_le.trans_lt (EReal.coe_lt_top _)).ne
    have hdist_uy : dist u.1 y ≤ 2 :=
      (dist_triangle u.1 x₀ y).trans
        (by linarith [mem_closedBall.1 u.2.1, mem_closedBall'.1 hy_ball])
    have hdist_w' : dist u.1 w' ≤ (1 / 2 : ℝ) ^ k := by
      rw [dist_pUniformGeodesic_source u.1 y ht]
      calc t * dist u.1 y ≤ t * 2 := mul_le_mul_of_nonneg_left hdist_uy ht.1
        _ = (1 / 2 : ℝ) ^ k := by dsimp only [t]; rw [pow_succ']; ring
    exact ⟨⟨w', hw'_ball, hw'_top⟩, hw'_le, hdist_w'⟩
  let w : ℕ → S := Nat.rec ⟨x₀, mem_closedBall_self zero_le_one, hx₀⟩ fun k u ↦ (hS_step k u).choose
  have hw_step (k : ℕ) : f (w (k + 1)).1 ≤ ((-(k + 1 : ℝ) : ℝ) : EReal) ∧
      dist (w k).1 (w (k + 1)).1 ≤ (1 / 2 : ℝ) ^ k :=
    (hS_step k (w k)).choose_spec
  have hw_cauchy : CauchySeq (fun k ↦ (w k).1) :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ (hw_step k).2)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨wstar, hwstar⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  obtain ⟨M, _, hM⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hprop.ne_bot wstar))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hwstar.eventually (hlsc wstar M hM))
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (-M)
  set K : ℕ := max K₁ K₂
  have h1 : (M : EReal) < f (w (K + 1)).1 :=
    hK₁ (K + 1) (le_trans (le_max_left K₁ K₂) (Nat.le_succ K))
  have h3 : ((-(K + 1 : ℝ) : ℝ) : EReal) < (M : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    have hK_le : (K₂ : ℝ) ≤ K := Nat.cast_le.2 (le_max_right K₁ K₂)
    linarith
  exact (h1.trans_le (hw_step K).1).not_gt h3

private lemma affine_le_of_ne_top {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {f : X → EReal} (hprop : IsProperERealFun f)
    (hlsc : LowerSemicontinuous f) (hconv : IsGeodesicallyConvexFun f)
    {x₀ : X} (hx₀ : f x₀ ≠ ⊤) :
    ∃ r₀ m₁ : ℝ, f x₀ = (r₀ : EReal) ∧ m₁ ≤ r₀ ∧
      ∀ y : X, ((r₀ - (r₀ - m₁) * max 1 (dist x₀ y) : ℝ) : EReal) ≤ f y := by
  obtain ⟨m₁, hm₁⟩ := bddBelow_closedBall_one_of_ne_top (p := p) (c := c) hprop hlsc hconv hx₀
  set r₀ : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀ (hprop.ne_bot x₀)).symm
  have hm₁_le : m₁ ≤ r₀ :=
    EReal.coe_le_coe_iff.1 (hfx₀ ▸ hm₁ x₀ (mem_closedBall_self zero_le_one))
  refine ⟨r₀, m₁, hfx₀, hm₁_le, fun y ↦ ?_⟩
  rcases le_or_gt (dist x₀ y) 1 with hy1 | h1y
  · rw [max_eq_left hy1]
    simpa only [mul_one, sub_sub_cancel] using hm₁ y (mem_closedBall'.2 hy1)
  · rw [max_eq_right h1y.le]
    by_cases hy_top : f y = ⊤
    · rw [hy_top]; exact le_top
    have hd_pos : 0 < dist x₀ y := zero_lt_one.trans h1y
    set t : ℝ := 1 / dist x₀ y
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ h1y.le hd_pos.le⟩
    set z : X := pUniformGeodesic x₀ y t
    have hz_dist : dist x₀ z = 1 := by
      rw [dist_pUniformGeodesic_source x₀ y ht]; dsimp only [t]; field_simp [hd_pos.ne']
    have hm₁z : (m₁ : EReal) ≤ f z := hm₁ z (mem_closedBall'.2 hz_dist.le)
    set ry : ℝ := (f y).toReal
    have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy_top (hprop.ne_bot y)).symm
    have hreal : m₁ ≤ (1 - t) * r₀ + t * ry :=
      EReal.coe_le_coe_iff.1 (hm₁z.trans (apply_pUniformGeodesic_coe_le hconv hfx₀ hfy ht))
    have hmul : m₁ * dist x₀ y ≤ ((1 - t) * r₀ + t * ry) * dist x₀ y :=
      mul_le_mul_of_nonneg_right hreal hd_pos.le
    have hid : ((1 - t) * r₀ + t * ry) * dist x₀ y = (dist x₀ y - 1) * r₀ + ry := by
      dsimp only [t]; field_simp [hd_pos.ne']
    rw [hid] at hmul
    exact hfy ▸ EReal.coe_le_coe_iff.2 (by linarith)

/-- A proper, lower semicontinuous, geodesically convex extended-real function on a complete
$p$-uniformly convex metric space admits a global affine lower bound
$y \mapsto r_0 - (r_0 - m_1) \max\{1, d(x_0, y)\}$. -/
theorem exists_affine_le_of_isProper_of_lowerSemicontinuous {p c : ℝ} {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) :
    ∃ x₀ : X, ∃ r₀ m₁ : ℝ, f x₀ = (r₀ : EReal) ∧ m₁ ≤ r₀ ∧
      ∀ y : X, ((r₀ - (r₀ - m₁) * max 1 (dist x₀ y) : ℝ) : EReal) ≤ f y := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  exact ⟨x₀, affine_le_of_ne_top (p := p) (c := c) hprop hlsc hconv hx₀⟩

/-- A proper, lower semicontinuous, geodesically convex extended-real function on a complete
$p$-uniformly convex metric space is bounded below on every closed ball. -/
theorem bddBelow_on_closedBall_of_lowerSemicontinuous {p c : ℝ} {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (z : X) (r : ℝ) :
    ∃ m : ℝ, ∀ y ∈ closedBall z r, (m : EReal) ≤ f y := by
  obtain ⟨x₀, r₀, m₁, _, hm₁, haff⟩ :=
    exists_affine_le_of_isProper_of_lowerSemicontinuous (p := p) (c := c) hprop hlsc hconv
  set R : ℝ := max 1 (dist x₀ z + max r 0)
  refine ⟨r₀ - (r₀ - m₁) * R, fun y hy ↦ ?_⟩
  have hdy : dist x₀ y ≤ dist x₀ z + max r 0 := by
    linarith [dist_triangle x₀ z y, (mem_closedBall'.1 hy).trans (le_max_left r 0)]
  have hmax : max 1 (dist x₀ y) ≤ R := max_le_max le_rfl hdy
  have hle : r₀ - (r₀ - m₁) * R ≤ r₀ - (r₀ - m₁) * max 1 (dist x₀ y) := by
    have hmul := mul_le_mul_of_nonneg_left hmax (sub_nonneg.2 hm₁)
    linarith
  exact (EReal.coe_le_coe_iff.2 hle).trans (haff y)

/-- The $p$-Moreau--Yosida envelope of a proper extended-real function never takes the value `⊤`. -/
theorem pMoreauYosida_ne_top {p lam : ℝ} {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    (hprop : IsProperERealFun f) (x : X) :
    pMoreauYosida p lam f x ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hne : f x₀ + ((dist x x₀ ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  exact ((pMoreauYosida_le p lam f x x₀).trans_lt hne.lt_top).ne

private lemma exists_real_le_pMoreauYosida_term {p c : ℝ} {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam)
    {f : X → EReal} (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    ∃ B : ℝ, ∀ y : X, (B : EReal) ≤ f y + ((dist x y ^ p / (p * lam ^ (p - 1)) : ℝ) : EReal) := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set α : ℝ := p * lam ^ (p - 1)
  have hα : 0 < α := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  obtain ⟨x₀, r₀, m₁, _, hm₁, haff⟩ :=
    exists_affine_le_of_isProper_of_lowerSemicontinuous (p := p) (c := c) hprop hlsc hconv
  set K : ℝ := r₀ - m₁
  have hK : 0 ≤ K := sub_nonneg.2 hm₁
  obtain ⟨C, hC⟩ := exists_le_rpow_div_sub_mul hp hα hK
  set D : ℝ := dist x₀ x
  refine ⟨r₀ - K * (1 + D) + C, fun y ↦ ?_⟩
  have hmax : max 1 (dist x₀ y) ≤ (1 + D) + dist x y :=
    max_le (by linarith [dist_nonneg (x := x₀) (y := x), dist_nonneg (x := x) (y := y)])
      (by linarith [dist_triangle x₀ x y])
  have hreal : r₀ - K * (1 + D) + C ≤ r₀ - K * max 1 (dist x₀ y) + dist x y ^ p / α := by
    have hmul := mul_le_mul_of_nonneg_left hmax hK
    linarith [hC (dist x y) dist_nonneg]
  calc ((r₀ - K * (1 + D) + C : ℝ) : EReal)
      ≤ ((r₀ - K * max 1 (dist x₀ y) + dist x y ^ p / α : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 hreal
    _ = ((r₀ - K * max 1 (dist x₀ y) : ℝ) : EReal) + ((dist x y ^ p / α : ℝ) : EReal) :=
        EReal.coe_add _ _
    _ ≤ f y + ((dist x y ^ p / α : ℝ) : EReal) := add_le_add (haff y) le_rfl

/-- On a complete $p$-uniformly convex metric space, the $p$-Moreau--Yosida envelope of a proper,
lower semicontinuous, geodesically convex extended-real function with `0 < lam` never takes the
value `⊥`. -/
theorem pMoreauYosida_ne_bot {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    pMoreauYosida p lam f x ≠ ⊥ := by
  obtain ⟨B, hB⟩ := exists_real_le_pMoreauYosida_term (p := p) (c := c) hlam hprop hlsc hconv x
  exact ((EReal.bot_lt_coe B).trans_le (le_iInf hB)).ne'

/-- Existence and uniqueness of a $p$-proximal point of a proper, lower semicontinuous, geodesically
convex extended-real function at any `x : X` for `0 < lam` in a complete $p$-uniformly convex
metric space. -/
theorem existsUnique_isPProximalPt {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    ∃! y : X, IsPProximalPt p lam f x y := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set α : ℝ := p * lam ^ (p - 1)
  have hα : 0 < α := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  let Φ : X → EReal := fun y ↦ f y + ((dist x y ^ p / α : ℝ) : EReal)
  set I : EReal := pMoreauYosida p lam f x
  have hI_top : I ≠ ⊤ := pMoreauYosida_ne_top hprop x
  have hI_bot : I ≠ ⊥ := pMoreauYosida_ne_bot (p := p) (c := c) hlam hprop hlsc hconv x
  set Ir : ℝ := I.toReal
  have hI_eq : I = (Ir : EReal) := (EReal.coe_toReal hI_top hI_bot).symm
  have hchoose (n : ℕ) : ∃ y : X, Φ y < ((Ir + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
    have hlt : I < ((Ir + 1 / (n + 1 : ℝ) : ℝ) : EReal) :=
      hI_eq ▸ EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right Ir (by positivity))
    dsimp only [I, pMoreauYosida_def] at hlt
    exact iInf_lt_iff.1 hlt
  choose u hu_lt using hchoose
  have hI_le (y : X) : I ≤ Φ y := pMoreauYosida_le p lam f x y
  have hmid_ineq {y₁ y₂ : X} (hy₁ : Φ y₁ ≠ ⊤) (hy₂ : Φ y₂ ≠ ⊤) :
      (c / (8 * α)) * dist y₁ y₂ ^ p ≤
        (1 / 2 : ℝ) * ((Φ y₁).toReal - Ir) + (1 / 2 : ℝ) * ((Φ y₂).toReal - Ir) := by
    set r₁ : ℝ := (f y₁).toReal
    set r₂ : ℝ := (f y₂).toReal
    have hf₁ : f y₁ = (r₁ : EReal) :=
      (EReal.coe_toReal (fun h ↦ hy₁ (by simp [Φ, h])) (hprop.ne_bot y₁)).symm
    have hf₂ : f y₂ = (r₂ : EReal) :=
      (EReal.coe_toReal (fun h ↦ hy₂ (by simp [Φ, h])) (hprop.ne_bot y₂)).symm
    have hΦ₁ : (Φ y₁).toReal = r₁ + dist x y₁ ^ p / α := by
      simp only [Φ, hf₁, ← EReal.coe_add, EReal.toReal_coe]
    have hΦ₂ : (Φ y₂).toReal = r₂ + dist x y₂ ^ p / α := by
      simp only [Φ, hf₂, ← EReal.coe_add, EReal.toReal_coe]
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    set m : X := pUniformGeodesic y₁ y₂ (1 / 2)
    have hconv_m := apply_pUniformGeodesic_coe_le hconv hf₁ hf₂ hhalf
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hconv_m
    have hdist_m := dist_pUniformGeodesic_rpow_le (p := p) (c := c) y₁ y₂ x hhalf
    have hc8 : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
    rw [hc8, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hdist_m
    have hdist_div := div_le_div_of_nonneg_right hdist_m hα.le
    have hΦm_le : Φ m ≤ (((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂ +
        ((1 / 2 : ℝ) * dist x y₁ ^ p + (1 / 2 : ℝ) * dist x y₂ ^ p -
          (c / 8) * dist y₁ y₂ ^ p) / α : ℝ) : EReal) :=
      (EReal.coe_add _ _).symm ▸ add_le_add hconv_m (EReal.coe_le_coe_iff.2 hdist_div)
    have hIm := EReal.coe_le_coe_iff.1 ((hI_eq ▸ hI_le m).trans hΦm_le)
    have hid :
        (1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂ +
          ((1 / 2 : ℝ) * dist x y₁ ^ p + (1 / 2 : ℝ) * dist x y₂ ^ p -
            (c / 8) * dist y₁ y₂ ^ p) / α =
          (1 / 2 : ℝ) * (r₁ + dist x y₁ ^ p / α) + (1 / 2 : ℝ) * (r₂ + dist x y₂ ^ p / α) -
            (c / (8 * α)) * dist y₁ y₂ ^ p := by
      field_simp [hα.ne']; ring
    rw [hid, ← hΦ₁, ← hΦ₂] at hIm
    linarith
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc8α : 0 < c / (8 * α) := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hc8α (Real.rpow_pos_of_pos hε p))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hΦ_lt (n : ℕ) (hn : N ≤ n) : (Φ (u n)).toReal - Ir < (c / (8 * α)) * ε ^ p := by
      have hbot : Φ (u n) ≠ ⊥ := ((EReal.bot_lt_coe Ir).trans_le (hI_eq ▸ hI_le (u n))).ne'
      have h1 : (Φ (u n)).toReal < Ir + 1 / (n + 1 : ℝ) :=
        EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal (hu_lt n).ne_top hbot).symm ▸ hu_lt n)
      have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    have hmid := hmid_ineq (hu_lt j).ne_top (hu_lt k).ne_top
    have hpow_lt : (c / (8 * α)) * dist (u j) (u k) ^ p < (c / (8 * α)) * ε ^ p := by
      linarith [hΦ_lt j hj, hΦ_lt k hk]
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).1 ((mul_lt_mul_iff_right₀ hc8α).1 hpow_lt)
  obtain ⟨ystar, hystar⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hpen_cont : Continuous (fun z : X ↦ ((dist x z ^ p / α : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      (((Real.continuous_rpow_const hp0.le).comp (continuous_const.dist continuous_id)).div_const α)
  have hΦ_lsc : LowerSemicontinuous Φ :=
    hlsc.add' hpen_cont.lowerSemicontinuous fun z ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hystar_le : Φ ystar ≤ I := by
    by_contra! hlt
    obtain ⟨M, hIM, hMstar⟩ := EReal.exists_between_coe_real hlt
    have hIrM : Ir < M := by rwa [hI_eq, EReal.coe_lt_coe_iff] at hIM
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hystar.eventually (hΦ_lsc ystar M hMstar))
    obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (sub_pos.2 hIrM)
    set K : ℕ := max K₁ K₂
    have hK_lt : (M : EReal) < Φ (u K) := hK₁ K (le_max_left K₁ K₂)
    have hK_inv : 1 / (K + 1 : ℝ) ≤ 1 / (K₂ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right K₁ K₂) 1)
    exact (hK_lt.trans ((hu_lt K).trans (EReal.coe_lt_coe_iff.2 (by linarith)))).false
  have hystar_prox : IsPProximalPt p lam f x ystar :=
    isPProximalPt_iff_eq_pMoreauYosida.2 (le_antisymm hystar_le (hI_le ystar))
  refine ⟨ystar, hystar_prox, fun y hy ↦ ?_⟩
  have hy_eq : Φ y = I := isPProximalPt_iff_eq_pMoreauYosida.1 hy
  have hystar_eq : Φ ystar = I := isPProximalPt_iff_eq_pMoreauYosida.1 hystar_prox
  have hmid := hmid_ineq (hy_eq ▸ hI_top) (hystar_eq ▸ hI_top)
  rw [hy_eq, hystar_eq, hI_eq, EReal.toReal_coe] at hmid
  have hc8α : 0 < c / (8 * α) := by positivity
  have hpow0 : dist y ystar ^ p = 0 :=
    (mul_eq_zero.1 (le_antisymm (by linarith)
      (mul_nonneg hc8α.le (Real.rpow_nonneg dist_nonneg p)))).resolve_left hc8α.ne'
  exact dist_eq_zero.1 ((Real.rpow_eq_zero dist_nonneg hp0.ne').1 hpow0)

/-- The unique $p$-proximal point `prox^p_{f, λ}(x)` of a proper, lower semicontinuous,
geodesically convex extended-real function `f` at `x : X` with parameter `0 < lam` in a complete
$p$-uniformly convex metric space. -/
noncomputable def pProx {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) : X :=
  (existsUnique_isPProximalPt (p := p) (c := c) hlam hprop hlsc hconv x).choose

/-- Definitional equality for `Metric.pProx`. -/
theorem pProx_def {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    pProx (p := p) (c := c) hlam hprop hlsc hconv x =
      (existsUnique_isPProximalPt (p := p) (c := c) hlam hprop hlsc hconv x).choose :=
  (rfl)

/-- `Metric.pProx` produces the unique $p$-proximal point of `f` at `x`. -/
theorem isPProximalPt_pProx {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    IsPProximalPt p lam f x (pProx (p := p) (c := c) hlam hprop hlsc hconv x) :=
  (existsUnique_isPProximalPt (p := p) (c := c) hlam hprop hlsc hconv x).choose_spec.1

/-- Any $p$-proximal point of `f` at `x` equals `Metric.pProx`. -/
theorem eq_pProx_of_isPProximalPt {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {x y : X} (hy : IsPProximalPt p lam f x y) :
    y = pProx (p := p) (c := c) hlam hprop hlsc hconv x :=
  (existsUnique_isPProximalPt (p := p) (c := c) hlam hprop hlsc hconv x).choose_spec.2 y hy

/-- `Metric.pProx` attains the $p$-Moreau--Yosida envelope `Metric.pMoreauYosida p lam f x`. -/
theorem apply_pProx_add_eq_pMoreauYosida {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    f (pProx (p := p) (c := c) hlam hprop hlsc hconv x) +
        ((dist x (pProx (p := p) (c := c) hlam hprop hlsc hconv x) ^ p /
          (p * lam ^ (p - 1)) : ℝ) : EReal) =
      pMoreauYosida p lam f x :=
  isPProximalPt_iff_eq_pMoreauYosida.1
    (isPProximalPt_pProx (p := p) (c := c) hlam hprop hlsc hconv x)

/-- The functional `f` is finite (`≠ ⊤`) at every proximal image `Metric.pProx ... x`. -/
theorem apply_pProx_ne_top {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x : X) :
    f (pProx (p := p) (c := c) hlam hprop hlsc hconv x) ≠ ⊤ := by
  intro htop
  have heq := apply_pProx_add_eq_pMoreauYosida (p := p) (c := c) hlam hprop hlsc hconv x
  rw [htop, EReal.top_add_coe] at heq
  exact pMoreauYosida_ne_top hprop x heq.symm

/-- A point `x : X` is a fixed point of the $p$-proximal mapping `Metric.pProx` if and only if
`x` is a global minimizer of `f` on `Set.univ`. -/
theorem isFixedPt_pProx_iff_isMinOn {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) {x : X} :
    Function.IsFixedPt (pProx (p := p) (c := c) hlam hprop hlsc hconv) x ↔ IsMinOn f univ x := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set α : ℝ := p * lam ^ (p - 1)
  have hα : 0 < α := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  have hxx0 : dist x x ^ p / α = 0 := by
    rw [dist_self, Real.zero_rpow hp0.ne', zero_div]
  constructor
  · intro hfix z _
    change f x ≤ f z
    have hprox : IsPProximalPt p lam f x x := by
      have h := isPProximalPt_pProx (p := p) (c := c) hlam hprop hlsc hconv x
      rwa [hfix.eq] at h
    have hx_top : f x ≠ ⊤ := by
      have h := apply_pProx_ne_top (p := p) (c := c) hlam hprop hlsc hconv x
      rwa [hfix.eq] at h
    rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
    · rw [hz_top]
      exact le_top
    set rx : ℝ := (f x).toReal
    set rz : ℝ := (f z).toReal
    have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx_top (hprop.ne_bot x)).symm
    have hfz : f z = (rz : EReal) := (EReal.coe_toReal hz_top (hprop.ne_bot z)).symm
    rw [hfx, hfz, EReal.coe_le_coe_iff]
    refine le_of_forall_Ioo_add_rpow_sub_one (C := dist x z ^ p / α) hp fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    set γt : X := pUniformGeodesic x z t
    have hle := hprox γt
    rw [hxx0, EReal.coe_zero, add_zero, hfx] at hle
    have hconv_t := apply_pUniformGeodesic_coe_le hconv hfx hfz htI
    have hdist_t : dist x γt ^ p / α = t ^ p * (dist x z ^ p / α) := by
      rw [dist_pUniformGeodesic_source x z htI, Real.mul_rpow ht.1.le dist_nonneg, mul_div_assoc']
    have hrhs_le :
        f γt + ((dist x γt ^ p / α : ℝ) : EReal) ≤
          (((1 - t) * rx + t * rz + t ^ p * (dist x z ^ p / α) : ℝ) : EReal) :=
      hdist_t ▸ (EReal.coe_add _ _).symm ▸ add_le_add hconv_t le_rfl
    have hreal : rx ≤ (1 - t) * rx + t * rz + t ^ p * (dist x z ^ p / α) :=
      EReal.coe_le_coe_iff.1 (hle.trans hrhs_le)
    have hmul : t * rx ≤ t * (rz + t ^ (p - 1) * (dist x z ^ p / α)) := by
      have hpow : t * t ^ (p - 1) = t ^ p := by
        calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (p - 1)) := (Real.rpow_add ht.1 1 (p - 1)).symm
          _ = t ^ p := by ring_nf
      calc t * rx ≤ t * rz + t ^ p * (dist x z ^ p / α) := by linarith
        _ = t * (rz + t ^ (p - 1) * (dist x z ^ p / α)) := by rw [mul_add, ← mul_assoc, hpow]
    exact le_of_mul_le_mul_left hmul ht.1
  · intro hmin
    refine (eq_pProx_of_isPProximalPt hlam hprop hlsc hconv fun z ↦ ?_).symm
    rw [hxx0, EReal.coe_zero, add_zero]
    have hfz : f x ≤ f z := hmin (mem_univ z)
    have hpen : (0 : EReal) ≤ ((dist x z ^ p / α : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (div_nonneg (Real.rpow_nonneg dist_nonneg p) hα.le)
    simpa only [add_zero] using add_le_add hfz hpen

/-- For a nonempty closed geodesically convex subset `C` of a complete $p$-uniformly convex metric
space, the $p$-proximal mapping of the extended-real indicator of `C` coincides with the Chebyshev
nearest-point projection `Metric.pUniformProj`. -/
theorem pProx_indicator_eq_pUniformProj {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {C : Set X}
    [DecidablePred (· ∈ C)] (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {f : X → EReal} (hprop : IsProperERealFun f)
    (hlsc : LowerSemicontinuous f) (hconv : IsGeodesicallyConvexFun f)
    (hf : ∀ z, f z = if z ∈ C then (0 : EReal) else ⊤) (x : X) :
    pProx (p := p) (c := c) hlam hprop hlsc hconv x =
      pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x := by
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hα : 0 < p * lam ^ (p - 1) := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  set y : X := pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv x
  refine (eq_pProx_of_isPProximalPt hlam hprop hlsc hconv fun z ↦ ?_).symm
  have hyC : y ∈ C := pUniformProj_mem hC_ne hC_closed hC_conv x
  rw [hf y, hf z]
  simp only [hyC, ite_true, zero_add]
  by_cases hzC : z ∈ C
  · simp only [hzC, ite_true, zero_add, EReal.coe_le_coe_iff]
    have hdist : dist x y ≤ dist x z := dist_pUniformProj_le hC_ne hC_closed hC_conv x hzC
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hdist hp0.le) hα.le
  · simp only [hzC, ite_false, EReal.top_add_coe]
    exact le_top

end ProximalExists

/-! ### Four-Point Variational Inequality and Nonexpansiveness -/

section FourPoint

private lemma pProx_single_step_ineq {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x y : X) :
    let v := pProx (p := p) (c := c) hlam hprop hlsc hconv x
    let w := pProx (p := p) (c := c) hlam hprop hlsc hconv y
    let α := p * lam ^ (p - 1)
    (f v).toReal + dist x v ^ p / α + (c / (2 * α)) * dist v w ^ p ≤
      (f w).toReal + dist x w ^ p / α := by
  intro v w α
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hα : 0 < α := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  have hv_top : f v ≠ ⊤ := apply_pProx_ne_top hlam hprop hlsc hconv x
  have hw_top : f w ≠ ⊤ := apply_pProx_ne_top hlam hprop hlsc hconv y
  set fv : ℝ := (f v).toReal
  set fw : ℝ := (f w).toReal
  have hfv : f v = (fv : EReal) := (EReal.coe_toReal hv_top (hprop.ne_bot v)).symm
  have hfw : f w = (fw : EReal) := (EReal.coe_toReal hw_top (hprop.ne_bot w)).symm
  have hv_prox : IsPProximalPt p lam f x v := isPProximalPt_pProx hlam hprop hlsc hconv x
  refine add_one_sub_mul_le_of_forall_Ioo fun t ht ↦ ?_
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  set u : X := pUniformGeodesic v w t
  have hconv_u := apply_pUniformGeodesic_coe_le hconv hfv hfw htI
  have hdist_div :
      dist x u ^ p / α ≤
        ((1 - t) * dist x v ^ p + t * dist x w ^ p -
          (c / 2) * t * (1 - t) * dist v w ^ p) / α :=
    div_le_div_of_nonneg_right (dist_pUniformGeodesic_rpow_le (p := p) (c := c) v w x htI) hα.le
  have hlhs : f v + ((dist x v ^ p / α : ℝ) : EReal) = ((fv + dist x v ^ p / α : ℝ) : EReal) := by
    rw [hfv, EReal.coe_add]
  have hrhs :
      f u + ((dist x u ^ p / α : ℝ) : EReal) ≤
        (((1 - t) * fv + t * fw +
          ((1 - t) * dist x v ^ p + t * dist x w ^ p -
            (c / 2) * t * (1 - t) * dist v w ^ p) / α : ℝ) : EReal) :=
    (EReal.coe_add _ _).symm ▸ add_le_add hconv_u (EReal.coe_le_coe_iff.2 hdist_div)
  have hreal :
      fv + dist x v ^ p / α ≤
        (1 - t) * fv + t * fw +
          ((1 - t) * dist x v ^ p + t * dist x w ^ p -
            (c / 2) * t * (1 - t) * dist v w ^ p) / α :=
    EReal.coe_le_coe_iff.1 (hlhs ▸ (hv_prox u).trans hrhs)
  have hmul :
      t * (fv + dist x v ^ p / α + (1 - t) * ((c / (2 * α)) * dist v w ^ p)) ≤
        t * (fw + dist x w ^ p / α) := by
    have hid2 :
        ((1 - t) * dist x v ^ p + t * dist x w ^ p -
          (c / 2) * t * (1 - t) * dist v w ^ p) / α =
          (1 - t) * (dist x v ^ p / α) + t * (dist x w ^ p / α) -
            (1 - t) * t * (c / (2 * α)) * dist v w ^ p := by
      field_simp [hα.ne']
    rw [hid2] at hreal
    linarith [show t * (fv + dist x v ^ p / α + (1 - t) * ((c / (2 * α)) * dist v w ^ p)) =
      t * fv + t * (dist x v ^ p / α) + (1 - t) * t * (c / (2 * α)) * dist v w ^ p by ring]
  exact le_of_mul_le_mul_left hmul ht.1

/-- Four-point variational inequality for $p$-proximal mappings in complete $p$-uniformly convex
metric spaces: setting $v = \mathrm{prox}^p_{f, \lambda}(x)$ and
$w = \mathrm{prox}^p_{f, \lambda}(y)$, one has
$d(v, w)^p \le \frac{1}{c} (d(v, y)^p + d(x, w)^p - d(x, v)^p - d(y, w)^p)$. -/
theorem dist_pProx_rpow_le {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) (x y : X) :
    let v := pProx (p := p) (c := c) hlam hprop hlsc hconv x
    let w := pProx (p := p) (c := c) hlam hprop hlsc hconv y
    dist v w ^ p ≤
      (1 / c) * (dist v y ^ p + dist x w ^ p - dist x v ^ p - dist y w ^ p) := by
  intro v w
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc0 : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  set α : ℝ := p * lam ^ (p - 1)
  have hα : 0 < α := mul_pos hp0 (Real.rpow_pos_of_pos hlam (p - 1))
  have h1 := pProx_single_step_ineq (p := p) (c := c) hlam hprop hlsc hconv x y
  have h2 := pProx_single_step_ineq (p := p) (c := c) hlam hprop hlsc hconv y x
  dsimp only at h1 h2
  change (f v).toReal + dist x v ^ p / α + (c / (2 * α)) * dist v w ^ p ≤
    (f w).toReal + dist x w ^ p / α at h1
  change (f w).toReal + dist y w ^ p / α + (c / (2 * α)) * dist w v ^ p ≤
    (f v).toReal + dist y v ^ p / α at h2
  rw [dist_comm w v, dist_comm y v] at h2
  have hsum :
      (c / α) * dist v w ^ p ≤
        (dist v y ^ p + dist x w ^ p - dist x v ^ p - dist y w ^ p) / α := by
    have hid1 : (c / (2 * α)) * dist v w ^ p + (c / (2 * α)) * dist v w ^ p =
        (c / α) * dist v w ^ p := by field_simp [hα.ne']; ring
    have hid2 : (dist v y ^ p + dist x w ^ p - dist x v ^ p - dist y w ^ p) / α =
        dist v y ^ p / α + dist x w ^ p / α - dist x v ^ p / α - dist y w ^ p / α := by ring
    rw [hid2]; linarith
  have hmul : c * dist v w ^ p ≤ dist v y ^ p + dist x w ^ p - dist x v ^ p - dist y w ^ p := by
    have h := mul_le_mul_of_nonneg_right hsum hα.le
    field_simp [hα.ne'] at h
    exact h
  calc dist v w ^ p = (1 / c) * (c * dist v w ^ p) := by field_simp [hc0.ne']
    _ ≤ (1 / c) * (dist v y ^ p + dist x w ^ p - dist x v ^ p - dist y w ^ p) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)

/-- In a complete $\mathrm{CAT}(0)$ (Hadamard) metric space ($p = c = 2$), the $2$-proximal mapping
`Metric.pProx` is $1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_pProx_two {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] {lam : ℝ} (hlam : 0 < lam) {f : X → EReal}
    (hprop : IsProperERealFun f) (hlsc : LowerSemicontinuous f)
    (hconv : IsGeodesicallyConvexFun f) :
    let _ : IsPUniformlyConvexSpace 2 2 X := TauCeti.IsCATZeroSpace.toIsPUniformlyConvexSpace
    LipschitzWith 1 (pProx (p := 2) (c := 2) hlam hprop hlsc hconv) := by
  have hpuc : IsPUniformlyConvexSpace 2 2 X := TauCeti.IsCATZeroSpace.toIsPUniformlyConvexSpace
  intro _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set v := pProx (p := 2) (c := 2) hlam hprop hlsc hconv x
  set w := pProx (p := 2) (c := 2) hlam hprop hlsc hconv y
  have h4 := dist_pProx_rpow_le (p := 2) (c := 2) hlam hprop hlsc hconv x y
  simp only [Real.rpow_two] at h4
  have hresh := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le v x w y
  rw [dist_comm w y, dist_comm v x] at hresh
  have hsq : dist v w ^ 2 ≤ dist v w * dist x y := by linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := v) (y := w)) with h0 | hpos
  · rw [← h0]
    simp only [NNReal.coe_one, one_mul]
    exact dist_nonneg
  · have hle : dist v w ≤ dist x y := by nlinarith
    simpa only [NNReal.coe_one, one_mul] using hle

end FourPoint

/-! ### Concrete Witnesses -/

section Witnesses

/-- The $p$-proximal mapping of any constant real function on a complete $p$-uniformly convex
metric space is the identity map. -/
theorem pProx_const {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {lam : ℝ} (hlam : 0 < lam) (a : ℝ)
    (hprop : IsProperERealFun (fun _ : X ↦ (a : EReal)))
    (hlsc : LowerSemicontinuous (fun _ : X ↦ (a : EReal)))
    (hconv : IsGeodesicallyConvexFun (fun _ : X ↦ (a : EReal))) (x : X) :
    pProx (p := p) (c := c) hlam hprop hlsc hconv x = x :=
  (isFixedPt_pProx_iff_isMinOn (p := p) (c := c) hlam hprop hlsc hconv).2
    fun _ _ ↦ show (a : EReal) ≤ a from le_rfl

/-- Concrete witness: on $\mathbb{R}$ ($p = c = 2$), the $2$-proximal mapping of the zero
function is the identity map. -/
theorem pProx_zero_real {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    let _ : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let hprop : IsProperERealFun f := isProperERealFun_of_coe (fun _ : ℝ ↦ (0 : ℝ))
    let hlsc : LowerSemicontinuous f := lowerSemicontinuous_const
    let hconv : IsGeodesicallyConvexFun f :=
      isGeodesicallyConvexFun_of_coe (f := fun _ : ℝ ↦ (0 : ℝ)) fun _ _ _ _ _ _ ↦ by norm_num
    pProx (p := 2) (c := 2) hlam hprop hlsc hconv x = x := by
  have hpuc : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
  intro _ f hprop hlsc hconv
  exact pProx_const (p := 2) (c := 2) hlam 0 hprop hlsc hconv x

/-- Concrete witness: on $\mathbb{R}$ ($p = c = 2$, $\lambda = 1$), the $2$-proximal mapping of
$y \mapsto \frac{1}{2} y^2$ evaluates to $x / 2$. -/
theorem pProx_half_sq_real (x : ℝ) :
    let _ : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
    let f : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
    let hprop : IsProperERealFun f := isProperERealFun_of_coe (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)
    let hlsc : LowerSemicontinuous f :=
      (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
    let hconv : IsGeodesicallyConvexFun f := isGeodesicallyConvexFun_of_coe fun γ a b hγ t ht ↦ by
      rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
      have hsq : 0 ≤ (1 / 2 : ℝ) * t * (1 - t) * (a - b) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.2 ht.2)) (sq_nonneg _)
      have hid : (1 - t) * ((1 / 2 : ℝ) * a ^ 2) + t * ((1 / 2 : ℝ) * b ^ 2) -
          (1 / 2 : ℝ) * (t * (b - a) + a) ^ 2 = (1 / 2 : ℝ) * t * (1 - t) * (a - b) ^ 2 := by ring
      linarith [hid, hsq]
    pProx (p := 2) (c := 2) zero_lt_one hprop hlsc hconv x = x / 2 := by
  have hpuc : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
  intro _ f hprop hlsc hconv
  refine (eq_pProx_of_isPProximalPt zero_lt_one hprop hlsc hconv fun z ↦ ?_).symm
  simp only [f, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.dist_eq, Real.rpow_two, sq_abs]
  rw [show (2 : ℝ) * (1 : ℝ) ^ ((2 : ℝ) - 1) = 2 by norm_num]
  have hid : ((1 / 2 : ℝ) * z ^ 2 + (x - z) ^ 2 / 2) -
      ((1 / 2 : ℝ) * (x / 2) ^ 2 + (x - x / 2) ^ 2 / 2) = (z - x / 2) ^ 2 := by ring
  linarith [sq_nonneg (z - x / 2), hid]

/-- Concrete non-$\mathrm{CAT}(0)$ witness: on $\mathbb{R}$ equipped with its $4$-uniformly convex
structure ($p = 4, c = 1 / 2$), the $4$-proximal mapping of the zero function is the identity
map. -/
theorem pProx_zero_real_four {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    let _ : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let hprop : IsProperERealFun f := isProperERealFun_of_coe (fun _ : ℝ ↦ (0 : ℝ))
    let hlsc : LowerSemicontinuous f := lowerSemicontinuous_const
    let hconv : IsGeodesicallyConvexFun f :=
      isGeodesicallyConvexFun_of_coe (f := fun _ : ℝ ↦ (0 : ℝ)) fun _ _ _ _ _ _ ↦ by norm_num
    pProx (p := 4) (c := 1 / 2) hlam hprop hlsc hconv x = x := by
  have hpuc : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
  intro _ f hprop hlsc hconv
  exact pProx_const (p := 4) (c := 1 / 2) hlam 0 hprop hlsc hconv x

/-- Negative separation witness: the concave function $y \mapsto -y^2$ on $\mathbb{R}$ is not
geodesically convex. -/
theorem not_isGeodesicallyConvexFun_neg_sq_real :
    ¬ IsGeodesicallyConvexFun (fun y : ℝ ↦ ((-y ^ 2 : ℝ) : EReal)) := by
  intro h
  have hle := h (TauCeti.isGeodesicSegment_lineMap (-1 : ℝ) 1) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [AffineMap.lineMap_apply_ring'] at hle
  norm_num [← EReal.coe_mul, ← EReal.coe_add] at hle

end Witnesses

end

end Metric
