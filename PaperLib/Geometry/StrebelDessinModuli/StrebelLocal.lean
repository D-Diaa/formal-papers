module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Mobius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Conformal.Biholomorph

/-!
# Strebel Ring-Domain Atlas, Height Function, and Local Canonical Coordinates

Develops the first half of the local analytic geometry of a Jenkins--Strebel quadratic differential
`q` on the Riemann sphere `OnePoint ℂ` (with pole set `P` and circumference profile `L`):

1. **Bundled Ring-Domain Atlas (`StrebelAtlas`)**: packages the open ring domains `(U, φ, ψ)` of
   `q.IsStrebelOn P L`, defines the critical graph `D.critGraph := (⋃ p, D.U p)ᶜ`, the finite
   zero locus `D.zeroSet`, and the continuous nonnegative height function `D.height` vanishing
   precisely on `D.critGraph`.
2. **Local Canonical Coordinate (`exists_holomorphic_canonical_coord`)**: at any point `z₀` where
   an analytic function `f` has vanishing order `k ∈ ℕ`, constructs a local biholomorphic
   coordinate `γ` with `f (γ ζ) * (deriv γ ζ) ^ 2 = ζ ^ k` via the polynomial-weight integral
   `G(w) = (k + 2) ∫_0^1 τ^{k+1} s(z₀ + τ² (w - z₀)) dτ`.

## Main declarations

* `TauCeti.RiemannSurface.StrebelAtlas`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.exists_strebelAtlas`.
* `TauCeti.RiemannSurface.StrebelAtlas.critGraph`,
  `TauCeti.RiemannSurface.StrebelAtlas.zeroSet`,
  `TauCeti.RiemannSurface.StrebelAtlas.finite_zeroSet`,
  `TauCeti.RiemannSurface.StrebelAtlas.nonempty_zeroSet`.
* `TauCeti.RiemannSurface.StrebelAtlas.height`,
  `TauCeti.RiemannSurface.StrebelAtlas.continuousOn_height`,
  `TauCeti.RiemannSurface.StrebelAtlas.height_eq_zero_iff`.
* `TauCeti.RiemannSurface.exists_holomorphic_canonical_coord`.
-/

@[expose] public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function OnePoint IsManifold
open scoped Real Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### 1. Bundled Strebel Ring-Domain Atlas, Critical Graph, Zero Set, and Height -/

/-- Bundled ring-domain charts `(U, φ, ψ)` witnessing `q.IsStrebelOn P L` on `OnePoint ℂ`. -/
structure StrebelAtlas (q : QuadraticDifferential (OnePoint ℂ)) (P : Finset (OnePoint ℂ))
    (L : OnePoint ℂ → ℝ) where
  /-- The underlying `IsStrebelOn` predicate. -/
  isStrebel : q.IsStrebelOn P L
  /-- Pairwise disjoint open ring domains `U p` around each pole `p ∈ P`. -/
  U : P → Set (OnePoint ℂ)
  /-- Conformal unit-disc parametrizations `φ p : ball 0 1 → U p`. -/
  φ : P → ℂ → OnePoint ℂ
  /-- Inverse conformal maps `ψ p : U p → ball 0 1`. -/
  ψ : P → OnePoint ℂ → ℂ
  /-- Each ring domain `U p` is open. -/
  isOpen_U : ∀ p, IsOpen (U p)
  /-- Each pole `p` lies in its ring domain `U p`. -/
  mem_U : ∀ p, p.1 ∈ U p
  /-- Distinct ring domains are disjoint. -/
  pairwise_disjoint : Pairwise fun p₁ p₂ ↦ Disjoint (U p₁) (U p₂)
  /-- The union of all ring domains is dense in `OnePoint ℂ`. -/
  dense_iUnion : Dense (⋃ p : P, U p)
  /-- `φ p` maps `ball 0 1` into `U p`. -/
  mapsTo_φ : ∀ p, MapsTo (φ p) (ball (0 : ℂ) 1) (U p)
  /-- `ψ p` maps `U p` into `ball 0 1`. -/
  mapsTo_ψ : ∀ p, MapsTo (ψ p) (U p) (ball (0 : ℂ) 1)
  /-- `ψ p` is a left inverse to `φ p` on `ball 0 1`. -/
  leftInvOn : ∀ p, LeftInvOn (ψ p) (φ p) (ball (0 : ℂ) 1)
  /-- `φ p` is a left inverse to `ψ p` on `U p`. -/
  rightInvOn : ∀ p, RightInvOn (ψ p) (φ p) (U p)
  /-- `φ p 0 = p`. -/
  φ_zero : ∀ p, φ p 0 = p.1
  /-- `φ p` is holomorphic on `ball 0 1`. -/
  mdiff_φ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (ball (0 : ℂ) 1)
  /-- `ψ p` is holomorphic on `U p`. -/
  mdiff_ψ : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p)
  /-- On `ball 0 1 \ {0}`, `q` pulls back along `φ p` to
  `-(L p / (2π))² / z² dz^{\otimes 2}`. -/
  coeff_pullback_φ : ∀ p, ∀ z ∈ ball (0 : ℂ) 1 \ {0},
    (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
      -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2

/-- Extract a bundled `StrebelAtlas` from `q.IsStrebelOn P L`. -/
theorem QuadraticDifferential.IsStrebelOn.exists_strebelAtlas
    {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (hq : q.IsStrebelOn P L) :
    Nonempty (StrebelAtlas q P L) := by
  obtain ⟨U, φ, ψ, hU, hdisj, hdense, hchart⟩ := hq.2.2.2.2
  exact ⟨⟨hq, U, φ, ψ, fun p ↦ (hU p).1, fun p ↦ (hU p).2, hdisj, hdense,
    fun p ↦ (hchart p).1, fun p ↦ (hchart p).2.1, fun p ↦ (hchart p).2.2.1,
    fun p ↦ (hchart p).2.2.2.1, fun p ↦ (hchart p).2.2.2.2.1,
    fun p ↦ (hchart p).2.2.2.2.2.1, fun p ↦ (hchart p).2.2.2.2.2.2.1,
    fun p ↦ (hchart p).2.2.2.2.2.2.2⟩⟩

namespace StrebelAtlas

/-- Every pole circumference `L p` is strictly positive. -/
theorem L_pos {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) : 0 < L p.1 :=
  (D.isStrebel.isStrebelRingPole p.2).1

/-- `ψ p p = 0`. -/
@[simp] theorem ψ_pole {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) : D.ψ p p.1 = 0 := by
  rw [← D.φ_zero p, D.leftInvOn p (mem_ball_self one_pos)]

/-- `ψ p x = 0` on `U p` iff `x = p`. -/
theorem ψ_eq_zero_iff {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {p : P} {x : OnePoint ℂ} (hx : x ∈ D.U p) :
    D.ψ p x = 0 ↔ x = p.1 := by
  constructor
  · intro h0
    have := D.rightInvOn p hx
    rw [h0, D.φ_zero p] at this
    exact this.symm
  · rintro rfl; exact D.ψ_pole p

/-- `φ p` is injective on `ball 0 1`. -/
theorem injOn_φ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    InjOn (D.φ p) (ball (0 : ℂ) 1) :=
  (D.leftInvOn p).injOn

/-- `ψ p` is injective on `U p`. -/
theorem injOn_ψ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    InjOn (D.ψ p) (D.U p) :=
  (D.rightInvOn p).injOn

/-- The image of `ball 0 1` under `φ p` is `U p`. -/
theorem image_φ_ball {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    D.φ p '' ball (0 : ℂ) 1 = D.U p :=
  (D.mapsTo_φ p).image_subset.antisymm fun x hx ↦
    ⟨D.ψ p x, D.mapsTo_ψ p hx, D.rightInvOn p hx⟩

/-- No pole `p' ≠ p` lies in `U p`. -/
theorem notMem_P_of_mem_U_ne {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {p : P} {x : OnePoint ℂ}
    (hx : x ∈ D.U p) (hne : x ≠ p.1) : x ∉ P := by
  intro hxP
  have hneP : p ≠ ⟨x, hxP⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
  exact Set.disjoint_left.mp (D.pairwise_disjoint hneP) hx (D.mem_U ⟨x, hxP⟩)

/-- The **critical graph** `Γ := (⋃ p : P, U p)ᶜ` of the Strebel differential. -/
def critGraph {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : Set (OnePoint ℂ) :=
  (⋃ p : P, D.U p)ᶜ

/-- Definitional characterization of `StrebelAtlas.critGraph`. -/
theorem critGraph_def {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    D.critGraph = (⋃ p : P, D.U p)ᶜ := rfl

/-- The critical graph is closed in `OnePoint ℂ`. -/
theorem isClosed_critGraph {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : IsClosed D.critGraph :=
  (isOpen_iUnion D.isOpen_U).isClosed_compl

/-- The critical graph is compact. -/
theorem isCompact_critGraph {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : IsCompact D.critGraph :=
  D.isClosed_critGraph.isCompact

/-- The critical graph is disjoint from the pole set `P`. -/
theorem notMem_P_of_mem_critGraph {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x : OnePoint ℂ} (hx : x ∈ D.critGraph) : x ∉ P :=
  fun hxP ↦ hx (mem_iUnion.mpr ⟨⟨x, hxP⟩, D.mem_U ⟨x, hxP⟩⟩)

/-- The **zero set** `Z := {x ∉ P | 0 < q.order x}` of `q`. -/
def zeroSet {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (_ : StrebelAtlas q P L) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | x ∉ P ∧ 0 < q.order x}

/-- Definitional characterization of `StrebelAtlas.zeroSet`. -/
theorem zeroSet_def {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    D.zeroSet = {x : OnePoint ℂ | x ∉ P ∧ 0 < q.order x} := rfl

/-- Every zero of `q` lies in the critical graph `D.critGraph`. -/
theorem zeroSet_subset_critGraph {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    D.zeroSet ⊆ D.critGraph := by
  intro x ⟨hxP, hord⟩ hxU
  obtain ⟨p, hxp⟩ := mem_iUnion.mp hxU
  have hne : x ≠ p.1 := fun h ↦ hxP (h ▸ p.2)
  set z : ℂ := D.ψ p x
  have hz_ball : z ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p hxp
  have hz0 : z ≠ 0 := fun h0 ↦ hne ((D.ψ_eq_zero_iff hxp).mp h0)
  have hφz : D.φ p z = x := D.rightInvOn p hxp
  have hpb := q.coeff_pullback (φ := D.φ p) (e := OpenPartialHomeomorph.refl ℂ)
    (d := chartAt ℂ x) (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) z)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x) (mem_univ z)
    (by rw [hφz]; exact mem_chart_source ℂ x)
    ((D.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hz_ball))
  rw [OpenPartialHomeomorph.refl_apply, id_eq, hφz,
    D.coeff_pullback_φ p z ⟨hz_ball, hz0⟩] at hpb
  have hq0 : q.coeff (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
    have ha := (QuadraticDifferential.holomorphicAt_def q x).mp
      (D.isStrebel.holomorphicAt_of_notMem hxP)
    have ho : (0 : WithTop ℤ) <
        _root_.meromorphicOrderAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) := hord
    rw [ha.meromorphicOrderAt_eq] at ho
    have hpos : (0 : ℕ∞) < analyticOrderAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) := by
      cases h : analyticOrderAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) with
      | top => simp
      | coe n =>
        rw [h, ENat.map_natCast] at ho
        have hn : (0 : ℤ) < (n : ℤ) := WithTop.coe_lt_coe.mp ho
        exact_mod_cast (by omega : 0 < n)
    exact ha.analyticOrderAt_ne_zero.mp hpos.ne'
  rw [hq0, zero_mul] at hpb
  exact div_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (D.L_pos p).ne') (mul_ne_zero two_ne_zero pi_ne_zero_C))))
    (pow_ne_zero 2 hz0) hpb

/-- The zero set `D.zeroSet` is finite. -/
theorem finite_zeroSet {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : D.zeroSet.Finite := by
  have hsub : D.zeroSet ⊆ (q.divisor.support : Set (OnePoint ℂ)) := by
    intro x ⟨_, hord⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have hfin := D.isStrebel.order_ne_top x
    have hcoeff := QuadraticDifferential.coe_coeff_divisor D.isStrebel.meromorphicAt hfin
    rw [← hcoeff] at hord
    exact (WithTop.coe_lt_coe.mp hord).ne'
  exact (q.divisor.support.finite_toSet).subset hsub

/-- When `3 ≤ P.card`, the Strebel differential has at least one zero (`D.zeroSet.Nonempty`). -/
theorem nonempty_zeroSet {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (hcard : 3 ≤ P.card) :
    D.zeroSet.Nonempty := by
  classical
  have hdeg := QuadraticDifferential.degree_divisor_sphere
    D.isStrebel.meromorphicAt D.isStrebel.order_ne_top
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsupp_sub : q.divisor.support ⊆ P := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx
    by_contra hxP
    have hfin := D.isStrebel.order_ne_top x
    have hnn := (D.isStrebel.holomorphicAt_of_notMem hxP).order_nonneg
    have hcoeff := QuadraticDifferential.coe_coeff_divisor D.isStrebel.meromorphicAt hfin
    have hnn' : (0 : ℤ) ≤ AlgebraicGeometry.WeilDivisor.coeff q.divisor x :=
      WithTop.coe_le_coe.mp (hcoeff ▸ hnn)
    have hpos : (0 : ℤ) < AlgebraicGeometry.WeilDivisor.coeff q.divisor x :=
      lt_of_le_of_ne hnn' (Ne.symm hx)
    have hmem : x ∈ D.zeroSet := ⟨hxP, hcoeff ▸ WithTop.coe_lt_coe.mpr hpos⟩
    rw [hemp] at hmem
    exact hmem
  have hdeg_eq : AlgebraicGeometry.WeilDivisor.degree q.divisor = -2 * (P.card : ℤ) := by
    rw [AlgebraicGeometry.WeilDivisor.degree_apply,
      Finset.sum_subset hsupp_sub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx)]
    have hval : ∀ p ∈ P, q.divisor p = -2 := fun p hp ↦ by
      have hfin := D.isStrebel.order_ne_top p
      have hcoeff := QuadraticDifferential.coe_coeff_divisor D.isStrebel.meromorphicAt hfin
      have hord := (D.isStrebel.isStrebelRingPole hp).2.2.1
      rw [hord] at hcoeff
      exact WithTop.coe_injective hcoeff
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    ring
  omega

/-- At any non-pole point `x₀ ∉ P`, `q` is analytic in `chartAt ℂ x₀` with finite natural
vanishing order `k`, and `x₀ ∈ D.zeroSet ↔ 0 < k`. -/
theorem exists_analyticOrder_at {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∉ P) :
    ∃ k : ℕ, AnalyticAt ℂ (q.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ x₀) ∧
      analyticOrderAt (q.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ x₀) = (k : ℕ∞) ∧
      q.order x₀ = (k : ℤ) ∧ (x₀ ∈ D.zeroSet ↔ 0 < k) := by
  have hhol := D.isStrebel.holomorphicAt_of_notMem hx₀
  have ha : AnalyticAt ℂ (q.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ x₀) :=
    (QuadraticDifferential.holomorphicAt_def q x₀).mp hhol
  have hne_top : q.order x₀ ≠ ⊤ := D.isStrebel.order_ne_top x₀
  have hord_eq : q.order x₀ =
      (analyticOrderAt (q.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ x₀)).map Nat.cast := by
    rw [QuadraticDifferential.order_def, ha.meromorphicOrderAt_eq]
  cases hk : analyticOrderAt (q.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ x₀) with
  | top =>
    rw [hk] at hord_eq
    exact (hne_top (by simpa using hord_eq)).elim
  | coe k =>
    refine ⟨k, ha, rfl, ?_, ?_⟩
    · rw [hord_eq, hk]; rfl
    · simp only [zeroSet_def, mem_ofPred_eq, hx₀, not_false_eq_true, true_and, hord_eq, hk,
        ENat.map_natCast]
      change ((0 : ℤ) : WithTop ℤ) < ((k : ℤ) : WithTop ℤ) ↔ 0 < k
      rw [WithTop.coe_lt_coe]
      exact Nat.cast_pos

/-- The continuous **height function** `u : OnePoint ℂ → ℝ`, equal to
`-(L p / (2π)) * log ‖ψ p x‖` on `U p \ {p}` and `0` on `D.critGraph` (totalized at `P`). -/
def height {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (x : OnePoint ℂ) : ℝ := by
  classical
  exact if h : ∃ p : P, x ∈ D.U p then
    -(L h.choose.1 / (2 * Real.pi)) * Real.log ‖D.ψ h.choose x‖
  else 0

/-- Height formula inside `D.U p`. -/
theorem height_of_mem_U {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {p : P} {x : OnePoint ℂ} (hx : x ∈ D.U p) :
    D.height x = -(L p.1 / (2 * Real.pi)) * Real.log ‖D.ψ p x‖ := by
  classical
  have hex : ∃ q : P, x ∈ D.U q := ⟨p, hx⟩
  simp only [height, hex, ↓reduceDIte]
  have hp_eq : hex.choose = p := by
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hex.choose_spec hx
  rw [hp_eq]

/-- Height vanishes on the critical graph `D.critGraph`. -/
@[simp] theorem height_of_mem_critGraph {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x : OnePoint ℂ} (hx : x ∈ D.critGraph) : D.height x = 0 := by
  classical
  have hnex : ¬ ∃ p : P, x ∈ D.U p := fun ⟨p, hp⟩ ↦ hx (mem_iUnion.mpr ⟨p, hp⟩)
  simp [height, hnex]

/-- Height is strictly positive inside `D.U p \ {p}`. -/
theorem height_pos_of_mem_U {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {p : P} {x : OnePoint ℂ} (hx : x ∈ D.U p) (hxP : x ∉ P) : 0 < D.height x := by
  rw [D.height_of_mem_U hx]
  have hnorm_lt : ‖D.ψ p x‖ < 1 := mem_ball_zero_iff.mp (D.mapsTo_ψ p hx)
  have hnorm_pos : 0 < ‖D.ψ p x‖ :=
    norm_pos_iff.mpr fun h0 ↦ hxP ((D.ψ_eq_zero_iff hx).mp h0 ▸ p.2)
  have hlog_neg : Real.log ‖D.ψ p x‖ < 0 := Real.log_neg hnorm_pos hnorm_lt
  have hLp : 0 < L p.1 / (2 * Real.pi) := by have := D.L_pos p; positivity
  nlinarith

/-- Height is nonnegative everywhere on `(P : Set (OnePoint ℂ))ᶜ`. -/
theorem height_nonneg {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {x : OnePoint ℂ} (hxP : x ∉ P) :
    0 ≤ D.height x := by
  by_cases hU : ∃ p : P, x ∈ D.U p
  · obtain ⟨p, hxp⟩ := hU
    exact (D.height_pos_of_mem_U hxp hxP).le
  · have hG : x ∈ D.critGraph := fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; hU ⟨p, hp⟩
    rw [D.height_of_mem_critGraph hG]

/-- Away from `P`, `D.height x = 0` iff `x ∈ D.critGraph`. -/
theorem height_eq_zero_iff {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {x : OnePoint ℂ} (hxP : x ∉ P) :
    D.height x = 0 ↔ x ∈ D.critGraph := by
  constructor
  · intro h0 hxU
    obtain ⟨p, hxp⟩ := mem_iUnion.mp hxU
    exact (D.height_pos_of_mem_U hxp hxP).ne' h0
  · exact D.height_of_mem_critGraph

/-- The height function `D.height` is continuous on `(P : Set (OnePoint ℂ))ᶜ`. -/
theorem continuousOn_height {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    ContinuousOn D.height (P : Set (OnePoint ℂ))ᶜ := by
  intro x hxP
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hU : ∃ p : P, x ∈ D.U p
  · obtain ⟨p, hxp⟩ := hU
    have hopen : IsOpen (D.U p \ {p.1}) := (D.isOpen_U p).sdiff isClosed_singleton
    have hx_mem : x ∈ D.U p \ {p.1} := ⟨hxp, fun h ↦ hxP (h ▸ p.2)⟩
    have hev : D.height =ᶠ[𝓝 x]
        fun y ↦ -(L p.1 / (2 * Real.pi)) * Real.log ‖D.ψ p y‖ :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_mem) fun y hy ↦ D.height_of_mem_U hy.1
    refine ContinuousAt.congr ?_ hev.symm
    have hψ_cont : ContinuousAt (D.ψ p) x :=
      ((D.mdiff_ψ p).mdifferentiableAt ((D.isOpen_U p).mem_nhds hxp)).continuousAt
    have hne : ‖D.ψ p x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ hx_mem.2 ((D.ψ_eq_zero_iff hxp).mp h0)
    exact continuousAt_const.mul ((hψ_cont.norm).log hne)
  · have hG : x ∈ D.critGraph := fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; hU ⟨p, hp⟩
    rw [ContinuousAt, D.height_of_mem_critGraph hG, Metric.tendsto_nhds]
    intro ε hε
    let r : P → ℝ := fun p ↦ Real.exp (-2 * Real.pi * (ε / 2) / L p.1)
    have hr_lt : ∀ p : P, r p < 1 := fun p ↦ by
      rw [Real.exp_lt_one_iff]
      have hLp := D.L_pos p
      have hpos : 0 < 2 * Real.pi * (ε / 2) / L p.1 := by positivity
      have heq : -2 * Real.pi * (ε / 2) / L p.1 = -(2 * Real.pi * (ε / 2) / L p.1) := by ring
      linarith
    let K : Set (OnePoint ℂ) := ⋃ p : P, D.φ p '' closedBall (0 : ℂ) (r p)
    have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun p ↦ by
      have hsub : closedBall (0 : ℂ) (r p) ⊆ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (hr_lt p)
      exact ((isCompact_closedBall (0 : ℂ) (r p)).image_of_continuousOn
        ((D.mdiff_φ p).continuousOn.mono hsub)).isClosed
    have hx_notK : x ∉ K := by
      intro hxK
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.mp hxK
      exact hU ⟨p, D.mapsTo_φ p (closedBall_subset_ball (hr_lt p) hz)⟩
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hx_notK] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hyU : ∃ p : P, y ∈ D.U p
    · obtain ⟨p, hyp⟩ := hyU
      have hyP : y ∉ P := fun hP ↦ hy (mem_iUnion.mpr ⟨p, 0, by
        rw [mem_closedBall_zero_iff, norm_zero]; exact (Real.exp_pos _).le, by
        have hdisj : y = p.1 := by
          by_contra hne; exact D.notMem_P_of_mem_U_ne hyp hne hP
        rw [hdisj, D.φ_zero p]⟩)
      rw [abs_of_nonneg (D.height_nonneg hyP), D.height_of_mem_U hyp]
      have hgt : r p < ‖D.ψ p y‖ := by
        by_contra hle; push Not at hle
        exact hy (mem_iUnion.mpr
          ⟨p, D.ψ p y, mem_closedBall_zero_iff.mpr hle, D.rightInvOn p hyp⟩)
      have hlog : -2 * Real.pi * (ε / 2) / L p.1 < Real.log ‖D.ψ p y‖ := by
        rw [← Real.log_exp (-2 * Real.pi * (ε / 2) / L p.1)]
        exact Real.log_lt_log (Real.exp_pos _) hgt
      have hLp : 0 < L p.1 / (2 * Real.pi) := by have := D.L_pos p; positivity
      have hprod : -(L p.1 / (2 * Real.pi)) * Real.log ‖D.ψ p y‖ < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left hlog hLp
        have heq : L p.1 / (2 * Real.pi) * (-2 * Real.pi * (ε / 2) / L p.1) = -(ε / 2) := by
          field_simp [Real.pi_ne_zero, (D.L_pos p).ne']
        linarith
      linarith
    · have hyG : y ∈ D.critGraph := fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; hyU ⟨p, hp⟩
      rw [D.height_of_mem_critGraph hyG, abs_zero]
      exact hε

end StrebelAtlas

/-! ### 2. Local Canonical Coordinates for Holomorphic Quadratic Differentials -/

private theorem exists_local_holo_sqrt {h : ℂ → ℂ} {z₀ : ℂ}
    (hh : AnalyticAt ℂ h z₀) (hne : h z₀ ≠ 0) :
    ∃ (r : ℝ) (s : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ s (ball z₀ r) ∧
      s z₀ ≠ 0 ∧ ∀ w ∈ ball z₀ r, (s w) ^ 2 = h w := by
  let a : ℂ := h z₀
  let b : ℂ := Complex.exp (Complex.log a / 2)
  have hb2 : b ^ 2 = a := by
    simp only [b, sq, ← Complex.exp_add]
    have : Complex.log a / 2 + Complex.log a / 2 = Complex.log a := by ring
    rw [this, Complex.exp_log hne]
  have hb_ne : b ≠ 0 := Complex.exp_ne_zero _
  have hratio_cont : ContinuousAt (fun w ↦ h w / a) z₀ :=
    hh.continuousAt.div_const a
  have h1_mem : h z₀ / a ∈ Complex.slitPlane := by
    rw [div_self hne]; exact Or.inl zero_lt_one
  have hopen_slit : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hh.eventually_analyticAt
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hratio_cont.preimage_mem_nhds (hopen_slit.mem_nhds h1_mem))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let s : ℂ → ℂ := fun w ↦ b * Complex.exp (Complex.log (h w / a) / 2)
  refine ⟨r, s, hr, ?_, ?_, ?_⟩
  · intro w hw
    have hw₁ : w ∈ ball z₀ r₁ := ball_subset_ball (min_le_left _ _) hw
    have hw₂ : w ∈ ball z₀ r₂ := ball_subset_ball (min_le_right _ _) hw
    have hd_h : DifferentiableAt ℂ h w := (hball₁ hw₁).differentiableAt
    have hslit : h w / a ∈ Complex.slitPlane := hball₂ hw₂
    have hd_log : DifferentiableAt ℂ (fun u ↦ Complex.log (h u / a)) w :=
      DifferentiableAt.comp (g := Complex.log) w
        (Complex.hasStrictDerivAt_log hslit).hasDerivAt.differentiableAt (hd_h.div_const a)
    exact (differentiableAt_const b |>.mul ((hd_log.div_const 2).cexp)).differentiableWithinAt
  · simp [s, a, hb_ne]
  · intro w hw
    have hslit : h w / a ∈ Complex.slitPlane := hball₂ (ball_subset_ball (min_le_right _ _) hw)
    have hne_w : h w / a ≠ 0 := Complex.slitPlane_ne_zero hslit
    simp only [s, mul_pow]
    have hhalf : Complex.log (h w / a) / 2 + Complex.log (h w / a) / 2 =
        Complex.log (h w / a) := by ring
    rw [hb2, sq (Complex.exp (Complex.log (h w / a) / 2)), ← Complex.exp_add, hhalf,
      Complex.exp_log hne_w, mul_div_cancel₀ _ hne]

/-- **Local canonical coordinate for a holomorphic quadratic differential**: if `f` is analytic at
`z₀` with finite vanishing order `k`, then there exists a local biholomorphic coordinate `γ` from
`ball 0 R` onto an open neighborhood `V` of `z₀` with `γ 0 = z₀` and
`f (γ ζ) * (deriv γ ζ) ^ 2 = ζ ^ k` on `ball 0 R`. -/
theorem exists_holomorphic_canonical_coord {f : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hord : analyticOrderAt f z₀ = (k : ℕ∞)) :
    ∃ (R : ℝ) (γ γInv : ℂ → ℂ) (V : Set ℂ),
      0 < R ∧ IsOpen V ∧ z₀ ∈ V ∧ γ 0 = z₀ ∧
      MapsTo γ (ball (0 : ℂ) R) V ∧ MapsTo γInv V (ball (0 : ℂ) R) ∧
      LeftInvOn γInv γ (ball (0 : ℂ) R) ∧ RightInvOn γInv γ V ∧
      DifferentiableOn ℂ γ (ball (0 : ℂ) R) ∧ DifferentiableOn ℂ γInv V ∧
      ∀ ζ ∈ ball (0 : ℂ) R, f (γ ζ) * (deriv γ ζ) ^ 2 = ζ ^ k := by
  obtain ⟨h, hh_an, hh_ne, hf_eq⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  obtain ⟨r_eq, hr_eq, hball_eq⟩ := Metric.mem_nhds_iff.mp hf_eq
  obtain ⟨r_s, s, hr_s, hs_diff, hs0_ne, hs_sq⟩ := exists_local_holo_sqrt hh_an hh_ne
  let r₀ : ℝ := min r_eq r_s
  have hr₀ : 0 < r₀ := lt_min hr_eq hr_s
  have hs_diff0 : DifferentiableOn ℂ s (ball z₀ r₀) :=
    hs_diff.mono (ball_subset_ball (min_le_right _ _))
  have hs_deriv_cont : ContinuousOn (deriv s) (ball z₀ r₀) :=
    (hs_diff0.contDiffOn isOpen_ball).continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hcl_sub : closedBall z₀ r₁ ⊆ ball z₀ r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
    (hs_deriv_cont.mono hcl_sub)
  let M_nn : ℝ := max 0 M
  -- Construct `G(w) = (k + 2) ∫_0^1 τ^{k+1} s(z₀ + τ² (w - z₀)) dτ` on `ball z₀ r₁`.
  let G : ℂ → ℂ := fun w ↦
    ((k + 2 : ℕ) : ℂ) * ∫ τ in (0 : ℝ)..1,
      (τ : ℂ) ^ (k + 1) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀))
  have hmem_cl : ∀ w ∈ ball z₀ r₁, ∀ τ ∈ Icc (0 : ℝ) 1,
      z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀) ∈ closedBall z₀ r₁ := fun w hw τ hτ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg τ)]
    have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    have hw' : ‖w - z₀‖ ≤ r₁ := by simpa [dist_eq_norm] using (mem_ball.mp hw).le
    nlinarith [norm_nonneg (w - z₀)]
  have hG_deriv : ∀ w ∈ ball z₀ r₁,
      HasDerivAt G (((k + 2 : ℕ) : ℂ) * ∫ τ in (0 : ℝ)..1,
        (τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀))) w := by
    intro w hw
    let F : ℂ → ℝ → ℂ := fun u τ ↦
      (τ : ℂ) ^ (k + 1) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀))
    let F' : ℂ → ℝ → ℂ := fun u τ ↦
      (τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀))
    have hF_cont : ∀ u ∈ ball z₀ r₁, ContinuousOn (F u) (Icc (0 : ℝ) 1) := fun u hu ↦ by
      refine (Complex.continuous_ofReal.continuousOn.pow (k + 1)).mul ?_
      refine hs_diff0.continuousOn.comp ?_ (fun τ hτ ↦ hcl_sub (hmem_cl u hu τ hτ))
      fun_prop
    have hF'_cont : ContinuousOn (F' w) (Icc (0 : ℝ) 1) := by
      refine (Complex.continuous_ofReal.continuousOn.pow (k + 3)).mul ?_
      refine hs_deriv_cont.comp ?_ (fun τ hτ ↦ hcl_sub (hmem_cl w hw τ hτ))
      fun_prop
    have hdiff : ∀ᵐ τ ∂volume, τ ∈ uIoc (0 : ℝ) 1 → ∀ u ∈ ball z₀ r₁,
        HasDerivAt (fun x ↦ F x τ) (F' u τ) u := Filter.Eventually.of_forall fun τ hτ u hu ↦ by
      have hτI : τ ∈ Icc (0 : ℝ) 1 := by
        simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hτ
      have hda_s : HasDerivAt s (deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀)))
          (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀)) :=
        (hs_diff0.differentiableAt
          (isOpen_ball.mem_nhds (hcl_sub (hmem_cl u hu τ hτI)))).hasDerivAt
      have hda_in : HasDerivAt (fun x : ℂ ↦ z₀ + ((τ ^ 2 : ℝ) : ℂ) * (x - z₀))
          ((τ ^ 2 : ℝ) : ℂ) u := by
        have h1 := (((hasDerivAt_id u).sub_const z₀).const_mul ((τ ^ 2 : ℝ) : ℂ)).const_add z₀
        exact h1.congr_deriv (by ring)
      have hcomp := (hda_s.comp u hda_in).const_mul ((τ : ℂ) ^ (k + 1))
      exact hcomp.congr_deriv (by dsimp only [F']; rw [Complex.ofReal_pow]; ring)
    have hbound : ∀ᵐ τ ∂volume, τ ∈ uIoc (0 : ℝ) 1 → ∀ u ∈ ball z₀ r₁,
        ‖F' u τ‖ ≤ M_nn :=
      Filter.Eventually.of_forall fun τ hτ u hu ↦ by
        have hτI : τ ∈ Icc (0 : ℝ) 1 := by
          simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hτ
        simp only [F', norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτI.1]
        have hpow : τ ^ (k + 3) ≤ 1 := pow_le_one₀ hτI.1 hτI.2
        have hds : ‖deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀))‖ ≤ M_nn :=
          (hM _ (hmem_cl u hu τ hτI)).trans (le_max_right 0 M)
        calc τ ^ (k + 3) * ‖deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (u - z₀))‖
            ≤ 1 * M_nn := mul_le_mul hpow hds (norm_nonneg _) zero_le_one
          _ = M_nn := one_mul M_nn
    have hmeasF : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) (volume.restrict (uIoc 0 1)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦
        (hF_cont u hu).aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    have hintF : IntervalIntegrable (F w) volume 0 1 :=
      (hF_cont w hw).intervalIntegrable_of_Icc zero_le_one
    have hmeasF' : AEStronglyMeasurable (F' w) (volume.restrict (uIoc 0 1)) :=
      hF'_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_ball.mem_nhds hw) hmeasF hintF hmeasF' hbound intervalIntegrable_const hdiff).2
    exact hmain.const_mul ((k + 2 : ℕ) : ℂ)
  have hG_diff : DifferentiableOn ℂ G (ball z₀ r₁) := fun w hw ↦
    (hG_deriv w hw).differentiableAt.differentiableWithinAt
  have hG_ode : ∀ w ∈ ball z₀ r₁,
      G w + (2 / ((k + 2 : ℕ) : ℂ)) * (w - z₀) * deriv G w = s w := by
    intro w hw
    let H : ℝ → ℂ := fun τ ↦
      (τ : ℂ) ^ (k + 2) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀))
    let H' : ℝ → ℂ := fun τ ↦
      ((k + 2 : ℕ) : ℂ) * ((τ : ℂ) ^ (k + 1) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀))) +
        2 * (w - z₀) * ((τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))
    have hH_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt H (H' τ) τ := fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 2))
          (((k + 2 : ℕ) : ℂ) * (τ : ℂ) ^ (k + 1)) τ := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 2) (τ : ℂ)).comp_ofReal
      have h2_in : HasDerivAt (fun t : ℝ ↦ z₀ + ((t ^ 2 : ℝ) : ℂ) * (w - z₀))
          (2 * (τ : ℂ) * (w - z₀)) τ := by
        have hsq : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) (2 * (τ : ℂ)) τ := by
          have h0 := (hasDerivAt_pow 2 (τ : ℂ)).comp_ofReal
          have hfun : (fun t : ℝ ↦ (t : ℂ) ^ 2) = fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) := by
            ext t; simp
          rw [hfun] at h0
          exact h0.congr_deriv (by simp)
        exact ((hsq.mul_const (w - z₀)).const_add z₀).congr_deriv (by ring)
      have h2_s : HasDerivAt s (deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))
          (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)) :=
        (hs_diff0.differentiableAt
          (isOpen_ball.mem_nhds (hcl_sub (hmem_cl w hw τ hτ)))).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ s (z₀ + ((t ^ 2 : ℝ) : ℂ) * (w - z₀)))
          (deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)) * (2 * (τ : ℂ) * (w - z₀))) τ := by
        have hcomp := (h2_s.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ h2_in
        exact hcomp.congr_deriv (by simp [smul_eq_mul, mul_comm])
      exact (h1.mul h2).congr_deriv (by dsimp only [H']; ring)
    have hH'_int : IntervalIntegrable H' volume 0 1 := by
      have hcont1 : ContinuousOn (fun τ : ℝ ↦ ((k + 2 : ℕ) : ℂ) *
          ((τ : ℂ) ^ (k + 1) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))) (Icc 0 1) :=
        continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn.pow (k + 1)).mul
          (hs_diff0.continuousOn.comp (by fun_prop) (fun τ hτ ↦ hcl_sub (hmem_cl w hw τ hτ))))
      have hcont2 : ContinuousOn (fun τ : ℝ ↦ 2 * (w - z₀) *
          ((τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))) (Icc 0 1) :=
        continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn.pow (k + 3)).mul
          (hs_deriv_cont.comp (by fun_prop) (fun τ hτ ↦ hcl_sub (hmem_cl w hw τ hτ))))
      exact (hcont1.add hcont2).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_int
    have hI1 : IntervalIntegrable
        (fun τ : ℝ ↦ (τ : ℂ) ^ (k + 1) * s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))
        volume 0 1 := by
      refine ((Complex.continuous_ofReal.continuousOn.pow (k + 1)).mul ?_).intervalIntegrable_of_Icc
        zero_le_one
      exact hs_diff0.continuousOn.comp (by fun_prop) (fun τ hτ ↦ hcl_sub (hmem_cl w hw τ hτ))
    have hI2 : IntervalIntegrable
        (fun τ : ℝ ↦ (τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)))
        volume 0 1 := by
      refine ((Complex.continuous_ofReal.continuousOn.pow (k + 3)).mul ?_).intervalIntegrable_of_Icc
        zero_le_one
      exact hs_deriv_cont.comp (by fun_prop) (fun τ hτ ↦ hcl_sub (hmem_cl w hw τ hτ))
    have hsplit : (∫ τ in (0 : ℝ)..1, H' τ) = G w + 2 * (w - z₀) *
        ∫ τ in (0 : ℝ)..1,
          (τ : ℂ) ^ (k + 3) * deriv s (z₀ + ((τ ^ 2 : ℝ) : ℂ) * (w - z₀)) := by
      rw [intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit] at hftc
    have hH1 : H 1 = s w := by simp [H]
    have hH0 : H 0 = 0 := by simp [H]
    rw [hH1, hH0, sub_zero] at hftc
    rw [(hG_deriv w hw).deriv]
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hftc]
    field_simp [hk2]
  have hG0 : G z₀ = s z₀ := by
    simp only [G, sub_self, mul_zero, add_zero, intervalIntegral.integral_mul_const]
    have hint_pow : (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ (k + 1)) = (((k + 2 : ℕ) : ℂ))⁻¹ := by
      have hreal : (∫ τ in (0 : ℝ)..1, τ ^ (k + 1)) = ((k + 2 : ℕ) : ℝ)⁻¹ := by
        rw [integral_pow]; norm_num; ring
      have hcast : (fun τ : ℝ ↦ (τ : ℂ) ^ (k + 1)) =
          fun τ : ℝ ↦ Complex.ofRealCLM (τ ^ (k + 1)) := by
        ext τ; simp
      rw [hcast,
        Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_pow (k + 1)).intervalIntegrable 0 1),
        hreal]
      simp
    rw [hint_pow, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  -- Take local holomorphic `u` with `u^(k+2) = G^2` and set `ζ(w) = (w - z₀) * u(w)`.
  let aG : ℂ := G z₀
  have haG : aG ≠ 0 := by simpa [aG, hG0] using hs0_ne
  let c_exp : ℂ := 2 / ((k + 2 : ℕ) : ℂ)
  let u₀ : ℂ := Complex.exp (c_exp * Complex.log aG)
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  have hu₀_pow : u₀ ^ (k + 2) = aG ^ 2 := by
    simp only [u₀, ← Complex.exp_nat_mul]
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((k + 2 : ℕ) : ℂ) * (c_exp * Complex.log aG) = (2 : ℕ) * Complex.log aG := by
      simp only [c_exp, Nat.cast_ofNat]; field_simp [hk2]
    rw [hmul, Complex.exp_nat_mul, Complex.exp_log haG]
  have hG_ratio_cont : ContinuousAt (fun w ↦ G w / aG) z₀ :=
    (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))).continuousAt.div_const aG
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hG_ratio_cont.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self haG]; exact Or.inl zero_lt_one)))
  let r₃ : ℝ := min r₁ r₂
  have hr₃ : 0 < r₃ := lt_min hr₁ hr₂
  let u : ℂ → ℂ := fun w ↦ u₀ * Complex.exp (c_exp * Complex.log (G w / aG))
  have hu_deriv : ∀ w ∈ ball z₀ r₃,
      HasDerivAt u (u w * c_exp * (deriv G w / G w)) w ∧
        G w ≠ 0 ∧ u w ^ (k + 2) = G w ^ 2 := by
    intro w hw
    have hw₁ : w ∈ ball z₀ r₁ := ball_subset_ball (min_le_left _ _) hw
    have hslit : G w / aG ∈ Complex.slitPlane := hball₂ (ball_subset_ball (min_le_right _ _) hw)
    have hGr_ne : G w / aG ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hGw_ne : G w ≠ 0 := fun h0 ↦ hGr_ne (by simp [h0])
    have hdG : HasDerivAt G (deriv G w) w :=
      (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw₁)).hasDerivAt
    have hd_log : HasDerivAt (fun x ↦ Complex.log (G x / aG)) (deriv G w / G w) w := by
      have h1 := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp w (hdG.div_const aG)
      exact h1.congr_deriv (by field_simp [haG, hGw_ne])
    have hd_u : HasDerivAt u (u w * c_exp * (deriv G w / G w)) w := by
      have h1 := ((hd_log.const_mul c_exp).cexp).const_mul u₀
      exact h1.congr_deriv (by simp only [u]; ring)
    have hpow : u w ^ (k + 2) = G w ^ 2 := by
      simp only [u, mul_pow, hu₀_pow, ← Complex.exp_nat_mul]
      have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : ((k + 2 : ℕ) : ℂ) * (c_exp * Complex.log (G w / aG)) =
          (2 : ℕ) * Complex.log (G w / aG) := by
        simp only [c_exp, Nat.cast_ofNat]; field_simp [hk2]
      rw [hmul, Complex.exp_nat_mul, Complex.exp_log hGr_ne, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 haG)]
    exact ⟨hd_u, hGw_ne, hpow⟩
  let ζfun : ℂ → ℂ := fun w ↦ (w - z₀) * u w
  have hζ_deriv : ∀ w ∈ ball z₀ r₃,
      HasDerivAt ζfun (u w * s w / G w) w ∧ ζfun w ^ k * (u w * s w / G w) ^ 2 = f w := by
    intro w hw
    obtain ⟨hdu, hGw_ne, hupow⟩ := hu_deriv w hw
    have hd : HasDerivAt ζfun (1 * u w + (w - z₀) * (u w * c_exp * (deriv G w / G w))) w :=
      ((hasDerivAt_id w).sub_const z₀).mul hdu
    have hval : 1 * u w + (w - z₀) * (u w * c_exp * (deriv G w / G w)) = u w * s w / G w := by
      have hode := hG_ode w (ball_subset_ball (min_le_left _ _) hw)
      have : u w * (G w + c_exp * (w - z₀) * deriv G w) = u w * s w := by
        simpa only [c_exp] using congrArg (u w * ·) hode
      rw [← this]
      field_simp [hGw_ne]
    rw [hval] at hd
    have hquad : ζfun w ^ k * (u w * s w / G w) ^ 2 = f w := by
      have hfw : f w = (w - z₀) ^ k * h w := by
        have := hball_eq (ball_subset_ball ((min_le_left _ _).trans
          ((half_lt_self hr₀).le.trans (min_le_left _ _))) hw)
        simpa [smul_eq_mul] using this
      have hsw : s w ^ 2 = h w := hs_sq w (ball_subset_ball ((min_le_left _ _).trans
        ((half_lt_self hr₀).le.trans (min_le_right _ _))) hw)
      rw [hfw, ← hsw]
      simp only [ζfun, mul_pow, div_pow]
      have hupow' : u w ^ k * u w ^ 2 = G w ^ 2 := by rw [← pow_add]; exact hupow
      field_simp [pow_ne_zero 2 hGw_ne]
      linear_combination (w - z₀) ^ k * s w ^ 2 * hupow'
    exact ⟨hd, hquad⟩
  -- Invert `ζfun` locally around `z₀` where `deriv ζfun z₀ = u₀ ≠ 0`.
  have hζ_diff : DifferentiableOn ℂ ζfun (ball z₀ r₃) := fun w hw ↦
    (hζ_deriv w hw).1.differentiableAt.differentiableWithinAt
  have hζ0 : ζfun z₀ = 0 := by simp [ζfun]
  have hζd0 : deriv ζfun z₀ = u₀ := by
    rw [(hζ_deriv z₀ (mem_ball_self hr₃)).1.deriv]
    have hu0 : u z₀ = u₀ := by simp [u, aG, div_self haG]
    rw [hu0, hG0, mul_div_cancel_right₀ _ hs0_ne]
  have hζ_strict : HasStrictDerivAt ζfun u₀ z₀ := by
    have ha : AnalyticAt ℂ ζfun z₀ :=
      (hζ_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hr₃)
    rw [← hζd0]; exact ha.hasStrictDerivAt
  obtain ⟨r₄, hr₄, hlinv⟩ := Metric.mem_nhds_iff.mp
    (hζ_strict.eventually_left_inverse hu₀_ne)
  let r₅ : ℝ := min r₃ r₄
  have hr₅ : 0 < r₅ := lt_min hr₃ hr₄
  have hζ_inj : InjOn ζfun (ball z₀ r₅) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := hlinv (ball_subset_ball (min_le_right _ _) hw₁)
    have h2 := hlinv (ball_subset_ball (min_le_right _ _) hw₂)
    rw [← h1, ← h2, heq]
  have hζ_diff5 : DifferentiableOn ℂ ζfun (ball z₀ r₅) :=
    hζ_diff.mono (ball_subset_ball (min_le_left _ _))
  let e : OpenPartialHomeomorph ℂ ℂ :=
    DifferentiableOn.toOpenPartialHomeomorph hζ_diff5 isOpen_ball hζ_inj
  have he_tgt_open : IsOpen e.target := e.open_target
  have h0_mem_tgt : (0 : ℂ) ∈ e.target := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target]
    exact ⟨z₀, mem_ball_self hr₅, hζ0⟩
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp he_tgt_open 0 h0_mem_tgt
  let V : Set ℂ := e.symm '' ball (0 : ℂ) R
  have hγ_diff : DifferentiableOn ℂ e.symm (ball (0 : ℂ) R) :=
    (DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
      hζ_diff5 isOpen_ball hζ_inj).mono
      (by rwa [← DifferentiableOn.toOpenPartialHomeomorph_target hζ_diff5 isOpen_ball hζ_inj])
  have hV_sub : V ⊆ ball z₀ r₅ := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have h := e.map_target (hballR hζ)
    simpa [e] using h
  have hV_open : IsOpen V :=
    e.symm.isOpen_image_of_subset_source isOpen_ball
      (by rwa [OpenPartialHomeomorph.symm_source])
  have hγ0 : e.symm 0 = z₀ := by
    have h := e.left_inv (x := z₀) (by simp [e, hr₅])
    simpa [e, hζ0] using h
  refine ⟨R, e.symm, ζfun, V, hR, hV_open, ⟨0, mem_ball_self hR, hγ0⟩, hγ0,
    mapsTo_image _ _, ?_, ?_, ?_, hγ_diff, hζ_diff5.mono hV_sub, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    have h : ζfun (e.symm ζ) = ζ := by simpa [e] using e.right_inv (hballR hζ)
    rw [h]; exact hζ
  · intro ζ hζ
    simpa [e] using e.right_inv (hballR hζ)
  · rintro _ ⟨ζ, hζ, rfl⟩
    have h := e.right_inv (hballR hζ)
    simpa [e] using congrArg e.symm h
  · intro ζ hζ
    have hw_ball : e.symm ζ ∈ ball z₀ r₅ := hV_sub ⟨ζ, hζ, rfl⟩
    have hw_r3 : e.symm ζ ∈ ball z₀ r₃ := ball_subset_ball (min_le_left _ _) hw_ball
    have hζ_val : ζfun (e.symm ζ) = ζ := by simpa [e] using e.right_inv (hballR hζ)
    have hda_symm : HasDerivAt e.symm (deriv e.symm ζ) ζ :=
      (hγ_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hda_ζ := (hζ_deriv (e.symm ζ) hw_r3).1
    have hcomp_ev : (ζfun ∘ e.symm) =ᶠ[𝓝 ζ] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun z hz ↦ by
        simpa [e] using e.right_inv (hballR hz)
    have hprod1 : (u (e.symm ζ) * s (e.symm ζ) / G (e.symm ζ)) * deriv e.symm ζ = 1 := by
      have h1 := (hda_ζ.comp ζ hda_symm).deriv
      rw [hcomp_ev.deriv_eq, deriv_id] at h1
      exact h1.symm
    have hquad := (hζ_deriv (e.symm ζ) hw_r3).2
    rw [hζ_val] at hquad
    calc f (e.symm ζ) * deriv e.symm ζ ^ 2
        = (ζ ^ k * (u (e.symm ζ) * s (e.symm ζ) / G (e.symm ζ)) ^ 2) * deriv e.symm ζ ^ 2 := by
            rw [hquad]
      _ = ζ ^ k * ((u (e.symm ζ) * s (e.symm ζ) / G (e.symm ζ)) * deriv e.symm ζ) ^ 2 := by
            ring
      _ = ζ ^ k := by rw [hprod1, one_pow, mul_one]

end TauCeti.RiemannSurface
