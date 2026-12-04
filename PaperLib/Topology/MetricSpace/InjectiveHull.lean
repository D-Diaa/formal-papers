/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.UrysohnSpace.Basic
public import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Isbell's Injective Hull (Tight Span) of a Metric Space

For a nonempty metric space $(X, d)$, John R. Isbell (*Six theorems about injective metric spaces*,
Comment. Math. Helv. 39, 1964, 65–76) and Andreas W. M. Dress (*Trees, tight extensions of metric
spaces, and the cohomological dimension of certain groups*, Adv. Math. 53, 1984, 321–402)
constructed the **injective hull** (or **tight span**) $E(X)$ as the space of extremal functions
$$
  E(X) = \Bigl\{ f : X \to \mathbb{R} \;\Big|\;
    \forall x \in X,\; f(x) = \sup_{y \in X} \bigl(d(x, y) - f(y)\bigr) \Bigr\},
$$
equipped with the uniform supremum metric $d_E(f, g) = \sup_{x \in X} |f(x) - g(x)|$.

This module develops the canonical metric carrier `Metric.InjectiveHull X` and its foundational
properties:

1. **Katětov uniform difference bound and extremal functions**: every pair of Katětov functions
   `f, g : X → ℝ` (`Metric.IsKatetov`) has bounded difference `|f x - g x| ≤ f x₀ + g x₀`, and
   every extremal function (`Metric.IsExtremalDistFn`) is Katětov (`1`-Lipschitz, nonnegative, and
   distance-dominating) and satisfies the $\varepsilon$-attainment property
   `∀ x, ∀ ε > 0, ∃ y, f x + f y ≤ dist x y + ε`.
2. **Supremum metric and Kuratowski–Isbell isometric embedding**: `Metric.InjectiveHull X` carries a
   canonical `MetricSpace` structure, a `CompleteSpace` instance (via uniform convergence of Cauchy
   sequences), the Yoneda-like distance evaluation identity `dist (injectiveHullEmb a) f = f a`, the
   isometric embedding `Metric.isometry_injectiveHullEmb : Isometry injectiveHullEmb`, and Dress's
   two-point supremum approximation `Metric.InjectiveHull.exists_dist_le_sub_sub_add`.
3. **Equivariant isometric group actions**: any isometric action `G ↷ X` extends canonically to an
   isometric action `G ↷ InjectiveHull X` via `(g • f) x = f (g⁻¹ • x)` commuting with
   `injectiveHullEmb`.

## Main declarations

* `Metric.IsExtremalDistFn`: Isbell–Dress extremal functions
  $f(x) = \sup_{y \in X} (d(x, y) - f(y))$.
* `Metric.IsKatetov.abs_sub_le_add`: uniform difference bound $|f(x) - g(x)| \le f(x_0) + g(x_0)$.
* `Metric.InjectiveHull`: the injective hull (tight span) $E(X)$ of a nonempty metric space $X$.
* `Metric.injectiveHullEmb`, `Metric.dist_injectiveHullEmb_left`,
  `Metric.isometry_injectiveHullEmb`: Kuratowski–Isbell isometric embedding $\iota : X \to E(X)$.
* `Metric.InjectiveHull.exists_dist_le_sub_sub_add`: two-point approximation for $d_E(f, g)$.
* `Metric.InjectiveHull.instCompleteSpace`: metric completeness of $E(X)$.
* `Metric.InjectiveHull.instMulAction`, `Metric.InjectiveHull.instIsIsometricSMul`,
  `Metric.smul_injectiveHullEmb`: canonical isometric group action extension to $E(X)$.
-/

public section

open Filter Set
open scoped Topology

namespace Metric

section ExtremalFunctions

variable {X : Type*} [MetricSpace X]

/-- Uniform difference bound for Katětov functions: for any `f, g` satisfying `Metric.IsKatetov` and
any points `x, x₀ : X`, one has `|f x - g x| ≤ f x₀ + g x₀`. -/
theorem IsKatetov.abs_sub_le_add {f g : X → ℝ} (hf : IsKatetov f) (hg : IsKatetov g)
    (x x₀ : X) : |f x - g x| ≤ f x₀ + g x₀ := by
  have h1 : f x ≤ f x₀ + dist x x₀ := hf.le_add_dist x x₀
  have h2 : dist x x₀ ≤ g x + g x₀ := hg.dist_le_add x x₀
  have h3 : g x ≤ g x₀ + dist x x₀ := hg.le_add_dist x x₀
  have h4 : dist x x₀ ≤ f x + f x₀ := hf.dist_le_add x x₀
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A function `f : X → ℝ` on a metric space `X` is an **Isbell–Dress extremal function** if for
every `x : X`, `{dist x y - f y | y : X}` is bounded above and its supremum equals `f x`. -/
def IsExtremalDistFn (f : X → ℝ) : Prop :=
  ∀ x : X, BddAbove (range fun y : X ↦ dist x y - f y) ∧ f x = ⨆ y : X, (dist x y - f y)

theorem isExtremalDistFn_def (f : X → ℝ) :
    IsExtremalDistFn f =
      (∀ x : X, BddAbove (range fun y : X ↦ dist x y - f y) ∧
        f x = ⨆ y : X, (dist x y - f y)) := by rfl

theorem isExtremalDistFn_iff {f : X → ℝ} :
    IsExtremalDistFn f ↔
      ∀ x : X, BddAbove (range fun y : X ↦ dist x y - f y) ∧
        f x = ⨆ y : X, (dist x y - f y) := by rfl

namespace IsExtremalDistFn

/-- Every extremal function satisfies `dist x y - f y ≤ f x`. -/
theorem le_of_sub {f : X → ℝ} (hf : IsExtremalDistFn f) (x y : X) :
    dist x y - f y ≤ f x := by
  rw [(hf x).2]
  exact le_ciSup (hf x).1 y

/-- Every extremal function dominates the metric: `dist x y ≤ f x + f y`. -/
theorem dist_le_add {f : X → ℝ} (hf : IsExtremalDistFn f) (x y : X) :
    dist x y ≤ f x + f y := by
  linarith [hf.le_of_sub x y]

/-- Every extremal function is nonnegative. -/
theorem nonneg {f : X → ℝ} (hf : IsExtremalDistFn f) (x : X) : 0 ≤ f x := by
  have h := hf.dist_le_add x x
  rw [dist_self] at h
  linarith

/-- On a nonempty metric space, every extremal function is `1`-Lipschitz:
`|f x - f y| ≤ dist x y`. -/
theorem abs_sub_le [Nonempty X] {f : X → ℝ} (hf : IsExtremalDistFn f) (x y : X) :
    |f x - f y| ≤ dist x y := by
  have hsub : ∀ a b : X, f a - f b ≤ dist a b := fun a b ↦ by
    suffices ha : f a ≤ dist a b + f b by linarith
    rw [(hf a).2]
    refine ciSup_le fun z ↦ ?_
    have htri : dist a z ≤ dist a b + dist b z := dist_triangle a b z
    have hbz : dist b z ≤ f b + f z := hf.dist_le_add b z
    linarith
  exact abs_sub_le_iff.mpr ⟨hsub x y, dist_comm y x ▸ hsub y x⟩

/-- On a nonempty metric space, every extremal function is Katětov (`Metric.IsKatetov`). -/
theorem isKatetov [Nonempty X] {f : X → ℝ} (hf : IsExtremalDistFn f) : IsKatetov f :=
  isKatetov_iff.mpr ⟨hf.abs_sub_le, hf.dist_le_add⟩

/-- $\varepsilon$-tightness of extremal functions: for every `x : X` and `ε > 0`, there exists
`y : X` with `f x + f y ≤ dist x y + ε`. -/
theorem exists_add_le_dist_add [Nonempty X] {f : X → ℝ} (hf : IsExtremalDistFn f)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, f x + f y ≤ dist x y + ε := by
  have hlt : f x - ε < ⨆ y : X, (dist x y - f y) := by
    rw [← (hf x).2]
    linarith
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
  exact ⟨y, by linarith⟩

/-- Adding a strictly positive constant to an extremal function destroys extremality. -/
theorem not_add_const [Nonempty X] {f : X → ℝ} (hf : IsExtremalDistFn f)
    {c : ℝ} (hc : 0 < c) : ¬ IsExtremalDistFn (fun x ↦ f x + c) := by
  intro hfc
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := hfc.exists_add_le_dist_add x hc
  have hy' : f x + c + (f y + c) ≤ dist x y + c := hy
  have hdist : dist x y ≤ f x + f y := hf.dist_le_add x y
  linarith

end IsExtremalDistFn

/-- Pointwise distance `x ↦ dist a x` from a fixed basepoint `a : X` is an extremal function. -/
theorem isExtremalDistFn_dist_left (a : X) :
    IsExtremalDistFn (fun x : X ↦ dist a x) := by
  have : Nonempty X := ⟨a⟩
  intro x
  have hbdd : BddAbove (range fun y : X ↦ dist x y - dist a y) :=
    ⟨dist a x, by
      rintro _ ⟨y, rfl⟩
      have htri := dist_triangle x a y
      rw [dist_comm x a] at htri
      linarith⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have hle : dist a x - dist a a ≤ ⨆ y : X, (dist x y - dist a y) :=
      dist_comm x a ▸ le_ciSup hbdd a
    simpa using hle
  · refine ciSup_le fun y ↦ ?_
    have htri := dist_triangle x a y
    rw [dist_comm x a] at htri
    linarith

end ExtremalFunctions

section HullCarrier

/-- **Isbell's injective hull** (or **tight span**) $E(X)$ of a nonempty metric space $X$,
consisting of all extremal functions $f : X \to \mathbb{R}$. -/
structure InjectiveHull (X : Type*) [MetricSpace X] [Nonempty X] where
  /-- Underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Extremality witness $f(x) = \sup_{y \in X} (d(x, y) - f(y))$. -/
  isExtremal : IsExtremalDistFn toFun

namespace InjectiveHull

variable {X : Type*} [MetricSpace X] [Nonempty X]

instance instFunLike : FunLike (InjectiveHull X) X ℝ where
  coe := InjectiveHull.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem toFun_eq_coe (f : InjectiveHull X) : f.toFun = (f : X → ℝ) := by rfl

@[simp]
theorem coe_mk (f : X → ℝ) (hf : IsExtremalDistFn f) :
    ((⟨f, hf⟩ : InjectiveHull X) : X → ℝ) = f := by rfl

@[ext]
theorem ext {f g : InjectiveHull X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coerced function `(f : X → ℝ)` is an extremal distance function. -/
theorem isExtremal_coe (f : InjectiveHull X) : IsExtremalDistFn (f : X → ℝ) :=
  f.isExtremal

/-- Every element of `InjectiveHull X` is a Katětov function. -/
theorem isKatetov (f : InjectiveHull X) : IsKatetov f :=
  f.isExtremal_coe.isKatetov

private lemma bddAbove_abs_sub (f g : InjectiveHull X) :
    BddAbove (range fun x : X ↦ |f x - g x|) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨f x₀ + g x₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact f.isKatetov.abs_sub_le_add g.isKatetov x x₀

/-- Supremum metric $d_E(f, g) = \sup_{x \in X} |f(x) - g(x)|$ on `InjectiveHull X`. -/
noncomputable instance instMetricSpace : MetricSpace (InjectiveHull X) where
  dist f g := ⨆ x : X, |f x - g x|
  dist_self f := by simp [ciSup_const]
  dist_comm f g := by simp only [abs_sub_comm]
  dist_triangle f g h := by
    refine ciSup_le fun x ↦ ?_
    calc
      |f x - h x| ≤ |f x - g x| + |g x - h x| := abs_sub_le (f x) (g x) (h x)
      _ ≤ (⨆ y : X, |f y - g y|) + ⨆ y : X, |g y - h y| :=
        add_le_add (le_ciSup (bddAbove_abs_sub f g) x) (le_ciSup (bddAbove_abs_sub g h) x)
  eq_of_dist_eq_zero {f g} h0 := by
    ext x
    have hx : |f x - g x| ≤ 0 := h0 ▸ le_ciSup (bddAbove_abs_sub f g) x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)

theorem dist_def (f g : InjectiveHull X) :
    dist f g = ⨆ x : X, |f x - g x| := by rfl

/-- Pointwise difference bound `|f x - g x| ≤ dist f g`. -/
theorem abs_sub_le_dist (f g : InjectiveHull X) (x : X) :
    |f x - g x| ≤ dist f g :=
  le_ciSup (bddAbove_abs_sub f g) x

/-- Upper bound criterion for `dist f g` on `InjectiveHull X`. -/
theorem dist_le_iff {f g : InjectiveHull X} {C : ℝ} :
    dist f g ≤ C ↔ ∀ x : X, |f x - g x| ≤ C :=
  ⟨fun h x ↦ (abs_sub_le_dist f g x).trans h, fun h ↦ ciSup_le h⟩

/-- Dress's two-point supremum approximation: for any `f, g : InjectiveHull X` and `ε > 0`, there
exist `x, y : X` with `dist f g ≤ dist x y - f x - g y + ε`. -/
theorem exists_dist_le_sub_sub_add (f g : InjectiveHull X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : X, dist f g ≤ dist x y - f x - g y + ε := by
  have hlt : dist f g - ε / 2 < ⨆ z : X, |f z - g z| := by
    rw [← dist_def]
    linarith
  obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
  rcases le_total (g z) (f z) with hgf | hfg
  · have h1 : dist f g - ε / 2 < f z - g z := by rwa [abs_of_nonneg (sub_nonneg.mpr hgf)] at hz
    obtain ⟨x, hx⟩ := f.isExtremal_coe.exists_add_le_dist_add z (half_pos hε)
    refine ⟨x, z, ?_⟩
    rw [dist_comm x z]
    linarith
  · have h1 : dist f g - ε / 2 < -(f z - g z) := by
      rwa [abs_of_nonpos (sub_nonpos.mpr hfg)] at hz
    obtain ⟨y, hy⟩ := g.isExtremal_coe.exists_add_le_dist_add z (half_pos hε)
    exact ⟨z, y, by linarith⟩

/-- Metric completeness of `InjectiveHull X`: uniform limits of Cauchy sequences of extremal
functions remain extremal. -/
instance instCompleteSpace : CompleteSpace (InjectiveHull X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ (Real.dist_eq _ _).trans_lt
      ((abs_sub_le_dist (u m) (u n) x).trans_lt (hN m hm n hn))⟩
  let limFn : X → ℝ := fun x ↦ limUnder atTop (fun n ↦ u n x)
  have htend : ∀ x : X, Tendsto (fun n ↦ u n x) atTop (𝓝 (limFn x)) :=
    fun x ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpt x))
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, |u n x - limFn x| ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hlim_dist : Tendsto (fun m ↦ dist (u n x) (u m x)) atTop
        (𝓝 (dist (u n x) (limFn x))) :=
      tendsto_const_nhds.dist (htend x)
    have hev : ∀ᶠ m in atTop, dist (u n x) (u m x) ≤ ε := by
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [Real.dist_eq]
      have hmn : |u n x - u m x| < ε / 2 :=
        (abs_sub_le_dist (u n) (u m) x).trans_lt (hN n hn m hm)
      linarith
    simpa only [Real.dist_eq] using le_of_tendsto hlim_dist hev
  have hext : IsExtremalDistFn limFn := by
    intro x
    obtain ⟨N₁, hN₁⟩ := hunif 1 zero_lt_one
    have hbdd : BddAbove (range fun y : X ↦ dist x y - limFn y) := by
      refine ⟨u N₁ x + 1, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hle := (u N₁).isExtremal_coe.le_of_sub x y
      have hdiff := abs_le.mp (hN₁ N₁ le_rfl y)
      linarith
    refine ⟨hbdd, le_antisymm ?_ ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
      obtain ⟨y, hy⟩ := (u N).isExtremal_coe.exists_add_le_dist_add x (ε := ε / 3) (by positivity)
      have hx_close := abs_le.mp (hN N le_rfl x)
      have hy_close := abs_le.mp (hN N le_rfl y)
      have hsup : dist x y - limFn y ≤ ⨆ z : X, (dist x z - limFn z) := le_ciSup hbdd y
      linarith
    · refine ciSup_le fun y ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      have hle := (u N).isExtremal_coe.le_of_sub x y
      have hx_close := abs_le.mp (hN N le_rfl x)
      have hy_close := abs_le.mp (hN N le_rfl y)
      linarith
  let fLim : InjectiveHull X := ⟨limFn, hext⟩
  refine ⟨fLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dist (u n) fLim ≤ ε / 2 :=
    dist_le_iff.mpr fun x ↦ hN n hn x
  linarith

end InjectiveHull

/-- The **Kuratowski–Isbell canonical embedding** $\iota : X \to E(X)$ sending $a \in X$ to
$x \mapsto d(a, x)$. -/
def injectiveHullEmb {X : Type*} [MetricSpace X] [Nonempty X] (a : X) : InjectiveHull X :=
  ⟨fun x ↦ dist a x, isExtremalDistFn_dist_left a⟩

@[simp]
theorem injectiveHullEmb_apply {X : Type*} [MetricSpace X] [Nonempty X] (a x : X) :
    injectiveHullEmb a x = dist a x := by rfl

/-- Yoneda distance evaluation identity on the injective hull:
$d_E(\iota(a), f) = f(a)$ for all $a \in X$ and $f \in E(X)$. -/
@[simp]
theorem dist_injectiveHullEmb_left {X : Type*} [MetricSpace X] [Nonempty X]
    (a : X) (f : InjectiveHull X) :
    dist (injectiveHullEmb a) f = f a := by
  refine le_antisymm ?_ ?_
  · refine InjectiveHull.dist_le_iff.mpr fun x ↦ ?_
    simp only [injectiveHullEmb_apply]
    have h1 : dist a x ≤ f a + f x := f.isExtremal_coe.dist_le_add a x
    have h2 : f x - f a ≤ dist x a := (abs_sub_le_iff.mp (f.isExtremal_coe.abs_sub_le x a)).1
    rw [dist_comm x a] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have h := InjectiveHull.abs_sub_le_dist (injectiveHullEmb a) f a
    rw [injectiveHullEmb_apply, dist_self, zero_sub, abs_neg,
      abs_of_nonneg (f.isExtremal_coe.nonneg a)] at h
    exact h

@[simp]
theorem dist_injectiveHullEmb_right {X : Type*} [MetricSpace X] [Nonempty X]
    (f : InjectiveHull X) (a : X) :
    dist f (injectiveHullEmb a) = f a := by
  rw [dist_comm, dist_injectiveHullEmb_left]

/-- The Kuratowski–Isbell map `injectiveHullEmb : X → InjectiveHull X` is an isometric embedding. -/
theorem isometry_injectiveHullEmb (X : Type*) [MetricSpace X] [Nonempty X] :
    Isometry (injectiveHullEmb (X := X)) :=
  Isometry.of_dist_eq fun a b ↦ by simp

instance InjectiveHull.instNonempty (X : Type*) [MetricSpace X] [Nonempty X] :
    Nonempty (InjectiveHull X) :=
  ⟨injectiveHullEmb (Classical.arbitrary X)⟩

end HullCarrier

section GroupActions

variable {G X : Type*} [Group G] [MetricSpace X] [Nonempty X] [MulAction G X] [IsIsometricSMul G X]

omit [Nonempty X] in
/-- Isometric group actions preserve extremal distance functions via `(g • f) x = f (g⁻¹ • x)`. -/
theorem isExtremalDistFn_smul (g : G) {f : X → ℝ} (hf : IsExtremalDistFn f) :
    IsExtremalDistFn (fun x : X ↦ f (g⁻¹ • x)) := by
  intro x
  have hrange : (range fun y : X ↦ dist x y - f (g⁻¹ • y)) =
      range fun z : X ↦ dist (g⁻¹ • x) z - f z := by
    ext r
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨g⁻¹ • y, ?_⟩
      dsimp only
      simp
    · rintro ⟨z, rfl⟩
      refine ⟨g • z, ?_⟩
      dsimp only
      have hd := dist_smul g⁻¹ x (g • z)
      rw [inv_smul_smul] at hd
      rw [hd, inv_smul_smul]
  refine ⟨hrange ▸ (hf (g⁻¹ • x)).1, ?_⟩
  dsimp only
  rw [(hf (g⁻¹ • x)).2]
  exact congr_arg sSup hrange.symm

/-- Canonical extension of an isometric action `G ↷ X` to `InjectiveHull X` via
`(g • f) x = f (g⁻¹ • x)`. -/
instance InjectiveHull.instMulAction : MulAction G (InjectiveHull X) where
  smul g f := ⟨fun x ↦ f (g⁻¹ • x), isExtremalDistFn_smul g f.isExtremal_coe⟩
  one_smul f := by ext x; change f (1⁻¹ • x) = f x; simp
  mul_smul g h f := by ext x; change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x)); simp [mul_smul]

@[simp]
theorem InjectiveHull.smul_apply (g : G) (f : InjectiveHull X) (x : X) :
    (g • f) x = f (g⁻¹ • x) := by rfl

/-- The induced `G`-action on `InjectiveHull X` is isometric. -/
instance InjectiveHull.instIsIsometricSMul : IsIsometricSMul G (InjectiveHull X) where
  isometry_smul g := Isometry.of_dist_eq fun f₁ f₂ ↦ by
    rw [InjectiveHull.dist_def, InjectiveHull.dist_def]
    simp only [InjectiveHull.smul_apply, iSup]
    have hrange : (range fun x : X ↦ |f₁ (g⁻¹ • x) - f₂ (g⁻¹ • x)|) =
        range fun y : X ↦ |f₁ y - f₂ y| :=
      (MulAction.toPerm g⁻¹).surjective.range_comp (fun y : X ↦ |f₁ y - f₂ y|)
    exact congr_arg sSup hrange

/-- `injectiveHullEmb` is `G`-equivariant: `g • injectiveHullEmb a = injectiveHullEmb (g • a)`. -/
@[simp]
theorem smul_injectiveHullEmb (g : G) (a : X) :
    g • injectiveHullEmb a = injectiveHullEmb (g • a) := by
  ext x
  simp only [InjectiveHull.smul_apply, injectiveHullEmb_apply]
  have hd := dist_smul g a (g⁻¹ • x)
  rwa [smul_inv_smul, eq_comm] at hd

end GroupActions

end Metric
