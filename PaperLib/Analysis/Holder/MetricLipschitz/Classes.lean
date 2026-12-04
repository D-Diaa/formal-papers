module

public import PaperLib.Analysis.Holder.MetricLipschitz.WeightedDistance

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lipschitz, Local Lipschitz, Bloch, and Regularly Oscillating Classes on Metric Spaces

Global and local $\varphi$-Lipschitz classes $\Lambda^\varphi(X, Y)$ and $\Lambda^\varphi_w(X, Y)$,
the finite local Lipschitz class $D^*(X, Y)$, Bloch classes $B_w(X, Y)$, and regularly oscillating
maps on arbitrary metric spaces, together with the metric Hardy--Littlewood forward and converse
theorems, regular oscillation of locally bounded holomorphic maps between complex normed spaces,
a boundary-distance bridge to `frontier`, and concrete witnesses on $\mathbb{R}$.

All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Metric.powerMajorant`: standard power majorants $t \mapsto t^\alpha$.
- `PaperLib.Metric.IsLipschitzClass`, `PaperLib.Metric.lipschitzClassNorm`: global
  $\varphi$-Lipschitz class $\Lambda^\varphi(X, Y)$ and seminorm.
- `PaperLib.Metric.IsLocalLipschitzClass`, `PaperLib.Metric.localLipschitzClassNorm`: local
  $\varphi$-Lipschitz class $\Lambda^\varphi_w(X, Y)$ on `Metric.ball` neighborhoods and seminorm.
- `PaperLib.Metric.IsLocalLipschitzOnDomain`, `PaperLib.Metric.localLipschitzOnDomainNorm`: domain
  specialization with half-boundary-distance radius weight $\frac{1}{2} d_X(x, D^c)$.
- `PaperLib.Metric.HasFiniteLocalLipschitz`, `PaperLib.Metric.IsBlochClass`,
  `PaperLib.Metric.blochClassNorm`: finite local Lipschitz class $D^*(X, Y)$ (via
  `TauCeti.localLipschitzConstant`), Bloch class $B_w(X, Y)$, and seminorm.
- `PaperLib.Metric.IsRegularlyOscillating`: regularly oscillating maps on metric spaces.

## Main results

- `PaperLib.Metric.powerMajorant_def`, `PaperLib.Metric.powerMajorant_apply`,
  `PaperLib.Metric.powerMajorant_nonneg`, `PaperLib.Metric.powerMajorant_zero_of_pos`,
  `PaperLib.Metric.monotoneOn_powerMajorant`, `PaperLib.Metric.hasDerivAt_powerMajorant`:
  API and calculus for power majorants.
- `PaperLib.Metric.dist_le_lipschitzClassNorm_mul`,
  `PaperLib.Metric.dist_le_localLipschitzClassNorm_mul`,
  `PaperLib.Metric.IsLipschitzClass.isLocalLipschitzClass`,
  `PaperLib.Metric.localLipschitzClassNorm_le_lipschitzClassNorm`: seminorm attainment and
  global-to-local inclusion.
- `PaperLib.Metric.toReal_localLipschitzConstant_le_blochClassNorm_mul`,
  `PaperLib.Metric.localLipschitzConstant_le_ofReal_blochClassNorm_mul`,
  `PaperLib.Metric.bddAbove_dist_image_of_isBounded`: Bloch seminorm attainment for
  `TauCeti.localLipschitzConstant` and bounded-image oscillation bound.
- `PaperLib.Metric.isLipschitzClass_of_isBlochClass_weightedDist`,
  `PaperLib.Metric.isLipschitzClass_of_isBlochClass`: metric Hardy--Littlewood forward theorem.
- `PaperLib.Metric.isBlochClass_of_isLipschitzClass_of_isRegularlyOscillating`:
  metric Hardy--Littlewood converse theorem.
- `PaperLib.Metric.ball_subset_of_le_boundaryDist`,
  `PaperLib.Metric.ball_subset_of_lt_boundaryDist`,
  `PaperLib.Metric.isRegularlyOscillating_one_of_differentiableOn`: regular oscillation with
  constant $K = 1$ for locally bounded holomorphic maps on open subsets of complex normed spaces.
- `PaperLib.Metric.frontier_nonempty_of_nonempty_compl`,
  `PaperLib.Metric.infDist_frontier_eq_boundaryDist_of_isOpen`: frontier nonemptiness and
  boundary-distance bridge to `frontier` on real normed spaces.
- `PaperLib.Metric.lipschitzClassNorm_const_mul_real`,
  `PaperLib.Metric.blochClassNorm_const_mul_real`,
  `PaperLib.Metric.isLocalLipschitzClass_id_real_not_global`: concrete positive and negative
  witnesses on $\mathbb{R}$.

## References

- N. Weaver, *Lipschitz Algebras*, World Scientific, River Edge, NJ, 1999,
  doi:10.1142/4100.
- Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Lecture Notes in Mathematics
  **2241**, Springer, Cham, 2019, doi:10.1007/978-3-030-16489-8.
- J. Clunie, J. Anderson, and C. Pommerenke, *On Bloch functions and normal functions*,
  J. Reine Angew. Math. **270** (1974), 12–37, doi:10.1515/crll.1974.270.12.
- D. D. Clahane and S. Stević, *Norm equivalence and composition operators between Bloch/Lipschitz
  spaces of the ball*, J. Inequal. Appl. (2006), Art. ID 61018, doi:10.1155/jia/2006/61018.
-/
namespace PaperLib.Metric

public section

open Filter Set Topology
open _root_.Metric (ball closedBall mem_ball mem_closedBall mem_ball_self
  boundaryDist boundaryDist_def boundaryDist_le_dist_of_notMem
  infDist le_infDist infDist_le_dist_of_mem infDist_le_infDist_of_subset)
open scoped ENNReal NNReal

private lemma le_sInf_mul {S : Set ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hS_nn : ∀ C ∈ S, 0 ≤ C) (hS_ne : S.Nonempty) (h : ∀ C ∈ S, a ≤ C * b) :
    a ≤ sInf S * b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rcases hS_ne with ⟨C, hC⟩
    have hC_nn : 0 ≤ C := hS_nn C hC
    have h1 : a ≤ C * b := h C hC
    have h2 : C * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_nn hb.le
    have ha0 : a = 0 := le_antisymm (h1.trans h2) ha
    have hCb0 : C * b = 0 := le_antisymm h2 (ha.trans h1)
    have hC0 : C = 0 := (mul_eq_zero.mp hCb0).resolve_right hb.ne
    have hsInf0 : sInf S = 0 :=
      le_antisymm ((csInf_le ⟨0, hS_nn⟩ hC).trans hC0.le) (Real.sInf_nonneg hS_nn)
    simp [ha0, hsInf0]
  · rcases hS_ne with ⟨C, hC⟩
    simpa using h C hC
  · exact (div_le_iff₀ hb).mp (le_csInf hS_ne fun C hC ↦ (div_le_iff₀ hb).mpr (h C hC))

/-! ### Standard power majorants -/

section PowerMajorant

/-- The standard power majorant $\varphi_\alpha(t) = t^\alpha$. -/
noncomputable def powerMajorant (α : ℝ) (t : ℝ) : ℝ :=
  t ^ α

/-- Unapplied definitional equation for `PaperLib.Metric.powerMajorant`. -/
lemma powerMajorant_def (α : ℝ) :
    powerMajorant α = fun t : ℝ ↦ t ^ α := by
  rfl

/-- Evaluation formula for `PaperLib.Metric.powerMajorant`. -/
@[grind =]
lemma powerMajorant_apply (α t : ℝ) :
    powerMajorant α t = t ^ α := by
  rfl

/-- The power majorant is nonnegative on $[0, \infty)$. -/
lemma powerMajorant_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ powerMajorant α t :=
  Real.rpow_nonneg ht α

/-- For $\alpha > 0$, the power majorant vanishes at $0$. -/
lemma powerMajorant_zero_of_pos {α : ℝ} (hα : 0 < α) :
    powerMajorant α 0 = 0 :=
  Real.zero_rpow hα.ne'

/-- For $\alpha \ge 0$, the power majorant $t \mapsto t^\alpha$ is nondecreasing on
$[0, \infty)$. -/
lemma monotoneOn_powerMajorant {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (powerMajorant α) (Ici 0) :=
  fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hα

/-- For $t > 0$, the power majorant $t \mapsto t^\alpha$ has derivative $\alpha t^{\alpha - 1}$. -/
lemma hasDerivAt_powerMajorant (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerMajorant α) (α * t ^ (α - 1)) t := by
  rw [powerMajorant_def]
  exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')

end PowerMajorant

/-! ### Global $\varphi$-Lipschitz class and seminorm -/

section GlobalLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ belongs to the global $\varphi$-Lipschitz class $\Lambda^\varphi(X, Y)$ if
there exists $C \ge 0$ such that $d_Y(f(x), f(y)) \le C\,\varphi(d_X(x, y))$ for all $x, y \in X$.
-/
def IsLipschitzClass (f : X → Y) (φ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)

/-- Definitional equation for `PaperLib.Metric.IsLipschitzClass`. -/
lemma isLipschitzClass_def (f : X → Y) (φ : ℝ → ℝ) :
    IsLipschitzClass f φ =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsLipschitzClass`. -/
@[grind =]
lemma isLipschitzClass_iff {f : X → Y} {φ : ℝ → ℝ} :
    IsLipschitzClass f φ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y) := by
  rfl

/-- The global $\Lambda^\varphi$-seminorm of $f : X \to Y$. -/
noncomputable def lipschitzClassNorm (f : X → Y) (φ : ℝ → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)}

/-- Definitional equation for `PaperLib.Metric.lipschitzClassNorm`. -/
lemma lipschitzClassNorm_def (f : X → Y) (φ : ℝ → ℝ) :
    lipschitzClassNorm f φ =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)} := by
  rfl

/-- The global $\Lambda^\varphi$-seminorm is always nonnegative. -/
lemma lipschitzClassNorm_nonneg (f : X → Y) (φ : ℝ → ℝ) :
    0 ≤ lipschitzClassNorm f φ :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Any admissible constant $C \ge 0$ bounds `PaperLib.Metric.lipschitzClassNorm` from above. -/
lemma lipschitzClassNorm_le {f : X → Y} {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)) :
    lipschitzClassNorm f φ ≤ C :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hC, h⟩

/-- Lower bound for `PaperLib.Metric.lipschitzClassNorm` from a uniform lower bound on admissible
constants. -/
lemma le_lipschitzClassNorm {f : X → Y} {φ : ℝ → ℝ} {B : ℝ} (hf : IsLipschitzClass f φ)
    (h : ∀ C : ℝ, 0 ≤ C → (∀ x y : X, dist (f x) (f y) ≤ C * φ (dist x y)) → B ≤ C) :
    B ≤ lipschitzClassNorm f φ :=
  le_csInf hf fun C hC ↦ h C hC.1 hC.2

/-- Attainment of the global $\Lambda^\varphi$-seminorm. -/
lemma dist_le_lipschitzClassNorm_mul {f : X → Y} {φ : ℝ → ℝ} (hf : IsLipschitzClass f φ)
    (x y : X) :
    dist (f x) (f y) ≤ lipschitzClassNorm f φ * φ (dist x y) :=
  le_sInf_mul dist_nonneg (fun _ hC ↦ hC.1) hf (fun _ hC ↦ hC.2 x y)

end GlobalLipschitz

/-! ### Local $\varphi$-Lipschitz class, seminorm, and domain specialization -/

section LocalLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ belongs to the local $\varphi$-Lipschitz class $\Lambda^\varphi_w(X, Y)$ if
there exists $C \ge 0$ such that $d_Y(f(x), f(y)) \le C\,\varphi(d_X(x, y))$ for all $x \in X$ and
$y \in B_X(x, w(x))$. -/
def IsLocalLipschitzClass (f : X → Y) (φ : ℝ → ℝ) (w : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ y ∈ ball x (w x), dist (f x) (f y) ≤ C * φ (dist x y)

/-- Definitional equation for `PaperLib.Metric.IsLocalLipschitzClass`. -/
lemma isLocalLipschitzClass_def (f : X → Y) (φ : ℝ → ℝ) (w : X → ℝ) :
    IsLocalLipschitzClass f φ w =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ y ∈ ball x (w x),
        dist (f x) (f y) ≤ C * φ (dist x y)) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsLocalLipschitzClass`. -/
@[grind =]
lemma isLocalLipschitzClass_iff {f : X → Y} {φ : ℝ → ℝ} {w : X → ℝ} :
    IsLocalLipschitzClass f φ w ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ y ∈ ball x (w x),
        dist (f x) (f y) ≤ C * φ (dist x y) := by
  rfl

/-- The local $\Lambda^\varphi_w$-seminorm of $f : X \to Y$. -/
noncomputable def localLipschitzClassNorm (f : X → Y) (φ : ℝ → ℝ) (w : X → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, ∀ y ∈ ball x (w x),
    dist (f x) (f y) ≤ C * φ (dist x y)}

/-- Definitional equation for `PaperLib.Metric.localLipschitzClassNorm`. -/
lemma localLipschitzClassNorm_def (f : X → Y) (φ : ℝ → ℝ) (w : X → ℝ) :
    localLipschitzClassNorm f φ w =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, ∀ y ∈ ball x (w x),
        dist (f x) (f y) ≤ C * φ (dist x y)} := by
  rfl

/-- The local $\Lambda^\varphi_w$-seminorm is always nonnegative. -/
lemma localLipschitzClassNorm_nonneg (f : X → Y) (φ : ℝ → ℝ) (w : X → ℝ) :
    0 ≤ localLipschitzClassNorm f φ w :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Any admissible local constant $C \ge 0$ bounds `PaperLib.Metric.localLipschitzClassNorm` from
above. -/
lemma localLipschitzClassNorm_le {f : X → Y} {φ : ℝ → ℝ} {w : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, ∀ y ∈ ball x (w x), dist (f x) (f y) ≤ C * φ (dist x y)) :
    localLipschitzClassNorm f φ w ≤ C :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hC, h⟩

/-- Lower bound for `PaperLib.Metric.localLipschitzClassNorm` from a uniform lower bound on
admissible constants. -/
lemma le_localLipschitzClassNorm {f : X → Y} {φ : ℝ → ℝ} {w : X → ℝ} {B : ℝ}
    (hf : IsLocalLipschitzClass f φ w)
    (h : ∀ C : ℝ, 0 ≤ C →
      (∀ x : X, ∀ y ∈ ball x (w x), dist (f x) (f y) ≤ C * φ (dist x y)) → B ≤ C) :
    B ≤ localLipschitzClassNorm f φ w :=
  le_csInf hf fun C hC ↦ h C hC.1 hC.2

/-- Attainment of the local $\Lambda^\varphi_w$-seminorm. -/
lemma dist_le_localLipschitzClassNorm_mul {f : X → Y} {φ : ℝ → ℝ} {w : X → ℝ}
    (hf : IsLocalLipschitzClass f φ w) {x y : X} (hy : y ∈ ball x (w x)) :
    dist (f x) (f y) ≤ localLipschitzClassNorm f φ w * φ (dist x y) :=
  le_sInf_mul dist_nonneg (fun _ hC ↦ hC.1) hf (fun _ hC ↦ hC.2 x y hy)

/-- Every globally $\varphi$-Lipschitz map is locally $\varphi$-Lipschitz with respect to any
radius function $w$. -/
lemma IsLipschitzClass.isLocalLipschitzClass {f : X → Y} {φ : ℝ → ℝ}
    (hf : IsLipschitzClass f φ) (w : X → ℝ) :
    IsLocalLipschitzClass f φ w := by
  rcases hf with ⟨C, hC, h⟩
  exact ⟨C, hC, fun x y _ ↦ h x y⟩

/-- The local $\Lambda^\varphi_w$-seminorm is bounded above by the global
$\Lambda^\varphi$-seminorm. -/
lemma localLipschitzClassNorm_le_lipschitzClassNorm {f : X → Y} {φ : ℝ → ℝ}
    (hf : IsLipschitzClass f φ) (w : X → ℝ) :
    localLipschitzClassNorm f φ w ≤ lipschitzClassNorm f φ :=
  localLipschitzClassNorm_le (lipschitzClassNorm_nonneg f φ)
    fun x y _ ↦ dist_le_lipschitzClassNorm_mul hf x y

/-- The domain-specialized local $\varphi$-Lipschitz class $\Lambda^\varphi_{\mathrm{loc}}(D, Y)$
with half-boundary-distance radius weight $x \mapsto \frac{1}{2} d_X(x, D^c)$. -/
def IsLocalLipschitzOnDomain (D : Set X) (f : D → Y) (φ : ℝ → ℝ) : Prop :=
  IsLocalLipschitzClass f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1)

/-- Definitional equation for `PaperLib.Metric.IsLocalLipschitzOnDomain`. -/
lemma isLocalLipschitzOnDomain_def (D : Set X) (f : D → Y) (φ : ℝ → ℝ) :
    IsLocalLipschitzOnDomain D f φ =
      IsLocalLipschitzClass f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsLocalLipschitzOnDomain`. -/
@[grind =]
lemma isLocalLipschitzOnDomain_iff {D : Set X} {f : D → Y} {φ : ℝ → ℝ} :
    IsLocalLipschitzOnDomain D f φ ↔
      IsLocalLipschitzClass f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1) := by
  rfl

/-- The domain-specialized local $\Lambda^\varphi_{\mathrm{loc}}(D, Y)$-seminorm. -/
noncomputable def localLipschitzOnDomainNorm (D : Set X) (f : D → Y) (φ : ℝ → ℝ) : ℝ :=
  localLipschitzClassNorm f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1)

/-- Unapplied definitional equation for `PaperLib.Metric.localLipschitzOnDomainNorm`. -/
lemma localLipschitzOnDomainNorm_def (D : Set X) (f : D → Y) :
    localLipschitzOnDomainNorm D f =
      fun φ : ℝ → ℝ ↦
        localLipschitzClassNorm f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1) := by
  rfl

/-- Evaluation formula for `PaperLib.Metric.localLipschitzOnDomainNorm`. -/
@[grind =]
lemma localLipschitzOnDomainNorm_eq (D : Set X) (f : D → Y) (φ : ℝ → ℝ) :
    localLipschitzOnDomainNorm D f φ =
      localLipschitzClassNorm f φ (fun x : D ↦ (1 / 2 : ℝ) * boundaryDist D x.1) := by
  rfl

end LocalLipschitz

/-! ### Finite local Lipschitz class and Bloch class -/

section Bloch

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ belongs to $D^*(X, Y)$ if its local Lipschitz constant $d^* f(x)$ is finite
at every point $x \in X$. -/
def HasFiniteLocalLipschitz (f : X → Y) : Prop :=
  ∀ x : X, TauCeti.localLipschitzConstant f x ≠ ⊤

/-- Definitional equation for `PaperLib.Metric.HasFiniteLocalLipschitz`. -/
lemma hasFiniteLocalLipschitz_def (f : X → Y) :
    HasFiniteLocalLipschitz f = (∀ x : X, TauCeti.localLipschitzConstant f x ≠ ⊤) := by
  rfl

/-- Characterization of `PaperLib.Metric.HasFiniteLocalLipschitz`. -/
@[grind =]
lemma hasFiniteLocalLipschitz_iff {f : X → Y} :
    HasFiniteLocalLipschitz f ↔ ∀ x : X, TauCeti.localLipschitzConstant f x ≠ ⊤ := by
  rfl

/-- A map $f : X \to Y$ belongs to the Bloch class $B_w(X, Y)$ if $f \in D^*(X, Y)$ and there exists
$C \ge 0$ such that $d^* f(x) \le C\,w(x)$ for all $x \in X$. -/
def IsBlochClass (f : X → Y) (w : X → ℝ) : Prop :=
  HasFiniteLocalLipschitz f ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x

/-- Definitional equation for `PaperLib.Metric.IsBlochClass`. -/
lemma isBlochClass_def (f : X → Y) (w : X → ℝ) :
    IsBlochClass f w =
      (HasFiniteLocalLipschitz f ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsBlochClass`. -/
@[grind =]
lemma isBlochClass_iff {f : X → Y} {w : X → ℝ} :
    IsBlochClass f w ↔
      HasFiniteLocalLipschitz f ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x := by
  rfl

/-- The Bloch seminorm $\|f\|_{B_w(X, Y)}$. -/
noncomputable def blochClassNorm (f : X → Y) (w : X → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x}

/-- Definitional equation for `PaperLib.Metric.blochClassNorm`. -/
lemma blochClassNorm_def (f : X → Y) (w : X → ℝ) :
    blochClassNorm f w =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x} := by
  rfl

/-- The Bloch seminorm is always nonnegative. -/
lemma blochClassNorm_nonneg (f : X → Y) (w : X → ℝ) :
    0 ≤ blochClassNorm f w :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Any admissible Bloch constant $C \ge 0$ bounds `PaperLib.Metric.blochClassNorm` from above. -/
lemma blochClassNorm_le {f : X → Y} {w : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x) :
    blochClassNorm f w ≤ C :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hC, h⟩

/-- Lower bound for `PaperLib.Metric.blochClassNorm` from a uniform lower bound on admissible
constants. -/
lemma le_blochClassNorm {f : X → Y} {w : X → ℝ} {B : ℝ} (hf : IsBlochClass f w)
    (h : ∀ C : ℝ, 0 ≤ C →
      (∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ C * w x) → B ≤ C) :
    B ≤ blochClassNorm f w :=
  le_csInf hf.2 fun C hC ↦ h C hC.1 hC.2

/-- Attainment of the Bloch seminorm in $\mathbb{R}$. -/
lemma toReal_localLipschitzConstant_le_blochClassNorm_mul {f : X → Y} {w : X → ℝ}
    (hf : IsBlochClass f w) (x : X) :
    (TauCeti.localLipschitzConstant f x).toReal ≤ blochClassNorm f w * w x :=
  le_sInf_mul ENNReal.toReal_nonneg (fun _ hC ↦ hC.1) hf.2 (fun _ hC ↦ hC.2 x)

/-- Attainment of the Bloch seminorm in $\mathbb{R}_{\ge 0}^\infty$. -/
lemma localLipschitzConstant_le_ofReal_blochClassNorm_mul {f : X → Y} {w : X → ℝ}
    (hf : IsBlochClass f w) (x : X) :
    TauCeti.localLipschitzConstant f x ≤ ENNReal.ofReal (blochClassNorm f w * w x) := by
  rw [← ENNReal.ofReal_toReal (hf.1 x)]
  exact ENNReal.ofReal_le_ofReal (toReal_localLipschitzConstant_le_blochClassNorm_mul hf x)

end Bloch

/-! ### Regularly oscillating maps -/

section RegularlyOscillating

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ is **regularly oscillating** with respect to $w : X \to \mathbb{R}$ with
constant $K \ge 0$ if $f \in D^*(X, Y)$ and for every $x \in X$ and $0 < r < w(x)$, $f$ is bounded
on $B_X(x, r)$ and $d^* f(x) \le \frac{K}{r} \sup_{y \in B_X(x, r)} d_Y(f(x), f(y))$. -/
def IsRegularlyOscillating (f : X → Y) (w : X → ℝ) (K : ℝ) : Prop :=
  HasFiniteLocalLipschitz f ∧ 0 ≤ K ∧
    ∀ x : X, ∀ r : ℝ, 0 < r → r < w x →
      Bornology.IsBounded (f '' ball x r) ∧
        (TauCeti.localLipschitzConstant f x).toReal ≤
          (K / r) * sSup ((fun y ↦ dist (f x) (f y)) '' ball x r)

/-- Definitional equation for `PaperLib.Metric.IsRegularlyOscillating`. -/
lemma isRegularlyOscillating_def (f : X → Y) (w : X → ℝ) (K : ℝ) :
    IsRegularlyOscillating f w K =
      (HasFiniteLocalLipschitz f ∧ 0 ≤ K ∧
        ∀ x : X, ∀ r : ℝ, 0 < r → r < w x →
          Bornology.IsBounded (f '' ball x r) ∧
            (TauCeti.localLipschitzConstant f x).toReal ≤
              (K / r) * sSup ((fun y ↦ dist (f x) (f y)) '' ball x r)) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsRegularlyOscillating`. -/
@[grind =]
lemma isRegularlyOscillating_iff {f : X → Y} {w : X → ℝ} {K : ℝ} :
    IsRegularlyOscillating f w K ↔
      HasFiniteLocalLipschitz f ∧ 0 ≤ K ∧
        ∀ x : X, ∀ r : ℝ, 0 < r → r < w x →
          Bornology.IsBounded (f '' ball x r) ∧
            (TauCeti.localLipschitzConstant f x).toReal ≤
              (K / r) * sSup ((fun y ↦ dist (f x) (f y)) '' ball x r) := by
  rfl

end RegularlyOscillating

/-- If $f(s)$ is bounded, then the set of distances $\{d_Y(f(x), f(y)) : y \in s\}$ is bounded
above. -/
lemma bddAbove_dist_image_of_isBounded {X Y : Type*} [PseudoMetricSpace Y]
    {s : Set X} {f : X → Y} (hbdd : Bornology.IsBounded (f '' s)) (x : X) :
    BddAbove ((fun y ↦ dist (f x) (f y)) '' s) := by
  rcases hbdd.subset_closedBall (f x) with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [dist_comm]
  exact hR ⟨y, hy, rfl⟩

/-! ### Metric Hardy--Littlewood forward and converse theorems -/

section HardyLittlewood

/-- **Metric Hardy--Littlewood forward theorem (weighted-distance form)**: if $w \ge 0$ is
continuous, every pair of points is joined by a rectifiable curve, and
$d_w(x, y) \le M\,\varphi(d_X(x, y))$, then every $f \in B_w(X, Y)$ belongs to
$\Lambda^\varphi(X, Y)$ with $\|f\|_{\Lambda^\varphi(X, Y)} \le M\,\|f\|_{B_w(X, Y)}$. -/
theorem isLipschitzClass_of_isBlochClass_weightedDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {w : X → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hw : Continuous w) (hw_nn : ∀ z, 0 ≤ w z) (hM : 0 ≤ M)
    (hconn : ∀ x y : X, ∃ γ, IsRectifiableCurveJoining γ x y)
    (hbound : ∀ x y : X, weightedDist w x y ≤ M * φ (dist x y))
    (hf : IsBlochClass f w) :
    IsLipschitzClass f φ ∧ lipschitzClassNorm f φ ≤ M * blochClassNorm f w := by
  set C : ℝ := blochClassNorm f w
  have hC : 0 ≤ C := blochClassNorm_nonneg f w
  have hLip : ∀ z : X, TauCeti.localLipschitzConstant f z ≤ ENNReal.ofReal (C * w z) :=
    localLipschitzConstant_le_ofReal_blochClassNorm_mul hf
  have hdist : ∀ x y : X, dist (f x) (f y) ≤ M * C * φ (dist x y) := by
    intro x y
    calc
      dist (f x) (f y) ≤ C * weightedDist w x y :=
        dist_le_mul_weightedDist_of_localLipschitzConstant_le hw hw_nn hC hLip (hconn x y)
      _ ≤ C * (M * φ (dist x y)) := mul_le_mul_of_nonneg_left (hbound x y) hC
      _ = M * C * φ (dist x y) := by ring
  have hMC : 0 ≤ M * C := mul_nonneg hM hC
  exact ⟨⟨M * C, hMC, hdist⟩, lipschitzClassNorm_le hMC hdist⟩

/-- **Metric Hardy--Littlewood forward theorem (curve-integral form)**: if $w \ge 0$ is continuous
and every pair $x, y \in X$ can be joined by a rectifiable curve $\gamma$ with
$\int_\gamma w \le M\,\varphi(d_X(x, y))$, then every $f \in B_w(X, Y)$ belongs to
$\Lambda^\varphi(X, Y)$ with $\|f\|_{\Lambda^\varphi(X, Y)} \le M\,\|f\|_{B_w(X, Y)}$. -/
theorem isLipschitzClass_of_isBlochClass {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {w : X → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hw : Continuous w) (hw_nn : ∀ z, 0 ≤ w z) (hM : 0 ≤ M)
    (hcurve : ∀ x y : X, ∃ γ, IsRectifiableCurveJoining γ x y ∧
      curveWeightIntegral w γ ≤ M * φ (dist x y))
    (hf : IsBlochClass f w) :
    IsLipschitzClass f φ ∧ lipschitzClassNorm f φ ≤ M * blochClassNorm f w := by
  refine isLipschitzClass_of_isBlochClass_weightedDist hw hw_nn hM ?_ ?_ hf
  · intro x y
    rcases hcurve x y with ⟨γ, hγ, _⟩
    exact ⟨γ, hγ⟩
  · intro x y
    rcases hcurve x y with ⟨γ, hγ, hle⟩
    exact (weightedDist_le_curveWeightIntegral hw_nn hγ).trans hle

/-- **Metric Hardy--Littlewood converse theorem**: if $w > 0$, $\varphi$ is nondecreasing on
$[0, \infty)$ and differentiable on $(0, \infty)$ with derivative $\varphi'$ satisfying
$\varphi(t) / t \le A\,\varphi'(t)$ for all $t > 0$ ($A > 0$), then every map
$f \in \Lambda^\varphi(X, Y)$ that is regularly oscillating with respect to $w$ with constant $K$
belongs to $B_{\varphi' \circ w}(X, Y)$ with
$\|f\|_{B_{\varphi' \circ w}(X, Y)} \le A K \|f\|_{\Lambda^\varphi(X, Y)}$. -/
theorem isBlochClass_of_isLipschitzClass_of_isRegularlyOscillating {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {w : X → ℝ} {φ φ' : ℝ → ℝ} {A K : ℝ}
    (hw : ∀ x, 0 < w x) (hφ_mono : MonotoneOn φ (Ici 0))
    (hφ_deriv : ∀ t, 0 < t → HasDerivAt φ (φ' t) t)
    (hA : 0 < A) (hφ_growth : ∀ t, 0 < t → φ t / t ≤ A * φ' t)
    (hreg : IsRegularlyOscillating f w K) (hf : IsLipschitzClass f φ) :
    IsBlochClass f (fun x ↦ φ' (w x)) ∧
      blochClassNorm f (fun x ↦ φ' (w x)) ≤ A * K * lipschitzClassNorm f φ := by
  set C : ℝ := lipschitzClassNorm f φ
  have hC : 0 ≤ C := lipschitzClassNorm_nonneg f φ
  have hfin : HasFiniteLocalLipschitz f := hreg.1
  have hK : 0 ≤ K := hreg.2.1
  have hKC : 0 ≤ K * C := mul_nonneg hK hC
  have hAKC : 0 ≤ A * K * C := by positivity
  have hpt : ∀ x : X, (TauCeti.localLipschitzConstant f x).toReal ≤ A * K * C * φ' (w x) := by
    intro x
    have hx : 0 < w x := hw x
    have h_ev : ∀ᶠ r in 𝓝[<] (w x),
        (TauCeti.localLipschitzConstant f x).toReal ≤ K * C * (φ r / r) := by
      filter_upwards [Ioo_mem_nhdsLT hx] with r hr
      have hr0 : 0 < r := hr.1
      have hrw : r < w x := hr.2
      have hosc := (hreg.2.2 x r hr0 hrw).2
      have hsup : sSup ((fun y ↦ dist (f x) (f y)) '' ball x r) ≤ C * φ r := by
        refine csSup_le (Set.Nonempty.image _ ⟨x, mem_ball_self hr0⟩) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hdy : dist x y ≤ r := by
          rw [dist_comm]
          exact le_of_lt (mem_ball.mp hy)
        calc
          dist (f x) (f y) ≤ C * φ (dist x y) := dist_le_lipschitzClassNorm_mul hf x y
          _ ≤ C * φ r := mul_le_mul_of_nonneg_left (hφ_mono dist_nonneg hr0.le hdy) hC
      calc
        (TauCeti.localLipschitzConstant f x).toReal
            ≤ (K / r) * sSup ((fun y ↦ dist (f x) (f y)) '' ball x r) := hosc
        _ ≤ (K / r) * (C * φ r) := mul_le_mul_of_nonneg_left hsup (div_nonneg hK hr0.le)
        _ = K * C * (φ r / r) := by ring
    have hcont : ContinuousAt (fun r : ℝ ↦ K * C * (φ r / r)) (w x) :=
      continuousAt_const.mul ((hφ_deriv (w x) hx).continuousAt.div continuousAt_id hx.ne')
    have hlim : (TauCeti.localLipschitzConstant f x).toReal ≤ K * C * (φ (w x) / w x) :=
      ge_of_tendsto (hcont.continuousWithinAt.tendsto) h_ev
    calc
      (TauCeti.localLipschitzConstant f x).toReal
          ≤ K * C * (φ (w x) / w x) := hlim
      _ ≤ K * C * (A * φ' (w x)) := mul_le_mul_of_nonneg_left (hφ_growth (w x) hx) hKC
      _ = A * K * C * φ' (w x) := by ring
  exact ⟨⟨hfin, A * K * C, hAKC, hpt⟩, blochClassNorm_le hAKC hpt⟩

end HardyLittlewood

/-! ### Regular oscillation of holomorphic maps on open subsets of complex normed spaces -/

section HolomorphicRegularOscillation

/-- Every open ball around $x$ of radius $r \le d_X(x, D^c)$ is contained in $D$. -/
theorem ball_subset_of_le_boundaryDist {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {x : X} {r : ℝ} (hr : r ≤ boundaryDist D x) :
    ball x r ⊆ D := by
  intro y hy
  by_contra hyD
  have h1 : boundaryDist D x ≤ dist x y := boundaryDist_le_dist_of_notMem hyD
  have h2 : dist x y < r := by
    rw [dist_comm]
    exact mem_ball.mp hy
  linarith

/-- Every open ball around $x$ of radius $r < d_X(x, D^c)$ is contained in $D$. -/
theorem ball_subset_of_lt_boundaryDist {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {x : X} {r : ℝ} (hr : r < boundaryDist D x) :
    ball x r ⊆ D :=
  ball_subset_of_le_boundaryDist hr.le

/-- Locally bounded holomorphic maps on an open subset $D$ of a complex normed space are regularly
oscillating with respect to the boundary distance $d_X(\cdot, D^c)$ with constant $K = 1$. -/
theorem isRegularlyOscillating_one_of_differentiableOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D : Set X} (hD : IsOpen D) {f : X → Y} (hf : DifferentiableOn ℂ f D)
    (hbdd : ∀ x : D, ∀ r : ℝ, 0 < r → r < boundaryDist D x.1 →
      Bornology.IsBounded (f '' ball x.1 r)) :
    IsRegularlyOscillating (fun x : D ↦ f x.1) (fun x : D ↦ boundaryDist D x.1) 1 := by
  have hfin : HasFiniteLocalLipschitz (fun x : D ↦ f x.1) := by
    intro x
    have hdiff : DifferentiableAt ℂ f x.1 := hf.differentiableAt (hD.mem_nhds x.2)
    rw [localLipschitzConstant_subtype_eq_enorm_fderiv hD hdiff.hasFDerivAt]
    exact eNorm_ne_top
  refine ⟨hfin, zero_le_one, ?_⟩
  intro x r hr0 hr_lt
  have hsub : ball x.1 r ⊆ D := ball_subset_of_lt_boundaryDist hr_lt
  have himg : (fun y : D ↦ f y.1) '' ball x r = f '' ball x.1 r := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, mem_ball.mpr (mem_ball.mp hy), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, mem_ball.mpr (mem_ball.mp hz), rfl⟩
  have hbdd_sub : Bornology.IsBounded ((fun y : D ↦ f y.1) '' ball x r) := by
    rw [himg]
    exact hbdd x r hr0 hr_lt
  refine ⟨hbdd_sub, ?_⟩
  set S : ℝ := sSup ((fun y : D ↦ dist (f x.1) (f y.1)) '' ball x r)
  have hBddAbove : BddAbove ((fun y : D ↦ dist (f x.1) (f y.1)) '' ball x r) :=
    bddAbove_dist_image_of_isBounded hbdd_sub x
  have hmaps : MapsTo f (ball x.1 r) (closedBall (f x.1) S) := by
    intro z hz
    have hzD : z ∈ D := hsub hz
    have hz_ball : (⟨z, hzD⟩ : D) ∈ ball x r :=
      mem_ball.mpr (mem_ball.mp hz)
    rw [mem_closedBall, dist_comm]
    exact le_csSup hBddAbove ⟨⟨z, hzD⟩, hz_ball, rfl⟩
  have hschwarz : ‖fderiv ℂ f x.1‖ ≤ S / r :=
    Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps hr0
  have hdiff : DifferentiableAt ℂ f x.1 := hf.differentiableAt (hD.mem_nhds x.2)
  rw [localLipschitzConstant_subtype_of_isOpen hD f x,
    toReal_localLipschitzConstant_eq_norm_fderiv hdiff]
  simpa [one_div, div_eq_inv_mul] using hschwarz

end HolomorphicRegularOscillation

/-! ### Frontier and boundary-distance bridge on real normed spaces -/

section FrontierBridge

/-- In a real normed space, every nonempty proper subset has nonempty topological frontier. -/
theorem frontier_nonempty_of_nonempty_compl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    (hD : D.Nonempty) (hDc : Dᶜ.Nonempty) :
    (frontier D).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hclopen : IsClopen D := isClopen_iff_frontier_eq_empty.mpr hemp
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · exact Set.not_nonempty_empty hD
  · rcases hDc with ⟨x, hx⟩
    exact hx (Set.mem_univ x)

/-- On an open subset $D$ of a real normed space, the distance from any interior point $x \in D$
to the topological frontier $\partial D$ equals the complement distance `Metric.boundaryDist D x`.
-/
theorem infDist_frontier_eq_boundaryDist_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD : IsOpen D)
    {x : E} (hx : x ∈ D) :
    infDist x (frontier D) = boundaryDist D x := by
  rw [boundaryDist_def]
  by_cases hDc : Dᶜ.Nonempty
  · have hfr : (frontier D).Nonempty := frontier_nonempty_of_nonempty_compl ⟨x, hx⟩ hDc
    refine le_antisymm ?_ ?_
    · refine (le_infDist hDc).mpr fun y hy ↦ ?_
      set γ : ℝ → E := fun t ↦ AffineMap.lineMap (k := ℝ) x y t
      set S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Dᶜ
      have hγ_cont : Continuous γ := AffineMap.lineMap_continuous
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (hD.isClosed_compl.preimage hγ_cont)
      have h1_mem : (1 : ℝ) ∈ S := by
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        simpa [γ] using hy
      have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      set t₀ : ℝ := sInf S
      have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₀_le1 : t₀ ≤ 1 := ht₀_mem.1.2
      have ht₀_ne0 : t₀ ≠ 0 := by
        intro h0
        have h0_mem : (0 : ℝ) ∈ S := h0 ▸ ht₀_mem
        have : x ∈ Dᶜ := by simpa [γ] using h0_mem.2
        exact this hx
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 ht₀_ne0.symm
      have hγt₀_cl : γ t₀ ∈ closure D := by
        refine mem_closure_of_tendsto (b := 𝓝[<] t₀)
          (hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
        by_contra htDc
        have ht_mem : t ∈ S := ⟨⟨ht.1.le, ht.2.le.trans ht₀_le1⟩, htDc⟩
        exact (csInf_le hS_bdd ht_mem).not_gt ht.2
      have hγt₀_fr : γ t₀ ∈ frontier D := by
        refine ⟨hγt₀_cl, ?_⟩
        rw [hD.interior_eq]
        exact ht₀_mem.2
      have hdist : dist x (γ t₀) = t₀ * dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : x - γ t₀ = t₀ • (x - y) := by
          simp only [γ, AffineMap.lineMap_apply_module]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
      calc
        infDist x (frontier D) ≤ dist x (γ t₀) := infDist_le_dist_of_mem hγt₀_fr
        _ = t₀ * dist x y := hdist
        _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht₀_le1 dist_nonneg
        _ = dist x y := one_mul _
    · refine infDist_le_infDist_of_subset ?_ hfr
      intro z hz
      have : z ∉ interior D := hz.2
      rwa [hD.interior_eq] at this
  · rw [Set.not_nonempty_iff_eq_empty] at hDc
    have hD_univ : D = Set.univ := Set.compl_empty_iff.mp hDc
    simp [hD_univ]

end FrontierBridge

/-! ### Concrete positive and negative witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Exact global $\Lambda^1$-seminorm of the linear map $x \mapsto a x$ on $\mathbb{R}$. -/
theorem lipschitzClassNorm_const_mul_real (a : ℝ) :
    IsLipschitzClass (fun x : ℝ ↦ a * x) (powerMajorant 1) ∧
      lipschitzClassNorm (fun x : ℝ ↦ a * x) (powerMajorant 1) = |a| := by
  have hdist : ∀ x y : ℝ, dist (a * x) (a * y) ≤ |a| * powerMajorant 1 (dist x y) := by
    intro x y
    simp only [powerMajorant_apply, Real.rpow_one, Real.dist_eq, ← mul_sub, abs_mul, le_refl]
  have hmem : IsLipschitzClass (fun x : ℝ ↦ a * x) (powerMajorant 1) :=
    ⟨|a|, abs_nonneg a, hdist⟩
  refine ⟨hmem, le_antisymm (lipschitzClassNorm_le (abs_nonneg a) hdist) ?_⟩
  have h10 := dist_le_lipschitzClassNorm_mul hmem (1 : ℝ) 0
  simpa [powerMajorant_apply, Real.dist_eq] using h10

/-- Exact Bloch $B_1$-seminorm of the linear map $x \mapsto a x$ on $\mathbb{R}$. -/
theorem blochClassNorm_const_mul_real (a : ℝ) :
    IsBlochClass (fun x : ℝ ↦ a * x) (fun _ ↦ 1) ∧
      blochClassNorm (fun x : ℝ ↦ a * x) (fun _ ↦ 1) = |a| := by
  have hloc : ∀ x : ℝ, TauCeti.localLipschitzConstant (fun t : ℝ ↦ a * t) x = ‖a‖ₑ := by
    intro x
    have hfderiv : HasFDerivAt (fun t : ℝ ↦ a * t) (a • ContinuousLinearMap.id ℝ ℝ) x :=
      ((a • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [localLipschitzConstant_eq_enorm_fderiv hfderiv, ← ofReal_norm,
      ← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  have hfin : HasFiniteLocalLipschitz (fun x : ℝ ↦ a * x) := by
    intro x
    rw [hloc x]
    exact eNorm_ne_top
  have hpt : ∀ x : ℝ, (TauCeti.localLipschitzConstant (fun t : ℝ ↦ a * t) x).toReal ≤ |a| * 1 := by
    intro x
    rw [hloc x, mul_one]
    simp [Real.eNorm_eq_ofReal_abs]
  have hmem : IsBlochClass (fun x : ℝ ↦ a * x) (fun _ ↦ 1) :=
    ⟨hfin, |a|, abs_nonneg a, hpt⟩
  refine ⟨hmem, le_antisymm (blochClassNorm_le (abs_nonneg a) hpt) ?_⟩
  have h0 := toReal_localLipschitzConstant_le_blochClassNorm_mul hmem (0 : ℝ)
  rw [hloc 0, mul_one] at h0
  simpa [Real.eNorm_eq_ofReal_abs] using h0

/-- For every $\alpha \in (0, 1)$, the identity map on $\mathbb{R}$ belongs to the local class
$\Lambda^\alpha_1(\mathbb{R}, \mathbb{R})$ with exact seminorm $1$, yet fails to belong to the
global class $\Lambda^\alpha(\mathbb{R}, \mathbb{R})$. -/
theorem isLocalLipschitzClass_id_real_not_global {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLocalLipschitzClass (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1) ∧
      localLipschitzClassNorm (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1) = 1 ∧
      ¬ IsLipschitzClass (id : ℝ → ℝ) (powerMajorant α) := by
  have hloc_bound : ∀ x : ℝ, ∀ y ∈ ball x 1,
      dist (id x) (id y) ≤ 1 * powerMajorant α (dist x y) := by
    intro x y hy
    simp only [id_eq, one_mul, powerMajorant_apply]
    have hd_lt : dist x y < 1 := by
      rw [dist_comm]
      exact mem_ball.mp hy
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hα0.ne']
    · calc
        dist x y = (dist x y) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (dist x y) ^ α := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt.le hα1.le
  have hmem : IsLocalLipschitzClass (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1) :=
    ⟨1, zero_le_one, hloc_bound⟩
  have hle1 : localLipschitzClassNorm (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1) ≤ 1 :=
    localLipschitzClassNorm_le zero_le_one hloc_bound
  have h1le : 1 ≤ localLipschitzClassNorm (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1) := by
    set L : ℝ := localLipschitzClassNorm (id : ℝ → ℝ) (powerMajorant α) (fun _ ↦ 1)
    have h_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ^ (1 - α) ≤ L := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht_ball : t ∈ ball (0 : ℝ) 1 := by
        simpa [mem_ball, Real.dist_eq, abs_of_pos ht0] using ht1
      have hdist := dist_le_localLipschitzClassNorm_mul hmem ht_ball
      have hdist' : t ≤ L * t ^ α := by
        simpa [id_eq, powerMajorant_apply, Real.dist_eq, abs_of_pos ht0] using hdist
      have hpow_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
      calc
        t ^ (1 - α) = t ^ (1 : ℝ) / t ^ α := Real.rpow_sub ht0 1 α
        _ = t / t ^ α := by rw [Real.rpow_one]
        _ ≤ L := (div_le_iff₀ hpow_pos).mpr hdist'
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 1 :=
      Real.continuousAt_rpow_const 1 (1 - α) (Or.inl one_ne_zero)
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using hcont.continuousWithinAt.tendsto
    exact le_of_tendsto hlim h_ev
  have hnot_glob : ¬ IsLipschitzClass (id : ℝ → ℝ) (powerMajorant α) := by
    rintro ⟨C, hC, h⟩
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hC1 : 0 < C + 1 := by linarith
    set R : ℝ := (C + 1) ^ (1 - α)⁻¹ + 1
    have hpow_pos : 0 < (C + 1) ^ (1 - α)⁻¹ := Real.rpow_pos_of_pos hC1 _
    have hR_gt : (C + 1) ^ (1 - α)⁻¹ < R := lt_add_one _
    have hR_pos : 0 < R := hpow_pos.trans hR_gt
    have hR_pow_gt : C + 1 < R ^ (1 - α) := by
      have h1 := Real.rpow_lt_rpow hpow_pos.le hR_gt h1a
      rw [← Real.rpow_mul hC1.le, inv_mul_cancel₀ h1a.ne', Real.rpow_one] at h1
      exact h1
    have hR0 : R ≤ C * R ^ α := by
      simpa [id_eq, powerMajorant_apply, Real.dist_eq, abs_of_pos hR_pos] using h R 0
    have hR_pow_le : R ^ (1 - α) ≤ C := by
      have hpow_R : 0 < R ^ α := Real.rpow_pos_of_pos hR_pos α
      calc
        R ^ (1 - α) = R ^ (1 : ℝ) / R ^ α := Real.rpow_sub hR_pos 1 α
        _ = R / R ^ α := by rw [Real.rpow_one]
        _ ≤ C := (div_le_iff₀ hpow_R).mpr hR0
    linarith
  exact ⟨hmem, le_antisymm hle1 h1le, hnot_glob⟩

end Witnesses

end

end PaperLib.Metric
