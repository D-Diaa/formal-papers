module

public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.Instances.AddCircle.Flow

import TauCeti.Dynamics.Flow.PeriodBound
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Expansive Flows, $k^*$-Expansivity, Flow Shadowing, Oka Equivalence, and Periodic Finiteness

This module develops reusable continuous-time topological dynamics for real flows (`Flow ℝ X`) on
metric and compact metric spaces in namespace `PaperLib.Flow`:

1. **Undirected interval orbit images (`PaperLib.Flow.intervalImage`)**:
   the image $\varphi_{[a, b]}(x) = \{\varphi_t(x) \mid t \in [a, b]_{\mathrm{u}}\}$ over the
   undirected closed interval `Set.uIcc a b`, symmetry in $(a, b)$, ordered simplification on
   `Set.Icc a b`, base-point membership, and collapse to $\{x\}$ at stationary points.
2. **Bowen--Walters expansivity, Komuro $k^*$-expansivity, and equicontinuity
   (`PaperLib.Flow.IsExpansiveOn`, `PaperLib.Flow.IsExpansive`,
   `PaperLib.Flow.IsKStarExpansiveOn`, `PaperLib.Flow.IsKStarExpansive`,
   `PaperLib.Flow.IsEquicontinuous`)**:
   subset monotonicity, implication from Bowen--Walters expansivity to $k^*$-expansivity,
   restriction equivalences onto invariant subsets via `Flow.restrict`, and unpinned-origin
   reparametrization freedom for $k^*$-expansivity on invariant sets.
3. **Komuro strong flow shadowing / SPOTP (`PaperLib.Flow.reparamSet`,
   `PaperLib.Flow.pseudoOrbitTime`, `PaperLib.Flow.IsPseudoOrbitOn`, `PaperLib.Flow.IsShadowedBy`,
   `PaperLib.Flow.HasFlowShadowingOn`, `PaperLib.Flow.HasFlowShadowing`)**:
   origin-fixing bi-Lipschitz orientation-preserving time reparametrizations,
   $\mathbb{Z}$-indexed cumulative jump times with strict monotonicity and unique half-open
   interval partition, $(\delta, T)$-pseudo orbits, $\varepsilon$-shadowing, and flow shadowing
   on subsets and whole spaces.
4. **Bowen--Walters reparametrization equivalence (`PaperLib.Flow.isExpansive_iff_homeomorph`)**:
   on compact metric spaces with empty stationary set, Bowen--Walters expansivity (against arbitrary
   continuous origin-fixing maps $s \colon \mathbb{R} \to \mathbb{R}$) is equivalent to expansivity
   against strictly increasing origin-fixing homeomorphisms $s \colon \mathbb{R} \simeq_{\mathrm{t}}
   \mathbb{R}$, proved directly via uniform short-time non-return separation and piecewise-linear
   grid interpolation without cross-sections.
5. **Oka's equivalence theorem (`PaperLib.Flow.isKStarExpansive_iff_isExpansive`,
   `PaperLib.Flow.isKStarExpansiveOn_iff_isExpansiveOn`)**:
   on compact metric spaces with empty stationary set (and on compact invariant nonsingular
   subsets), Komuro $k^*$-expansivity and Bowen--Walters expansivity coincide.
6. **Bowen--Walters periodic-orbit finiteness and countability
   (`PaperLib.Flow.finite_periodicOrbits_of_minimalPeriod_le_of_stationarySet_eq_empty`,
   `PaperLib.Flow.countable_periodicOrbits_of_stationarySet_eq_empty`,
   `PaperLib.Flow.IsExpansive.finite_periodicOrbits_of_minimalPeriod_le`,
   `PaperLib.Flow.IsExpansive.countable_periodicOrbits`)**:
   for expansive flows on compact metric spaces (both nonsingular and with general stationary sets,
   using isolation of stationary points), there are only finitely many periodic orbits of minimal
   period $\le T$ for each $T \in \mathbb{R}$, and at most countably many periodic orbits overall.
7. **Concrete benchmark witnesses**:
   equicontinuity and failure of expansivity and $k^*$-expansivity for `Flow.id ℝ X` on infinite
   compact metric spaces (contrasted with expansivity of `Flow.id ℝ ℕ`), nonsingularity,
   equicontinuity, and expansivity of `AddCircle.translationFlow 1` on `AddCircle (1 : ℝ)`, and
   nonsingularity, equicontinuity, and non-expansivity of the diagonal translation flow
   `PaperLib.Flow.torusTranslationFlow` on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`.

## Main definitions

* `PaperLib.Flow.intervalImage`: undirected closed-interval orbit segment of a point under a flow.
* `PaperLib.Flow.IsExpansiveOn`, `PaperLib.Flow.IsExpansive`: Bowen--Walters expansivity on a
  subset and on the whole space.
* `PaperLib.Flow.IsKStarExpansiveOn`, `PaperLib.Flow.IsKStarExpansive`: Komuro $k^*$-expansivity
  on a subset and on the whole space.
* `PaperLib.Flow.IsEquicontinuous`: uniform equicontinuity of a real flow.
* `PaperLib.Flow.reparamSet`, `PaperLib.Flow.pseudoOrbitTime`, `PaperLib.Flow.IsPseudoOrbitOn`,
  `PaperLib.Flow.IsShadowedBy`, `PaperLib.Flow.HasFlowShadowingOn`,
  `PaperLib.Flow.HasFlowShadowing`: Komuro strong flow shadowing (SPOTP).
* `PaperLib.Flow.torusTranslationFlow`: diagonal unit-speed translation flow on the compact
  two-torus `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`.

## Main results

* `PaperLib.Flow.intervalImage_comm`, `PaperLib.Flow.intervalImage_of_le`,
  `PaperLib.Flow.self_mem_intervalImage_neg_self`, `PaperLib.Flow.apply_mem_intervalImage_sub_add`,
  `PaperLib.Flow.intervalImage_stationaryPt`: basic properties of interval orbit segments.
* `PaperLib.Flow.IsExpansiveOn.mono`, `PaperLib.Flow.IsKStarExpansiveOn.mono`,
  `PaperLib.Flow.IsExpansiveOn.isKStarExpansiveOn`, `PaperLib.Flow.IsExpansive.isKStarExpansive`,
  `PaperLib.Flow.isExpansiveOn_iff_restrict`, `PaperLib.Flow.isKStarExpansiveOn_iff_restrict`,
  `PaperLib.Flow.IsKStarExpansiveOn.exists_mem_intervalImage_of_isInvariant`: monotonicity,
  invariant-subset restriction, and unpinned-origin reparametrization freedom.
* `PaperLib.Flow.refl_mem_reparamSet`, `PaperLib.Flow.pseudoOrbitTime_zero`,
  `PaperLib.Flow.pseudoOrbitTime_add_one`, `PaperLib.Flow.strictMono_pseudoOrbitTime`,
  `PaperLib.Flow.existsUnique_pseudoOrbitTime_le_lt`: reparametrization and jump-time partition API.
* `PaperLib.Flow.isExpansive_iff_homeomorph`: Bowen--Walters reparametrization equivalence on
  compact nonsingular metric spaces.
* `PaperLib.Flow.isKStarExpansive_iff_isExpansive`,
  `PaperLib.Flow.isKStarExpansiveOn_iff_isExpansiveOn`: Oka's equivalence between Komuro
  $k^*$-expansivity and Bowen--Walters expansivity.
* `PaperLib.Flow.finite_periodicOrbits_of_minimalPeriod_le_of_stationarySet_eq_empty`,
  `PaperLib.Flow.countable_periodicOrbits_of_stationarySet_eq_empty`,
  `PaperLib.Flow.IsExpansive.finite_periodicOrbits_of_minimalPeriod_le`,
  `PaperLib.Flow.IsExpansive.countable_periodicOrbits`: finiteness of bounded-period periodic orbits
  and countability of all periodic orbits for expansive flows on compact metric spaces.
* `PaperLib.Flow.isEquicontinuous_id`, `PaperLib.Flow.not_isKStarExpansive_id`,
  `PaperLib.Flow.not_isExpansive_id`, `PaperLib.Flow.isExpansive_id_nat`,
  `PaperLib.Flow.isEquicontinuous_translationFlow`, `PaperLib.Flow.isExpansive_translationFlow_one`,
  `PaperLib.Flow.stationarySet_torusTranslationFlow_eq_empty`,
  `PaperLib.Flow.isEquicontinuous_torusTranslationFlow`,
  `PaperLib.Flow.not_isKStarExpansive_torusTranslationFlow`,
  `PaperLib.Flow.not_isExpansive_torusTranslationFlow`,
  `PaperLib.Flow.not_isExpansive_id_unitAddCircle`: benchmark examples and counterexamples.

## References

* R. Bowen and P. Walters, *Expansive one-parameter flows*, Journal of Differential Equations
  **12** (1972), 180–193, `doi:10.1016/0022-0396(72)90013-7`.
* M. Komuro, *Expansive properties of Lorenz attractors*, in *The Theory of Dynamical Systems and
  Its Applications to Nonlinear Problems* (Kyoto, 1984), World Scientific, Singapore (1984), 4–26.
* M. Oka, *Expansiveness of real flows*, Tsukuba Journal of Mathematics **14** (1990), 1–8.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), `doi:10.1017/cbo9780511809187`.
* P. Walters, *An Introduction to Ergodic Theory*, Springer, New York (1982),
  `doi:10.1007/978-1-4612-5775-2`.
-/

public section

open Filter Function Set Topology

namespace PaperLib.Flow

open _root_.Flow

/-! ### 1. Undirected interval orbit image -/

section IntervalImage

variable {X : Type*} [TopologicalSpace X]

/-- The orbit segment $\varphi_{[a, b]}(x) = \{\varphi_t(x) \mid t \in [a, b]_{\mathrm{u}}\}$ of a
point $x \in X$ over the undirected closed interval `Set.uIcc a b`. -/
def intervalImage (φ : _root_.Flow ℝ X) (a b : ℝ) (x : X) : Set X :=
  (fun t ↦ φ t x) '' Set.uIcc a b

/-- Definitional equality for `PaperLib.Flow.intervalImage`. -/
lemma intervalImage_def (φ : _root_.Flow ℝ X) (a b : ℝ) (x : X) :
    intervalImage φ a b x = (fun t ↦ φ t x) '' Set.uIcc a b := by rfl

lemma mem_intervalImage_iff {φ : _root_.Flow ℝ X} {a b : ℝ} {x y : X} :
    y ∈ intervalImage φ a b x ↔ ∃ t ∈ Set.uIcc a b, φ t x = y := Iff.rfl

/-- Symmetry of the undirected interval orbit image in the interval endpoints. -/
theorem intervalImage_comm (φ : _root_.Flow ℝ X) (a b : ℝ) (x : X) :
    intervalImage φ a b x = intervalImage φ b a x := by
  rw [intervalImage_def, intervalImage_def, Set.uIcc_comm]

/-- When $a \le b$, `intervalImage φ a b x` is the image of the ordered interval `Set.Icc a b`. -/
theorem intervalImage_of_le (φ : _root_.Flow ℝ X) {a b : ℝ} (hab : a ≤ b) (x : X) :
    intervalImage φ a b x = (fun t ↦ φ t x) '' Set.Icc a b := by
  rw [intervalImage_def, Set.uIcc_of_le hab]

/-- For $\varepsilon \ge 0$, every point $x$ belongs to `intervalImage φ (-ε) ε x`. -/
theorem self_mem_intervalImage_neg_self (φ : _root_.Flow ℝ X) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    x ∈ intervalImage φ (-ε) ε x := by
  rw [intervalImage_of_le φ (by linarith)]
  exact ⟨0, ⟨by linarith, hε⟩, φ.map_zero_apply x⟩

/-- For $\varepsilon \ge 0$, $\varphi_{t_0}(x)$ belongs to
`intervalImage φ (t₀ - ε) (t₀ + ε) x`. -/
theorem apply_mem_intervalImage_sub_add (φ : _root_.Flow ℝ X) {ε : ℝ} (hε : 0 ≤ ε) (t₀ : ℝ)
    (x : X) :
    φ t₀ x ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x := by
  rw [intervalImage_of_le φ (by linarith)]
  exact ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩

/-- At a stationary point $x$ of $\varphi$, every interval orbit image collapses to $\{x\}$. -/
theorem intervalImage_stationaryPt {φ : _root_.Flow ℝ X} {x : X} (hx : φ.IsStationaryPt x)
    (a b : ℝ) :
    intervalImage φ a b x = {x} := by
  ext y
  simp only [mem_intervalImage_iff, mem_singleton_iff]
  exact ⟨fun ⟨t, _, ht⟩ ↦ ht.symm.trans (hx t), fun hy ↦ ⟨a, Set.left_mem_uIcc, hy ▸ hx a⟩⟩

private lemma intervalImage_subset_orbit (φ : _root_.Flow ℝ X) (a b : ℝ) (x : X) :
    intervalImage φ a b x ⊆ _root_.Flow.orbit φ x := by
  rintro _ ⟨t, -, rfl⟩
  exact φ.mem_orbit x t

private lemma mem_intervalImage_restrict_iff {φ : _root_.Flow ℝ X} {Λ : Set X}
    (hΛ : IsInvariant φ Λ) {a b : ℝ} {x y : Λ} :
    y ∈ intervalImage (φ.restrict hΛ) a b x ↔ y.1 ∈ intervalImage φ a b x.1 := by
  simp [mem_intervalImage_iff, Subtype.ext_iff]

end IntervalImage

/-! ### 2. Bowen--Walters expansivity, Komuro $k^*$-expansivity, and equicontinuity -/

section ExpansiveDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- **Bowen--Walters expansivity on a subset**: for every $\varepsilon > 0$ there exists
$\delta > 0$ such that if $x, y \in \Lambda$ and a continuous map $s \colon \mathbb{R} \to
\mathbb{R}$ with $s(0) = 0$ satisfy $d(\varphi_t(x), \varphi_{s(t)}(y)) \le \delta$ for all
$t \in \mathbb{R}$, then $y \in \varphi_{[-\varepsilon, \varepsilon]}(x)$. -/
def IsExpansiveOn (φ : _root_.Flow ℝ X) (Λ : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
      (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) → y ∈ intervalImage φ (-ε) ε x

/-- Definitional equality for `PaperLib.Flow.IsExpansiveOn`. -/
lemma isExpansiveOn_def (φ : _root_.Flow ℝ X) (Λ : Set X) :
    IsExpansiveOn φ Λ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) → y ∈ intervalImage φ (-ε) ε x) := by rfl

lemma isExpansiveOn_iff {φ : _root_.Flow ℝ X} {Λ : Set X} :
    IsExpansiveOn φ Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) → y ∈ intervalImage φ (-ε) ε x := Iff.rfl

/-- **Bowen--Walters expansivity** of a continuous flow $\varphi$ on the whole space $X$. -/
def IsExpansive (φ : _root_.Flow ℝ X) : Prop :=
  IsExpansiveOn φ Set.univ

/-- Definitional equality for `PaperLib.Flow.IsExpansive`. -/
lemma isExpansive_def (φ : _root_.Flow ℝ X) :
    IsExpansive φ = IsExpansiveOn φ Set.univ := by rfl

lemma isExpansive_iff {φ : _root_.Flow ℝ X} :
    IsExpansive φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) → y ∈ intervalImage φ (-ε) ε x := by
  simp [isExpansive_def, isExpansiveOn_iff]

/-- **Komuro $k^*$-expansivity on a subset**: for every $\varepsilon > 0$ there exists $\delta > 0$
such that if $x, y \in \Lambda$ and a strictly increasing homeomorphism
$s \colon \mathbb{R} \simeq_{\mathrm{t}} \mathbb{R}$ with $s(0) = 0$ satisfy
$d(\varphi_t(x), \varphi_{s(t)}(y)) \le \delta$ for all $t \in \mathbb{R}$, then there exists
$t_0 \in \mathbb{R}$ such that $\varphi_{s(t_0)}(y) \in
\varphi_{[t_0 - \varepsilon, t_0 + \varepsilon]}(x)$. -/
def IsKStarExpansiveOn (φ : _root_.Flow ℝ X) (Λ : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ ≃ₜ ℝ, StrictMono s → s 0 = 0 →
      (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
        ∃ t₀ : ℝ, φ (s t₀) y ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x

/-- Definitional equality for `PaperLib.Flow.IsKStarExpansiveOn`. -/
lemma isKStarExpansiveOn_def (φ : _root_.Flow ℝ X) (Λ : Set X) :
    IsKStarExpansiveOn φ Λ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ ≃ₜ ℝ, StrictMono s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
            ∃ t₀ : ℝ, φ (s t₀) y ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x) := by rfl

lemma isKStarExpansiveOn_iff {φ : _root_.Flow ℝ X} {Λ : Set X} :
    IsKStarExpansiveOn φ Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ ≃ₜ ℝ, StrictMono s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
            ∃ t₀ : ℝ, φ (s t₀) y ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x := Iff.rfl

/-- **Komuro $k^*$-expansivity** of a continuous flow $\varphi$ on the whole space $X$. -/
def IsKStarExpansive (φ : _root_.Flow ℝ X) : Prop :=
  IsKStarExpansiveOn φ Set.univ

/-- Definitional equality for `PaperLib.Flow.IsKStarExpansive`. -/
lemma isKStarExpansive_def (φ : _root_.Flow ℝ X) :
    IsKStarExpansive φ = IsKStarExpansiveOn φ Set.univ := by rfl

lemma isKStarExpansive_iff {φ : _root_.Flow ℝ X} :
    IsKStarExpansive φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, ∀ s : ℝ ≃ₜ ℝ, StrictMono s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
            ∃ t₀ : ℝ, φ (s t₀) y ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x := by
  simp [isKStarExpansive_def, isKStarExpansiveOn_iff]

/-- **Equicontinuity** of a continuous flow $\varphi$: for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $d(x, y) \le \delta$ implies $d(\varphi_t(x), \varphi_t(y)) \le \varepsilon$
for all $t \in \mathbb{R}$. -/
def IsEquicontinuous (φ : _root_.Flow ℝ X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y ≤ δ → ∀ t : ℝ, dist (φ t x) (φ t y) ≤ ε

/-- Definitional equality for `PaperLib.Flow.IsEquicontinuous`. -/
lemma isEquicontinuous_def (φ : _root_.Flow ℝ X) :
    IsEquicontinuous φ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y ≤ δ → ∀ t : ℝ, dist (φ t x) (φ t y) ≤ ε) := by rfl

lemma isEquicontinuous_iff {φ : _root_.Flow ℝ X} :
    IsEquicontinuous φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y ≤ δ → ∀ t : ℝ, dist (φ t x) (φ t y) ≤ ε := Iff.rfl

/-- Subset monotonicity of Bowen--Walters expansivity. -/
theorem IsExpansiveOn.mono {φ : _root_.Flow ℝ X} {Λ₁ Λ₂ : Set X} (h : IsExpansiveOn φ Λ₂)
    (hsub : Λ₁ ⊆ Λ₂) : IsExpansiveOn φ Λ₁ := by
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx y hy ↦ hspec x (hsub hx) y (hsub hy)⟩

/-- Subset monotonicity of Komuro $k^*$-expansivity. -/
theorem IsKStarExpansiveOn.mono {φ : _root_.Flow ℝ X} {Λ₁ Λ₂ : Set X}
    (h : IsKStarExpansiveOn φ Λ₂) (hsub : Λ₁ ⊆ Λ₂) : IsKStarExpansiveOn φ Λ₁ := by
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx y hy ↦ hspec x (hsub hx) y (hsub hy)⟩

/-- Bowen--Walters expansivity on $\Lambda$ implies Komuro $k^*$-expansivity on $\Lambda$. -/
theorem IsExpansiveOn.isKStarExpansiveOn {φ : _root_.Flow ℝ X} {Λ : Set X}
    (h : IsExpansiveOn φ Λ) : IsKStarExpansiveOn φ Λ := by
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx y hy s _ hs0 hd ↦ ⟨0, ?_⟩⟩
  have hy_mem : y ∈ intervalImage φ (-ε) ε x := hspec x hx y hy s s.continuous hs0 hd
  simpa [hs0, φ.map_zero_apply] using hy_mem

/-- Bowen--Walters expansivity implies Komuro $k^*$-expansivity. -/
theorem IsExpansive.isKStarExpansive {φ : _root_.Flow ℝ X} (h : IsExpansive φ) :
    IsKStarExpansive φ :=
  IsExpansiveOn.isKStarExpansiveOn h

/-- On a $\varphi$-invariant subset $\Lambda \subseteq X$, Bowen--Walters expansivity on $\Lambda$
is equivalent to Bowen--Walters expansivity of the restricted flow `φ.restrict hΛ`. -/
theorem isExpansiveOn_iff_restrict {φ : _root_.Flow ℝ X} {Λ : Set X} (hΛ : IsInvariant φ Λ) :
    IsExpansiveOn φ Λ ↔ IsExpansive (φ.restrict hΛ) := by
  simp only [isExpansiveOn_iff, isExpansive_iff, Subtype.forall, mem_intervalImage_restrict_iff,
    Subtype.dist_eq, coe_restrict_apply]

/-- On a $\varphi$-invariant subset $\Lambda \subseteq X$, Komuro $k^*$-expansivity on $\Lambda$ is
equivalent to Komuro $k^*$-expansivity of the restricted flow `φ.restrict hΛ`. -/
theorem isKStarExpansiveOn_iff_restrict {φ : _root_.Flow ℝ X} {Λ : Set X} (hΛ : IsInvariant φ Λ) :
    IsKStarExpansiveOn φ Λ ↔ IsKStarExpansive (φ.restrict hΛ) := by
  simp only [isKStarExpansiveOn_iff, isKStarExpansive_iff, Subtype.forall,
    mem_intervalImage_restrict_iff, Subtype.dist_eq, coe_restrict_apply]

/-- On a $\varphi$-invariant subset $\Lambda \subseteq X$, Komuro $k^*$-expansivity holds against
arbitrary strictly increasing homeomorphisms $s \colon \mathbb{R} \simeq_{\mathrm{t}} \mathbb{R}$
without assuming $s(0) = 0$. -/
theorem IsKStarExpansiveOn.exists_mem_intervalImage_of_isInvariant {φ : _root_.Flow ℝ X}
    {Λ : Set X} (hΛ : IsInvariant φ Λ) (h : IsKStarExpansiveOn φ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ s : ℝ ≃ₜ ℝ, StrictMono s →
      (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) →
        ∃ t₀ : ℝ, φ (s t₀) y ∈ intervalImage φ (t₀ - ε) (t₀ + ε) x := by
  obtain ⟨δ, hδ, hspec⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx y hy s hs hd ↦ ?_⟩
  let y' : X := φ (s 0) y
  have hy' : y' ∈ Λ := hΛ (s 0) hy
  let s' : ℝ ≃ₜ ℝ := s.trans (Homeomorph.addRight (-s 0))
  have hs'_apply (t : ℝ) : s' t = s t - s 0 := by
    simp [s', sub_eq_add_neg]
  have hs'_mono : StrictMono s' := fun a b hab ↦ by
    rw [hs'_apply, hs'_apply]
    exact sub_lt_sub_right (hs hab) (s 0)
  have hs'0 : s' 0 = 0 := by rw [hs'_apply, sub_self]
  have hφ_eq (t : ℝ) : φ (s' t) y' = φ (s t) y := by
    rw [hs'_apply]
    simp [y', ← φ.map_add]
  obtain ⟨t₀, ht₀⟩ := hspec x hx y' hy' s' hs'_mono hs'0 (fun t ↦ by rw [hφ_eq]; exact hd t)
  exact ⟨t₀, by rwa [hφ_eq] at ht₀⟩

end ExpansiveDefs

/-! ### 3. Komuro flow shadowing (SPOTP) -/

section FlowShadowing

/-- The Komuro reparametrization set $\mathrm{Rep}(\varepsilon)$ of strictly increasing
homeomorphisms $s \colon \mathbb{R} \simeq_{\mathrm{t}} \mathbb{R}$ fixing $0$ with difference
quotients within $\varepsilon$ of $1$. -/
def reparamSet (ε : ℝ) : Set (ℝ ≃ₜ ℝ) :=
  {s : ℝ ≃ₜ ℝ | StrictMono s ∧ s 0 = 0 ∧ ∀ t r : ℝ, t ≠ r → |(s t - s r) / (t - r) - 1| ≤ ε}

/-- Definitional equality for `PaperLib.Flow.reparamSet`. -/
lemma reparamSet_def (ε : ℝ) :
    reparamSet ε =
      {s : ℝ ≃ₜ ℝ | StrictMono s ∧ s 0 = 0 ∧
        ∀ t r : ℝ, t ≠ r → |(s t - s r) / (t - r) - 1| ≤ ε} := by rfl

lemma mem_reparamSet_iff {ε : ℝ} {s : ℝ ≃ₜ ℝ} :
    s ∈ reparamSet ε ↔
      StrictMono s ∧ s 0 = 0 ∧ ∀ t r : ℝ, t ≠ r → |(s t - s r) / (t - r) - 1| ≤ ε := Iff.rfl

/-- For $\varepsilon \ge 0$, the identity homeomorphism belongs to `PaperLib.Flow.reparamSet ε`. -/
theorem refl_mem_reparamSet {ε : ℝ} (hε : 0 ≤ ε) : Homeomorph.refl ℝ ∈ reparamSet ε := by
  refine ⟨strictMono_id, rfl, fun t r htr ↦ ?_⟩
  have hsub : t - r ≠ 0 := sub_ne_zero.mpr htr
  simp [div_self hsub, hε]

/-- Cumulative jump times $S(i)$ of a $\mathbb{Z}$-indexed step-duration sequence $\tau \colon
\mathbb{Z} \to \mathbb{R}$, normalized by $S(0) = 0$ and $S(i + 1) = S(i) + \tau(i)$. -/
def pseudoOrbitTime (τ : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => ∑ k ∈ Finset.range n, τ k
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), τ (-(k + 1 : ℤ))

/-- Definitional characterization of `PaperLib.Flow.pseudoOrbitTime` on `Int.ofNat` and
`Int.negSucc`. -/
lemma pseudoOrbitTime_def (τ : ℤ → ℝ) (i : ℤ) :
    pseudoOrbitTime τ i =
      match i with
      | Int.ofNat n => ∑ k ∈ Finset.range n, τ k
      | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), τ (-(k + 1 : ℤ)) := by rfl

@[simp, grind =]
theorem pseudoOrbitTime_zero (τ : ℤ → ℝ) : pseudoOrbitTime τ 0 = 0 := by
  simp [pseudoOrbitTime]

@[simp, grind =]
theorem pseudoOrbitTime_add_one (τ : ℤ → ℝ) (i : ℤ) :
    pseudoOrbitTime τ (i + 1) = pseudoOrbitTime τ i + τ i := by
  cases i with
  | ofNat n =>
    change pseudoOrbitTime τ (Int.ofNat (n + 1)) = pseudoOrbitTime τ (Int.ofNat n) + τ n
    simp [pseudoOrbitTime, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change pseudoOrbitTime τ 0 = pseudoOrbitTime τ (Int.negSucc 0) + τ (-1)
      simp [pseudoOrbitTime]
    | succ m =>
      have hidx : (Int.negSucc (m + 1) : ℤ) = -(((m + 1 : ℕ) : ℤ) + 1) := by omega
      change pseudoOrbitTime τ (Int.negSucc m) =
        pseudoOrbitTime τ (Int.negSucc (m + 1)) + τ (Int.negSucc (m + 1))
      rw [pseudoOrbitTime, pseudoOrbitTime, hidx, Finset.sum_range_succ (n := m + 1)]
      ring

/-- When every step duration $\tau(i)$ is strictly positive, `PaperLib.Flow.pseudoOrbitTime τ` is
strictly increasing on $\mathbb{Z}$. -/
theorem strictMono_pseudoOrbitTime {τ : ℤ → ℝ} (hτ : ∀ i : ℤ, 0 < τ i) :
    StrictMono (pseudoOrbitTime τ) :=
  strictMono_int_of_lt_succ fun i ↦ by
    rw [pseudoOrbitTime_add_one]
    linarith [hτ i]

private lemma mul_le_pseudoOrbitTime_nat {τ : ℤ → ℝ} {T : ℝ} (hτ : ∀ i : ℤ, T ≤ τ i) (n : ℕ) :
    (n : ℝ) * T ≤ pseudoOrbitTime τ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pseudoOrbitTime_add_one]
    linarith [hτ n]

private lemma pseudoOrbitTime_neg_nat_le {τ : ℤ → ℝ} {T : ℝ} (hτ : ∀ i : ℤ, T ≤ τ i) (n : ℕ) :
    pseudoOrbitTime τ (-(n : ℤ)) ≤ -(n : ℝ) * T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := pseudoOrbitTime_add_one τ (-(n + 1 : ℤ))
    have hidx : (-(n + 1 : ℤ)) + 1 = -(n : ℤ) := by omega
    rw [hidx] at hstep
    push_cast at hstep ⊢
    linarith [hτ (-(n + 1 : ℤ))]

/-- When every step duration satisfies $\tau(i) \ge T > 0$, the half-open intervals
$[S(i), S(i + 1))$ partition $\mathbb{R}$ uniquely. -/
theorem existsUnique_pseudoOrbitTime_le_lt {τ : ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hτ : ∀ i : ℤ, T ≤ τ i) (t : ℝ) :
    ∃! i : ℤ, pseudoOrbitTime τ i ≤ t ∧ t < pseudoOrbitTime τ (i + 1) := by
  have hmono : StrictMono (pseudoOrbitTime τ) :=
    strictMono_pseudoOrbitTime fun i ↦ hT.trans_le (hτ i)
  let N : ℕ := ⌈|t| / T⌉₊ + 1
  have hNt : |t| < (N : ℝ) * T := by
    have hceil : |t| / T < (N : ℝ) :=
      (Nat.le_ceil (|t| / T)).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    exact (div_lt_iff₀ hT).mp hceil
  have hlow : pseudoOrbitTime τ (-(N : ℤ)) ≤ t :=
    (pseudoOrbitTime_neg_nat_le hτ N).trans (by linarith [neg_abs_le t])
  have hhigh : t < pseudoOrbitTime τ (N : ℤ) :=
    (le_abs_self t).trans_lt (hNt.trans_le (mul_le_pseudoOrbitTime_nat hτ N))
  have hbdd : BddAbove {i : ℤ | pseudoOrbitTime τ i ≤ t} :=
    ⟨N, fun i hi ↦ le_of_lt (hmono.lt_iff_lt.mp (hi.trans_lt hhigh))⟩
  obtain ⟨i, hi_le, hi_max⟩ := Int.exists_greatest_of_bdd hbdd ⟨-(N : ℤ), hlow⟩
  have hi_lt : t < pseudoOrbitTime τ (i + 1) := by
    by_contra hnot
    exact absurd (hi_max (i + 1) (not_lt.mp hnot)) (by omega)
  refine ⟨i, ⟨hi_le, hi_lt⟩, fun j ⟨hj_le, hj_lt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hle : j + 1 ≤ i := Int.add_one_le_iff.mpr hji
    exact absurd (hj_lt.trans_le ((hmono.monotone hle).trans hi_le)) (lt_irrefl t)
  · have hle : i + 1 ≤ j := Int.add_one_le_iff.mpr hij
    exact absurd (hi_lt.trans_le ((hmono.monotone hle).trans hj_le)) (lt_irrefl t)

variable {X : Type*} [PseudoMetricSpace X]

/-- A $(\delta, T)$-pseudo orbit of $\varphi$ on $\Lambda \subseteq X$ is a $\mathbb{Z}$-indexed
sequence of points $x_i \in \Lambda$ and step durations $\tau_i \ge T$ satisfying
$d(\varphi_{\tau_i}(x_i), x_{i + 1}) \le \delta$ for every $i \in \mathbb{Z}$. -/
def IsPseudoOrbitOn (φ : _root_.Flow ℝ X) (Λ : Set X) (δ T : ℝ) (x : ℤ → X) (τ : ℤ → ℝ) : Prop :=
  (∀ i : ℤ, x i ∈ Λ) ∧ (∀ i : ℤ, T ≤ τ i) ∧ ∀ i : ℤ, dist (φ (τ i) (x i)) (x (i + 1)) ≤ δ

/-- Definitional equality for `PaperLib.Flow.IsPseudoOrbitOn`. -/
lemma isPseudoOrbitOn_def (φ : _root_.Flow ℝ X) (Λ : Set X) (δ T : ℝ) (x : ℤ → X) (τ : ℤ → ℝ) :
    IsPseudoOrbitOn φ Λ δ T x τ =
      ((∀ i : ℤ, x i ∈ Λ) ∧ (∀ i : ℤ, T ≤ τ i) ∧
        ∀ i : ℤ, dist (φ (τ i) (x i)) (x (i + 1)) ≤ δ) := by rfl

lemma isPseudoOrbitOn_iff {φ : _root_.Flow ℝ X} {Λ : Set X} {δ T : ℝ} {x : ℤ → X} {τ : ℤ → ℝ} :
    IsPseudoOrbitOn φ Λ δ T x τ ↔
      (∀ i : ℤ, x i ∈ Λ) ∧ (∀ i : ℤ, T ≤ τ i) ∧
        ∀ i : ℤ, dist (φ (τ i) (x i)) (x (i + 1)) ≤ δ := Iff.rfl

/-- A sequence $(x_i, \tau_i)_{i \in \mathbb{Z}}$ is $\varepsilon$-shadowed by $z \in X$ under the
reparametrization $s \in \mathrm{Rep}(\varepsilon)$ if $d(\varphi_{s(t)}(z),
\varphi_{t - S(i)}(x_i)) \le \varepsilon$ on every step interval $[S(i), S(i + 1))$. -/
def IsShadowedBy (φ : _root_.Flow ℝ X) (ε : ℝ) (x : ℤ → X) (τ : ℤ → ℝ) (z : X) (s : ℝ ≃ₜ ℝ) :
    Prop :=
  s ∈ reparamSet ε ∧ ∀ i : ℤ, ∀ t : ℝ, pseudoOrbitTime τ i ≤ t → t < pseudoOrbitTime τ (i + 1) →
    dist (φ (s t) z) (φ (t - pseudoOrbitTime τ i) (x i)) ≤ ε

/-- Definitional equality for `PaperLib.Flow.IsShadowedBy`. -/
lemma isShadowedBy_def (φ : _root_.Flow ℝ X) (ε : ℝ) (x : ℤ → X) (τ : ℤ → ℝ) (z : X)
    (s : ℝ ≃ₜ ℝ) :
    IsShadowedBy φ ε x τ z s =
      (s ∈ reparamSet ε ∧
        ∀ i : ℤ, ∀ t : ℝ, pseudoOrbitTime τ i ≤ t → t < pseudoOrbitTime τ (i + 1) →
          dist (φ (s t) z) (φ (t - pseudoOrbitTime τ i) (x i)) ≤ ε) := by rfl

lemma isShadowedBy_iff {φ : _root_.Flow ℝ X} {ε : ℝ} {x : ℤ → X} {τ : ℤ → ℝ} {z : X}
    {s : ℝ ≃ₜ ℝ} :
    IsShadowedBy φ ε x τ z s ↔
      s ∈ reparamSet ε ∧
        ∀ i : ℤ, ∀ t : ℝ, pseudoOrbitTime τ i ≤ t → t < pseudoOrbitTime τ (i + 1) →
          dist (φ (s t) z) (φ (t - pseudoOrbitTime τ i) (x i)) ≤ ε := Iff.rfl

/-- **Komuro flow shadowing property (SPOTP) on $\Lambda \subseteq X$**: for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every $(\delta, 1)$-pseudo orbit on
$\Lambda$ is $\varepsilon$-shadowed by some point $z \in X$ and reparametrization
$s \in \mathrm{Rep}(\varepsilon)$. -/
def HasFlowShadowingOn (φ : _root_.Flow ℝ X) (Λ : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : ℤ → X) (τ : ℤ → ℝ), IsPseudoOrbitOn φ Λ δ 1 x τ →
      ∃ (z : X) (s : ℝ ≃ₜ ℝ), IsShadowedBy φ ε x τ z s

/-- Definitional equality for `PaperLib.Flow.HasFlowShadowingOn`. -/
lemma hasFlowShadowingOn_def (φ : _root_.Flow ℝ X) (Λ : Set X) :
    HasFlowShadowingOn φ Λ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : ℤ → X) (τ : ℤ → ℝ), IsPseudoOrbitOn φ Λ δ 1 x τ →
          ∃ (z : X) (s : ℝ ≃ₜ ℝ), IsShadowedBy φ ε x τ z s) := by rfl

lemma hasFlowShadowingOn_iff {φ : _root_.Flow ℝ X} {Λ : Set X} :
    HasFlowShadowingOn φ Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : ℤ → X) (τ : ℤ → ℝ), IsPseudoOrbitOn φ Λ δ 1 x τ →
          ∃ (z : X) (s : ℝ ≃ₜ ℝ), IsShadowedBy φ ε x τ z s := Iff.rfl

/-- **Komuro flow shadowing property (SPOTP)** on the whole space $X$. -/
def HasFlowShadowing (φ : _root_.Flow ℝ X) : Prop :=
  HasFlowShadowingOn φ Set.univ

/-- Definitional equality for `PaperLib.Flow.HasFlowShadowing`. -/
lemma hasFlowShadowing_def (φ : _root_.Flow ℝ X) :
    HasFlowShadowing φ = HasFlowShadowingOn φ Set.univ := by rfl

lemma hasFlowShadowing_iff {φ : _root_.Flow ℝ X} :
    HasFlowShadowing φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : ℤ → X) (τ : ℤ → ℝ), IsPseudoOrbitOn φ Set.univ δ 1 x τ →
          ∃ (z : X) (s : ℝ ≃ₜ ℝ), IsShadowedBy φ ε x τ z s := Iff.rfl

end FlowShadowing

/-! ### 4. Bowen--Walters reparametrization equivalence & 5. Oka's equivalence theorem -/

section ReparamAndOka

private noncomputable def unitPiecewiseLinear (b : ℤ → ℝ) (r : ℝ) : ℝ :=
  b ⌊r⌋ + (r - ⌊r⌋) * (b (⌊r⌋ + 1) - b ⌊r⌋)

private lemma unitPiecewiseLinear_intCast (b : ℤ → ℝ) (n : ℤ) :
    unitPiecewiseLinear b n = b n := by
  simp [unitPiecewiseLinear]

private lemma unitPiecewiseLinear_eq_on_Icc (b : ℤ → ℝ) (n : ℤ) {r : ℝ}
    (hr : r ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    unitPiecewiseLinear b r = b n + (r - n) * (b (n + 1) - b n) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hcast : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, unitPiecewiseLinear_intCast, ← hcast]
    ring
  · have hfl : ⌊r⌋ = n := Int.floor_eq_iff.mpr ⟨hr.1, hlt⟩
    simp [unitPiecewiseLinear, hfl]

private lemma continuous_unitPiecewiseLinear (b : ℤ → ℝ) :
    Continuous (unitPiecewiseLinear b) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · let m : ℤ := ⌈x⌉ - 1
    have hmx : (m : ℝ) < x := by
      have := Int.ceil_lt_add_one x
      push_cast [m]
      linarith
    have hxm1 : x ≤ (m : ℝ) + 1 := by
      have := Int.le_ceil x
      push_cast [m]
      linarith
    let aff : ℝ → ℝ := fun r ↦ b m + (r - m) * (b (m + 1) - b m)
    have hcont : Continuous aff := by fun_prop
    have heq : unitPiecewiseLinear b =ᶠ[𝓝[≤] x] aff := by
      filter_upwards [Icc_mem_nhdsLE hmx] with r hr
      exact unitPiecewiseLinear_eq_on_Icc b m ⟨hr.1, hr.2.trans hxm1⟩
    exact hcont.continuousWithinAt.congr_of_eventuallyEq heq
      (unitPiecewiseLinear_eq_on_Icc b m ⟨hmx.le, hxm1⟩)
  · let n : ℤ := ⌊x⌋
    have hnx : (n : ℝ) ≤ x := Int.floor_le x
    have hxn1 : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
    let aff : ℝ → ℝ := fun r ↦ b n + (r - n) * (b (n + 1) - b n)
    have hcont : Continuous aff := by fun_prop
    have heq : unitPiecewiseLinear b =ᶠ[𝓝[≥] x] aff := by
      filter_upwards [Icc_mem_nhdsGE hxn1] with r hr
      exact unitPiecewiseLinear_eq_on_Icc b n ⟨hnx.trans hr.1, hr.2⟩
    exact hcont.continuousWithinAt.congr_of_eventuallyEq heq
      (unitPiecewiseLinear_eq_on_Icc b n ⟨hnx, hxn1.le⟩)

private lemma strictMono_unitPiecewiseLinear {b : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ n : ℤ, c ≤ b (n + 1) - b n) : StrictMono (unitPiecewiseLinear b) := by
  have hb_mono : StrictMono b := strictMono_int_of_lt_succ fun n ↦ by linarith [hb n]
  intro x y hxy
  let n : ℤ := ⌊x⌋
  have hnx : (n : ℝ) ≤ x := Int.floor_le x
  have hxn1 : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hdn : 0 < b (n + 1) - b n := hc.trans_le (hb n)
  by_cases hy : y ≤ (n : ℝ) + 1
  · rw [unitPiecewiseLinear_eq_on_Icc b n ⟨hnx, hxn1.le⟩,
      unitPiecewiseLinear_eq_on_Icc b n ⟨hnx.trans hxy.le, hy⟩]
    nlinarith
  · push Not at hy
    have hlt1 : unitPiecewiseLinear b x < b (n + 1) := by
      rw [unitPiecewiseLinear_eq_on_Icc b n ⟨hnx, hxn1.le⟩]
      nlinarith
    have hn1_le : n + 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by push_cast; exact hy.le)
    have hle2 : b (n + 1) ≤ b ⌊y⌋ := hb_mono.monotone hn1_le
    have hle3 : b ⌊y⌋ ≤ unitPiecewiseLinear b y := by
      simp only [unitPiecewiseLinear]
      have hfy : 0 ≤ y - (⌊y⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le y)
      have hdy : 0 ≤ b (⌊y⌋ + 1) - b ⌊y⌋ := hc.le.trans (hb ⌊y⌋)
      nlinarith [mul_nonneg hfy hdy]
    exact hlt1.trans_le (hle2.trans hle3)

private lemma mul_le_seq_nat {b : ℤ → ℝ} {c : ℝ} (hb0 : b 0 = 0)
    (hb : ∀ n : ℤ, c ≤ b (n + 1) - b n) (k : ℕ) : (k : ℝ) * c ≤ b k := by
  induction k with
  | zero => simp [hb0]
  | succ k ih =>
    have hstep := hb k
    push_cast at hstep ⊢
    linarith

private lemma seq_neg_nat_le {b : ℤ → ℝ} {c : ℝ} (hb0 : b 0 = 0)
    (hb : ∀ n : ℤ, c ≤ b (n + 1) - b n) (k : ℕ) : b (-(k : ℤ)) ≤ -(k : ℝ) * c := by
  induction k with
  | zero => simp [hb0]
  | succ k ih =>
    have hstep := hb (-(k + 1 : ℤ))
    have hidx : (-(k + 1 : ℤ)) + 1 = -(k : ℤ) := by omega
    rw [hidx] at hstep
    push_cast at hstep ⊢
    linarith

private lemma surjective_unitPiecewiseLinear {b : ℤ → ℝ} {c : ℝ} (hc : 0 < c) (hb0 : b 0 = 0)
    (hb : ∀ n : ℤ, c ≤ b (n + 1) - b n) : Function.Surjective (unitPiecewiseLinear b) := by
  intro w
  let N : ℕ := ⌈|w| / c⌉₊ + 1
  have hNw : |w| ≤ (N : ℝ) * c := by
    have hceil : |w| / c ≤ (N : ℝ) :=
      (Nat.le_ceil (|w| / c)).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hc).mp hceil
  let m : ℤ := -(N : ℤ)
  have hlow : unitPiecewiseLinear b (m : ℝ) ≤ w := by
    rw [unitPiecewiseLinear_intCast]
    exact (seq_neg_nat_le hb0 hb N).trans (by linarith [neg_abs_le w])
  have hhigh : w ≤ unitPiecewiseLinear b ((N : ℤ) : ℝ) := by
    rw [unitPiecewiseLinear_intCast]
    exact (le_abs_self w).trans (hNw.trans (mul_le_seq_nat hb0 hb N))
  have hab : (m : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast (by omega : m ≤ (N : ℤ))
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc hab
    (continuous_unitPiecewiseLinear b).continuousOn ⟨hlow, hhigh⟩
  exact ⟨r, hr⟩

private lemma exists_grid_homeomorph {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) {b : ℤ → ℝ}
    (hb0 : b 0 = 0) (hb : ∀ n : ℤ, c ≤ b (n + 1) - b n) :
    ∃ sh : ℝ ≃ₜ ℝ, StrictMono sh ∧ sh 0 = 0 ∧
      ∀ t : ℝ, sh t = unitPiecewiseLinear b (t / θ) := by
  let f : ℝ → ℝ := fun t ↦ unitPiecewiseLinear b (t / θ)
  have hf_mono : StrictMono f := fun t₁ t₂ ht ↦
    strictMono_unitPiecewiseLinear hc hb (div_lt_div_of_pos_right ht hθ)
  have hf_surj : Function.Surjective f := fun w ↦ by
    obtain ⟨r, hr⟩ := surjective_unitPiecewiseLinear hc hb0 hb w
    exact ⟨r * θ, by simp [f, mul_div_cancel_right₀ r hθ.ne', hr]⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hf_mono hf_surj
  refine ⟨e.toHomeomorph, e.strictMono, ?_, fun _ ↦ rfl⟩
  change unitPiecewiseLinear b (0 / θ) = 0
  simp [unitPiecewiseLinear, hb0]

private lemma reparam_step_drift_lt {X : Type*} [PseudoMetricSpace X] {φ : _root_.Flow ℝ X}
    {T₀ θ α μ δ : ℝ} (hα : 0 < α) (hαT : α ≤ T₀) (hμ_pos : 0 < μ)
    (hsep : ∀ z : X, ∀ v : ℝ, α ≤ |v| → |v| ≤ T₀ → μ ≤ dist (φ v z) z)
    (hδμ : δ ≤ μ / 3)
    (heq : ∀ a b : X, dist a b ≤ δ → ∀ u : ℝ, |u| ≤ θ → dist (φ u a) (φ u b) < μ / 3)
    {x y : X} {s : ℝ → ℝ} (hs : Continuous s)
    (hd : ∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ)
    (t : ℝ) {u : ℝ} (hu : |u| ≤ θ) :
    |s (t + u) - s t - u| < α := by
  let g : ℝ → ℝ := fun r ↦ abs (s (t + r) - s t - r)
  have hg_cont : Continuous g := by
    have : Continuous (fun r : ℝ ↦ s (t + r) - s t - r) :=
      ((hs.comp (continuous_const.add continuous_id)).sub continuous_const).sub continuous_id
    exact continuous_abs.comp this
  have hg0 : g 0 = 0 := by simp [g]
  have hnot_eq : ∀ r : ℝ, |r| ≤ θ → g r ≠ α := by
    intro r hr hgr
    let v : ℝ := s (t + r) - s t - r
    have hv_abs : |v| = α := hgr
    have hv_sep : μ ≤ dist (φ v (φ (s t + r) y)) (φ (s t + r) y) :=
      hsep (φ (s t + r) y) v (by linarith) (by linarith)
    have hφv : φ v (φ (s t + r) y) = φ (s (t + r)) y := by
      rw [← φ.map_add]
      congr 1
      dsimp [v]
      ring
    rw [hφv] at hv_sep
    have h1 : dist (φ (s (t + r)) y) (φ (t + r) x) ≤ δ := by
      rw [dist_comm]
      exact hd (t + r)
    have h2 : dist (φ (t + r) x) (φ (s t + r) y) < μ / 3 := by
      rw [add_comm t r, add_comm (s t) r, φ.map_add, φ.map_add]
      exact heq (φ t x) (φ (s t) y) (hd t) r hr
    have htri := dist_triangle (φ (s (t + r)) y) (φ (t + r) x) (φ (s t + r) y)
    linarith
  by_contra hge
  push Not at hge
  have hmem : α ∈ Set.uIcc (g 0) (g u) := by
    rw [hg0, Set.uIcc_of_le (hα.le.trans hge)]
    exact ⟨hα.le, hge⟩
  obtain ⟨r, hr_uIcc, hgr⟩ := intermediate_value_uIcc hg_cont.continuousOn hmem
  have hr_abs : |r| ≤ θ := by
    rcases le_total 0 u with hu0 | hu0
    · rw [Set.uIcc_of_le hu0] at hr_uIcc
      rw [abs_of_nonneg hr_uIcc.1]
      exact hr_uIcc.2.trans ((le_abs_self u).trans hu)
    · rw [Set.uIcc_of_ge hu0] at hr_uIcc
      rw [abs_of_nonpos hr_uIcc.2]
      linarith [hr_uIcc.1, neg_le_abs u]
  exact hnot_eq r hr_abs hgr

section CompactMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_nonreturn_bound_of_stationarySet_eq_empty {φ : _root_.Flow ℝ X}
    (hns : φ.stationarySet = ∅) :
    ∃ T₀ > 0, ∀ z : X, ∀ u : ℝ, u ≠ 0 → |u| ≤ T₀ → φ u z ≠ z := by
  have hmove : ∀ x ∈ (Set.univ : Set X), ∃ s, φ s x ≠ x := by
    intro x _
    by_contra hstat
    push Not at hstat
    have hx : x ∈ φ.stationarySet := φ.mem_stationarySet_iff.mpr hstat
    rw [hns] at hx
    exact hx
  obtain ⟨ε, hε, hbound⟩ := φ.exists_pos_period_le_of_isCompact isCompact_univ hmove
  refine ⟨ε / 2, half_pos hε, fun z u hu0 hu hfix ↦ ?_⟩
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    have hfix' : φ (-u) z = z := by
      have := congrArg (φ (-u)) hfix
      simpa using this.symm
    have hle := hbound z (Set.mem_univ z) (-u) hpos' hfix'
    linarith [abs_of_neg hneg]
  · have hle := hbound z (Set.mem_univ z) u hpos hfix
    linarith [abs_of_pos hpos]

private lemma exists_short_time_sep (hne : Nonempty X) {φ : _root_.Flow ℝ X} {T₀ : ℝ}
    (hno : ∀ z : X, ∀ u : ℝ, u ≠ 0 → |u| ≤ T₀ → φ u z ≠ z) {α : ℝ}
    (hα : 0 < α) (hαT : α ≤ T₀) :
    ∃ μ > 0, ∀ z : X, ∀ u : ℝ, α ≤ |u| → |u| ≤ T₀ → μ ≤ dist (φ u z) z := by
  let J : Set ℝ := Set.Icc (-T₀) (-α) ∪ Set.Icc α T₀
  have hJc : IsCompact J := isCompact_Icc.union isCompact_Icc
  have hJne : J.Nonempty := ⟨α, Or.inr ⟨le_rfl, hαT⟩⟩
  let K : Set (ℝ × X) := J ×ˢ Set.univ
  have hKc : IsCompact K := hJc.prod isCompact_univ
  have hKne : K.Nonempty := hJne.prod (@Set.univ_nonempty X hne)
  let f : ℝ × X → ℝ := fun p ↦ dist (φ p.1 p.2) p.2
  have hf : Continuous f :=
    Continuous.dist (φ.continuous continuous_fst continuous_snd) continuous_snd
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hKc.exists_isMinOn hKne hf.continuousOn
  have hp₀_abs : α ≤ |p₀.1| ∧ |p₀.1| ≤ T₀ := by
    rcases hp₀K.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [neg_le_abs p₀.1], abs_le.mpr ⟨h1, by linarith⟩⟩
    · exact ⟨h1.trans (le_abs_self p₀.1), abs_le.mpr ⟨by linarith, h2⟩⟩
  have hμ_pos : 0 < f p₀ :=
    dist_pos.mpr (hno p₀.2 p₀.1 (by intro h0; simp [h0] at hp₀_abs; linarith) hp₀_abs.2)
  refine ⟨f p₀, hμ_pos, fun z u huα huT ↦ ?_⟩
  have hmem : (u, z) ∈ K := by
    refine ⟨?_, Set.mem_univ z⟩
    rcases le_total 0 u with hu0 | hu0
    · exact Or.inr ⟨by rwa [abs_of_nonneg hu0] at huα, by rwa [abs_of_nonneg hu0] at huT⟩
    · exact Or.inl ⟨by linarith [(abs_le.mp huT).1], by rw [abs_of_nonpos hu0] at huα; linarith⟩
  exact isMinOn_iff.mp hp₀min (u, z) hmem

private lemma exists_time_continuity_bound (φ : _root_.Flow ℝ X) {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ > 0, ∀ u : ℝ, |u| ≤ θ₀ → ∀ z : X, dist (φ u z) z ≤ η := by
  let K : Set (ℝ × X) := Set.Icc (-1) 1 ×ˢ Set.univ
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : ℝ × X ↦ φ p.1 p.2) K :=
    hKc.uniformContinuousOn_of_continuous (φ.continuous continuous_fst continuous_snd).continuousOn
  obtain ⟨r, hr, hrspec⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min (1 / 2) (r / 2), lt_min (by positivity) (half_pos hr), fun u hu z ↦ ?_⟩
  have hu1 : |u| ≤ 1 := hu.trans ((min_le_left _ _).trans (by norm_num))
  have hur : |u| < r := (hu.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hp : (u, z) ∈ K := ⟨abs_le.mp hu1, Set.mem_univ z⟩
  have hq : ((0 : ℝ), z) ∈ K := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ z⟩
  have hd : dist (u, z) ((0 : ℝ), z) < r := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_eq_left (abs_nonneg u)]
    exact hur
  have hlt := hrspec (u, z) hp ((0 : ℝ), z) hq hd
  simpa [φ.map_zero_apply] using hlt.le

private lemma exists_space_equicont_on_Icc (φ : _root_.Flow ℝ X) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ a b : X, dist a b ≤ δ₀ → ∀ u : ℝ, |u| ≤ R → dist (φ u a) (φ u b) < η := by
  let K : Set (ℝ × X) := Set.Icc (-R) R ×ˢ Set.univ
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : ℝ × X ↦ φ p.1 p.2) K :=
    hKc.uniformContinuousOn_of_continuous (φ.continuous continuous_fst continuous_snd).continuousOn
  obtain ⟨r, hr, hrspec⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨r / 2, half_pos hr, fun a b hab u hu ↦ ?_⟩
  have hp : (u, a) ∈ K := ⟨abs_le.mp hu, Set.mem_univ a⟩
  have hq : (u, b) ∈ K := ⟨abs_le.mp hu, Set.mem_univ b⟩
  have hd : dist (u, a) (u, b) < r := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hab.trans_lt (half_lt_self hr)
  exact hrspec (u, a) hp (u, b) hq hd

/-- **Bowen--Walters reparametrization equivalence**: on a compact metric space $X$, if a
continuous flow $\varphi$ has no stationary points (`φ.stationarySet = ∅`), then Bowen--Walters
expansivity is equivalent to expansivity tested solely against strictly increasing homeomorphisms
$s \colon \mathbb{R} \simeq_{\mathrm{t}} \mathbb{R}$ fixing $0$. -/
theorem isExpansive_iff_homeomorph {φ : _root_.Flow ℝ X} (hns : φ.stationarySet = ∅) :
    IsExpansive φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, ∀ s : ℝ ≃ₜ ℝ, StrictMono s → s 0 = 0 →
          (∀ t : ℝ, dist (φ t x) (φ (s t) y) ≤ δ) → y ∈ intervalImage φ (-ε) ε x := by
  refine ⟨fun hexp ε hε ↦ ?_, fun hhomeo ↦ isExpansive_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hspec⟩ := isExpansive_iff.mp hexp ε hε
    exact ⟨δ, hδ, fun x y s _ hs0 hd ↦ hspec x y s s.continuous hs0 hd⟩
  · by_cases hne : Nonempty X
    · obtain ⟨δ, hδ, hspec⟩ := hhomeo ε hε
      obtain ⟨T₀, hT₀, hno⟩ := exists_nonreturn_bound_of_stationarySet_eq_empty hns
      obtain ⟨θ₀, hθ₀, hθ₀_cont⟩ := exists_time_continuity_bound φ (half_pos hδ)
      let θ : ℝ := min (T₀ / 6) (θ₀ / 4)
      have hθ : 0 < θ := lt_min (by positivity) (by positivity)
      have hθT : θ / 2 ≤ T₀ := by
        have : θ ≤ T₀ / 6 := min_le_left _ _
        linarith
      obtain ⟨μ, hμ, hsep⟩ := exists_short_time_sep hne hno (half_pos hθ) hθT
      obtain ⟨δ_eq, hδ_eq, heq⟩ := exists_space_equicont_on_Icc φ θ (by positivity : 0 < μ / 3)
      let δ₁ : ℝ := min (δ / 2) (min (μ / 3) δ_eq)
      have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) (lt_min (by positivity) hδ_eq)
      have hδ₁_half : δ₁ ≤ δ / 2 := min_le_left _ _
      have hδ₁_μ : δ₁ ≤ μ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ₁_eq : δ₁ ≤ δ_eq := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨δ₁, hδ₁, fun x y s hs hs0 hd ↦ ?_⟩
      have hdrift : ∀ t : ℝ, ∀ u : ℝ, |u| ≤ θ → |s (t + u) - s t - u| < θ / 2 :=
        fun t u hu ↦ reparam_step_drift_lt (half_pos hθ) hθT hμ hsep hδ₁_μ
          (fun a b hab ↦ heq a b (hab.trans hδ₁_eq)) hs hd t hu
      let b : ℤ → ℝ := fun n ↦ s ((n : ℝ) * θ)
      have hb0 : b 0 = 0 := by simp [b, hs0]
      have hb_step : ∀ n : ℤ, θ / 2 ≤ b (n + 1) - b n := by
        intro n
        have hstep := hdrift ((n : ℝ) * θ) θ (by rw [abs_of_pos hθ])
        have hcast : ((n + 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
        have hlt := (abs_lt.mp hstep).1
        dsimp [b]
        rw [hcast]
        linarith
      obtain ⟨sh, hsh_mono, hsh0, hsh_eq⟩ := exists_grid_homeomorph hθ (half_pos hθ) hb0 hb_step
      refine hspec x y sh hsh_mono hsh0 fun t ↦ ?_
      let n : ℤ := ⌊t / θ⌋
      have hnt : (n : ℝ) * θ ≤ t := (le_div_iff₀ hθ).mp (Int.floor_le (t / θ))
      have htn1 : t < ((n : ℝ) + 1) * θ := (div_lt_iff₀ hθ).mp (Int.lt_floor_add_one (t / θ))
      have hfrac0 : 0 ≤ t / θ - n := sub_nonneg.mpr (Int.floor_le (t / θ))
      have hfrac1 : t / θ - n ≤ 1 := by linarith [Int.lt_floor_add_one (t / θ)]
      have hb_diff : |b (n + 1) - b n| ≤ 3 * θ / 2 := by
        have hstep := hdrift ((n : ℝ) * θ) θ (by rw [abs_of_pos hθ])
        have hcast : ((n + 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
        dsimp [b]
        rw [hcast]
        exact abs_le.mpr ⟨by linarith [(abs_lt.mp hstep).1], by linarith [(abs_lt.mp hstep).2]⟩
      have hsh_bn : |sh t - b n| ≤ 3 * θ / 2 := by
        rw [hsh_eq t]
        simp only [unitPiecewiseLinear, show ⌊t / θ⌋ = n from rfl, add_sub_cancel_left, abs_mul,
          abs_of_nonneg hfrac0]
        nlinarith [abs_nonneg (b (n + 1) - b n)]
      have hs_bn : |s t - b n| ≤ 3 * θ / 2 := by
        let u : ℝ := t - (n : ℝ) * θ
        have hu_abs : |u| ≤ θ := abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
        have hstep := hdrift ((n : ℝ) * θ) u hu_abs
        have htu : (n : ℝ) * θ + u = t := by dsimp [u]; ring
        dsimp [b]
        rw [← htu]
        exact abs_le.mpr ⟨by linarith [(abs_lt.mp hstep).1, (abs_le.mp hu_abs).1],
          by linarith [(abs_lt.mp hstep).2, (abs_le.mp hu_abs).2]⟩
      have hdiff_s : |sh t - s t| ≤ 4 * θ := by
        have htri : |sh t - s t| ≤ |sh t - b n| + |s t - b n| := by
          have : sh t - s t = (sh t - b n) - (s t - b n) := by ring
          rw [this]
          exact abs_sub _ _
        linarith
      have hdiff_θ₀ : |sh t - s t| ≤ θ₀ := by
        have : θ ≤ θ₀ / 4 := min_le_right _ _
        linarith
      have hφ_shift : dist (φ (s t) y) (φ (sh t) y) ≤ δ / 2 := by
        have heq_φ : φ (sh t) y = φ (sh t - s t) (φ (s t) y) := by
          rw [← φ.map_add, sub_add_cancel]
        rw [heq_φ, dist_comm]
        exact hθ₀_cont (sh t - s t) hdiff_θ₀ (φ (s t) y)
      exact (dist_triangle (φ t x) (φ (s t) y) (φ (sh t) y)).trans
        (by linarith [hd t])
    · exact ⟨1, one_pos, fun x ↦ (hne ⟨x⟩).elim⟩

/-- **Oka's equivalence theorem**: on a compact metric space $X$, if a continuous flow $\varphi$
has no stationary points (`φ.stationarySet = ∅`), then Komuro $k^*$-expansivity and Bowen--Walters
expansivity are equivalent. -/
theorem isKStarExpansive_iff_isExpansive {φ : _root_.Flow ℝ X} (hns : φ.stationarySet = ∅) :
    IsKStarExpansive φ ↔ IsExpansive φ := by
  refine ⟨fun hk ↦ (isExpansive_iff_homeomorph hns).mpr fun ε₀ hε₀ ↦ ?_,
    IsExpansive.isKStarExpansive⟩
  by_cases hne : Nonempty X
  · obtain ⟨T₀, hT₀, hno⟩ := exists_nonreturn_bound_of_stationarySet_eq_empty hns
    let θ : ℝ := T₀ / 4
    have hθ : 0 < θ := by positivity
    let ε : ℝ := min ε₀ (θ / 2)
    have hε : 0 < ε := lt_min hε₀ (half_pos hθ)
    have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
    have hε_le_half : ε ≤ θ / 2 := min_le_right _ _
    obtain ⟨μ_ε, hμ_ε, hsep_ε⟩ :=
      exists_short_time_sep hne hno hε (by dsimp [θ] at hε_le_half; linarith)
    obtain ⟨μ_θ, hμ_θ, hsep_θ⟩ := exists_short_time_sep hne hno hθ (by dsimp [θ]; linarith)
    obtain ⟨δ_k, hδ_k, hk_spec⟩ := isKStarExpansive_iff.mp hk ε hε
    obtain ⟨δ_eq, hδ_eq, heq⟩ := exists_space_equicont_on_Icc φ θ (by positivity : 0 < μ_θ / 3)
    let δ : ℝ := min δ_k (min (μ_ε / 2) (min (μ_θ / 3) δ_eq))
    have hδ : 0 < δ := lt_min hδ_k (lt_min (half_pos hμ_ε) (lt_min (by positivity) hδ_eq))
    have hδ_k_le : δ ≤ δ_k := min_le_left _ _
    have hδ_lt_με : δ < μ_ε :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hμ_ε)
    have hδ_μθ : δ ≤ μ_θ / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_eq_le : δ ≤ δ_eq :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨δ, hδ, fun x y s hs_mono hs0 hd ↦ ?_⟩
    have hdrift : ∀ t : ℝ, ∀ u : ℝ, |u| ≤ θ → |s (t + u) - s t - u| < θ :=
      fun t u hu ↦ reparam_step_drift_lt hθ (by dsimp [θ]; linarith) hμ_θ hsep_θ hδ_μθ
        (fun a b hab ↦ heq a b (hab.trans hδ_eq_le)) s.continuous hd t hu
    have hprop_step : ∀ t : ℝ, ∀ u : ℝ, |u| ≤ θ →
        (∃ τ : ℝ, |τ| ≤ ε ∧ φ (s t) y = φ τ (φ t x)) →
        ∃ τ' : ℝ, |τ'| ≤ ε ∧ φ (s (t + u)) y = φ τ' (φ (t + u) x) := by
      rintro t u hu ⟨τ, hτ, hφt⟩
      let τ' : ℝ := (s (t + u) - s t - u) + τ
      have hφt' : φ (s (t + u)) y = φ τ' (φ (t + u) x) := by
        have hshift : s (t + u) = (s (t + u) - s t) + s t := by ring
        rw [hshift, φ.map_add, hφt, ← φ.map_add, ← φ.map_add, ← φ.map_add]
        congr 1
        dsimp [τ']
        ring
      have hτ'_T₀ : |τ'| ≤ T₀ := by
        have hdr := hdrift t u hu
        have htri : |τ'| ≤ |s (t + u) - s t - u| + |τ| := abs_add_le _ _
        dsimp [θ] at hdr hε_le_half
        linarith
      have hτ'_ε : |τ'| ≤ ε := by
        by_contra hgt
        push Not at hgt
        have hge : μ_ε ≤ dist (φ τ' (φ (t + u) x)) (φ (t + u) x) :=
          hsep_ε (φ (t + u) x) τ' hgt.le hτ'_T₀
        rw [← hφt', dist_comm] at hge
        exact absurd (hge.trans (hd (t + u))) (not_le_of_gt hδ_lt_με)
      exact ⟨τ', hτ'_ε, hφt'⟩
    obtain ⟨t₀, ht₀⟩ := hk_spec x y s hs_mono hs0 (fun t ↦ (hd t).trans hδ_k_le)
    rw [intervalImage_of_le φ (by linarith)] at ht₀
    obtain ⟨r₀, hr₀_Icc, hr₀_eq⟩ := ht₀
    dsimp only at hr₀_eq
    have hbase : ∃ τ : ℝ, |τ| ≤ ε ∧ φ (s t₀) y = φ τ (φ t₀ x) :=
      ⟨r₀ - t₀, abs_le.mpr ⟨by linarith [hr₀_Icc.1], by linarith [hr₀_Icc.2]⟩,
        by rw [← φ.map_add, sub_add_cancel, hr₀_eq]⟩
    let N : ℕ := ⌈|t₀| / θ⌉₊ + 1
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
    let u : ℝ := -t₀ / (N : ℝ)
    have hu_abs : |u| ≤ θ := by
      have hceil : |t₀| / θ ≤ (N : ℝ) :=
        (Nat.le_ceil (|t₀| / θ)).trans (by exact_mod_cast Nat.le_succ _)
      have ht₀N : |t₀| ≤ (N : ℝ) * θ := (div_le_iff₀ hθ).mp hceil
      rw [show |u| = |t₀| / (N : ℝ) by rw [abs_div, abs_neg, abs_of_pos hN_pos]]
      exact (div_le_iff₀ hN_pos).mpr (by linarith)
    have hind : ∀ k : ℕ, ∃ τ : ℝ, |τ| ≤ ε ∧
        φ (s (t₀ + (k : ℝ) * u)) y = φ τ (φ (t₀ + (k : ℝ) * u) x) := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        have hstep_eq : t₀ + ((k + 1 : ℕ) : ℝ) * u = (t₀ + (k : ℝ) * u) + u := by
          push_cast; ring
        rw [hstep_eq]
        exact hprop_step (t₀ + (k : ℝ) * u) u hu_abs ih
    obtain ⟨τ, hτ, hend⟩ := hind N
    have hNu : t₀ + (N : ℝ) * u = 0 := by
      dsimp [u]
      rw [mul_div_cancel₀ (-t₀) hN_pos.ne', add_neg_cancel]
    rw [hNu, hs0, φ.map_zero_apply, φ.map_zero_apply] at hend
    rw [intervalImage_of_le φ (by linarith)]
    exact ⟨τ, abs_le.mp (hτ.trans hε_le_ε₀), hend.symm⟩
  · exact ⟨1, one_pos, fun x ↦ (hne ⟨x⟩).elim⟩

end CompactMetric

section OkaOnSubset

variable {X : Type*} [MetricSpace X]

/-- **Oka's equivalence theorem on compact invariant nonsingular subsets**: if $\Lambda \subseteq X$
is compact, $\varphi$-invariant, and disjoint from `φ.stationarySet`, then Komuro
$k^*$-expansivity on $\Lambda$ is equivalent to Bowen--Walters expansivity on $\Lambda$. -/
theorem isKStarExpansiveOn_iff_isExpansiveOn {φ : _root_.Flow ℝ X} {Λ : Set X} (hΛc : IsCompact Λ)
    (hΛinv : IsInvariant φ Λ) (hΛns : Disjoint Λ φ.stationarySet) :
    IsKStarExpansiveOn φ Λ ↔ IsExpansiveOn φ Λ := by
  have : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛc
  have hns_sub : (φ.restrict hΛinv).stationarySet = ∅ := by
    ext ⟨x, hx⟩
    simp only [mem_stationarySet_iff, isStationaryPt_restrict_iff, mem_empty_iff_false, iff_false]
    exact fun hstat ↦ Set.disjoint_left.mp hΛns hx (φ.mem_stationarySet_iff.mpr hstat)
  rw [isKStarExpansiveOn_iff_restrict hΛinv, isExpansiveOn_iff_restrict hΛinv]
  exact isKStarExpansive_iff_isExpansive hns_sub

end OkaOnSubset

end ReparamAndOka

/-! ### 6. Bowen--Walters periodic-orbit finiteness and countability -/

section PeriodicFiniteness

variable {X : Type*} [MetricSpace X]

private lemma isOpen_stationarySet_of_isExpansive {φ : _root_.Flow ℝ X} (hexp : IsExpansive φ) :
    IsOpen φ.stationarySet := by
  obtain ⟨δ, hδ, hspec⟩ := isExpansive_iff.mp hexp 1 one_pos
  rw [Metric.isOpen_iff]
  intro p hp
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hp_stat : φ.IsStationaryPt p := φ.mem_stationarySet_iff.mp hp
  have hd : ∀ t : ℝ, dist (φ t p) (φ ((fun _ : ℝ ↦ (0 : ℝ)) t) y) ≤ δ := by
    intro t
    rw [hp_stat t, φ.map_zero_apply, dist_comm]
    exact (Metric.mem_ball.mp hy).le
  have hy_mem := hspec p y (fun _ ↦ 0) continuous_const rfl hd
  rw [intervalImage_stationaryPt hp_stat, mem_singleton_iff] at hy_mem
  exact hy_mem ▸ hp

private lemma isInvariant_compl_stationarySet (φ : _root_.Flow ℝ X) :
    IsInvariant φ (φ.stationarySet)ᶜ := by
  intro t x hx hstat
  apply hx
  have hback := φ.isInvariant_stationarySet (-t) hstat
  simpa using hback

variable [CompactSpace X]

/-- **Bowen--Walters periodic-orbit finiteness (nonsingular case)**: for a nonsingular expansive
flow $\varphi$ on a compact metric space $X$, there are only finitely many periodic orbits of
minimal period $\le T$ for each $T \in \mathbb{R}$. -/
theorem finite_periodicOrbits_of_minimalPeriod_le_of_stationarySet_eq_empty {φ : _root_.Flow ℝ X}
    (hns : φ.stationarySet = ∅) (hexp : IsExpansive φ) (T : ℝ) :
    {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ T ∧
      O = _root_.Flow.orbit φ x}.Finite := by
  let S : Set (Set X) :=
    {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ T ∧
      O = _root_.Flow.orbit φ x}
  by_cases hT : T ≤ 0
  · refine Set.Finite.subset Set.finite_empty fun O ⟨x, hxper, hxle, _⟩ ↦ ?_
    have hpos : 0 < φ.minimalPeriod x := (φ.isPeriodicPoint_iff_minimalPeriod_pos).mp hxper
    linarith
  push Not at hT
  by_contra hinf
  have hSinf : S.Infinite := hinf
  let emb : ℕ ↪ S := hSinf.natEmbedding
  have hmem : ∀ n : ℕ, ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ T ∧
      (emb n : Set X) = _root_.Flow.orbit φ x := fun n ↦ (emb n).2
  choose x hxper hxle hxorb using hmem
  have : Nonempty X := ⟨x 0⟩
  have hmove : ∀ z ∈ (Set.univ : Set X), ∃ s, φ s z ≠ z := by
    intro z _
    by_contra hstat
    push Not at hstat
    have hz : z ∈ φ.stationarySet := φ.mem_stationarySet_iff.mpr hstat
    rw [hns] at hz
    exact hz
  obtain ⟨τ₀, hτ₀, hτ₀_le⟩ := φ.exists_pos_period_le_of_isCompact isCompact_univ hmove
  let τ : ℕ → ℝ := fun n ↦ φ.minimalPeriod (x n)
  have hτ_pos : ∀ n : ℕ, 0 < τ n :=
    fun n ↦ (φ.isPeriodicPoint_iff_minimalPeriod_pos).mp (hxper n)
  have hτ_low : ∀ n : ℕ, τ₀ ≤ τ n :=
    fun n ↦ hτ₀_le (x n) (Set.mem_univ _) (τ n) (hτ_pos n) (φ.apply_minimalPeriod (x n))
  let Kseq : Set (X × ℝ) := Set.univ ×ˢ Set.Icc τ₀ T
  have hKseq : IsCompact Kseq := isCompact_univ.prod isCompact_Icc
  obtain ⟨⟨x_lim, τ_lim⟩, -, ψ, hψ_mono, hψ_lim⟩ :=
    hKseq.tendsto_subseq (x := fun n ↦ (x n, τ n)) fun n ↦ ⟨Set.mem_univ (x n), hτ_low n, hxle n⟩
  obtain ⟨δ, hδ, hexp_spec⟩ := isExpansive_iff.mp hexp 1 one_pos
  let Kflow : Set (ℝ × X) := Set.Icc 0 T ×ˢ Set.univ
  have huc : UniformContinuousOn (fun q : ℝ × X ↦ φ q.1 q.2) Kflow :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
      (φ.continuous continuous_fst continuous_snd).continuousOn
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  let r : ℝ := min (η / 2) (η * τ₀ / (4 * T))
  have hr : 0 < r := lt_min (half_pos hη) (by positivity)
  have hev := Metric.tendsto_atTop.mp hψ_lim r hr
  obtain ⟨N₀, hN₀⟩ := hev
  let i : ℕ := ψ N₀
  let j : ℕ := ψ (N₀ + 1)
  have hij : i ≠ j := (hψ_mono (Nat.lt_succ_self N₀)).ne
  have hdi : dist (x i, τ i) (x_lim, τ_lim) < r := hN₀ N₀ le_rfl
  have hdj : dist (x j, τ j) (x_lim, τ_lim) < r := hN₀ (N₀ + 1) (Nat.le_succ N₀)
  rw [Prod.dist_eq] at hdi hdj
  have hdist_x : dist (x i) (x j) < η := by
    have hxi : dist (x i) x_lim < r := (le_max_left _ _).trans_lt hdi
    have hxj : dist (x j) x_lim < r := (le_max_left _ _).trans_lt hdj
    have htri := dist_triangle_right (x i) (x j) x_lim
    have hrη : r ≤ η / 2 := min_le_left _ _
    linarith
  have hdist_τ : |τ i - τ j| < η * τ₀ / (2 * T) := by
    have hτi : |τ i - τ_lim| < r := by
      simpa only [Real.dist_eq] using (le_max_right _ _).trans_lt hdi
    have hτj : |τ j - τ_lim| < r := by
      simpa only [Real.dist_eq] using (le_max_right _ _).trans_lt hdj
    have htri : |τ i - τ j| ≤ |τ i - τ_lim| + |τ j - τ_lim| := by
      have : τ i - τ j = (τ i - τ_lim) - (τ j - τ_lim) := by ring
      rw [this]
      exact abs_sub _ _
    have hrτ : r ≤ η * τ₀ / (4 * T) := min_le_right _ _
    have htwo : 2 * (η * τ₀ / (4 * T)) = η * τ₀ / (2 * T) := by ring
    linarith
  let s : ℝ → ℝ := fun t ↦ (τ j / τ i) * t
  have hs_cont : Continuous s := continuous_const.mul continuous_id
  have hs0 : s 0 = 0 := mul_zero _
  let d : ℝ → ℝ := fun t ↦ dist (φ t (x i)) (φ (s t) (x j))
  have hd_per : Function.Periodic d (τ i) := by
    intro t
    have hs_per : s (t + τ i) = s t + τ j := by
      dsimp [s]
      rw [mul_add, div_mul_cancel₀ (τ j) (hτ_pos i).ne']
    dsimp [d, τ]
    rw [hs_per, φ.map_add, φ.map_add, φ.apply_minimalPeriod (x i), φ.apply_minimalPeriod (x j)]
  have hd_bound : ∀ t : ℝ, d t ≤ δ := by
    intro t
    let t' : ℝ := toIcoMod (hτ_pos i) 0 t
    have ht'_mem : t' ∈ Set.Ico 0 (0 + τ i) := toIcoMod_mem_Ico (hτ_pos i) 0 t
    have ht'0 : 0 ≤ t' := ht'_mem.1
    have ht'τ : t' ≤ τ i := by linarith [ht'_mem.2]
    have hd_eq : d t = d t' := by
      have hdecomp := toIcoMod_add_toIcoDiv_mul (hτ_pos i) 0 t
      conv_lhs => rw [← hdecomp]
      exact hd_per.int_mul (toIcoDiv (hτ_pos i) 0 t) t'
    rw [hd_eq]
    have hst'0 : 0 ≤ s t' := mul_nonneg (div_nonneg (hτ_pos j).le (hτ_pos i).le) ht'0
    have hst'T : s t' ≤ T := by
      have hle : (τ j / τ i) * t' ≤ (τ j / τ i) * τ i :=
        mul_le_mul_of_nonneg_left ht'τ (div_nonneg (hτ_pos j).le (hτ_pos i).le)
      rw [div_mul_cancel₀ (τ j) (hτ_pos i).ne'] at hle
      exact hle.trans (hxle j)
    have hqi : (t', x i) ∈ Kflow := ⟨⟨ht'0, ht'τ.trans (hxle i)⟩, Set.mem_univ _⟩
    have hqj : (s t', x j) ∈ Kflow := ⟨⟨hst'0, hst'T⟩, Set.mem_univ _⟩
    have htime_diff : |t' - s t'| < η := by
      have heq_t : t' - s t' = ((τ i - τ j) / τ i) * t' := by
        dsimp [s]
        field_simp [(hτ_pos i).ne']
      rw [heq_t, abs_mul, abs_div, abs_of_pos (hτ_pos i), abs_of_nonneg ht'0]
      have h1 : |τ i - τ j| / τ i ≤ |τ i - τ j| / τ₀ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hτ₀ (hτ_low i)
      have h2 : |τ i - τ j| / τ i * t' ≤ (|τ i - τ j| / τ₀) * T :=
        mul_le_mul h1 (ht'τ.trans (hxle i)) ht'0 (div_nonneg (abs_nonneg _) hτ₀.le)
      have h3 : (|τ i - τ j| / τ₀) * T < (η * τ₀ / (2 * T) / τ₀) * T :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hdist_τ hτ₀) hT
      have h4 : (η * τ₀ / (2 * T) / τ₀) * T = η / 2 := by
        field_simp [hτ₀.ne', hT.ne']
      linarith
    have hd_prod : dist (t', x i) (s t', x j) < η := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact max_lt htime_diff hdist_x
    exact (hη_spec (t', x i) hqi (s t', x j) hqj hd_prod).le
  have hxj_mem : x j ∈ _root_.Flow.orbit φ (x i) :=
    intervalImage_subset_orbit φ (-1) 1 (x i) (hexp_spec (x i) (x j) s hs_cont hs0 hd_bound)
  obtain ⟨u, hu⟩ := (_root_.Flow.mem_orbit_iff φ).mp hxj_mem
  have horb_eq : (emb j : Set X) = (emb i : Set X) := by
    rw [hxorb j, hxorb i, ← hu, φ.orbit_apply]
  exact hij (emb.injective (Subtype.ext horb_eq)).symm

/-- **Bowen--Walters periodic-orbit countability (nonsingular case)**: for a nonsingular expansive
flow $\varphi$ on a compact metric space $X$, the set of periodic orbits is countable. -/
theorem countable_periodicOrbits_of_stationarySet_eq_empty {φ : _root_.Flow ℝ X}
    (hns : φ.stationarySet = ∅) (hexp : IsExpansive φ) :
    {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ O = _root_.Flow.orbit φ x}.Countable := by
  have hsub : {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ O = _root_.Flow.orbit φ x} ⊆
      ⋃ n : ℕ, {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ (n : ℝ) ∧
        O = _root_.Flow.orbit φ x} := by
    rintro O ⟨x, hxper, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⌈φ.minimalPeriod x⌉₊, x, hxper, Nat.le_ceil _, rfl⟩
  exact (Set.countable_iUnion fun n : ℕ ↦
    (finite_periodicOrbits_of_minimalPeriod_le_of_stationarySet_eq_empty hns hexp
      (n : ℝ)).countable).mono hsub

/-- **Bowen--Walters periodic-orbit finiteness**: for any expansive flow $\varphi$ on a compact
metric space $X$ (allowing stationary points), there are only finitely many periodic orbits of
minimal period $\le T$ for each $T \in \mathbb{R}$. -/
theorem IsExpansive.finite_periodicOrbits_of_minimalPeriod_le {φ : _root_.Flow ℝ X}
    (hexp : IsExpansive φ) (T : ℝ) :
    {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ T ∧
      O = _root_.Flow.orbit φ x}.Finite := by
  let K : Set X := (φ.stationarySet)ᶜ
  have hKc : IsCompact K := (isOpen_stationarySet_of_isExpansive hexp).isClosed_compl.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hKinv : IsInvariant φ K := isInvariant_compl_stationarySet φ
  have hψ_ns : (φ.restrict hKinv).stationarySet = ∅ := by
    ext ⟨x, hx⟩
    simp only [mem_stationarySet_iff, isStationaryPt_restrict_iff, mem_empty_iff_false, iff_false]
    exact fun hstat ↦ hx (φ.mem_stationarySet_iff.mpr hstat)
  have hψ_exp : IsExpansive (φ.restrict hKinv) :=
    (isExpansiveOn_iff_restrict hKinv).mp (IsExpansiveOn.mono hexp (Set.subset_univ K))
  have hfin_K := finite_periodicOrbits_of_minimalPeriod_le_of_stationarySet_eq_empty hψ_ns hψ_exp T
  refine (hfin_K.image (fun O : Set K ↦ Subtype.val '' O)).subset ?_
  rintro O ⟨x, hxper, hxle, rfl⟩
  have hxK : x ∈ K := fun hstat ↦ hxper.1 (φ.mem_stationarySet_iff.mp hstat)
  let x' : K := ⟨x, hxK⟩
  have hx'_per : (φ.restrict hKinv).IsPeriodicPoint x' := by
    obtain ⟨hns_x, P, hP, hPx⟩ := hxper
    refine ⟨by rwa [isStationaryPt_restrict_iff], P, hP, Subtype.ext hPx⟩
  have hmin : (φ.restrict hKinv).minimalPeriod x' = φ.minimalPeriod x := by
    have hpos1 : 0 < (φ.restrict hKinv).minimalPeriod x' :=
      ((φ.restrict hKinv).isPeriodicPoint_iff_minimalPeriod_pos).mp hx'_per
    have hpos2 : 0 < φ.minimalPeriod x :=
      (φ.isPeriodicPoint_iff_minimalPeriod_pos).mp hxper
    have hfix1 : φ ((φ.restrict hKinv).minimalPeriod x') x = x :=
      congrArg Subtype.val ((φ.restrict hKinv).apply_minimalPeriod x')
    have hfix2 : (φ.restrict hKinv) (φ.minimalPeriod x) x' = x' :=
      Subtype.ext (φ.apply_minimalPeriod x)
    exact le_antisymm ((φ.restrict hKinv).minimalPeriod_le hfix2 hpos2)
      (φ.minimalPeriod_le hfix1 hpos1)
  have horb : Subtype.val '' _root_.Flow.orbit (φ.restrict hKinv) x' = _root_.Flow.orbit φ x := by
    ext y
    simp only [mem_image, _root_.Flow.mem_orbit_iff, Subtype.exists]
    refine ⟨fun ⟨z, _, ⟨t, htz⟩, hzy⟩ ↦ ⟨t, ?_⟩,
      fun ⟨t, hty⟩ ↦ ⟨φ t x, hKinv t hxK, ⟨t, Subtype.ext rfl⟩, hty⟩⟩
    exact (congrArg Subtype.val htz).trans hzy
  exact ⟨_root_.Flow.orbit (φ.restrict hKinv) x', ⟨x', hx'_per, hmin.le.trans hxle, rfl⟩, horb⟩

/-- **Bowen--Walters periodic-orbit countability**: for any expansive flow $\varphi$ on a compact
metric space $X$ (allowing stationary points), the set of periodic orbits is countable. -/
theorem IsExpansive.countable_periodicOrbits {φ : _root_.Flow ℝ X} (hexp : IsExpansive φ) :
    {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ O = _root_.Flow.orbit φ x}.Countable := by
  have hsub : {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ O = _root_.Flow.orbit φ x} ⊆
      ⋃ n : ℕ, {O : Set X | ∃ x : X, φ.IsPeriodicPoint x ∧ φ.minimalPeriod x ≤ (n : ℝ) ∧
        O = _root_.Flow.orbit φ x} := by
    rintro O ⟨x, hxper, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⌈φ.minimalPeriod x⌉₊, x, hxper, Nat.le_ceil _, rfl⟩
  exact (Set.countable_iUnion fun n : ℕ ↦
    (hexp.finite_periodicOrbits_of_minimalPeriod_le (n : ℝ)).countable).mono hsub

end PeriodicFiniteness

/-! ### 7. Concrete benchmark witnesses -/

section Witnesses

/-- On any pseudometric space $X$, the trivial identity flow `Flow.id ℝ X` is equicontinuous. -/
theorem isEquicontinuous_id (X : Type*) [PseudoMetricSpace X] :
    IsEquicontinuous (_root_.Flow.id ℝ X) :=
  fun ε hε ↦ ⟨ε, hε, fun _ _ hxy _ ↦ by simpa using hxy⟩

/-- On an infinite compact metric space $X$, the trivial flow `Flow.id ℝ X` is not
$k^*$-expansive. -/
theorem not_isKStarExpansive_id (X : Type*) [MetricSpace X] [CompactSpace X] [Infinite X] :
    ¬ IsKStarExpansive (_root_.Flow.id ℝ X) := by
  intro hk
  obtain ⟨δ, hδ, hspec⟩ := isKStarExpansive_iff.mp hk 1 one_pos
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.ball z (δ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hδ)⟩)
  have hmem : ∀ x : X, ∃ z : s, x ∈ Metric.ball z.1 (δ / 2) := by
    intro x
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨z, hzs⟩, hxz⟩
  choose f hf using hmem
  obtain ⟨x, y, hxy, hfxy⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hdist : dist x y ≤ δ := by
    have hx : dist x (f x).1 < δ / 2 := Metric.mem_ball.mp (hf x)
    have hy : dist y (f x).1 < δ / 2 := hfxy ▸ Metric.mem_ball.mp (hf y)
    have htri := dist_triangle_right x y (f x).1
    linarith
  obtain ⟨t₀, ht₀⟩ := hspec x y (Homeomorph.refl ℝ) strictMono_id rfl
    (fun _ ↦ by simpa using hdist)
  have hstat : (_root_.Flow.id ℝ X).IsStationaryPt x := fun _ ↦ rfl
  rw [intervalImage_stationaryPt hstat] at ht₀
  exact hxy (by simpa using ht₀.symm)

/-- On an infinite compact metric space $X$, the trivial flow `Flow.id ℝ X` is not expansive. -/
theorem not_isExpansive_id (X : Type*) [MetricSpace X] [CompactSpace X] [Infinite X] :
    ¬ IsExpansive (_root_.Flow.id ℝ X) :=
  fun hexp ↦ not_isKStarExpansive_id X hexp.isKStarExpansive

/-- Compactness is essential in `PaperLib.Flow.not_isExpansive_id`: on the discrete infinite metric
space `ℕ`, the trivial flow `Flow.id ℝ ℕ` is expansive. -/
theorem isExpansive_id_nat : IsExpansive (_root_.Flow.id ℝ ℕ) := by
  rw [isExpansive_iff]
  refine fun ε hε ↦ ⟨1 / 2, by positivity, fun x y s _ hs0 hd ↦ ?_⟩
  have h0 : dist x y ≤ 1 / 2 := by simpa [hs0] using hd 0
  have hxy : x = y := by
    by_contra hne
    have hge : (1 : ℝ) ≤ dist x y := by
      rw [Nat.dist_eq]
      have : 1 ≤ |(x : ℤ) - y| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast this
    linarith
  subst hxy
  exact self_mem_intervalImage_neg_self (_root_.Flow.id ℝ ℕ) hε.le x

/-- For every period $p \in \mathbb{R}$, the circle translation flow `AddCircle.translationFlow p`
is equicontinuous. -/
theorem isEquicontinuous_translationFlow (p : ℝ) :
    IsEquicontinuous (AddCircle.translationFlow p) :=
  fun ε hε ↦ ⟨ε, hε, fun x y hxy t ↦ by simpa [dist_add_right] using hxy⟩

/-- On the compact circle `AddCircle (1 : ℝ)`, the unit-speed translation flow
`AddCircle.translationFlow 1` is expansive (forming a single closed periodic orbit, hence jointly
witnessing compactness, empty stationary set, equicontinuity, and expansivity). -/
theorem isExpansive_translationFlow_one :
    IsExpansive (AddCircle.translationFlow (1 : ℝ)) := by
  rw [isExpansive_iff]
  intro ε hε
  refine ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by positivity), fun x y s _ hs0 hd ↦ ?_⟩
  have h0 : dist x y ≤ min (ε / 2) (1 / 4) := by simpa [hs0] using hd 0
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y - x)
  let r : ℝ := u - round u
  have hr_coe : (r : AddCircle (1 : ℝ)) = y - x := by
    have hround : (((round u : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [show ((round u : ℤ) : ℝ) = round u • (1 : ℝ) by simp, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero]
    rw [show (r : AddCircle (1 : ℝ)) =
      (u : AddCircle (1 : ℝ)) - ((round u : ℝ) : AddCircle (1 : ℝ))
      from AddCircle.coe_sub (1 : ℝ) u (round u), hround, sub_zero]
    exact hu
  have hr_abs : |r| ≤ ε := by
    have hnorm : ‖(u : AddCircle (1 : ℝ))‖ = |r| := UnitAddCircle.norm_eq (x := u)
    have hxy_norm : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
    have hle : |r| ≤ ε / 2 := by
      have : |r| = dist x y := hnorm.symm.trans ((congrArg norm hu).trans hxy_norm)
      linarith [h0.trans (min_le_left _ _)]
    linarith
  rw [intervalImage_of_le (AddCircle.translationFlow (1 : ℝ)) (by linarith)]
  refine ⟨r, abs_le.mp hr_abs, ?_⟩
  simp [hr_coe]

/-- The diagonal unit-speed translation flow on the compact $2$-torus
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
noncomputable def torusTranslationFlow :
    _root_.Flow ℝ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) where
  toFun t p := (AddCircle.translationFlow 1 t p.1, AddCircle.translationFlow 1 t p.2)
  cont' := ((AddCircle.translationFlow 1).continuous continuous_fst
    (continuous_fst.comp continuous_snd)).prodMk
    ((AddCircle.translationFlow 1).continuous continuous_fst
      (continuous_snd.comp continuous_snd))
  map_add' t₁ t₂ p := Prod.ext ((AddCircle.translationFlow 1).map_add t₁ t₂ p.1)
    ((AddCircle.translationFlow 1).map_add t₁ t₂ p.2)
  map_zero' p := Prod.ext ((AddCircle.translationFlow 1).map_zero_apply p.1)
    ((AddCircle.translationFlow 1).map_zero_apply p.2)

/-- Definitional equality for `PaperLib.Flow.torusTranslationFlow`. -/
lemma torusTranslationFlow_def (t : ℝ) (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    torusTranslationFlow t p =
      (AddCircle.translationFlow 1 t p.1, AddCircle.translationFlow 1 t p.2) := by rfl

@[simp, grind =]
lemma torusTranslationFlow_apply (t : ℝ) (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    torusTranslationFlow t p = (p.1 + (t : AddCircle (1 : ℝ)), p.2 + (t : AddCircle (1 : ℝ))) := by
  simp [torusTranslationFlow_def]

/-- The torus translation flow `PaperLib.Flow.torusTranslationFlow` has empty stationary set. -/
theorem stationarySet_torusTranslationFlow_eq_empty :
    torusTranslationFlow.stationarySet = ∅ := by
  ext p
  simp only [mem_stationarySet_iff, isStationaryPt_iff, mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1 / 2, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [torusTranslationFlow_apply, add_eq_left] at h1
  have hnorm : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = |(1 : ℝ)| / 2 :=
    AddCircle.norm_half_period_eq (1 : ℝ)
  rw [h1, norm_zero, abs_one] at hnorm
  norm_num at hnorm

/-- The torus translation flow `PaperLib.Flow.torusTranslationFlow` is equicontinuous. -/
theorem isEquicontinuous_torusTranslationFlow :
    IsEquicontinuous torusTranslationFlow := by
  refine fun ε hε ↦ ⟨ε, hε, fun p q hpq t ↦ ?_⟩
  simpa [Prod.dist_eq, dist_add_right] using hpq

/-- The nonsingular compact torus translation flow `PaperLib.Flow.torusTranslationFlow` is not
$k^*$-expansive. -/
theorem not_isKStarExpansive_torusTranslationFlow :
    ¬ IsKStarExpansive torusTranslationFlow := by
  intro hk
  obtain ⟨δ, hδ, hspec⟩ := isKStarExpansive_iff.mp hk 1 one_pos
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
  have hr_half : |r| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_pos hr_pos, abs_one]
    exact (min_le_right _ _).trans (by norm_num)
  have hr_norm : ‖(r : AddCircle (1 : ℝ))‖ = r := by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hr_half, abs_of_pos hr_pos]
  let p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := (0, 0)
  let q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := (0, (r : AddCircle (1 : ℝ)))
  have hd : ∀ t : ℝ, dist (torusTranslationFlow t p) (torusTranslationFlow t q) ≤ δ := by
    intro t
    have hdist : dist (torusTranslationFlow t p) (torusTranslationFlow t q) = r := by
      simp [p, q, Prod.dist_eq, hr_norm, hr_pos.le]
    exact hdist.le.trans ((min_le_left _ _).trans (half_lt_self hδ).le)
  obtain ⟨t₀, ht₀⟩ := hspec p q (Homeomorph.refl ℝ) strictMono_id rfl hd
  obtain ⟨u, -, hu⟩ := ht₀
  have h1 := congrArg Prod.fst hu
  have h2 := congrArg Prod.snd hu
  simp only [p, q, torusTranslationFlow_apply, zero_add, Homeomorph.refl_apply] at h1 h2
  rw [h1] at h2
  have hr0 : (r : AddCircle (1 : ℝ)) = 0 := by simpa using h2.symm
  rw [hr0, norm_zero] at hr_norm
  linarith

/-- The nonsingular compact torus translation flow `PaperLib.Flow.torusTranslationFlow` is not
expansive. -/
theorem not_isExpansive_torusTranslationFlow :
    ¬ IsExpansive torusTranslationFlow :=
  fun hexp ↦ not_isKStarExpansive_torusTranslationFlow hexp.isKStarExpansive

/-- Concrete inhabitation of `PaperLib.Flow.not_isExpansive_id` on the infinite compact metric
space `AddCircle (1 : ℝ)`. -/
theorem not_isExpansive_id_unitAddCircle :
    ¬ IsExpansive (_root_.Flow.id ℝ (AddCircle (1 : ℝ))) :=
  not_isExpansive_id (AddCircle (1 : ℝ))

end Witnesses

end PaperLib.Flow
