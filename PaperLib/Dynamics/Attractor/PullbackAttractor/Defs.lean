module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Non-Autonomous Processes, Invariant Families, and Pullback Attraction Concepts

This module develops the topological and metric definitions for continuous-time non-autonomous
dynamical processes $S(t, s) : D \to D$ ($s \le t$) on subsets $D \subseteq X$ of topological and
pseudometric spaces:
1. Continuous processes `PaperLib.Dynamics.IsProcessOn` and `PaperLib.Dynamics.IsProcess`,
   order-preserving processes `PaperLib.Dynamics.IsOrderPreservingProcessOn`, two-sided processes
   `PaperLib.Dynamics.IsTwoSidedProcessOn`, time reversal `PaperLib.Dynamics.reverseProcess`, and
   the autonomous flow bridge `PaperLib.Flow.toProcess`.
2. Time-varying invariant families `PaperLib.Dynamics.IsProcessInvariantOn` and complete
   two-sided orbits `PaperLib.Dynamics.IsCompleteOrbitOn`, together with singleton invariance
   equivalence and automatic continuity of complete orbits
   `PaperLib.Dynamics.IsProcessOn.continuous_of_isCompleteOrbitOn`.
3. Forwards and pullback attraction (global on bounded sets, compact, and local on open
   $\delta$-thickenings), pullback Lyapunov stability, asymptotic instability, and pullback
   repulsion in the asymmetric extended Hausdorff semidistance `Metric.hausdorffESemidist`,
   together with compact specializations, time-reversal dualities, singleton-orbit metric
   characterizations, and concrete linear exponential contraction/expansion witnesses on
   $\mathbb{R}$.

## Main declarations

- `PaperLib.Dynamics.IsProcessOn`, `PaperLib.Dynamics.IsProcess`,
  `PaperLib.Dynamics.IsOrderPreservingProcessOn`, `PaperLib.Dynamics.IsTwoSidedProcessOn`,
  `PaperLib.Dynamics.reverseProcess`, `PaperLib.Flow.toProcess`: continuous non-autonomous
  processes, order preservation, two-sided processes, time reversal, and flow bridge.
- `PaperLib.Dynamics.IsProcessInvariantOn`, `PaperLib.Dynamics.IsCompleteOrbitOn`,
  `PaperLib.Dynamics.isProcessInvariantOn_singleton_iff_isCompleteOrbitOn`,
  `PaperLib.Dynamics.IsProcessOn.continuous_of_isCompleteOrbitOn`: invariant families and complete
  orbits.
- `PaperLib.Dynamics.IsForwardsAttractingOn`, `PaperLib.Dynamics.IsCompactForwardsAttractingOn`,
  `PaperLib.Dynamics.IsLocallyForwardsAttractingOn`, `PaperLib.Dynamics.IsPullbackAttractingOn`,
  `PaperLib.Dynamics.IsCompactPullbackAttractingOn`,
  `PaperLib.Dynamics.IsLocallyPullbackAttractingOn`,
  `PaperLib.Dynamics.IsPullbackLyapunovStableOn`, `PaperLib.Dynamics.IsAsymptoticallyUnstableOn`,
  `PaperLib.Dynamics.IsPullbackRepellingOn`, `PaperLib.Dynamics.IsCompactPullbackRepellingOn`,
  `PaperLib.Dynamics.IsLocallyPullbackRepellingOn`: non-autonomous attraction, stability,
  instability, and repulsion predicates.
- `PaperLib.Dynamics.expLinearProcess`: linear exponential contraction/expansion benchmark process
  on $\mathbb{R}$ witnessing attraction, stability, repulsion, and asymptotic instability.

- `\label{def:pa-defs-process}` and `\label{prop:pa-defs-reversal-flow}`
  `PaperLib.Dynamics.IsProcessOn`, `PaperLib.Dynamics.IsProcess`,
  `PaperLib.Dynamics.IsOrderPreservingProcessOn`, `PaperLib.Dynamics.IsTwoSidedProcessOn`,
  `PaperLib.Dynamics.reverseProcess`, `PaperLib.Dynamics.reverseProcess_reverseProcess`,
  `PaperLib.Dynamics.IsTwoSidedProcessOn.isProcessOn`,
  `PaperLib.Dynamics.IsTwoSidedProcessOn.isTwoSidedProcessOn_reverseProcess`,
  `PaperLib.Dynamics.IsTwoSidedProcessOn.isProcessOn_reverseProcess`,
  `PaperLib.Flow.toProcess`, `PaperLib.Flow.isTwoSidedProcessOn_univ`, `PaperLib.Flow.isProcess`.
- `\label{def:pa-defs-invariance}` and `\label{prop:pa-defs-complete-orbit}`
  `PaperLib.Dynamics.IsProcessInvariantOn`, `PaperLib.Dynamics.IsCompleteOrbitOn`,
  `PaperLib.Dynamics.isProcessInvariantOn_singleton_iff_isCompleteOrbitOn`,
  `PaperLib.Dynamics.IsProcessOn.continuous_of_isCompleteOrbitOn`.
- `\label{def:pa-defs-attraction}` and `\label{prop:pa-defs-duality-singleton}`
  `PaperLib.Dynamics.IsForwardsAttractingOn`, `PaperLib.Dynamics.IsCompactForwardsAttractingOn`,
  `PaperLib.Dynamics.IsLocallyForwardsAttractingOn`, `PaperLib.Dynamics.IsPullbackAttractingOn`,
  `PaperLib.Dynamics.IsCompactPullbackAttractingOn`,
  `PaperLib.Dynamics.IsLocallyPullbackAttractingOn`,
  `PaperLib.Dynamics.IsPullbackLyapunovStableOn`, `PaperLib.Dynamics.IsAsymptoticallyUnstableOn`,
  `PaperLib.Dynamics.IsPullbackRepellingOn`, `PaperLib.Dynamics.IsCompactPullbackRepellingOn`,
  `PaperLib.Dynamics.IsLocallyPullbackRepellingOn`,
  `PaperLib.Dynamics.IsForwardsAttractingOn.isCompactForwardsAttractingOn`,
  `PaperLib.Dynamics.IsPullbackAttractingOn.isCompactPullbackAttractingOn`,
  `PaperLib.Dynamics.IsPullbackRepellingOn.isCompactPullbackRepellingOn`,
  `PaperLib.Dynamics.isPullbackAttractingOn_reverseProcess_iff`,
  `PaperLib.Dynamics.isCompactPullbackAttractingOn_reverseProcess_iff`,
  `PaperLib.Dynamics.isLocallyPullbackAttractingOn_reverseProcess_iff`,
  `PaperLib.Dynamics.isPullbackLyapunovStableOn_singleton_iff`,
  `PaperLib.Dynamics.isLocallyPullbackAttractingOn_singleton_iff`,
  `PaperLib.Dynamics.expLinearProcess`,
  `PaperLib.Dynamics.isPullbackAttractingOn_expLinearProcess`,
  `PaperLib.Dynamics.isPullbackLyapunovStableOn_expLinearProcess`,
  `PaperLib.Dynamics.isPullbackRepellingOn_expLinearProcess`,
  `PaperLib.Dynamics.isAsymptoticallyUnstableOn_expLinearProcess`.
-/

public section

open Set Filter Bornology
open scoped ENNReal

namespace PaperLib.Dynamics

/-! ### Non-autonomous processes, order preservation, and time reversal -/

section TopologicalProcess

variable {X : Type*} [TopologicalSpace X]

/-- A two-parameter map family $S : \mathbb{R} \to \mathbb{R} \to X \to X$ is a continuous
non-autonomous process on $D \subseteq X$ if $S(t, t)$ is the identity on $D$, $S(t, s)$ maps $D$
into $D$ for $s \le t$, the cocycle identity $S(t, \tau)(S(\tau, s)x) = S(t, s)x$ holds on $D$ for
$s \le \tau \le t$, and $(t, s, x) \mapsto S(t, s)x$ is continuous on
$\{(t, s, x) \mid s \le t \wedge x \in D\}$. -/
@[expose]
def IsProcessOn (S : ℝ → ℝ → X → X) (D : Set X) : Prop :=
  (∀ t, ∀ x ∈ D, S t t x = x) ∧
    (∀ t s, s ≤ t → Set.MapsTo (S t s) D D) ∧
    (∀ t τ s, s ≤ τ → τ ≤ t → ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
    ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.1 ≤ p.1 ∧ p.2.2 ∈ D}

lemma isProcessOn_def :
    IsProcessOn (X := X) = fun S D ↦
      (∀ t, ∀ x ∈ D, S t t x = x) ∧ (∀ t s, s ≤ t → Set.MapsTo (S t s) D D) ∧
        (∀ t τ s, s ≤ τ → τ ≤ t → ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
        ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.1 ≤ p.1 ∧ p.2.2 ∈ D} := rfl

@[grind =]
lemma isProcessOn_iff {S : ℝ → ℝ → X → X} {D : Set X} :
    IsProcessOn S D ↔
      (∀ t, ∀ x ∈ D, S t t x = x) ∧ (∀ t s, s ≤ t → Set.MapsTo (S t s) D D) ∧
        (∀ t τ s, s ≤ τ → τ ≤ t → ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
        ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.1 ≤ p.1 ∧ p.2.2 ∈ D} :=
  Iff.rfl

/-- For a process $S$ on $D$, $S(t, t)x = x$ for every $x \in D$. -/
lemma IsProcessOn.map_self {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) (t : ℝ) {x : X}
    (hx : x ∈ D) : S t t x = x := hS.1 t x hx

/-- For a process $S$ on $D$, $S(t, s)$ maps $D$ into $D$ whenever $s \le t$. -/
lemma IsProcessOn.mapsTo {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) {t s : ℝ}
    (hst : s ≤ t) : Set.MapsTo (S t s) D D := hS.2.1 t s hst

/-- For a process $S$ on $D$, $S(t, s)x \in D$ whenever $s \le t$ and $x \in D$. -/
lemma IsProcessOn.map_mem {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) {t s : ℝ}
    (hst : s ≤ t) {x : X} (hx : x ∈ D) : S t s x ∈ D := hS.mapsTo hst hx

/-- Cocycle composition law $S(t, \tau)(S(\tau, s)x) = S(t, s)x$ for $s \le \tau \le t$ and
$x \in D$. -/
lemma IsProcessOn.map_comp {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) {t τ s : ℝ}
    (hsτ : s ≤ τ) (hτt : τ ≤ t) {x : X} (hx : x ∈ D) : S t τ (S τ s x) = S t s x :=
  hS.2.2.1 t τ s hsτ hτt x hx

/-- Set-image cocycle law $S(t, \tau)(S(\tau, s)B) = S(t, s)B$ for $s \le \tau \le t$ and
$B \subseteq D$. -/
lemma IsProcessOn.image_comp {S : ℝ → ℝ → X → X} {D B : Set X} (hS : IsProcessOn S D) {t τ s : ℝ}
    (hsτ : s ≤ τ) (hτt : τ ≤ t) (hBD : B ⊆ D) : S t τ '' (S τ s '' B) = S t s '' B := by
  ext y; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hS.map_comp hsτ hτt (hBD hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨S τ s x, ⟨x, hx, rfl⟩, hS.map_comp hsτ hτt (hBD hx)⟩

/-- Joint continuity of $(t, s, x) \mapsto S(t, s)x$ on $\{(t, s, x) \mid s \le t \wedge x \in D\}$.
-/
lemma IsProcessOn.continuousOn {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) :
    ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.1 ≤ p.1 ∧ p.2.2 ∈ D} :=
  hS.2.2.2

/-- Spatial continuity of $S(t, s)$ on $D$ for fixed $s \le t$. -/
lemma IsProcessOn.continuousOn_map {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D) {t s : ℝ}
    (hst : s ≤ t) : ContinuousOn (S t s) D :=
  hS.continuousOn.comp (f := fun x ↦ (t, s, x)) (Continuous.continuousOn (by fun_prop))
    fun _ hx ↦ ⟨hst, hx⟩

/-- Joint continuity of $(s, x) \mapsto S(t, s)x$ on $\{(s, x) \mid s \le t \wedge x \in D\}$ for
fixed target time $t \in \mathbb{R}$. -/
lemma IsProcessOn.continuousOn_snd_Iic {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsProcessOn S D)
    (t : ℝ) : ContinuousOn (fun q : ℝ × X ↦ S t q.1 q.2) {q | q.1 ≤ t ∧ q.2 ∈ D} :=
  hS.continuousOn.comp (f := fun q : ℝ × X ↦ (t, q.1, q.2)) (Continuous.continuousOn (by fun_prop))
    fun _ hq ↦ ⟨hq.1, hq.2⟩

/-- A global continuous non-autonomous process on the entire space $X$, defined as
`IsProcessOn S Set.univ`. -/
@[expose]
def IsProcess (S : ℝ → ℝ → X → X) : Prop := IsProcessOn S Set.univ

lemma isProcess_def : IsProcess (X := X) = fun S ↦ IsProcessOn S Set.univ := rfl

@[simp, grind =]
lemma isProcess_iff {S : ℝ → ℝ → X → X} : IsProcess S ↔ IsProcessOn S Set.univ := Iff.rfl

/-- A two-parameter map family $S$ is a two-sided process on $D \subseteq X$ if $S(t, t)$ is the
identity on $D$, $S(t, s)$ maps $D$ into $D$ for all $t, s \in \mathbb{R}$, the unrestricted
cocycle identity $S(t, \tau)(S(\tau, s)x) = S(t, s)x$ holds on $D$ for all $t, \tau, s \in
\mathbb{R}$, and $(t, s, x) \mapsto S(t, s)x$ is continuous on $\mathbb{R} \times \mathbb{R} \times
D$. -/
@[expose]
def IsTwoSidedProcessOn (S : ℝ → ℝ → X → X) (D : Set X) : Prop :=
  (∀ t, ∀ x ∈ D, S t t x = x) ∧ (∀ t s, Set.MapsTo (S t s) D D) ∧
    (∀ t τ s, ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
    ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.2 ∈ D}

lemma isTwoSidedProcessOn_def :
    IsTwoSidedProcessOn (X := X) = fun S D ↦
      (∀ t, ∀ x ∈ D, S t t x = x) ∧ (∀ t s, Set.MapsTo (S t s) D D) ∧
        (∀ t τ s, ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
        ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.2 ∈ D} := rfl

@[grind =]
lemma isTwoSidedProcessOn_iff {S : ℝ → ℝ → X → X} {D : Set X} :
    IsTwoSidedProcessOn S D ↔
      (∀ t, ∀ x ∈ D, S t t x = x) ∧ (∀ t s, Set.MapsTo (S t s) D D) ∧
        (∀ t τ s, ∀ x ∈ D, S t τ (S τ s x) = S t s x) ∧
        ContinuousOn (fun p : ℝ × ℝ × X ↦ S p.1 p.2.1 p.2.2) {p | p.2.2 ∈ D} := Iff.rfl

/-- Every two-sided process on $D$ restricts to a forward process on $D$. -/
theorem IsTwoSidedProcessOn.isProcessOn {S : ℝ → ℝ → X → X} {D : Set X}
    (hS : IsTwoSidedProcessOn S D) : IsProcessOn S D :=
  ⟨hS.1, fun t s _ ↦ hS.2.1 t s, fun t τ s _ _ ↦ hS.2.2.1 t τ s,
    hS.2.2.2.mono fun _ hp ↦ hp.2⟩

end TopologicalProcess

section OrderPreservingProcess

variable {X : Type*} [TopologicalSpace X] [Preorder X]

/-- A family $S : \mathbb{R} \to \mathbb{R} \to X \to X$ is an order-preserving process on
$D \subseteq X$ if it is a process on $D$ and $S(t, s)$ is monotone on $D$ whenever $s \le t$. -/
@[expose]
def IsOrderPreservingProcessOn (S : ℝ → ℝ → X → X) (D : Set X) : Prop :=
  IsProcessOn S D ∧ ∀ t s, s ≤ t → ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ≤ y → S t s x ≤ S t s y

lemma isOrderPreservingProcessOn_def :
    IsOrderPreservingProcessOn (X := X) = fun S D ↦
      IsProcessOn S D ∧ ∀ t s, s ≤ t → ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ≤ y → S t s x ≤ S t s y := rfl

@[grind =]
lemma isOrderPreservingProcessOn_iff {S : ℝ → ℝ → X → X} {D : Set X} :
    IsOrderPreservingProcessOn S D ↔
      IsProcessOn S D ∧ ∀ t s, s ≤ t → ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ≤ y → S t s x ≤ S t s y :=
  Iff.rfl

/-- Projection from `PaperLib.Dynamics.IsOrderPreservingProcessOn` to
`PaperLib.Dynamics.IsProcessOn`. -/
lemma IsOrderPreservingProcessOn.isProcessOn {S : ℝ → ℝ → X → X} {D : Set X}
    (hS : IsOrderPreservingProcessOn S D) : IsProcessOn S D := hS.1

/-- Monotonicity of $S(t, s)$ on $D$ for $s \le t$ under
`PaperLib.Dynamics.IsOrderPreservingProcessOn`. -/
lemma IsOrderPreservingProcessOn.mono_map {S : ℝ → ℝ → X → X} {D : Set X}
    (hS : IsOrderPreservingProcessOn S D) {t s : ℝ} (hst : s ≤ t) {x y : X}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y) : S t s x ≤ S t s y := hS.2 t s hst hx hy hxy

end OrderPreservingProcess

section ReverseProcess

variable {X : Type*}

/-- The time-reversed family $S^{\mathrm{rev}}(t, s)x = S(-t, -s)x$ associated to a two-parameter
family $S : \mathbb{R} \to \mathbb{R} \to X \to X$. -/
@[expose]
def reverseProcess (S : ℝ → ℝ → X → X) (t s : ℝ) (x : X) : X := S (-t) (-s) x

lemma reverseProcess_def (S : ℝ → ℝ → X → X) : reverseProcess S = fun t s x ↦ S (-t) (-s) x := rfl

@[simp, grind =]
lemma reverseProcess_apply (S : ℝ → ℝ → X → X) (t s : ℝ) (x : X) :
    reverseProcess S t s x = S (-t) (-s) x := rfl

/-- Time reversal is an involution: $(S^{\mathrm{rev}})^{\mathrm{rev}} = S$. -/
@[simp, grind =]
lemma reverseProcess_reverseProcess (S : ℝ → ℝ → X → X) :
    reverseProcess (reverseProcess S) = S := by
  ext t s x; simp

private lemma reverseProcess_neg_neg (S : ℝ → ℝ → X → X) (t s : ℝ) :
    reverseProcess S (-t) (-s) = S t s := by
  ext x; simp

/-- If $S$ is a two-sided process on $D$, then `reverseProcess S` is a two-sided process on $D$. -/
theorem IsTwoSidedProcessOn.isTwoSidedProcessOn_reverseProcess [TopologicalSpace X]
    {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsTwoSidedProcessOn S D) :
    IsTwoSidedProcessOn (reverseProcess S) D :=
  ⟨fun t x hx ↦ hS.1 (-t) x hx, fun t s ↦ hS.2.1 (-t) (-s),
    fun t τ s x hx ↦ hS.2.2.1 (-t) (-τ) (-s) x hx,
    hS.2.2.2.comp (f := fun p : ℝ × ℝ × X ↦ (-p.1, -p.2.1, p.2.2))
      (Continuous.continuousOn (by fun_prop)) fun _ hp ↦ hp⟩

/-- If $S$ is a two-sided process on $D$, then `reverseProcess S` is a continuous process on $D$. -/
theorem IsTwoSidedProcessOn.isProcessOn_reverseProcess [TopologicalSpace X]
    {S : ℝ → ℝ → X → X} {D : Set X} (hS : IsTwoSidedProcessOn S D) :
    IsProcessOn (reverseProcess S) D :=
  hS.isTwoSidedProcessOn_reverseProcess.isProcessOn

end ReverseProcess

end PaperLib.Dynamics

namespace PaperLib.Flow

section ToProcess

variable {X : Type*} [TopologicalSpace X]

/-- The two-parameter process $(t, s, x) \mapsto \varphi(t - s, x)$ associated with an autonomous
flow $\varphi : \mathrm{Flow}\;\mathbb{R}\;X$. -/
@[expose]
def toProcess (φ : Flow ℝ X) (t s : ℝ) (x : X) : X := φ (t - s) x

lemma toProcess_def (φ : Flow ℝ X) : toProcess φ = fun t s x ↦ φ (t - s) x := rfl

@[simp, grind =]
lemma toProcess_apply (φ : Flow ℝ X) (t s : ℝ) (x : X) : toProcess φ t s x = φ (t - s) x := rfl

/-- For every autonomous flow $\varphi : \mathrm{Flow}\;\mathbb{R}\;X$, `toProcess φ` is a
two-sided process on `Set.univ`. -/
theorem isTwoSidedProcessOn_univ (φ : Flow ℝ X) :
    PaperLib.Dynamics.IsTwoSidedProcessOn (toProcess φ) Set.univ := by
  rw [PaperLib.Dynamics.isTwoSidedProcessOn_iff]
  refine ⟨fun t x _ ↦ by simp, fun _ _ ↦ mapsTo_univ _ _, fun t τ s x _ ↦ ?_, ?_⟩
  · simp only [toProcess_apply, ← φ.map_add, sub_add_sub_cancel]
  · exact (φ.continuous (by fun_prop) (by fun_prop)).continuousOn

/-- For every autonomous flow $\varphi : \mathrm{Flow}\;\mathbb{R}\;X$, `toProcess φ` is a global
continuous process on $X$. -/
theorem isProcess (φ : Flow ℝ X) : PaperLib.Dynamics.IsProcess (toProcess φ) :=
  (isTwoSidedProcessOn_univ φ).isProcessOn

end ToProcess

end PaperLib.Flow

namespace PaperLib.Dynamics

/-! ### Invariant families and complete orbits -/

section InvarianceAndOrbits

variable {X : Type*}

/-- A time-varying subset family $A : \mathbb{R} \to \mathcal{P}(X)$ is process-invariant on
$D \subseteq X$ under $S$ if $A(t) \subseteq D$ for all $t \in \mathbb{R}$ and
$S(t, s)(A(s)) = A(t)$ whenever $s \le t$. -/
@[expose]
def IsProcessInvariantOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, A t ⊆ D) ∧ ∀ t s, s ≤ t → S t s '' (A s) = A t

lemma isProcessInvariantOn_def :
    IsProcessInvariantOn (X := X) =
      fun S D A ↦ (∀ t, A t ⊆ D) ∧ ∀ t s, s ≤ t → S t s '' (A s) = A t := rfl

@[grind =]
lemma isProcessInvariantOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsProcessInvariantOn S D A ↔ (∀ t, A t ⊆ D) ∧ ∀ t s, s ≤ t → S t s '' (A s) = A t := Iff.rfl

/-- Every fiber of a family invariant on $D$ is contained in $D$. -/
lemma IsProcessInvariantOn.subset {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X}
    (h : IsProcessInvariantOn S D A) (t : ℝ) : A t ⊆ D := h.1 t

/-- Strict image invariance $S(t, s)(A(s)) = A(t)$ for $s \le t$. -/
lemma IsProcessInvariantOn.image_eq {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X}
    (h : IsProcessInvariantOn S D A) {t s : ℝ} (hst : s ≤ t) : S t s '' (A s) = A t := h.2 t s hst

/-- A curve $\gamma : \mathbb{R} \to X$ is a complete orbit on $D \subseteq X$ under $S$ if
$\gamma(t) \in D$ for all $t \in \mathbb{R}$ and $S(t, s)(\gamma(s)) = \gamma(t)$ whenever
$s \le t$. -/
@[expose]
def IsCompleteOrbitOn (S : ℝ → ℝ → X → X) (D : Set X) (γ : ℝ → X) : Prop :=
  (∀ t, γ t ∈ D) ∧ ∀ t s, s ≤ t → S t s (γ s) = γ t

lemma isCompleteOrbitOn_def :
    IsCompleteOrbitOn (X := X) =
      fun S D γ ↦ (∀ t, γ t ∈ D) ∧ ∀ t s, s ≤ t → S t s (γ s) = γ t := rfl

@[grind =]
lemma isCompleteOrbitOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsCompleteOrbitOn S D γ ↔ (∀ t, γ t ∈ D) ∧ ∀ t s, s ≤ t → S t s (γ s) = γ t := Iff.rfl

/-- Membership $\gamma(t) \in D$ of a complete orbit on $D$. -/
lemma IsCompleteOrbitOn.mem {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X}
    (h : IsCompleteOrbitOn S D γ) (t : ℝ) : γ t ∈ D := h.1 t

/-- Evolution identity $S(t, s)(\gamma(s)) = \gamma(t)$ for $s \le t$ along a complete orbit. -/
lemma IsCompleteOrbitOn.map_eq {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X}
    (h : IsCompleteOrbitOn S D γ) {t s : ℝ} (hst : s ≤ t) : S t s (γ s) = γ t := h.2 t s hst

/-- A singleton family $t \mapsto \{\gamma(t)\}$ is process-invariant on $D$ if and only if
$\gamma$ is a complete orbit on $D$. -/
theorem isProcessInvariantOn_singleton_iff_isCompleteOrbitOn {S : ℝ → ℝ → X → X} {D : Set X}
    {γ : ℝ → X} : IsProcessInvariantOn S D (fun t ↦ {γ t}) ↔ IsCompleteOrbitOn S D γ := by
  simp [isProcessInvariantOn_iff, isCompleteOrbitOn_iff]

/-- Every complete orbit $\gamma$ on $D$ defines a process-invariant singleton family
$t \mapsto \{\gamma(t)\}$ on $D$. -/
lemma IsCompleteOrbitOn.isProcessInvariantOn_singleton {S : ℝ → ℝ → X → X} {D : Set X}
    {γ : ℝ → X} (hγ : IsCompleteOrbitOn S D γ) : IsProcessInvariantOn S D (fun t ↦ {γ t}) :=
  isProcessInvariantOn_singleton_iff_isCompleteOrbitOn.mpr hγ

/-- Every complete orbit on $D$ of a continuous process $S$ on $D$ is continuous on $\mathbb{R}$. -/
theorem IsProcessOn.continuous_of_isCompleteOrbitOn [TopologicalSpace X] {S : ℝ → ℝ → X → X}
    {D : Set X} {γ : ℝ → X} (hS : IsProcessOn S D) (hγ : IsCompleteOrbitOn S D γ) :
    Continuous γ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ := t₀ - 1
  have h_cont : ContinuousOn (fun t ↦ S t T (γ T)) (Ici T) :=
    hS.continuousOn.comp (f := fun t : ℝ ↦ (t, T, γ T)) (Continuous.continuousOn (by fun_prop))
      fun _ ht ↦ ⟨ht, hγ.mem T⟩
  have h_eq : EqOn (fun t ↦ S t T (γ T)) γ (Ici T) := fun _ ht ↦ hγ.map_eq ht
  exact (h_cont.congr h_eq.symm).continuousAt (Ici_mem_nhds (by linarith))

end InvarianceAndOrbits

/-! ### Attraction, pullback Lyapunov stability, asymptotic instability, and repulsion -/

section MetricAttraction

variable {X : Type*} [PseudoMetricSpace X]

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is forwards attracting on $D$ under $S$ if every
fiber $A(t)$ is nonempty and $\lim_{t \to +\infty} d_H^{\mathrm{ext}}(S(t, s)B, A(t)) = 0$ for
every bounded subset $B \subseteq D$ and initial time $s \in \mathbb{R}$. -/
@[expose]
def IsForwardsAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧
    ∀ B, B ⊆ D → Bornology.IsBounded B →
      ∀ s : ℝ, Filter.Tendsto (fun t ↦ Metric.hausdorffESemidist (S t s '' B) (A t))
        Filter.atTop (nhds 0)

lemma isForwardsAttractingOn_def :
    IsForwardsAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B →
        ∀ s : ℝ, Filter.Tendsto (fun t ↦ Metric.hausdorffESemidist (S t s '' B) (A t))
          Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isForwardsAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsForwardsAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B →
        ∀ s : ℝ, Filter.Tendsto (fun t ↦ Metric.hausdorffESemidist (S t s '' B) (A t))
          Filter.atTop (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is compactly forwards attracting on $D$ under $S$
if every fiber $A(t)$ is nonempty and $\lim_{t \to +\infty} d_H^{\mathrm{ext}}(S(t, s)K, A(t)) = 0$
for every compact subset $K \subseteq D$ and initial time $s \in \mathbb{R}$. -/
@[expose]
def IsCompactForwardsAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ K, K ⊆ D → IsCompact K → ∀ s : ℝ,
    Filter.Tendsto (fun t ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0)

lemma isCompactForwardsAttractingOn_def :
    IsCompactForwardsAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ s : ℝ, Filter.Tendsto
        (fun t ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isCompactForwardsAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsCompactForwardsAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ s : ℝ, Filter.Tendsto
        (fun t ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is locally forwards attracting on $D$ under $S$
if every fiber $A(t)$ is nonempty and for every $s \in \mathbb{R}$ there exists $\delta > 0$ such
that $\lim_{t \to +\infty} d_H^{\mathrm{ext}}(S(t, s)(N_\delta(A(s)) \cap D), A(t)) = 0$. -/
@[expose]
def IsLocallyForwardsAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ s : ℝ, ∃ δ > 0, Filter.Tendsto
    (fun t ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
    Filter.atTop (nhds 0)

lemma isLocallyForwardsAttractingOn_def :
    IsLocallyForwardsAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ s : ℝ, ∃ δ > 0, Filter.Tendsto
        (fun t ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isLocallyForwardsAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsLocallyForwardsAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ s : ℝ, ∃ δ > 0, Filter.Tendsto
        (fun t ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atTop (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is pullback attracting on $D$ under $S$ if every
fiber $A(t)$ is nonempty and $\lim_{s \to -\infty} d_H^{\mathrm{ext}}(S(t, s)B, A(t)) = 0$ for
every bounded subset $B \subseteq D$ and target time $t \in \mathbb{R}$. -/
@[expose]
def IsPullbackAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ,
    Filter.Tendsto (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atBot (nhds 0)

lemma isPullbackAttractingOn_def :
    IsPullbackAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atBot (nhds 0) := rfl

@[grind =]
lemma isPullbackAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsPullbackAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atBot (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is compactly pullback attracting on $D$ under $S$
if every fiber $A(t)$ is nonempty and $\lim_{s \to -\infty} d_H^{\mathrm{ext}}(S(t, s)K, A(t)) = 0$
for every compact subset $K \subseteq D$ and target time $t \in \mathbb{R}$. -/
@[expose]
def IsCompactPullbackAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ,
    Filter.Tendsto (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atBot (nhds 0)

lemma isCompactPullbackAttractingOn_def :
    IsCompactPullbackAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atBot (nhds 0) := rfl

@[grind =]
lemma isCompactPullbackAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsCompactPullbackAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atBot (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is locally pullback attracting on $D$ under $S$
if every fiber $A(t)$ is nonempty and there exists a uniform radius $\delta > 0$ such that
$\lim_{s \to -\infty} d_H^{\mathrm{ext}}(S(t, s)(N_\delta(A(s)) \cap D), A(t)) = 0$ for every
$t \in \mathbb{R}$. -/
@[expose]
def IsLocallyPullbackAttractingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
    (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
    Filter.atBot (nhds 0)

lemma isLocallyPullbackAttractingOn_def :
    IsLocallyPullbackAttractingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atBot (nhds 0) := rfl

@[grind =]
lemma isLocallyPullbackAttractingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsLocallyPullbackAttractingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atBot (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is pullback Lyapunov stable on $D$ under $S$ if
every fiber $A(t)$ is nonempty and for every $t \in \mathbb{R}$ and $\varepsilon > 0$ there exists
$\delta > 0$ such that $d_H^{\mathrm{ext}}(S(t, s)(N_\delta(A(s)) \cap D), A(t)) \le \varepsilon$
for all $s \le t$. -/
@[expose]
def IsPullbackLyapunovStableOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧
    ∀ t : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t,
      Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t) ≤
        ENNReal.ofReal ε

lemma isPullbackLyapunovStableOn_def :
    IsPullbackLyapunovStableOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ t : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t,
        Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t) ≤
          ENNReal.ofReal ε := rfl

@[grind =]
lemma isPullbackLyapunovStableOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsPullbackLyapunovStableOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ t : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t,
        Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t) ≤
          ENNReal.ofReal ε := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is asymptotically unstable on $D$ under $S$ if
there exist $t_0 \in \mathbb{R}$ and $\varepsilon_0 > 0$ such that for all $\delta > 0$ and
$T \in \mathbb{R}$, some initial state $x_0 \in D$ at time $s \le \min(T, t_0)$ satisfies
$\mathrm{dist}^{\mathrm{ext}}(x_0, A(s)) < \delta$ and
$\mathrm{dist}^{\mathrm{ext}}(S(t_0, s)x_0, A(t_0)) \ge \varepsilon_0$. -/
@[expose]
def IsAsymptoticallyUnstableOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  ∃ t₀ : ℝ, ∃ ε₀ > 0, ∀ δ > 0, ∀ T : ℝ, ∃ s ≤ min T t₀, ∃ x₀ ∈ D,
    Metric.infEDist x₀ (A s) < ENNReal.ofReal δ ∧
      ENNReal.ofReal ε₀ ≤ Metric.infEDist (S t₀ s x₀) (A t₀)

lemma isAsymptoticallyUnstableOn_def :
    IsAsymptoticallyUnstableOn (X := X) = fun S D A ↦
      ∃ t₀ : ℝ, ∃ ε₀ > 0, ∀ δ > 0, ∀ T : ℝ, ∃ s ≤ min T t₀, ∃ x₀ ∈ D,
        Metric.infEDist x₀ (A s) < ENNReal.ofReal δ ∧
          ENNReal.ofReal ε₀ ≤ Metric.infEDist (S t₀ s x₀) (A t₀) := rfl

@[grind =]
lemma isAsymptoticallyUnstableOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsAsymptoticallyUnstableOn S D A ↔
      ∃ t₀ : ℝ, ∃ ε₀ > 0, ∀ δ > 0, ∀ T : ℝ, ∃ s ≤ min T t₀, ∃ x₀ ∈ D,
        Metric.infEDist x₀ (A s) < ENNReal.ofReal δ ∧
          ENNReal.ofReal ε₀ ≤ Metric.infEDist (S t₀ s x₀) (A t₀) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is pullback repelling on $D$ under $S$ if every
fiber $A(t)$ is nonempty and $\lim_{s \to +\infty} d_H^{\mathrm{ext}}(S(t, s)B, A(t)) = 0$ for
every bounded subset $B \subseteq D$ and time $t \in \mathbb{R}$. -/
@[expose]
def IsPullbackRepellingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ,
    Filter.Tendsto (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atTop (nhds 0)

lemma isPullbackRepellingOn_def :
    IsPullbackRepellingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isPullbackRepellingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsPullbackRepellingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ B, B ⊆ D → Bornology.IsBounded B → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (A t)) Filter.atTop (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is compactly pullback repelling on $D$ under $S$
if every fiber $A(t)$ is nonempty and $\lim_{s \to +\infty} d_H^{\mathrm{ext}}(S(t, s)K, A(t)) = 0$
for every compact subset $K \subseteq D$ and time $t \in \mathbb{R}$. -/
@[expose]
def IsCompactPullbackRepellingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ,
    Filter.Tendsto (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0)

lemma isCompactPullbackRepellingOn_def :
    IsCompactPullbackRepellingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isCompactPullbackRepellingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsCompactPullbackRepellingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∀ K, K ⊆ D → IsCompact K → ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' K) (A t)) Filter.atTop (nhds 0) := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is locally pullback repelling on $D$ under $S$ if
every fiber $A(t)$ is nonempty and there exists a uniform radius $\delta > 0$ such that
$\lim_{s \to +\infty} d_H^{\mathrm{ext}}(S(t, s)(N_\delta(A(s)) \cap D), A(t)) = 0$ for every
$t \in \mathbb{R}$. -/
@[expose]
def IsLocallyPullbackRepellingOn (S : ℝ → ℝ → X → X) (D : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty) ∧ ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
    (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
    Filter.atTop (nhds 0)

lemma isLocallyPullbackRepellingOn_def :
    IsLocallyPullbackRepellingOn (X := X) = fun S D A ↦ (∀ t, (A t).Nonempty) ∧
      ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atTop (nhds 0) := rfl

@[grind =]
lemma isLocallyPullbackRepellingOn_iff {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} :
    IsLocallyPullbackRepellingOn S D A ↔ (∀ t, (A t).Nonempty) ∧
      ∃ δ > 0, ∀ t : ℝ, Filter.Tendsto
        (fun s ↦ Metric.hausdorffESemidist (S t s '' (Metric.thickening δ (A s) ∩ D)) (A t))
        Filter.atTop (nhds 0) := Iff.rfl

/-! ### Compact specializations and time-reversal dualities -/

/-- Every forwards attracting family on $D$ is compactly forwards attracting on $D$. -/
theorem IsForwardsAttractingOn.isCompactForwardsAttractingOn {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} (h : IsForwardsAttractingOn S D A) :
    IsCompactForwardsAttractingOn S D A :=
  ⟨h.1, fun K hKD hK ↦ h.2 K hKD hK.isBounded⟩

/-- Every pullback attracting family on $D$ is compactly pullback attracting on $D$. -/
theorem IsPullbackAttractingOn.isCompactPullbackAttractingOn {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} (h : IsPullbackAttractingOn S D A) :
    IsCompactPullbackAttractingOn S D A :=
  ⟨h.1, fun K hKD hK ↦ h.2 K hKD hK.isBounded⟩

/-- Every pullback repelling family on $D$ is compactly pullback repelling on $D$. -/
theorem IsPullbackRepellingOn.isCompactPullbackRepellingOn {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} (h : IsPullbackRepellingOn S D A) :
    IsCompactPullbackRepellingOn S D A :=
  ⟨h.1, fun K hKD hK ↦ h.2 K hKD hK.isBounded⟩

/-- Pullback attraction of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to pullback
repulsion of $A$ under $S$. -/
theorem isPullbackAttractingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsPullbackAttractingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔ IsPullbackRepellingOn S D A := by
  refine ⟨fun ⟨hne, hattr⟩ ↦ ⟨fun t ↦ by simpa using hne (-t), fun B hBD hB t ↦ ?_⟩,
    fun ⟨hne, hrep⟩ ↦ ⟨fun t ↦ hne (-t),
      fun B hBD hB t ↦ (hrep B hBD hB (-t)).comp tendsto_neg_atBot_atTop⟩⟩
  exact ((hattr B hBD hB (-t)).comp tendsto_neg_atTop_atBot).congr fun s ↦ by
    simp only [Function.comp_apply, neg_neg, reverseProcess_neg_neg]

/-- Compact pullback attraction of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to
compact pullback repulsion of $A$ under $S$. -/
theorem isCompactPullbackAttractingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsCompactPullbackAttractingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔
      IsCompactPullbackRepellingOn S D A := by
  refine ⟨fun ⟨hne, hattr⟩ ↦ ⟨fun t ↦ by simpa using hne (-t), fun K hKD hK t ↦ ?_⟩,
    fun ⟨hne, hrep⟩ ↦ ⟨fun t ↦ hne (-t),
      fun K hKD hK t ↦ (hrep K hKD hK (-t)).comp tendsto_neg_atBot_atTop⟩⟩
  exact ((hattr K hKD hK (-t)).comp tendsto_neg_atTop_atBot).congr fun s ↦ by
    simp only [Function.comp_apply, neg_neg, reverseProcess_neg_neg]

/-- Local pullback attraction of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to
local pullback repulsion of $A$ under $S$. -/
theorem isLocallyPullbackAttractingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsLocallyPullbackAttractingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔
      IsLocallyPullbackRepellingOn S D A := by
  refine ⟨fun ⟨hne, δ, hδ, hattr⟩ ↦ ⟨fun t ↦ by simpa using hne (-t), δ, hδ, fun t ↦ ?_⟩,
    fun ⟨hne, δ, hδ, hrep⟩ ↦ ⟨fun t ↦ hne (-t), δ, hδ,
      fun t ↦ (hrep (-t)).comp tendsto_neg_atBot_atTop⟩⟩
  exact ((hattr (-t)).comp tendsto_neg_atTop_atBot).congr fun s ↦ by
    simp only [Function.comp_apply, neg_neg, reverseProcess_neg_neg]

/-- Pullback repulsion of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to pullback
attraction of $A$ under $S$. -/
theorem isPullbackRepellingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsPullbackRepellingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔ IsPullbackAttractingOn S D A := by
  rw [← isPullbackAttractingOn_reverseProcess_iff, reverseProcess_reverseProcess]; simp

/-- Compact pullback repulsion of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to
compact pullback attraction of $A$ under $S$. -/
theorem isCompactPullbackRepellingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsCompactPullbackRepellingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔
      IsCompactPullbackAttractingOn S D A := by
  rw [← isCompactPullbackAttractingOn_reverseProcess_iff, reverseProcess_reverseProcess]; simp

/-- Local pullback repulsion of $t \mapsto A(-t)$ under `reverseProcess S` is equivalent to
local pullback attraction of $A$ under $S$. -/
theorem isLocallyPullbackRepellingOn_reverseProcess_iff {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} :
    IsLocallyPullbackRepellingOn (reverseProcess S) D (fun t ↦ A (-t)) ↔
      IsLocallyPullbackAttractingOn S D A := by
  rw [← isLocallyPullbackAttractingOn_reverseProcess_iff, reverseProcess_reverseProcess]; simp

/-! ### Singleton-orbit metric characterizations in terms of `dist` -/

/-- For $\varepsilon \ge 0$, `Metric.hausdorffESemidist F {y} ≤ ENNReal.ofReal ε` holds if and only
if every $z \in F$ satisfies $\mathrm{dist}(z, y) \le \varepsilon$. -/
lemma hausdorffESemidist_singleton_right_le_ofReal_iff {F : Set X} {y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.hausdorffESemidist F {y} ≤ ENNReal.ofReal ε ↔ ∀ z ∈ F, dist z y ≤ ε := by
  rw [Metric.hausdorffESemidist_le_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [Metric.infEDist_singleton, edist_dist, ENNReal.ofReal_le_ofReal_iff hε]

/-- Along any filter $l$, `Metric.hausdorffESemidist (F i) {y i}` tends to $0$ if and only if for
every $\varepsilon > 0$, eventually every $z \in F(i)$ satisfies $\mathrm{dist}(z, y(i)) <
\varepsilon$. -/
theorem tendsto_hausdorffESemidist_singleton_right_iff {ι : Type*} {l : Filter ι} {F : ι → Set X}
    {y : ι → X} :
    Filter.Tendsto (fun i ↦ Metric.hausdorffESemidist (F i) {y i}) l (nhds 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ F i, dist z (y i) < ε := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    filter_upwards [h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))] with i hi
      z hz
    linarith [(hausdorffESemidist_singleton_right_le_ofReal_iff (half_pos hε).le).mp hi z hz]
  · intro h r hr
    by_cases htop : r = ⊤
    · simp [htop]
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
      filter_upwards [h r.toReal hr_pos] with i hi
      rw [← ENNReal.ofReal_toReal htop,
        hausdorffESemidist_singleton_right_le_ofReal_iff hr_pos.le]
      exact fun z hz ↦ (hi z hz).le

private lemma tendsto_thickening_inter_singleton_iff {l : Filter ℝ} {F : ℝ → X → X} {D : Set X}
    {c d : ℝ → X} {δ : ℝ} :
    Filter.Tendsto
        (fun i ↦ Metric.hausdorffESemidist (F i '' (Metric.thickening δ {c i} ∩ D)) {d i}) l
        (nhds 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ D, dist x (c i) < δ → dist (F i x) (d i) < ε := by
  simp only [Metric.thickening_singleton, tendsto_hausdorffESemidist_singleton_right_iff,
    mem_image, mem_inter_iff, Metric.mem_ball, forall_exists_index, and_imp]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_)
  aesop

/-- Metric characterization of `PaperLib.Dynamics.IsForwardsAttractingOn` for a singleton family
$t \mapsto \{\gamma(t)\}$. -/
theorem isForwardsAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsForwardsAttractingOn S D (fun t ↦ {γ t}) ↔
      ∀ B, B ⊆ D → Bornology.IsBounded B →
        ∀ s : ℝ, ∀ ε > 0, ∀ᶠ t in Filter.atTop, ∀ x ∈ B, dist (S t s x) (γ t) < ε := by
  simp only [isForwardsAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsCompactForwardsAttractingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isCompactForwardsAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsCompactForwardsAttractingOn S D (fun t ↦ {γ t}) ↔
      ∀ K, K ⊆ D → IsCompact K →
        ∀ s : ℝ, ∀ ε > 0, ∀ᶠ t in Filter.atTop, ∀ x ∈ K, dist (S t s x) (γ t) < ε := by
  simp only [isCompactForwardsAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsLocallyForwardsAttractingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isLocallyForwardsAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsLocallyForwardsAttractingOn S D (fun t ↦ {γ t}) ↔
      ∀ s : ℝ, ∃ δ > 0, ∀ ε > 0, ∀ᶠ t in Filter.atTop,
        ∀ x ∈ D, dist x (γ s) < δ → dist (S t s x) (γ t) < ε := by
  simp only [isLocallyForwardsAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_thickening_inter_singleton_iff (c := fun _ ↦ γ _) (d := γ)]

/-- Metric characterization of `PaperLib.Dynamics.IsPullbackAttractingOn` for a singleton family
$t \mapsto \{\gamma(t)\}$. -/
theorem isPullbackAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsPullbackAttractingOn S D (fun t ↦ {γ t}) ↔
      ∀ B, B ⊆ D → Bornology.IsBounded B →
        ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atBot, ∀ x ∈ B, dist (S t s x) (γ t) < ε := by
  simp only [isPullbackAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsCompactPullbackAttractingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isCompactPullbackAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsCompactPullbackAttractingOn S D (fun t ↦ {γ t}) ↔
      ∀ K, K ⊆ D → IsCompact K →
        ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atBot, ∀ x ∈ K, dist (S t s x) (γ t) < ε := by
  simp only [isCompactPullbackAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsLocallyPullbackAttractingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isLocallyPullbackAttractingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsLocallyPullbackAttractingOn S D (fun t ↦ {γ t}) ↔
      ∃ δ > 0, ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atBot,
        ∀ x ∈ D, dist x (γ s) < δ → dist (S t s x) (γ t) < ε := by
  simp only [isLocallyPullbackAttractingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_thickening_inter_singleton_iff (c := γ) (d := fun _ ↦ γ _)]

/-- Metric characterization of `PaperLib.Dynamics.IsPullbackLyapunovStableOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isPullbackLyapunovStableOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsPullbackLyapunovStableOn S D (fun t ↦ {γ t}) ↔
      ∀ t : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t, ∀ x ∈ D, dist x (γ s) < δ → dist (S t s x) (γ t) ≤ ε := by
  simp only [isPullbackLyapunovStableOn_iff, singleton_nonempty, implies_true, true_and,
    Metric.thickening_singleton]
  refine forall_congr' fun t ↦ forall₂_congr fun ε hε ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [hausdorffESemidist_singleton_right_le_ofReal_iff hε.le]
  simp only [mem_image, mem_inter_iff, Metric.mem_ball, forall_exists_index, and_imp]
  aesop

/-- Metric characterization of `PaperLib.Dynamics.IsAsymptoticallyUnstableOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isAsymptoticallyUnstableOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsAsymptoticallyUnstableOn S D (fun t ↦ {γ t}) ↔
      ∃ t₀ : ℝ, ∃ ε₀ > 0, ∀ δ > 0, ∀ T : ℝ, ∃ s ≤ min T t₀, ∃ x₀ ∈ D,
        dist x₀ (γ s) < δ ∧ ε₀ ≤ dist (S t₀ s x₀) (γ t₀) := by
  simp only [isAsymptoticallyUnstableOn_iff, Metric.infEDist_singleton, edist_dist]
  refine exists_congr fun t₀ ↦ exists_congr fun ε₀ ↦ and_congr_right fun _ ↦
    forall₂_congr fun δ hδ ↦ forall_congr' fun T ↦
      exists_congr fun s ↦ and_congr_right fun _ ↦
        exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hδ, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- Metric characterization of `PaperLib.Dynamics.IsPullbackRepellingOn` for a singleton family
$t \mapsto \{\gamma(t)\}$. -/
theorem isPullbackRepellingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsPullbackRepellingOn S D (fun t ↦ {γ t}) ↔
      ∀ B, B ⊆ D → Bornology.IsBounded B →
        ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ x ∈ B, dist (S t s x) (γ t) < ε := by
  simp only [isPullbackRepellingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsCompactPullbackRepellingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isCompactPullbackRepellingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsCompactPullbackRepellingOn S D (fun t ↦ {γ t}) ↔
      ∀ K, K ⊆ D → IsCompact K →
        ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ x ∈ K, dist (S t s x) (γ t) < ε := by
  simp only [isCompactPullbackRepellingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_hausdorffESemidist_singleton_right_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Metric characterization of `PaperLib.Dynamics.IsLocallyPullbackRepellingOn` for a singleton
family $t \mapsto \{\gamma(t)\}$. -/
theorem isLocallyPullbackRepellingOn_singleton_iff {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} :
    IsLocallyPullbackRepellingOn S D (fun t ↦ {γ t}) ↔
      ∃ δ > 0, ∀ t : ℝ, ∀ ε > 0, ∀ᶠ s in Filter.atTop,
        ∀ x ∈ D, dist x (γ s) < δ → dist (S t s x) (γ t) < ε := by
  simp only [isLocallyPullbackRepellingOn_iff, singleton_nonempty, implies_true, true_and,
    tendsto_thickening_inter_singleton_iff (c := γ) (d := fun _ ↦ γ _)]

end MetricAttraction

/-! ### Non-vacuity benchmark witnesses on `ℝ` -/

section LinearExponentialBenchmarks

/-- The scalar linear exponential process $S_\lambda(t, s)x = e^{-\lambda(t - s)}x$ with decay rate
$\lambda \in \mathbb{R}$. -/
@[expose]
noncomputable def expLinearProcess (rate t s x : ℝ) : ℝ :=
  Real.exp (-rate * (t - s)) * x

lemma expLinearProcess_def (rate : ℝ) :
    expLinearProcess rate = fun t s x ↦ Real.exp (-rate * (t - s)) * x := rfl

@[simp, grind =]
lemma expLinearProcess_apply (rate t s x : ℝ) :
    expLinearProcess rate t s x = Real.exp (-rate * (t - s)) * x := rfl

/-- Time reversal of `expLinearProcess rate` negates the decay rate. -/
@[simp, grind =]
lemma reverseProcess_expLinearProcess (rate : ℝ) :
    reverseProcess (expLinearProcess rate) = expLinearProcess (-rate) := by
  ext t s x
  simp only [reverseProcess_apply, expLinearProcess_apply]
  congr 2; ring

/-- For every $\lambda \in \mathbb{R}$, `expLinearProcess rate` is a two-sided process on
`Set.univ`. -/
theorem isTwoSidedProcessOn_expLinearProcess (rate : ℝ) :
    IsTwoSidedProcessOn (expLinearProcess rate) Set.univ := by
  refine ⟨fun t x _ ↦ by simp, fun _ _ ↦ mapsTo_univ _ _, fun t τ s x _ ↦ ?_, ?_⟩
  · simp only [expLinearProcess_apply, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · exact (Continuous.mul (Real.continuous_exp.comp (by fun_prop)) (by fun_prop)).continuousOn

/-- For every $\lambda \in \mathbb{R}$, `expLinearProcess rate` is an order-preserving process on
`Set.univ`. -/
theorem isOrderPreservingProcessOn_expLinearProcess (rate : ℝ) :
    IsOrderPreservingProcessOn (expLinearProcess rate) Set.univ :=
  ⟨(isTwoSidedProcessOn_expLinearProcess rate).isProcessOn,
    fun _ _ _ _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le⟩

/-- The zero trajectory $t \mapsto 0$ is a complete orbit of `expLinearProcess rate` on
`Set.univ`. -/
theorem isCompleteOrbitOn_zero_expLinearProcess (rate : ℝ) :
    IsCompleteOrbitOn (expLinearProcess rate) Set.univ (fun _ ↦ 0) :=
  ⟨fun _ ↦ trivial, fun _ _ _ ↦ by simp⟩

private lemma dist_expLinearProcess_zero_le (rate t s : ℝ) {x M : ℝ} (hxM : |x| ≤ M) :
    dist (expLinearProcess rate t s x) 0 ≤ M * Real.exp (-rate * (t - s)) := by
  rw [expLinearProcess_apply, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right hxM (Real.exp_pos _).le

/-- When $\lambda > 0$, `{0}` is globally forwards attracting on $\mathbb{R}$ under
`expLinearProcess rate`. -/
theorem isForwardsAttractingOn_expLinearProcess {rate : ℝ} (hrate : 0 < rate) :
    IsForwardsAttractingOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [isForwardsAttractingOn_singleton_iff]
  intro B _ hB s ε hε
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  have h_sub : Tendsto (fun t : ℝ ↦ -rate * (t - s)) atTop atBot := by
    have h_eq : (fun t : ℝ ↦ -rate * (t - s)) = fun t ↦ -(rate * t) + rate * s := by ext t; ring
    exact h_eq ▸ tendsto_atBot_add_const_right atTop (rate * s)
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hrate tendsto_id))
  have h_lim : Tendsto (fun t ↦ max R 0 * Real.exp (-rate * (t - s))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_sub)
  filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with t ht x hx
  exact (dist_expLinearProcess_zero_le rate t s
    ((by simpa [Real.dist_eq] using hR hx : |x| ≤ R).trans (le_max_left R 0))).trans_lt ht

/-- When $\lambda > 0$, `{0}` is globally pullback attracting on $\mathbb{R}$ under
`expLinearProcess rate`. -/
theorem isPullbackAttractingOn_expLinearProcess {rate : ℝ} (hrate : 0 < rate) :
    IsPullbackAttractingOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [isPullbackAttractingOn_singleton_iff]
  intro B _ hB t ε hε
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  have h_sub : Tendsto (fun s : ℝ ↦ -rate * (t - s)) atBot atBot := by
    have h_eq : (fun s : ℝ ↦ -rate * (t - s)) = fun s ↦ rate * s + (-rate * t) := by ext s; ring
    exact h_eq ▸ tendsto_atBot_add_const_right atBot (-rate * t)
      (Filter.Tendsto.const_mul_atBot hrate tendsto_id)
  have h_lim : Tendsto (fun s ↦ max R 0 * Real.exp (-rate * (t - s))) atBot (nhds 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_sub)
  filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with s hs x hx
  exact (dist_expLinearProcess_zero_le rate t s
    ((by simpa [Real.dist_eq] using hR hx : |x| ≤ R).trans (le_max_left R 0))).trans_lt hs

/-- When $\lambda > 0$, `{0}` is pullback Lyapunov stable on $\mathbb{R}$ under
`expLinearProcess rate`. -/
theorem isPullbackLyapunovStableOn_expLinearProcess {rate : ℝ} (hrate : 0 < rate) :
    IsPullbackLyapunovStableOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [isPullbackLyapunovStableOn_singleton_iff]
  refine fun t ε hε ↦ ⟨ε, hε, fun s hst x _ hx ↦ ?_⟩
  have hexp : Real.exp (-rate * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sub_nonneg.mpr hst))
  exact (dist_expLinearProcess_zero_le rate t s (by simpa [Real.dist_eq] using hx.le)).trans
    (by nlinarith)

/-- When $\lambda < 0$, `{0}` is globally pullback repelling on $\mathbb{R}$ under
`expLinearProcess rate`. -/
theorem isPullbackRepellingOn_expLinearProcess {rate : ℝ} (hrate : rate < 0) :
    IsPullbackRepellingOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [← isPullbackAttractingOn_reverseProcess_iff, reverseProcess_expLinearProcess]
  exact isPullbackAttractingOn_expLinearProcess (neg_pos.mpr hrate)

/-- When $\lambda < 0$, `{0}` is asymptotically unstable on $\mathbb{R}$ under
`expLinearProcess rate`. -/
theorem isAsymptoticallyUnstableOn_expLinearProcess {rate : ℝ} (hrate : rate < 0) :
    IsAsymptoticallyUnstableOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [isAsymptoticallyUnstableOn_singleton_iff]
  refine ⟨0, 1, zero_lt_one, fun δ hδ T ↦ ?_⟩
  have h_lim : Tendsto (fun s : ℝ ↦ Real.exp (-rate * s)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot (neg_pos.mpr hrate) tendsto_id)
  rcases ((eventually_le_atBot (min T 0)).and ((tendsto_order.mp h_lim).2 δ hδ)).exists with
    ⟨s, hs_le, hs_lt⟩
  refine ⟨s, hs_le, Real.exp (-rate * s), trivial, ?_, ?_⟩
  · simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hs_lt
  · have hprod : Real.exp (-rate * (0 - s)) * Real.exp (-rate * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [Real.dist_eq, sub_zero, expLinearProcess_apply, hprod, abs_one]

/-- Non-vacuity negation witness: when $\lambda > 0$, `{0}` is not pullback repelling on
$\mathbb{R}$ under `expLinearProcess rate`. -/
theorem not_isPullbackRepellingOn_expLinearProcess {rate : ℝ} (hrate : 0 < rate) :
    ¬ IsPullbackRepellingOn (expLinearProcess rate) Set.univ (fun _ ↦ {0}) := by
  rw [isPullbackRepellingOn_singleton_iff]
  intro h
  have hev := h {1} (subset_univ _) isCompact_singleton.isBounded 0 1 zero_lt_one
  rcases (hev.and (eventually_ge_atTop (0 : ℝ))).exists with ⟨s, hs_lt, hs0⟩
  have h1 : dist (expLinearProcess rate 0 s 1) 0 < 1 := hs_lt 1 rfl
  have hge : (1 : ℝ) ≤ dist (expLinearProcess rate 0 s 1) 0 := by
    simp only [expLinearProcess_apply, mul_one, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos _), Real.one_le_exp_iff]
    nlinarith
  linarith

end LinearExponentialBenchmarks

end PaperLib.Dynamics
