module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Topological Transitivity, Mixing, Sensitivity, and Torus Rotations

We formalize the classical hierarchy of topological recurrence and mixing properties for discrete
topological dynamical systems `(X, T)` under standard Lean axioms: open-set topological
transitivity, existence of a dense forward orbit, the Birkhoff transitivity theorem on
second-countable Baire spaces without isolated points, topological mixing, topological exactness,
sensitive dependence on initial conditions, and topological transitivity (without mixing or
sensitivity) of irrational rotations on `AddCircle p` and on finite-dimensional tori.

## Main definitions

* `PaperLib.Dynamics.IsTopologicallyTransitive`: every pair of nonempty open sets `U, V` admits
  `n ≥ 1` with `(T^[n] '' U) ∩ V` nonempty.
* `PaperLib.Dynamics.HasDenseForwardOrbit`: some point `x : X` has dense forward orbit
  `{T^[n] x | n : ℕ}`.
* `PaperLib.Dynamics.IsTopologicallyMixing`: every pair of nonempty open sets `U, V` admits `N`
  such that `(T^[n] '' U) ∩ V` is nonempty for all `n ≥ N`.
* `PaperLib.Dynamics.IsTopologicallyExact`: every nonempty open set `U` admits `n` with
  `T^[n] '' U = Set.univ`.
* `PaperLib.Dynamics.HasSensitiveDependence`: uniform orbit separation parameter `δ > 0` achieved
  arbitrarily close to every point.

## Main results

* `PaperLib.Dynamics.birkhoff_transitivity`: on a nonempty second-countable `T₁` Baire space
  without isolated points, a continuous map is topologically transitive if and only if it admits a
  dense forward orbit.
* `PaperLib.Dynamics.IsTopologicallyExact.isTopologicallyMixing` and
  `PaperLib.Dynamics.IsTopologicallyMixing.isTopologicallyTransitive`: exact implies mixing and
  mixing implies transitive.
* `PaperLib.Dynamics.not_hasSensitiveDependence_of_lipschitzWith_one` and
  `PaperLib.Dynamics.not_isTopologicallyMixing_of_isometry`: non-expansive maps are never
  sensitive, and isometries of spaces with three distinct points are never topologically mixing.
* `PaperLib.Dynamics.dense_forwardOrbit_of_dense_zsmul`: in a compact topological additive group,
  density of the two-sided subgroup `{z • g | z : ℤ}` implies density of every positive forward
  orbit `{x + (n + 1) • g | n : ℕ}`.
* `PaperLib.Dynamics.isTopologicallyTransitive_addCircle_add` and
  `PaperLib.Dynamics.isTopologicallyTransitive_torus_add`: irrational circle and rationally
  independent torus translations are topologically transitive.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982 (reprinted 2000), §1.4 and §5.4 (Theorem 5.8),
  ISBN 978-0-387-95152-2.
* M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press, 2002,
  §2.1–§2.3, ISBN 978-0-521-80841-5.
* C. Robinson, *Dynamical Systems: Stability, Symbolic Dynamics, and Chaos*, 2nd ed., CRC Press,
  1998, ISBN 978-0-8493-8495-0.

## Tags

topological dynamics, topological transitivity, Birkhoff transitivity theorem, topological mixing,
topological exactness, sensitivity, Kronecker theorem, circle rotation
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A transformation `T : X → X` is *topologically transitive* if for every pair of nonempty open
sets `U, V ⊆ X`, there exists `n ≥ 1` such that `(T^[n] '' U) ∩ V` is nonempty. -/
def IsTopologicallyTransitive (T : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ ((T^[n] '' U) ∩ V).Nonempty

/-- On an empty topological space, every transformation is vacuously topologically transitive. -/
@[simp]
theorem isTopologicallyTransitive_of_isEmpty [IsEmpty X] (T : X → X) :
    IsTopologicallyTransitive T :=
  fun _ _ _ ⟨x, _⟩ _ _ ↦ isEmptyElim x

/-- Explicit characterization of `IsTopologicallyTransitive`. -/
theorem isTopologicallyTransitive_iff {T : X → X} :
    IsTopologicallyTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ ((T^[n] '' U) ∩ V).Nonempty :=
  Iff.rfl

/-- A transformation `T : X → X` *has a dense forward orbit* if there exists a point `x : X` whose
nonnegative orbit `{T^[n] x | n : ℕ}` is dense in `X`. -/
def HasDenseForwardOrbit (T : X → X) : Prop :=
  ∃ x : X, Dense (range fun n : ℕ ↦ T^[n] x)

/-- Explicit characterization of `HasDenseForwardOrbit`. -/
theorem hasDenseForwardOrbit_iff {T : X → X} :
    HasDenseForwardOrbit T ↔ ∃ x : X, Dense (range fun n : ℕ ↦ T^[n] x) :=
  Iff.rfl

/-- A transformation `T : X → X` is *topologically mixing* if for every pair of nonempty open sets
`U, V ⊆ X`, there exists `N : ℕ` such that `(T^[n] '' U) ∩ V` is nonempty for all `n ≥ N`. -/
def IsTopologicallyMixing (T : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((T^[n] '' U) ∩ V).Nonempty

/-- Explicit characterization of `IsTopologicallyMixing`. -/
theorem isTopologicallyMixing_iff {T : X → X} :
    IsTopologicallyMixing T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((T^[n] '' U) ∩ V).Nonempty :=
  Iff.rfl

/-- A transformation `T : X → X` is *topologically exact* (or *locally eventually onto*) if every
nonempty open set `U ⊆ X` maps onto the entire space under some iterate `T^[n]`. -/
def IsTopologicallyExact (T : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, T^[n] '' U = univ

/-- Explicit characterization of `IsTopologicallyExact`. -/
theorem isTopologicallyExact_iff {T : X → X} :
    IsTopologicallyExact T ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, T^[n] '' U = univ :=
  Iff.rfl

/-- Every topologically mixing transformation is topologically transitive. -/
theorem IsTopologicallyMixing.isTopologicallyTransitive {T : X → X}
    (h : IsTopologicallyMixing T) : IsTopologicallyTransitive T := by
  intro U V hUo hUne hVo hVne
  obtain ⟨N, hN⟩ := h U V hUo hUne hVo hVne
  exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩

/-- Every surjective topologically exact transformation is topologically mixing. -/
theorem IsTopologicallyExact.isTopologicallyMixing {T : X → X} (h : IsTopologicallyExact T)
    (hsurj : Function.Surjective T) : IsTopologicallyMixing T := by
  intro U V hUo hUne _ hVne
  obtain ⟨N, hN⟩ := h U hUo hUne
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have himg : T^[N + k] '' U = univ := by
    rw [add_comm, Function.iterate_add, Set.image_comp, hN]
    exact Set.image_univ_of_surjective (hsurj.iterate k)
  rw [himg, univ_inter]
  exact hVne

/-- Under a topologically transitive map `T`, the forward orbit `⋃ n : ℕ, T^[n] '' U` of any
nonempty open set `U` is dense in `X`. -/
theorem IsTopologicallyTransitive.dense_iUnion_iterate {T : X → X}
    (hT : IsTopologicallyTransitive T) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    Dense (⋃ n : ℕ, T^[n] '' U) := by
  rw [dense_iff_inter_open]
  intro V hVo hVne
  obtain ⟨n, -, y, hyU, hyV⟩ := hT U V hUo hUne hVo hVne
  exact ⟨y, hyV, mem_iUnion.mpr ⟨n, hyU⟩⟩

/-- Under a topologically transitive homeomorphism `e : X ≃ₜ X`, the two-sided orbit
`⋃ n : ℤ, (e ^ n) '' U` of any nonempty open set `U` is open and dense in `X`. -/
theorem IsTopologicallyTransitive.isOpen_and_dense_iUnion_zpow {e : X ≃ₜ X}
    (he : IsTopologicallyTransitive e) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    IsOpen (⋃ n : ℤ, (⇑(e ^ n)) '' U) ∧ Dense (⋃ n : ℤ, (⇑(e ^ n)) '' U) := by
  refine ⟨isOpen_iUnion fun n ↦ (e ^ n).isOpenMap U hUo, ?_⟩
  refine (he.dense_iUnion_iterate hUo hUne).mono ?_
  intro y hy
  obtain ⟨n, hy⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨(n : ℤ), ?_⟩
  have hpow : ∀ m : ℕ, (⇑(e ^ m) : X → X) = (⇑e)^[m] := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      ext z
      rw [pow_succ', Homeomorph.mul_apply, Function.iterate_succ_apply', ih]
  rwa [zpow_natCast, hpow n]

/-- Topological transitivity passes to topological factors via any surjective continuous
semiconjugacy. -/
theorem IsTopologicallyTransitive.of_semiconj {T : X → X} {S : Y → Y} {φ : X → Y}
    (hφc : Continuous φ) (hφs : Function.Surjective φ) (hconj : Function.Semiconj φ T S)
    (hT : IsTopologicallyTransitive T) : IsTopologicallyTransitive S := by
  intro U V hUo hUne hVo hVne
  obtain ⟨y₁, hy₁⟩ := hUne
  obtain ⟨x₁, rfl⟩ := hφs y₁
  obtain ⟨y₂, hy₂⟩ := hVne
  obtain ⟨x₂, rfl⟩ := hφs y₂
  obtain ⟨n, hn, z, ⟨x, hxU, rfl⟩, hzV⟩ :=
    hT (φ ⁻¹' U) (φ ⁻¹' V) (hUo.preimage hφc) ⟨x₁, hy₁⟩ (hVo.preimage hφc) ⟨x₂, hy₂⟩
  refine ⟨n, hn, φ (T^[n] x), ⟨φ x, hxU, ?_⟩, hzV⟩
  exact (hconj.iterate_right n x).symm

/-- Dense forward orbits pass to topological factors via any surjective continuous
semiconjugacy. -/
theorem HasDenseForwardOrbit.of_semiconj {T : X → X} {S : Y → Y} {φ : X → Y}
    (hφc : Continuous φ) (hφs : Function.Surjective φ) (hconj : Function.Semiconj φ T S)
    (hT : HasDenseForwardOrbit T) : HasDenseForwardOrbit S := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨φ x, ?_⟩
  have hrange : (range fun n : ℕ ↦ S^[n] (φ x)) = φ '' range fun n : ℕ ↦ T^[n] x := by
    ext y
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨T^[n] x, ⟨n, rfl⟩, hconj.iterate_right n x⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hconj.iterate_right n x).symm⟩
  rw [hrange]
  exact hφs.denseRange.dense_image hφc hx

private lemma nonempty_diff_finset_of_not_isOpen_singleton [T1Space X]
    (hnoiso : ∀ x : X, ¬IsOpen ({x} : Set X)) {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty)
    (s : Finset X) : (V \ (s : Set X)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hVne
  | insert a s _ ih =>
    obtain ⟨y, hy⟩ := ih
    by_cases hya : y = a
    · subst hya
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hsing : V \ (s : Set X) = {y} := by
        ext z
        simp only [Set.mem_sdiff, mem_singleton_iff]
        refine ⟨fun hz ↦ ?_, fun hzy ↦ hzy ▸ hy⟩
        by_contra hzy
        have hz' : z ∈ V \ (↑(insert y s) : Set X) := by
          simp [Finset.coe_insert, hz.1, hz.2, hzy]
        rw [hempty] at hz'
        exact hz'
      have hop : IsOpen (V \ (s : Set X)) := hVo.sdiff s.finite_toSet.isClosed
      rw [hsing] at hop
      exact hnoiso y hop
    · exact ⟨y, hy.1, by simp [Finset.coe_insert, hy.2, hya]⟩

/-- In a `T₁` space without isolated points, any map with a dense forward orbit is topologically
transitive. -/
theorem HasDenseForwardOrbit.isTopologicallyTransitive [T1Space X]
    (hnoiso : ∀ x : X, ¬IsOpen ({x} : Set X)) {T : X → X} (hd : HasDenseForwardOrbit T) :
    IsTopologicallyTransitive T := by
  classical
  obtain ⟨p, hp⟩ := hd
  intro U V hUo hUne hVo hVne
  obtain ⟨_, hmU, m, rfl⟩ := (dense_iff_inter_open.mp hp) U hUo hUne
  let s : Finset X := (Finset.range (m + 1)).image fun k ↦ T^[k] p
  have hdiff_open : IsOpen (V \ (s : Set X)) := hVo.sdiff s.finite_toSet.isClosed
  have hdiff_ne : (V \ (s : Set X)).Nonempty :=
    nonempty_diff_finset_of_not_isOpen_singleton hnoiso hVo hVne s
  obtain ⟨_, ⟨hkV, hks⟩, k, rfl⟩ := (dense_iff_inter_open.mp hp) (V \ s) hdiff_open hdiff_ne
  have hmk : m < k := by
    by_contra hle
    have hlt : k < m + 1 := by omega
    exact hks (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩))
  refine ⟨k - m, by omega, T^[k] p, ⟨T^[m] p, hmU, ?_⟩, hkV⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmk.le]

/-- **Birkhoff transitivity theorem** (open-set to dense-orbit direction): on a nonempty
second-countable Baire space, every continuous topologically transitive map has a dense forward
orbit. -/
theorem IsTopologicallyTransitive.hasDenseForwardOrbit [SecondCountableTopology X] [BaireSpace X]
    [Nonempty X] {T : X → X} (hTc : Continuous T) (htr : IsTopologicallyTransitive T) :
    HasDenseForwardOrbit T := by
  let B := TopologicalSpace.countableBasis X
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis X
  let B' : Set (Set X) := {V ∈ B | V.Nonempty}
  have : Countable B' := (hBc.mono (sep_subset _ _)).to_subtype
  let G : B' → Set X := fun V ↦ ⋃ n : ℕ, T^[n + 1] ⁻¹' V.1
  have hGo : ∀ V : B', IsOpen (G V) := fun V ↦
    isOpen_iUnion fun n ↦ (hB.isOpen V.2.1).preimage (hTc.iterate (n + 1))
  have hGd : ∀ V : B', Dense (G V) := by
    intro V
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨n, hn, _, ⟨x, hxU, rfl⟩, hxV⟩ :=
      htr U V.1 hUo hUne (hB.isOpen V.2.1) V.2.2
    refine ⟨x, hxU, mem_iUnion.mpr ⟨n - 1, ?_⟩⟩
    simpa only [mem_preimage, Nat.sub_add_cancel hn] using hxV
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hGo hGd).nonempty
  refine ⟨x, dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_⟩
  obtain ⟨w, hw⟩ := hWne
  obtain ⟨V, hVB, hwV, hVW⟩ := hB.exists_subset_of_mem_open hw hWo
  have hxG : x ∈ G ⟨V, hVB, ⟨w, hwV⟩⟩ := mem_iInter.mp hx ⟨V, hVB, ⟨w, hwV⟩⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hxG
  exact ⟨T^[n + 1] x, hVW hxn, mem_range_self (n + 1)⟩

/-- **Birkhoff transitivity theorem**: on a nonempty second-countable `T₁` Baire space without
isolated points, a continuous map is topologically transitive if and only if it admits a dense
forward orbit. -/
theorem birkhoff_transitivity [T1Space X] [SecondCountableTopology X] [BaireSpace X] [Nonempty X]
    (hnoiso : ∀ x : X, ¬IsOpen ({x} : Set X)) {T : X → X} (hTc : Continuous T) :
    IsTopologicallyTransitive T ↔ HasDenseForwardOrbit T :=
  ⟨fun h ↦ h.hasDenseForwardOrbit hTc, fun h ↦ h.isTopologicallyTransitive hnoiso⟩

end General

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A map `T : X → X` on a pseudometric space has *sensitive dependence on initial conditions* if
there exists a sensitivity constant `δ > 0` such that every ball around every point `x : X`
contains a point `y` with `δ ≤ dist (T^[n] x) (T^[n] y)` for some `n : ℕ`. -/
def HasSensitiveDependence (T : X → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ Metric.ball x ε, ∃ n : ℕ, δ ≤ dist (T^[n] x) (T^[n] y)

/-- Explicit characterization of `HasSensitiveDependence`. -/
theorem hasSensitiveDependence_iff {T : X → X} :
    HasSensitiveDependence T ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ Metric.ball x ε, ∃ n : ℕ, δ ≤ dist (T^[n] x) (T^[n] y) :=
  Iff.rfl

/-- A non-expansive (`1`-Lipschitz) transformation on a nonempty pseudometric space never has
sensitive dependence on initial conditions. -/
theorem not_hasSensitiveDependence_of_lipschitzWith_one [Nonempty X] {T : X → X}
    (hL : LipschitzWith 1 T) : ¬HasSensitiveDependence T := by
  rintro ⟨δ, hδ, hsens⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, n, hdist⟩ := hsens x (δ / 2) (half_pos hδ)
  have hiter : dist (T^[n] x) (T^[n] y) ≤ dist x y := by
    simpa using (hL.iterate n).dist_le_mul x y
  have hlt : dist x y < δ / 2 := Metric.mem_ball'.mp hy
  linarith

/-- An isometry on a metric space containing at least two distinct points is never topologically
mixing: the image of a sufficiently small open ball cannot simultaneously meet open balls around
two separated targets. -/
theorem not_isTopologicallyMixing_of_isometry {Y : Type*} [MetricSpace Y] {T : Y → Y}
    (hT : Isometry T) (hsep : ∃ y₁ y₂ : Y, y₁ ≠ y₂) : ¬IsTopologicallyMixing T := by
  obtain ⟨y₁, y₂, hy⟩ := hsep
  intro hmix
  set r : ℝ := dist y₁ y₂ / 4
  have hr : 0 < r := by positivity [dist_pos.mpr hy]
  obtain ⟨N₁, hN₁⟩ := hmix (Metric.ball y₁ r) (Metric.ball y₁ r)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  obtain ⟨N₂, hN₂⟩ := hmix (Metric.ball y₁ r) (Metric.ball y₂ r)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  let N := max N₁ N₂
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hv₁⟩ := hN₁ N (le_max_left N₁ N₂)
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hv₂⟩ := hN₂ N (le_max_right N₁ N₂)
  have hiso : dist (T^[N] u₁) (T^[N] u₂) = dist u₁ u₂ := by
    induction N with
    | zero => rfl
    | succ k ih => simpa only [Function.iterate_succ_apply', hT.dist_eq] using ih
  have hu : dist u₁ u₂ < 2 * r := by
    calc dist u₁ u₂ ≤ dist u₁ y₁ + dist y₁ u₂ := dist_triangle u₁ y₁ u₂
      _ < r + r := add_lt_add (Metric.mem_ball.mp hu₁) (Metric.mem_ball'.mp hu₂)
      _ = 2 * r := by ring
  have hd : dist y₁ y₂ < 4 * r := by
    calc dist y₁ y₂ ≤ dist y₁ (T^[N] u₁) + dist (T^[N] u₂) y₂ + dist (T^[N] u₁) (T^[N] u₂) := by
          linarith [dist_triangle y₁ (T^[N] u₁) y₂, dist_triangle (T^[N] u₁) (T^[N] u₂) y₂]
      _ < r + r + 2 * r := by
          rw [hiso]
          linarith [Metric.mem_ball'.mp hv₁, Metric.mem_ball.mp hv₂]
      _ = 4 * r := by ring
  have h4r : 4 * r = dist y₁ y₂ := by simp [r]; ring
  linarith

/-- On any nontrivial metric space, no isometry is topologically mixing. -/
theorem not_isTopologicallyMixing_of_isometry_nontrivial {Y : Type*} [MetricSpace Y] [Nontrivial Y]
    {T : Y → Y} (hT : Isometry T) : ¬IsTopologicallyMixing T :=
  not_isTopologicallyMixing_of_isometry hT (exists_pair_ne Y)

end Metric

section CompactGroupRotation

/-- In a compact topological additive group `G`, the closure of the positive semigroup
`{(n + 1) • g | n : ℕ}` generated by any element `g : G` coincides with the closure of the full
cyclic subgroup `{z • g | z : ℤ}`. -/
theorem closure_pos_nsmul_eq_closure_zsmul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (g : G) :
    closure (range fun n : ℕ ↦ (n + 1) • g) = closure (range fun z : ℤ ↦ z • g) := by
  let S : Set G := closure (range fun n : ℕ ↦ (n + 1) • g)
  refine Subset.antisymm (closure_mono ?_) (isClosed_closure.closure_subset_iff.mpr ?_)
  · rintro _ ⟨n, rfl⟩
    exact ⟨((n + 1 : ℕ) : ℤ), natCast_zsmul g (n + 1)⟩
  -- Step 1: Show `-g ∈ S` by compactness and pigeonhole on even multiples `(2 * m) • g`.
  have hneg : -g ∈ S := by
    rw [mem_closure_iff]
    intro W hWo hWg
    have hU : {u : G | -g + u ∈ W} ∈ 𝓝 (0 : G) :=
      (hWo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hWg)
    obtain ⟨V, hVo, h0V, hVV⟩ : ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧
        ∀ a ∈ V, ∀ b ∈ V, -g + (a - b) ∈ W := by
      have hsub : Continuous fun p : G × G ↦ p.1 - p.2 := continuous_fst.sub continuous_snd
      have hmem : ((0 : G), (0 : G)) ∈ (fun p : G × G ↦ p.1 - p.2) ⁻¹' {u : G | -g + u ∈ W} := by
        simpa using hWg
      obtain ⟨V₁, V₂, hV₁, hV₂, h0₁, h0₂, hsub'⟩ :=
        isOpen_prod_iff.mp ((hWo.preimage (continuous_const.add continuous_id)).preimage hsub)
          0 0 hmem
      refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h0₁, h0₂⟩, fun a ha b hb ↦ ?_⟩
      exact hsub' (mk_mem_prod ha.1 hb.2)
    obtain ⟨F, hcover⟩ := isCompact_univ.elim_finite_subcover (fun x : G ↦ (x + ·) ⁻¹' V)
      (fun x ↦ hVo.preimage (continuous_const.add continuous_id))
      (fun x _ ↦ mem_iUnion.mpr ⟨-x, by simpa using h0V⟩)
    have hchoice : ∀ m : ℕ, ∃ x : F, x.1 + (2 * m) • g ∈ V := fun m ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover (mem_univ ((2 * m) • g)))
      obtain ⟨hxF, hxV⟩ := mem_iUnion.mp hx
      exact ⟨⟨x, hxF⟩, hxV⟩
    choose f hf using hchoice
    have : Finite F := F.finite_toSet
    obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hwin : -g + ((2 * j) • g - (2 * i) • g) ∈ W := by
      have hdiff : (f j : G) + (2 * j) • g - ((f j : G) + (2 * i) • g) =
          (2 * j) • g - (2 * i) • g := add_sub_add_left_eq_sub _ _ _
      rw [← hdiff]
      exact hVV _ (hf j) _ (hfeq ▸ hf i)
    let k : ℕ := 2 * (j - i) - 2
    have hcalc : -g + ((2 * j) • g - (2 * i) • g) = (k + 1) • g := by
      have hsub_nsmul : (2 * j) • g - (2 * i) • g = (2 * (j - i)) • g := by
        have h2 : 2 * j = 2 * (j - i) + 2 * i := by omega
        rw [h2, add_nsmul, add_sub_cancel_right]
      have hk2 : 2 * (j - i) = (k + 1) + 1 := by omega
      rw [hsub_nsmul, hk2, succ_nsmul', ← add_assoc, neg_add_cancel, zero_add]
    exact ⟨(k + 1) • g, by rwa [← hcalc], mem_range_self k⟩
  -- Step 2: Show `S` is closed under addition.
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    intro a ha b hb
    have h1 : ∀ n : ℕ, ∀ y ∈ S, (n + 1) • g + y ∈ S := by
      intro n y hy
      have hsub1 : range (fun m : ℕ ↦ (m + 1) • g) ⊆ {z : G | (n + 1) • g + z ∈ S} := by
        rintro _ ⟨m, rfl⟩
        refine subset_closure ⟨n + 1 + m, ?_⟩
        dsimp only
        rw [show n + 1 + m + 1 = (n + 1) + (m + 1) by omega, add_nsmul]
      have hcl1 : IsClosed {z : G | (n + 1) • g + z ∈ S} :=
        isClosed_closure.preimage (continuous_const.add continuous_id)
      exact (hcl1.closure_subset_iff.mpr hsub1) hy
    have hsub2 : range (fun n : ℕ ↦ (n + 1) • g) ⊆ {z : G | z + b ∈ S} := by
      rintro _ ⟨n, rfl⟩
      exact h1 n b hb
    have hcl2 : IsClosed {z : G | z + b ∈ S} :=
      isClosed_closure.preimage (continuous_id.add continuous_const)
    exact (hcl2.closure_subset_iff.mpr hsub2) ha
  -- Step 3: Conclude `z • g ∈ S` for every `z : ℤ`.
  have hg : g ∈ S := subset_closure ⟨0, by simp⟩
  have hzero : (0 : G) ∈ S := by simpa using hadd g hg (-g) hneg
  have hneg_nsmul : ∀ n : ℕ, -((n + 1) • g) ∈ S := by
    intro n
    induction n with
    | zero => simpa using hneg
    | succ n ih =>
      have : -((n + 1 + 1) • g) = -((n + 1) • g) + -g := by rw [succ_nsmul, neg_add_rev, add_comm]
      rw [this]
      exact hadd _ ih _ hneg
  rintro _ ⟨z, rfl⟩
  cases z with
  | ofNat n =>
    cases n with
    | zero => simpa using hzero
    | succ n => exact subset_closure ⟨n, (natCast_zsmul g (n + 1)).symm⟩
  | negSucc n => simpa [negSucc_zsmul] using hneg_nsmul n

/-- In a compact topological additive group `G`, if the cyclic subgroup `{z • g | z : ℤ}` is dense,
then for every `x : G` the forward orbit of `x` under `y ↦ y + g` is dense in `G`. -/
theorem dense_forwardOrbit_of_dense_zsmul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] {g : G} (hd : DenseRange fun z : ℤ ↦ z • g)
    (x : G) : Dense (range fun n : ℕ ↦ ((· + g)^[n]) x) := by
  have hiter : ∀ n : ℕ, ((· + g)^[n]) x = x + n • g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  have hpos : Dense (range fun n : ℕ ↦ (n + 1) • g) := by
    rw [dense_iff_closure_eq, closure_pos_nsmul_eq_closure_zsmul]
    exact hd.closure_eq
  have htrans : Dense ((x + ·) '' range fun n : ℕ ↦ (n + 1) • g) :=
    (Homeomorph.addLeft x).surjective.denseRange.dense_image (continuous_const.add continuous_id)
      hpos
  refine htrans.mono ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, hiter (n + 1)⟩

/-- **Kronecker transitivity for circle rotations**: for any period `p > 0` and real translation `a`
with `Irrational (a / p)`, the rigid rotation `x ↦ x + (a : AddCircle p)` on `AddCircle p` is
topologically transitive and every point has a dense forward orbit. -/
theorem isTopologicallyTransitive_addCircle_add {p : ℝ} [Fact (0 < p)] {a : ℝ}
    (ha : Irrational (a / p)) :
    IsTopologicallyTransitive (fun x : AddCircle p ↦ x + (a : AddCircle p)) ∧
      ∀ x : AddCircle p, Dense (range fun n : ℕ ↦ ((· + (a : AddCircle p))^[n]) x) := by
  have hdense : ∀ x : AddCircle p, Dense (range fun n : ℕ ↦ ((· + (a : AddCircle p))^[n]) x) :=
    dense_forwardOrbit_of_dense_zsmul (AddCircle.denseRange_zsmul_coe_iff.mpr ha)
  refine ⟨?_, hdense⟩
  intro U V hUo hUne hVo hVne
  obtain ⟨u, hu⟩ := hUne
  have hpos : Dense (range fun n : ℕ ↦ (n + 1) • (a : AddCircle p)) := by
    rw [dense_iff_closure_eq, closure_pos_nsmul_eq_closure_zsmul]
    exact (AddCircle.denseRange_zsmul_coe_iff.mpr ha).closure_eq
  have htrans : Dense ((u + ·) '' range fun n : ℕ ↦ (n + 1) • (a : AddCircle p)) :=
    (Homeomorph.addLeft u).surjective.denseRange.dense_image (continuous_const.add continuous_id)
      hpos
  obtain ⟨_, hyV, _, ⟨n, rfl⟩, rfl⟩ := (dense_iff_inter_open.mp htrans) V hVo hVne
  have hiter : ∀ k : ℕ, ((· + (a : AddCircle p))^[k]) u = u + k • (a : AddCircle p) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  exact ⟨n + 1, Nat.succ_pos n, u + (n + 1) • (a : AddCircle p),
    ⟨u, hu, hiter (n + 1)⟩, hyV⟩

/-- **Kronecker transitivity for discrete torus translations**: on a finite-dimensional torus
`ι → AddCircle p` (`p > 0`), if `1` and `{α i / p | i : ι}` are `ℤ`-linearly independent (meaning
`∑ i, k i * α i + m * p = 0` implies `k = 0`), then the translation `x ↦ x + (α · : AddCircle p)`
is topologically transitive and every forward orbit is dense. -/
theorem isTopologicallyTransitive_torus_add {ι : Type*} [Fintype ι] {p : ℝ} [Fact (0 < p)]
    {α : ι → ℝ}
    (hind : ∀ (k : ι → ℤ) (m : ℤ), (∑ i, (k i : ℝ) * α i) + (m : ℝ) * p = 0 → k = 0) :
    IsTopologicallyTransitive
        (fun (x : ι → AddCircle p) (i : ι) ↦ x i + (α i : AddCircle p)) ∧
      ∀ x : ι → AddCircle p, Dense (range fun n : ℕ ↦
        ((fun (y : ι → AddCircle p) (i : ι) ↦ y i + (α i : AddCircle p))^[n]) x) := by
  classical
  have hp : (0 : ℝ) < p := Fact.out
  let g : ι → AddCircle p := fun i ↦ (α i : AddCircle p)
  -- Step 1: Reduce discrete translation on `ι` to a continuous flow on `Option ι` via Kronecker.
  let ν : Option ι → ℝ := fun o ↦ match o with | none => p | some i => α i
  have hν : ∀ k : Option ι → ℤ, (∑ o, (k o : ℝ) * ν o) = 0 → k = 0 := by
    intro k hk
    rw [Fintype.sum_option, add_comm] at hk
    have hsome : (fun i ↦ k (some i)) = 0 := hind (fun i ↦ k (some i)) (k none) hk
    have hks : ∀ i, k (some i) = 0 := congrFun hsome
    simp only [hks, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, ν] at hk
    have hkn : k none = 0 := by
      have : (k none : ℝ) = 0 := (mul_eq_zero.mp hk).resolve_right hp.ne'
      exact_mod_cast this
    ext o
    cases o with
    | none => exact hkn
    | some i => exact hks i
  have hflow : DenseRange fun t : ℝ ↦ fun o : Option ι ↦ ((0 + ν o * t : ℝ) : AddCircle p) :=
    (TauCeti.AddCircle.denseRange_coe_add_mul_iff hp.ne' 0 ν).mpr hν
  -- Step 2: Deduce `DenseRange (fun z : ℤ ↦ z • g)` by looking at times where `none` hits `0`.
  have hzdense : DenseRange fun z : ℤ ↦ z • g := by
    rw [denseRange_iff_closure_range, eq_univ_iff_forall]
    intro y
    rw [mem_closure_iff]
    intro W hWo hyW
    rw [isOpen_pi_iff] at hWo
    obtain ⟨I, u, hu, hIW⟩ := hWo y hyW
    -- Build small open neighborhoods `V i` so `v ∈ V i` and `|δ| < ε` gives `v - α i * δ ∈ u i`.
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧
        ∀ i ∈ I, ∃ V : Set (AddCircle p), IsOpen V ∧ y i ∈ V ∧
          ∀ v ∈ V, ∀ δ : ℝ, |δ| < ε → v + ((-(α i * δ) : ℝ) : AddCircle p) ∈ u i := by
      have hsingle : ∀ i : ι, i ∈ I → ∃ εi : ℝ, 0 < εi ∧
          ∃ V : Set (AddCircle p), IsOpen V ∧ y i ∈ V ∧
            ∀ v ∈ V, ∀ δ : ℝ, |δ| < εi → v + ((-(α i * δ) : ℝ) : AddCircle p) ∈ u i := by
        intro i hi
        have hcont : Continuous fun q : AddCircle p × ℝ ↦
            q.1 + ((-(α i * q.2) : ℝ) : AddCircle p) :=
          continuous_fst.add ((QuotientAddGroup.continuous_mk (G := ℝ)).comp
            (continuous_neg.comp (continuous_const.mul continuous_snd)))
        have hmem : (y i, (0 : ℝ)) ∈ (fun q : AddCircle p × ℝ ↦
            q.1 + ((-(α i * q.2) : ℝ) : AddCircle p)) ⁻¹' u i := by
          simpa using (hu i hi).2
        obtain ⟨V, E, hVo, hEo, hyV, h0E, hsub⟩ :=
          isOpen_prod_iff.mp ((hu i hi).1.preimage hcont) (y i) 0 hmem
        obtain ⟨εi, hεi, hball⟩ := Metric.isOpen_iff.mp hEo 0 h0E
        refine ⟨εi, hεi, V, hVo, hyV, fun v hv δ hδ ↦ hsub (mk_mem_prod hv (hball ?_))⟩
        simpa [Real.dist_eq] using hδ
      choose εf hεf using fun (i : I) ↦ hsingle i.1 i.2
      let ε₀ : ℝ := I.attach.fold min (p / 4) fun i ↦ εf i
      have hε₀_pos : 0 < ε₀ := by
        rw [Finset.lt_fold_min]
        exact ⟨by linarith, fun i _ ↦ (hεf i).1⟩
      refine ⟨ε₀, hε₀_pos, fun i hi ↦ ?_⟩
      obtain ⟨V, hVo, hyV, hV⟩ := (hεf ⟨i, hi⟩).2
      have hε₀_le : ε₀ ≤ εf ⟨i, hi⟩ :=
        (Finset.fold_min_le (b := p / 4) (f := fun j : I ↦ εf j) (c := εf ⟨i, hi⟩)).mpr
          (Or.inr ⟨⟨i, hi⟩, Finset.mem_attach I ⟨i, hi⟩, le_rfl⟩)
      exact ⟨V, hVo, hyV, fun v hv δ hδ ↦ hV v hv δ (lt_of_lt_of_le hδ hε₀_le)⟩
    obtain ⟨ε, hε, hVex⟩ := hex_eps
    choose V hV using hVex
    let Uprod : Set (Option ι → AddCircle p) :=
      Set.pi (insert none (I.image Option.some) : Finset (Option ι)) fun o ↦
        match o with
        | none => QuotientAddGroup.mk '' Metric.ball (0 : ℝ) (p * ε)
        | some i => if hi : i ∈ I then V i hi else univ
    have hUprod_open : IsOpen Uprod := by
      refine isOpen_set_pi (Finset.finite_toSet _) fun o _ ↦ ?_
      cases o with
      | none => exact QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
      | some i =>
        by_cases hi : i ∈ I
        · simpa only [hi, ↓reduceDIte] using (hV i hi).1
        · simpa only [hi, ↓reduceDIte] using isOpen_univ
    have hUprod_ne : Uprod.Nonempty := by
      refine ⟨fun o ↦ match o with | none => 0 | some i => y i, fun o _ ↦ ?_⟩
      cases o with
      | none => exact ⟨0, Metric.mem_ball_self (mul_pos hp hε), QuotientAddGroup.mk_zero _⟩
      | some i =>
        by_cases hi : i ∈ I
        · simpa only [hi, ↓reduceDIte] using (hV i hi).2.1
        · simp [hi]
    obtain ⟨t, ht⟩ := hflow.exists_mem_open hUprod_open hUprod_ne
    have htnone : ((0 + p * t : ℝ) : AddCircle p) ∈
        QuotientAddGroup.mk '' Metric.ball (0 : ℝ) (p * ε) :=
      ht none (Finset.mem_insert_self _ _)
    obtain ⟨r, hr, hreq⟩ := htnone
    have hdiff : ((p * t - r : ℝ) : AddCircle p) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      simpa [zero_add] using hreq.symm
    rw [AddCircle.coe_eq_zero_iff] at hdiff
    obtain ⟨z, hz⟩ := hdiff
    have htz : t = (z : ℝ) + r / p := by
      have : p * t = (z : ℝ) * p + r := by
        linarith [hz, zsmul_eq_mul p z]
      field_simp [hp.ne']
      linarith
    have hrp : |r / p| < ε := by
      have hr' : |r| < p * ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
      rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
      linarith
    refine ⟨z • g, hIW fun i hi ↦ ?_, mem_range_self z⟩
    have hti : ((0 + α i * t : ℝ) : AddCircle p) ∈ V i hi := by
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hmem := ht (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi'))
      simpa only [ν, hi', ↓reduceDIte] using hmem
    have hspec := (hV i hi).2.2 _ hti (r / p) hrp
    have heq : ((0 + α i * t : ℝ) : AddCircle p) + ((-(α i * (r / p)) : ℝ) : AddCircle p) =
        (z • g) i := by
      rw [Pi.smul_apply, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 1
      rw [htz]
      ring
    rwa [heq] at hspec
  -- Step 3: Upgrade two-sided density to forward-orbit density and topological transitivity.
  have hfun : (fun (y : ι → AddCircle p) (i : ι) ↦ y i + (α i : AddCircle p)) = (· + g) := by
    ext y i; rfl
  rw [hfun]
  have hdense : ∀ x : ι → AddCircle p, Dense (range fun n : ℕ ↦ ((· + g)^[n]) x) :=
    dense_forwardOrbit_of_dense_zsmul hzdense
  refine ⟨?_, hdense⟩
  intro U V hUo hUne hVo hVne
  obtain ⟨u, hu⟩ := hUne
  have hpos : Dense (range fun n : ℕ ↦ (n + 1) • g) := by
    rw [dense_iff_closure_eq, closure_pos_nsmul_eq_closure_zsmul]
    exact hzdense.closure_eq
  have htrans : Dense ((u + ·) '' range fun n : ℕ ↦ (n + 1) • g) :=
    (Homeomorph.addLeft u).surjective.denseRange.dense_image (continuous_const.add continuous_id)
      hpos
  obtain ⟨_, hyV, _, ⟨n, rfl⟩, rfl⟩ := (dense_iff_inter_open.mp htrans) V hVo hVne
  have hiter : ∀ k : ℕ, ((· + g)^[k]) u = u + k • g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  exact ⟨n + 1, Nat.succ_pos n, u + (n + 1) • g, ⟨u, hu, hiter (n + 1)⟩, hyV⟩

-- Private non-vacuity check: irrational rotation by `√2` on `AddCircle 1` is transitive.
private example :
    ∃ _ : Fact ((0 : ℝ) < 1),
      IsTopologicallyTransitive
        (fun x : AddCircle (1 : ℝ) ↦ x + (Real.sqrt 2 : AddCircle (1 : ℝ))) := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨h1, (isTopologicallyTransitive_addCircle_add (by simpa using irrational_sqrt_two)).1⟩

end CompactGroupRotation

end PaperLib.Dynamics
