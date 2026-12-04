module

public import PaperLib.Dynamics.PeriodicPts.PingPong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.FreeGroup.Orbit

import TauCeti.GroupTheory.FreeGroup.StartsWith


/-!
# Schottky Ping-Pong Families, Free Semigroups, and Exponential Orbital Growth

This module develops Schottky ping-pong families and exponential metric growth bounds on top of
`Dynamics.IsPingPongFamily`:
1. `Dynamics.IsSchottkyFamily` with ambient source domain $V \subseteq X$ and its reduction
   `Dynamics.IsSchottkyFamily.isPingPongFamily` to `Dynamics.IsPingPongFamily`;
2. group-action Schottky generator families `MulAction.IsSchottkyGeneratorFamily`, automatic
   injectivity constructors (`MulAction.IsSchottkyGeneratorFamily.of_mapsTo`), and injectivity of
   free-monoid homomorphisms `FreeMonoid.lift g`, list word products, and fixed-length tuple
   products;
3. metric word-ball displacement bounds under `[IsIsometricSMul G G]` and exponential / logarithmic
   growth bounds for finite subsets containing $n$-letter Schottky products;
4. positive-prefix Schottky generator witnesses on `FreeGroup I` and `FreeGroup (Fin 2)` via
   `FreeGroup.startsWith`, paired with non-tautology witnesses.

## Main declarations

- `Dynamics.IsSchottkyFamily`, `Dynamics.IsSchottkyFamily.isPingPongFamily`: Schottky families of
  self-maps with source neighborhood $V$ and reduction to `Dynamics.IsPingPongFamily`.
- `MulAction.IsSchottkyGeneratorFamily`, `MulAction.IsSchottkyGeneratorFamily.of_mapsTo`,
  `MulAction.IsSchottkyGeneratorFamily.lift_injective`,
  `MulAction.IsSchottkyGeneratorFamily.prod_map_injective`,
  `MulAction.IsSchottkyGeneratorFamily.prod_ofFn_injective`: group-action Schottky generator
  families and free-monoid / word / tuple product injectivity.
- `FreeMonoid.dist_one_lift_le`, `FreeMonoid.lift_mem_closedBall`,
  `MulAction.IsSchottkyGeneratorFamily.card_pow_le_card_of_mapsTo`,
  `MulAction.IsSchottkyGeneratorFamily.mul_log_card_le_log_card`,
  `MulAction.IsSchottkyGeneratorFamily.div_log_card_le_div_log_card`,
  `MulAction.IsSchottkyGeneratorFamily.div_log_card_pos_of_two_le`: metric word-ball displacement
  and exponential orbital growth rate lower bounds.
- `FreeGroup.isSchottkyGeneratorFamily_of`, `FreeGroup.isSchottkyGeneratorFamily_fin_two`,
  `MulAction.exists_isSchottkyGeneratorFamily`, `MulAction.not_isSchottkyGeneratorFamily_univ`:
  positive-prefix `FreeGroup.startsWith` Schottky witnesses and non-tautology witnesses.
-/

@[expose] public section

section SchottkyFamilies

namespace Dynamics

open Function

variable {I X : Type*}

/-- Given self-maps $\varphi : I \to X \to X$, an ambient source set $V \subseteq X$, target sets
$U : I \to \mathrm{Set}\,X$, and a basepoint $x_0 \in X$, $(\varphi, V, U, x_0)$ is a Schottky
family if the sets $U(i)$ are pairwise disjoint subsets of $V$,
$x_0 \in V \setminus \bigcup_i U(i)$, and each $\varphi(i)$ maps $V$ injectively into $U(i)$. -/
def IsSchottkyFamily (φ : I → X → X) (V : Set X) (U : I → Set X) (x₀ : X) : Prop :=
  Pairwise (Disjoint on U) ∧
    (∀ i, U i ⊆ V) ∧
    x₀ ∈ V ∧
    (∀ i, x₀ ∉ U i) ∧
    (∀ i, Set.MapsTo (φ i) V (U i)) ∧
    (∀ i, Set.InjOn (φ i) V)

/-- Definitional unfolding of `Dynamics.IsSchottkyFamily`. -/
lemma isSchottkyFamily_def (φ : I → X → X) (V : Set X) (U : I → Set X) (x₀ : X) :
    IsSchottkyFamily φ V U x₀ =
      (Pairwise (Disjoint on U) ∧
        (∀ i, U i ⊆ V) ∧
        x₀ ∈ V ∧
        (∀ i, x₀ ∉ U i) ∧
        (∀ i, Set.MapsTo (φ i) V (U i)) ∧
        (∀ i, Set.InjOn (φ i) V)) := rfl

/-- Characterization of `Dynamics.IsSchottkyFamily`. -/
@[grind =]
lemma isSchottkyFamily_iff (φ : I → X → X) (V : Set X) (U : I → Set X) (x₀ : X) :
    IsSchottkyFamily φ V U x₀ ↔
      Pairwise (Disjoint on U) ∧
        (∀ i, U i ⊆ V) ∧
        x₀ ∈ V ∧
        (∀ i, x₀ ∉ U i) ∧
        (∀ i, Set.MapsTo (φ i) V (U i)) ∧
        (∀ i, Set.InjOn (φ i) V) := Iff.rfl

namespace IsSchottkyFamily

variable {φ : I → X → X} {V : Set X} {U : I → Set X} {x₀ : X}

/-- The target sets of a Schottky family are pairwise disjoint. -/
lemma pairwise_disjoint (h : IsSchottkyFamily φ V U x₀) : Pairwise (Disjoint on U) := h.1

/-- Every target set of a Schottky family is contained in the ambient source domain $V$. -/
lemma subset_source (h : IsSchottkyFamily φ V U x₀) (i : I) : U i ⊆ V := h.2.1 i

/-- The basepoint of a Schottky family belongs to the ambient source domain $V$. -/
lemma mem_source (h : IsSchottkyFamily φ V U x₀) : x₀ ∈ V := h.2.2.1

/-- The basepoint of a Schottky family lies outside every target set $U(i)$. -/
lemma notMem_basepoint (h : IsSchottkyFamily φ V U x₀) (i : I) : x₀ ∉ U i := h.2.2.2.1 i

/-- Each generator map $\varphi(i)$ of a Schottky family maps $V$ into $U(i)$. -/
lemma mapsTo (h : IsSchottkyFamily φ V U x₀) (i : I) : Set.MapsTo (φ i) V (U i) := h.2.2.2.2.1 i

/-- Each generator map $\varphi(i)$ of a Schottky family is injective on $V$. -/
lemma injOn (h : IsSchottkyFamily φ V U x₀) (i : I) : Set.InjOn (φ i) V := h.2.2.2.2.2 i

/-- Every Schottky family `Dynamics.IsSchottkyFamily` is a Ping-Pong family
`Dynamics.IsPingPongFamily`. -/
theorem isPingPongFamily (h : IsSchottkyFamily φ V U x₀) : IsPingPongFamily φ U x₀ := by
  have hsub : ({x₀} : Set X) ∪ (⋃ j, U j) ⊆ V :=
    Set.union_subset (Set.singleton_subset_iff.mpr h.mem_source) (Set.iUnion_subset h.subset_source)
  exact (isPingPongFamily_iff φ U x₀).mpr
    ⟨h.pairwise_disjoint, h.notMem_basepoint,
      fun i ↦ (h.mapsTo i).mono_left hsub, fun i ↦ (h.injOn i).mono hsub⟩

/-- For any Schottky family, basepoint word evaluation `w ↦ Dynamics.evalWord φ w x₀` is
injective. -/
theorem injective_evalWord_apply (h : IsSchottkyFamily φ V U x₀) :
    Function.Injective (fun w : List I ↦ evalWord φ w x₀) :=
  h.isPingPongFamily.injective_evalWord_apply

/-- Every Schottky family generates a free endomorphism semigroup `Dynamics.IsFreeSemigroup`. -/
theorem isFreeSemigroup (h : IsSchottkyFamily φ V U x₀) : IsFreeSemigroup φ :=
  h.isPingPongFamily.isFreeSemigroup

end IsSchottkyFamily

/-- Positive witness: the binary affine maps $n \mapsto 2n + 2$ and $n \mapsto 2n + 1$ on
$\mathbb{N}$ form a Schottky family on `Set.univ` with positive even and odd target sets and
basepoint $0$. -/
theorem isSchottkyFamily_bool_nat :
    IsSchottkyFamily (fun b : Bool ↦ fun n : ℕ ↦ 2 * n + if b then 1 else 2) Set.univ
      (fun b : Bool ↦ {n : ℕ | 0 < n ∧ n % 2 = if b then 1 else 0}) 0 := by
  have hpp := isPingPongFamily_bool_nat
  refine ⟨hpp.pairwise_disjoint, fun _ _ _ ↦ trivial, trivial, hpp.notMem_basepoint, ?_, ?_⟩
  · intro b n _
    cases b <;> refine ⟨by dsimp; omega, by dsimp; omega⟩
  · intro b n₁ _ n₂ _ heq
    cases b <;> · dsimp at heq; omega

/-- Non-tautology witness: over a nonempty alphabet $I$, `Set.univ` target sets never form a
Schottky family. -/
theorem not_isSchottkyFamily_univ [Nonempty I] (φ : I → X → X) (V : Set X) (x₀ : X) :
    ¬ IsSchottkyFamily φ V (fun _ ↦ Set.univ) x₀ := fun h ↦
  let ⟨i⟩ := ‹Nonempty I›
  h.notMem_basepoint i (Set.mem_univ x₀)

end Dynamics

end SchottkyFamilies

section SchottkyGeneratorFamilies

namespace MulAction

open Function

/-- For any monoid action of $M$ on $X$, acting on $x_0$ by the word product `(w.map g).prod`
coincides with `Dynamics.evalWord` for `i ↦ (g i • ·)`. -/
theorem list_prod_map_smul {I M X : Type*} [Monoid M] [MulAction M X] (g : I → M) (w : List I)
    (x₀ : X) :
    (w.map g).prod • x₀ = Dynamics.evalWord (fun i x ↦ g i • x) w x₀ := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul, Dynamics.evalWord_nil_apply]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih, Dynamics.evalWord_cons_apply]

/-- Acting on $x_0$ by `FreeMonoid.lift g w` coincides with `Dynamics.evalWord` on `w.toList`. -/
theorem freeMonoid_lift_smul {I M X : Type*} [Monoid M] [MulAction M X] (g : I → M)
    (w : FreeMonoid I) (x₀ : X) :
    FreeMonoid.lift g w • x₀ = Dynamics.evalWord (fun i x ↦ g i • x) w.toList x₀ := by
  rw [FreeMonoid.lift_apply, list_prod_map_smul]

section GroupAction

variable {I G X : Type*} [Group G] [MulAction G X]

/-- A family of group elements $g : I \to G$ acting on $X$ is a Schottky generator family with
target sets $U : I \to \mathrm{Set}\,X$ and basepoint $x_0 \in X$ if `fun i x ↦ g i • x` satisfies
`Dynamics.IsPingPongFamily`. -/
def IsSchottkyGeneratorFamily (g : I → G) (U : I → Set X) (x₀ : X) : Prop :=
  Dynamics.IsPingPongFamily (fun i x ↦ g i • x) U x₀

/-- Definitional unfolding of `MulAction.IsSchottkyGeneratorFamily`. -/
lemma isSchottkyGeneratorFamily_def (g : I → G) (U : I → Set X) (x₀ : X) :
    IsSchottkyGeneratorFamily g U x₀ = Dynamics.IsPingPongFamily (fun i x ↦ g i • x) U x₀ := rfl

/-- Characterization of `MulAction.IsSchottkyGeneratorFamily` via `Dynamics.IsPingPongFamily`. -/
@[simp, grind =]
lemma isSchottkyGeneratorFamily_iff (g : I → G) (U : I → Set X) (x₀ : X) :
    IsSchottkyGeneratorFamily g U x₀ ↔ Dynamics.IsPingPongFamily (fun i x ↦ g i • x) U x₀ :=
  Iff.rfl

/-- Constructor for `MulAction.IsSchottkyGeneratorFamily` omitting injectivity, since left scalar
multiplication by a group element $g(i)$ is globally injective. -/
theorem IsSchottkyGeneratorFamily.of_mapsTo {g : I → G} {U : I → Set X} {x₀ : X}
    (hdisj : Pairwise (Disjoint on U)) (hx₀ : ∀ i, x₀ ∉ U i)
    (hmaps : ∀ i, Set.MapsTo (fun x ↦ g i • x) ({x₀} ∪ ⋃ j, U j) (U i)) :
    IsSchottkyGeneratorFamily g U x₀ :=
  (Dynamics.isPingPongFamily_iff _ U x₀).mpr
    ⟨hdisj, hx₀, hmaps, fun i ↦ (MulAction.injective (g i)).injOn⟩

/-- Constructor for `MulAction.IsSchottkyGeneratorFamily` from pairwise disjoint targets, basepoint
avoidance, target-to-target trapping, and basepoint-to-target mapping. -/
theorem IsSchottkyGeneratorFamily.of_mapsTo_target {g : I → G} {U : I → Set X} {x₀ : X}
    (hdisj : Pairwise (Disjoint on U)) (hx₀ : ∀ i, x₀ ∉ U i)
    (hU : ∀ i j, Set.MapsTo (fun x ↦ g i • x) (U j) (U i))
    (hbase : ∀ i, g i • x₀ ∈ U i) :
    IsSchottkyGeneratorFamily g U x₀ := by
  refine IsSchottkyGeneratorFamily.of_mapsTo hdisj hx₀ fun i x hx ↦ ?_
  rcases hx with rfl | hxU
  · exact hbase i
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
    exact hU i j hj

/-- Every `Dynamics.IsSchottkyFamily` induced by a group action gives a
`MulAction.IsSchottkyGeneratorFamily`. -/
theorem IsSchottkyGeneratorFamily.of_isSchottkyFamily {g : I → G} {V : Set X} {U : I → Set X}
    {x₀ : X} (h : Dynamics.IsSchottkyFamily (fun i x ↦ g i • x) V U x₀) :
    IsSchottkyGeneratorFamily g U x₀ :=
  h.isPingPongFamily

/-- For a Schottky generator family, the basepoint orbit evaluation `w ↦ (w.map g).prod • x₀` is
injective on `List I`. -/
theorem IsSchottkyGeneratorFamily.injective_evalWord_apply {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) :
    Function.Injective (fun w : List I ↦ (w.map g).prod • x₀) := by
  intro w₁ w₂ heq
  dsimp only at heq
  rw [list_prod_map_smul, list_prod_map_smul] at heq
  exact Dynamics.IsPingPongFamily.injective_evalWord_apply hS heq

/-- Freeness of a Schottky semigroup: the list word-product map `w ↦ (w.map g).prod` from `List I`
to `G` is injective. -/
theorem IsSchottkyGeneratorFamily.prod_map_injective {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) :
    Function.Injective (fun w : List I ↦ (w.map g).prod) :=
  fun _ _ heq ↦ hS.injective_evalWord_apply (congrArg (· • x₀) heq)

/-- Freeness of a Schottky submonoid: the monoid homomorphism
`FreeMonoid.lift g : FreeMonoid I →* G` is injective. -/
theorem IsSchottkyGeneratorFamily.lift_injective {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) :
    Function.Injective (FreeMonoid.lift g) := by
  intro w₁ w₂ heq
  rw [FreeMonoid.lift_apply, FreeMonoid.lift_apply] at heq
  exact FreeMonoid.ext (hS.prod_map_injective heq)

/-- For a Schottky generator family, the fixed-length tuple product
`v ↦ (List.ofFn (g ∘ v)).prod` on `Fin n → I` is injective. -/
theorem IsSchottkyGeneratorFamily.prod_ofFn_injective {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) (n : ℕ) :
    Function.Injective (fun v : Fin n → I ↦ (List.ofFn (g ∘ v)).prod) := by
  intro v₁ v₂ heq
  dsimp only at heq
  rw [← List.map_ofFn, ← List.map_ofFn] at heq
  exact List.ofFn_injective (hS.prod_map_injective heq)

end GroupAction

end MulAction

end SchottkyGeneratorFamilies

section MetricGrowthBounds

namespace FreeMonoid

/-- In a group $G$ with isometric left multiplication, if $\mathrm{dist}(1, g(i)) \le L$ for all
$i \in I$, then $\mathrm{dist}(1, \mathrm{FreeMonoid.lift}\,g\,w) \le |w| \cdot L$. -/
theorem dist_one_lift_le {I G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    {g : I → G} {L : ℝ} (hL : ∀ i, dist (1 : G) (g i) ≤ L) (w : FreeMonoid I) :
    dist (1 : G) (FreeMonoid.lift g w) ≤ (w.toList.length : ℝ) * L := by
  rw [FreeMonoid.lift_apply]
  induction w.toList with
  | nil => simp
  | cons i u ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htri := dist_triangle 1 (g i) (g i * (u.map g).prod)
    have hiso : dist (g i) (g i * (u.map g).prod) = dist (1 : G) (u.map g).prod := by
      simpa only [smul_eq_mul, mul_one] using dist_smul (g i) (1 : G) (u.map g).prod
    linarith [hL i]

/-- Under $\mathrm{dist}(1, g(i)) \le L$, every free-monoid word product `FreeMonoid.lift g w` lies
in the closed ball $\overline{B}(1, |w| \cdot L)$. -/
theorem lift_mem_closedBall {I G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]
    {g : I → G} {L : ℝ} (hL : ∀ i, dist (1 : G) (g i) ≤ L) (w : FreeMonoid I) :
    FreeMonoid.lift g w ∈ Metric.closedBall (1 : G) ((w.toList.length : ℝ) * L) := by
  rw [Metric.mem_closedBall, dist_comm]
  exact dist_one_lift_le hL w

end FreeMonoid

namespace MulAction

section MetricDisplacement

variable {I G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]

/-- Under $\mathrm{dist}(1, g(i)) \le L$, every $n$-tuple word product `(List.ofFn (g ∘ v)).prod`
has distance at most $n L$ from $1$. -/
theorem dist_one_prod_ofFn_le {g : I → G} {L : ℝ} (hL : ∀ i, dist (1 : G) (g i) ≤ L) {n : ℕ}
    (v : Fin n → I) :
    dist (1 : G) (List.ofFn (g ∘ v)).prod ≤ (n : ℝ) * L := by
  have h := FreeMonoid.dist_one_lift_le hL (FreeMonoid.ofList (List.ofFn v))
  rwa [FreeMonoid.lift_ofList, List.map_ofFn, FreeMonoid.toList_ofList, List.length_ofFn] at h

/-- Under $\mathrm{dist}(1, g(i)) \le L$, every $n$-tuple word product `(List.ofFn (g ∘ v)).prod`
lies in $\overline{B}(1, n L)$. -/
theorem prod_ofFn_mem_closedBall {g : I → G} {L : ℝ} (hL : ∀ i, dist (1 : G) (g i) ≤ L) {n : ℕ}
    (v : Fin n → I) :
    (List.ofFn (g ∘ v)).prod ∈ Metric.closedBall (1 : G) ((n : ℝ) * L) := by
  rw [Metric.mem_closedBall, dist_comm]
  exact dist_one_prod_ofFn_le hL v

end MetricDisplacement

section ExponentialGrowth

variable {I G X : Type*} [Fintype I] [Group G] [MulAction G X]

/-- Exponential word-ball cardinality lower bound $|I|^n \le |S|$ for any finite subset
$S \subseteq G$ containing all $n$-letter tuple products of a Schottky generator family. -/
theorem IsSchottkyGeneratorFamily.card_pow_le_card_of_mapsTo {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) (n : ℕ) (S : Finset G)
    (hsub : ∀ v : Fin n → I, (List.ofFn (g ∘ v)).prod ∈ S) :
    Fintype.card I ^ n ≤ S.card := by
  classical
  have hcard : Fintype.card (Fin n → I) = Fintype.card I ^ n := by simp
  rw [← hcard]
  exact Finset.card_le_card_of_injOn (fun v ↦ (List.ofFn (g ∘ v)).prod) (fun v _ ↦ hsub v)
    fun _ _ _ _ heq ↦ hS.prod_ofFn_injective n heq

/-- Real-power cardinality lower bound $(|I| : \mathbb{R})^n \le (|S| : \mathbb{R})$ for a Schottky
generator family whose $n$-letter tuple products lie in $S$. -/
theorem IsSchottkyGeneratorFamily.rpow_card_le_card_of_mapsTo {g : I → G} {U : I → Set X} {x₀ : X}
    (hS : IsSchottkyGeneratorFamily g U x₀) (n : ℕ) (S : Finset G)
    (hsub : ∀ v : Fin n → I, (List.ofFn (g ∘ v)).prod ∈ S) :
    (Fintype.card I : ℝ) ^ n ≤ (S.card : ℝ) := by
  exact_mod_cast hS.card_pow_le_card_of_mapsTo n S hsub

/-- Logarithmic growth bound $n \log |I| \le \log |S|$ for a nonempty Schottky generator family. -/
theorem IsSchottkyGeneratorFamily.mul_log_card_le_log_card [Nonempty I] {g : I → G}
    {U : I → Set X} {x₀ : X} (hS : IsSchottkyGeneratorFamily g U x₀) (n : ℕ) (S : Finset G)
    (hsub : ∀ v : Fin n → I, (List.ofFn (g ∘ v)).prod ∈ S) :
    (n : ℝ) * Real.log (Fintype.card I) ≤ Real.log S.card := by
  have hI : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle := Real.log_le_log (pow_pos hI n) (hS.rpow_card_le_card_of_mapsTo n S hsub)
  rwa [Real.log_pow] at hle

/-- Orbital growth rate lower bound $\frac{\log |I|}{L} \le \frac{\log |S|}{n L}$ for a nonempty
Schottky generator family at word length $n > 0$ and displacement scale $L > 0$. -/
theorem IsSchottkyGeneratorFamily.div_log_card_le_div_log_card [Nonempty I] {g : I → G}
    {U : I → Set X} {x₀ : X} (hS : IsSchottkyGeneratorFamily g U x₀) {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L) (S : Finset G)
    (hsub : ∀ v : Fin n → I, (List.ofFn (g ∘ v)).prod ∈ S) :
    Real.log (Fintype.card I) / L ≤ Real.log S.card / ((n : ℝ) * L) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hL (mul_pos hnR hL)]
  nlinarith [hS.mul_log_card_le_log_card n S hsub]

/-- Strict positivity of the finite-scale orbital growth rate $\frac{\log |S|}{n L} > 0$ for a
Schottky generator family on at least two generators ($2 \le |I|$). -/
theorem IsSchottkyGeneratorFamily.div_log_card_pos_of_two_le (hcard : 2 ≤ Fintype.card I)
    {g : I → G} {U : I → Set X} {x₀ : X} (hS : IsSchottkyGeneratorFamily g U x₀) {n : ℕ}
    (hn : 0 < n) {L : ℝ} (hL : 0 < L) (S : Finset G)
    (hsub : ∀ v : Fin n → I, (List.ofFn (g ∘ v)).prod ∈ S) :
    0 < Real.log S.card / ((n : ℝ) * L) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < Real.log (Fintype.card I) / L :=
    div_pos (Real.log_pos (by exact_mod_cast hcard)) hL
  exact hpos.trans_le (hS.div_log_card_le_div_log_card hn hL S hsub)

end ExponentialGrowth

end MulAction

end MetricGrowthBounds

section FreeGroupSchottkyWitnesses

namespace FreeGroup

/-- The free generators `FreeGroup.of` acting on `FreeGroup I` by left multiplication form a
Schottky generator family with positive-prefix target sets `FreeGroup.startsWith (i, true)` and
basepoint `1`. -/
theorem isSchottkyGeneratorFamily_of (I : Type*) [DecidableEq I] :
    MulAction.IsSchottkyGeneratorFamily (FreeGroup.of : I → FreeGroup I)
      (fun i ↦ FreeGroup.startsWith (i, true)) (1 : FreeGroup I) := by
  refine MulAction.IsSchottkyGeneratorFamily.of_mapsTo_target ?_ ?_ ?_ ?_
  · intro i j hij
    exact FreeGroup.startsWith.disjoint_iff_ne.mpr fun heq ↦ hij (Prod.mk.inj heq).1
  · intro i h1
    exact FreeGroup.startsWith.ne_one 1 h1 rfl
  · intro i j x hx
    change FreeGroup.of i * x ∈ FreeGroup.startsWith (i, true)
    rw [FreeGroup.of, FreeGroup.mk_singleton_mul_mem_startsWith_iff]
    intro hinv
    exact Set.disjoint_left.mp
      (FreeGroup.startsWith.disjoint_iff_ne.mpr fun heq ↦
        Bool.false_ne_true (Prod.mk.inj heq).2.symm)
      hx hinv
  · intro i
    simpa only [smul_eq_mul, mul_one] using FreeGroup.of_mem_startsWith i

/-- Concrete rank-$2$ positive-prefix Schottky generator family on `FreeGroup (Fin 2)`. -/
theorem isSchottkyGeneratorFamily_fin_two :
    MulAction.IsSchottkyGeneratorFamily (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))
      (fun i ↦ FreeGroup.startsWith (i, true)) (1 : FreeGroup (Fin 2)) :=
  isSchottkyGeneratorFamily_of (Fin 2)

end FreeGroup

namespace MulAction

/-- Non-vacuity witness: `MulAction.IsSchottkyGeneratorFamily` holds on a nontrivial group action
over `Fin 2`. -/
theorem exists_isSchottkyGeneratorFamily :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : Nontrivial X) (_ : MulAction G X)
      (g : Fin 2 → G) (U : Fin 2 → Set X) (x₀ : X),
      IsSchottkyGeneratorFamily g U x₀ :=
  ⟨FreeGroup (Fin 2), FreeGroup (Fin 2), inferInstance, inferInstance, inferInstance,
    inferInstance, FreeGroup.of, fun i ↦ FreeGroup.startsWith (i, true), 1,
    FreeGroup.isSchottkyGeneratorFamily_fin_two⟩

/-- Non-tautology witness: over a nonempty alphabet $I$, `Set.univ` target sets never form a
Schottky generator family. -/
theorem not_isSchottkyGeneratorFamily_univ {I G X : Type*} [Nonempty I] [Group G] [MulAction G X]
    (g : I → G) (x₀ : X) :
    ¬ IsSchottkyGeneratorFamily g (fun _ ↦ Set.univ) x₀ := fun h ↦
  let ⟨i⟩ := ‹Nonempty I›
  Dynamics.IsPingPongFamily.notMem_basepoint h i (Set.mem_univ x₀)

end MulAction

end FreeGroupSchottkyWitnesses
