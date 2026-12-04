module

public import PaperLib.Topology.Compactness.SelectionGames.Transfer
public import PaperLib.Topology.SelectionPrinciples.FanTightness
public import PaperLib.Topology.SelectionPrinciples.FunctionFamily

/-!
# Player II Selection Games for Strong and Countable Fan Tightness

Foundational theory of Player II strategies in the two-player fan-tightness selection games
$\mathsf{G}_1(\Omega_x, \Omega_x)$ and $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$ at a
point $x \in X$ and globally across a topological space $X$, built on the canonical selection-game
carriers `PaperLib.Topology.HasWinningSingleII` and `PaperLib.Topology.HasWinningFinII` from
`PaperLib.Topology.Compactness.SelectionGames.Transfer`, together with selection-principle bridges,
cardinal-tightness bounds, first-countable and inducing stability, Scheepers' theorem for
$\mathrm{C}_p(X)$ over compact spaces $X$, and separating witnesses under standard Lean axioms:

- **Strong and countable fan tightness games for Player II**
  (`PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyII`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyII`): defined directly as
  `HasWinningSingleII (closureFamiliesAt x) (closureFamiliesAt x)` and
  `HasWinningFinII (closureFamiliesAt x) (closureFamiliesAt x)`.
- **Selection-principle, Player I, and cardinal-tightness bridges**: winning Player II strategies
  witness `Topology.HasStrongCountableFanTightnessAt` and `Topology.HasCountableFanTightnessAt`,
  preclude winning strategies for Player I in $\mathsf{G}_1(\Omega_x, \Omega_x)$ and
  $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$, bound local tightness by $t(x, X) \le \aleph_0$,
  and hold whenever `nhds x` is countably generated (hence in all first-countable spaces).
- **Structural stability**: heredity along `Topology.IsInducing` maps and subspaces, and
  topological invariance under `Homeomorph`.
- **Scheepers' theorem for $\mathrm{C}_p(X)$ of compact spaces**
  (`PaperLib.Topology.hasWinningFanTightnessStrategyIIAt_continuousRealFuns_of_compactSpace`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_continuousRealFuns_of_compactSpace`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_continuousRealFuns_cantorCube`): for every
  compact space $X$, Player II has a winning strategy in
  $\mathsf{G}_{\mathrm{fin}}(\Omega_f, \Omega_f)$ at every $f \in \mathrm{C}_p(X)$, in particular on
  $\mathrm{C}_p(\{0, 1\}^{\iota})$ and $\mathrm{C}_p([0, 1])$.
- **Separating witnesses**: positive witnesses on $\mathbb{R}$, $\mathrm{C}_p(\{0, 1\}^{\iota})$,
  and $\mathrm{C}_p([0, 1])$, and negative witnesses for `TopologicalSpace.cocountableTopology` on
  uncountable types and on $\mathbb{R}$.

## Main declarations

- `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyII`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyII`,
  `PaperLib.Topology.hasWinningStrongFanTightnessStrategyIIAt_iff_explicit`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyIIAt_iff_explicit`.
- `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt.hasStrongCountableFanTightnessAt`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt.hasCountableFanTightnessAt`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyII.hasStrongCountableFanTightness`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyII.hasCountableFanTightness`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt.hasWinningFanTightnessStrategyIIAt`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyII.hasWinningFanTightnessStrategyII`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt.pointTightness_le_aleph0`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyII.isCountablyTight`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt.not_hasWinningSingleStrategyOne`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt.not_hasWinningFinStrategyOne`,
  `PaperLib.Topology.hasWinningStrongFanTightnessStrategyIIAt_of_isCountablyGenerated`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyIIAt_of_isCountablyGenerated`,
  `PaperLib.Topology.hasWinningStrongFanTightnessStrategyII_of_firstCountableTopology`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_of_firstCountableTopology`.
- `PaperLib.Topology.IsInducing.hasWinningStrongFanTightnessStrategyIIAt`,
  `PaperLib.Topology.IsInducing.hasWinningFanTightnessStrategyIIAt`,
  `PaperLib.Topology.IsInducing.hasWinningStrongFanTightnessStrategyII`,
  `PaperLib.Topology.IsInducing.hasWinningFanTightnessStrategyII`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt.subtype`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt.subtype`,
  `PaperLib.Topology.HasWinningStrongFanTightnessStrategyII.subtype`,
  `PaperLib.Topology.HasWinningFanTightnessStrategyII.subtype`,
  `PaperLib.Topology.Homeomorph.hasWinningStrongFanTightnessStrategyIIAt_iff`,
  `PaperLib.Topology.Homeomorph.hasWinningFanTightnessStrategyIIAt_iff`,
  `PaperLib.Topology.Homeomorph.hasWinningStrongFanTightnessStrategyII_iff`,
  `PaperLib.Topology.Homeomorph.hasWinningFanTightnessStrategyII_iff`.
- `PaperLib.Topology.hasWinningFanTightnessStrategyIIAt_continuousRealFuns_of_compactSpace`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_continuousRealFuns_of_compactSpace`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_continuousRealFuns_cantorCube`.
- `PaperLib.Topology.hasWinningStrongFanTightnessStrategyII_real`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_real`,
  `PaperLib.Topology.not_hasWinningFanTightnessStrategyIIAt_cocountableTopology`,
  `PaperLib.Topology.not_hasWinningFanTightnessStrategyII_cocountableTopology_real`,
  `PaperLib.Topology.not_hasWinningStrongFanTightnessStrategyII_cocountableTopology_real`,
  `PaperLib.Topology.hasWinningFanTightnessStrategyII_continuousRealFuns_Icc_zero_one`.

## Formalization notes

None.
-/

public section

universe u

open _root_.Topology

namespace PaperLib.Topology

/-! ### Player II strong and countable fan tightness games -/

section FanTightnessGamesII

/-- Player II has a winning strategy in the **strong countable fan tightness game**
$\mathsf{G}_1(\Omega_x, \Omega_x)$ at $x \in X$. -/
def HasWinningStrongFanTightnessStrategyIIAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  HasWinningSingleII (closureFamiliesAt x) (closureFamiliesAt x)

theorem hasWinningStrongFanTightnessStrategyIIAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    HasWinningStrongFanTightnessStrategyIIAt X x =
      HasWinningSingleII (closureFamiliesAt x) (closureFamiliesAt x) := by rfl

@[simp, grind =]
theorem hasWinningStrongFanTightnessStrategyIIAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasWinningStrongFanTightnessStrategyIIAt X x ↔
      HasWinningSingleII (closureFamiliesAt x) (closureFamiliesAt x) := by rfl

/-- Player II has a winning strategy in the **countable fan tightness game**
$\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$ at $x \in X$. -/
def HasWinningFanTightnessStrategyIIAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  HasWinningFinII (closureFamiliesAt x) (closureFamiliesAt x)

theorem hasWinningFanTightnessStrategyIIAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    HasWinningFanTightnessStrategyIIAt X x =
      HasWinningFinII (closureFamiliesAt x) (closureFamiliesAt x) := by rfl

@[simp, grind =]
theorem hasWinningFanTightnessStrategyIIAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasWinningFanTightnessStrategyIIAt X x ↔
      HasWinningFinII (closureFamiliesAt x) (closureFamiliesAt x) := by rfl

/-- Player II has a winning strategy in the strong countable fan tightness game at every point
$x \in X$. -/
def HasWinningStrongFanTightnessStrategyII (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, HasWinningStrongFanTightnessStrategyIIAt X x

theorem hasWinningStrongFanTightnessStrategyII_def (X : Type*) [TopologicalSpace X] :
    HasWinningStrongFanTightnessStrategyII X =
      ∀ x : X, HasWinningStrongFanTightnessStrategyIIAt X x := by rfl

@[grind =]
theorem hasWinningStrongFanTightnessStrategyII_iff {X : Type*} [TopologicalSpace X] :
    HasWinningStrongFanTightnessStrategyII X ↔
      ∀ x : X, HasWinningStrongFanTightnessStrategyIIAt X x := by rfl

/-- Player II has a winning strategy in the countable fan tightness game at every point
$x \in X$. -/
def HasWinningFanTightnessStrategyII (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, HasWinningFanTightnessStrategyIIAt X x

theorem hasWinningFanTightnessStrategyII_def (X : Type*) [TopologicalSpace X] :
    HasWinningFanTightnessStrategyII X =
      ∀ x : X, HasWinningFanTightnessStrategyIIAt X x := by rfl

@[grind =]
theorem hasWinningFanTightnessStrategyII_iff {X : Type*} [TopologicalSpace X] :
    HasWinningFanTightnessStrategyII X ↔
      ∀ x : X, HasWinningFanTightnessStrategyIIAt X x := by rfl

/-- Explicit point-closure characterization of
`PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt`. -/
theorem hasWinningStrongFanTightnessStrategyIIAt_iff_explicit {X : Type*} [TopologicalSpace X]
    {x : X} :
    HasWinningStrongFanTightnessStrategyIIAt X x ↔
      ∃ σ : List (Set X) → Set X → X,
        (∀ (s : List (Set X)) (A : Set X), x ∈ closure A → σ s A ∈ A) ∧
        ∀ A : ℕ → Set X,
          (∀ n, x ∈ closure (A n)) →
          x ∈ closure (Set.range fun n ↦ σ (List.ofFn fun i : Fin n ↦ A i) (A n)) := by
  rw [hasWinningStrongFanTightnessStrategyIIAt_iff, hasWinningSingleII_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.move, fun s A hA ↦ τ.move_mem s A (mem_closureFamiliesAt_iff.mpr hA),
      fun A hA ↦ mem_closureFamiliesAt_iff.mp (hτ A fun n ↦ mem_closureFamiliesAt_iff.mpr (hA n))⟩
  · rintro ⟨σ, hstrat, hwin⟩
    exact ⟨⟨σ, fun s A hA ↦ hstrat s A (mem_closureFamiliesAt_iff.mp hA)⟩,
      fun A hA ↦ mem_closureFamiliesAt_iff.mpr (hwin A fun n ↦ mem_closureFamiliesAt_iff.mp (hA n))⟩

/-- Explicit point-closure characterization of
`PaperLib.Topology.HasWinningFanTightnessStrategyIIAt`. -/
theorem hasWinningFanTightnessStrategyIIAt_iff_explicit {X : Type*} [TopologicalSpace X] {x : X} :
    HasWinningFanTightnessStrategyIIAt X x ↔
      ∃ σ : List (Set X) → Set X → Finset X,
        (∀ (s : List (Set X)) (A : Set X), x ∈ closure A → (σ s A : Set X) ⊆ A) ∧
        ∀ A : ℕ → Set X,
          (∀ n, x ∈ closure (A n)) →
          x ∈ closure (⋃ n, (σ (List.ofFn fun i : Fin n ↦ A i) (A n) : Set X)) := by
  rw [hasWinningFanTightnessStrategyIIAt_iff, hasWinningFinII_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.move, fun s A hA ↦ τ.move_subset s A (mem_closureFamiliesAt_iff.mpr hA),
      fun A hA ↦ mem_closureFamiliesAt_iff.mp (hτ A fun n ↦ mem_closureFamiliesAt_iff.mpr (hA n))⟩
  · rintro ⟨σ, hstrat, hwin⟩
    exact ⟨⟨σ, fun s A hA ↦ hstrat s A (mem_closureFamiliesAt_iff.mp hA)⟩,
      fun A hA ↦ mem_closureFamiliesAt_iff.mpr (hwin A fun n ↦ mem_closureFamiliesAt_iff.mp (hA n))⟩

end FanTightnessGamesII

/-! ### Hierarchy, selection-principle bridges, and first-countability -/

section Hierarchy

/-- If Player II has a winning strategy in $\mathsf{G}_1(\Omega_x, \Omega_x)$, then $X$ has
strong countable fan tightness at $x$. -/
theorem HasWinningStrongFanTightnessStrategyIIAt.hasStrongCountableFanTightnessAt {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasWinningStrongFanTightnessStrategyIIAt X x) :
    HasStrongCountableFanTightnessAt X x :=
  hasStrongCountableFanTightnessAt_iff_hasSingleSelection.mpr
    (HasSingleSelection.of_hasWinningSingleII h)

/-- If Player II has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$, then
$X$ has countable fan tightness at $x$. -/
theorem HasWinningFanTightnessStrategyIIAt.hasCountableFanTightnessAt {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasWinningFanTightnessStrategyIIAt X x) :
    HasCountableFanTightnessAt X x :=
  hasCountableFanTightnessAt_iff_hasFinSelection.mpr (HasFinSelection.of_hasWinningFinII h)

/-- If Player II has a winning strategy in the strong countable fan tightness game at every point,
then $X$ has strong countable fan tightness. -/
theorem HasWinningStrongFanTightnessStrategyII.hasStrongCountableFanTightness {X : Type*}
    [TopologicalSpace X] (h : HasWinningStrongFanTightnessStrategyII X) :
    HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_iff.mpr fun x ↦ (h x).hasStrongCountableFanTightnessAt

/-- If Player II has a winning strategy in the countable fan tightness game at every point, then
$X$ has countable fan tightness. -/
theorem HasWinningFanTightnessStrategyII.hasCountableFanTightness {X : Type*} [TopologicalSpace X]
    (h : HasWinningFanTightnessStrategyII X) : HasCountableFanTightness X :=
  hasCountableFanTightness_iff.mpr fun x ↦ (h x).hasCountableFanTightnessAt

/-- Every winning strategy for Player II in $\mathsf{G}_1(\Omega_x, \Omega_x)$ induces a winning
strategy for Player II in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$. -/
theorem HasWinningStrongFanTightnessStrategyIIAt.hasWinningFanTightnessStrategyIIAt {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasWinningStrongFanTightnessStrategyIIAt X x) :
    HasWinningFanTightnessStrategyIIAt X x :=
  HasWinningFinII.of_hasWinningSingleII h

/-- Every global winning strategy for Player II in the strong countable fan tightness game induces
one in the countable fan tightness game. -/
theorem HasWinningStrongFanTightnessStrategyII.hasWinningFanTightnessStrategyII {X : Type*}
    [TopologicalSpace X] (h : HasWinningStrongFanTightnessStrategyII X) :
    HasWinningFanTightnessStrategyII X :=
  fun x ↦ (h x).hasWinningFanTightnessStrategyIIAt

/-- A winning Player II strategy in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$ bounds the
local tightness at $x$ by $t(x, X) \le \aleph_0$. -/
theorem HasWinningFanTightnessStrategyIIAt.pointTightness_le_aleph0 {X : Type u}
    [TopologicalSpace X] {x : X} (h : HasWinningFanTightnessStrategyIIAt X x) :
    TopologicalSpace.pointTightness x ≤ Cardinal.aleph0 :=
  h.hasCountableFanTightnessAt.pointTightness_le_aleph0

/-- If Player II has a winning strategy in the countable fan tightness game at every point, then
$X$ has countable tightness (`TopologicalSpace.IsCountablyTight X`). -/
theorem HasWinningFanTightnessStrategyII.isCountablyTight {X : Type*} [TopologicalSpace X]
    (h : HasWinningFanTightnessStrategyII X) : TopologicalSpace.IsCountablyTight X :=
  h.hasCountableFanTightness.isCountablyTight

/-- If Player II has a winning strategy in $\mathsf{G}_1(\Omega_x, \Omega_x)$, then Player I has
no winning strategy in $\mathsf{G}_1(\Omega_x, \Omega_x)$. -/
theorem HasWinningStrongFanTightnessStrategyIIAt.not_hasWinningSingleStrategyOne {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasWinningStrongFanTightnessStrategyIIAt X x) :
    ¬ HasWinningSingleStrategyOne (closureFamiliesAt x) (closureFamiliesAt x) :=
  fun hOne ↦ not_hasWinningSingleI_and_hasWinningSingleII (closureFamiliesAt x)
    (closureFamiliesAt x) ⟨hasWinningSingleI_iff_hasWinningSingleStrategyOne.mpr hOne, h⟩

/-- If Player II has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$, then
Player I has no winning strategy in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$. -/
theorem HasWinningFanTightnessStrategyIIAt.not_hasWinningFinStrategyOne {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasWinningFanTightnessStrategyIIAt X x) :
    ¬ HasWinningFinStrategyOne (closureFamiliesAt x) (closureFamiliesAt x) :=
  fun hOne ↦ not_hasWinningFinI_and_hasWinningFinII (closureFamiliesAt x)
    (closureFamiliesAt x) ⟨hasWinningFinI_iff_hasWinningFinStrategyOne.mpr hOne, h⟩

/-- If the neighborhood filter `nhds x` is countably generated, then Player II has a winning
strategy in $\mathsf{G}_1(\Omega_x, \Omega_x)$ (by choosing a point from $A_n \cap U_n$ at round
$n$ along a countable neighborhood basis $\{U_n\}_{n \in \mathbb{N}}$ of $x$). -/
theorem hasWinningStrongFanTightnessStrategyIIAt_of_isCountablyGenerated {X : Type*}
    [TopologicalSpace X] (x : X) [(nhds x).IsCountablyGenerated] :
    HasWinningStrongFanTightnessStrategyIIAt X x := by
  classical
  rw [hasWinningStrongFanTightnessStrategyIIAt_iff_explicit]
  obtain ⟨U, hU⟩ := (nhds x).exists_antitone_basis
  let σ : List (Set X) → Set X → X := fun s A ↦
    if h : ∃ y ∈ A, y ∈ U s.length then h.choose else x
  refine ⟨σ, fun s A hA ↦ ?_, fun A hA ↦ ?_⟩
  · have hex : ∃ y ∈ A, y ∈ U s.length := by
      obtain ⟨y, hyU, hyA⟩ :=
        mem_closure_iff_nhds.mp hA (U s.length) (hU.toHasBasis.mem_of_mem trivial)
      exact ⟨y, hyA, hyU⟩
    dsimp only [σ]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec.1
  · refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
    obtain ⟨n, -, hnV⟩ := hU.toHasBasis.mem_iff.mp hV
    have hex : ∃ y ∈ A n, y ∈ U n := by
      obtain ⟨y, hyU, hyA⟩ :=
        mem_closure_iff_nhds.mp (hA n) (U n) (hU.toHasBasis.mem_of_mem trivial)
      exact ⟨y, hyA, hyU⟩
    refine ⟨σ (List.ofFn fun i : Fin n ↦ A i) (A n), hnV ?_, n, rfl⟩
    simp only [List.length_ofFn, σ, hex, ↓reduceDIte]
    exact hex.choose_spec.2

/-- If `nhds x` is countably generated, then Player II has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$. -/
theorem hasWinningFanTightnessStrategyIIAt_of_isCountablyGenerated {X : Type*}
    [TopologicalSpace X] (x : X) [(nhds x).IsCountablyGenerated] :
    HasWinningFanTightnessStrategyIIAt X x :=
  (hasWinningStrongFanTightnessStrategyIIAt_of_isCountablyGenerated
    x).hasWinningFanTightnessStrategyIIAt

/-- In every first-countable topological space, Player II has a winning strategy in the strong
countable fan tightness game at every point. -/
theorem hasWinningStrongFanTightnessStrategyII_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [FirstCountableTopology X] :
    HasWinningStrongFanTightnessStrategyII X :=
  fun x ↦ hasWinningStrongFanTightnessStrategyIIAt_of_isCountablyGenerated x

/-- In every first-countable topological space, Player II has a winning strategy in the countable
fan tightness game at every point. -/
theorem hasWinningFanTightnessStrategyII_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [FirstCountableTopology X] :
    HasWinningFanTightnessStrategyII X :=
  (hasWinningStrongFanTightnessStrategyII_of_firstCountableTopology
    X).hasWinningFanTightnessStrategyII

end Hierarchy

/-! ### Stability under inducing maps, subspaces, and homeomorphisms -/

section Stability

/-- Player II winning strategies in $\mathsf{G}_1(\Omega_x, \Omega_x)$ pull back along any
topological inducing map. -/
theorem IsInducing.hasWinningStrongFanTightnessStrategyIIAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g) {x : X}
    (hy : HasWinningStrongFanTightnessStrategyIIAt Y (g x)) :
    HasWinningStrongFanTightnessStrategyIIAt X x := by
  classical
  rw [hasWinningStrongFanTightnessStrategyIIAt_iff] at hy ⊢
  let lift (A : Set X) (y : Y) : X :=
    if h : ∃ z ∈ A, g z = y then h.choose else x
  have hlift : ∀ {A : Set X} {y : Y}, y ∈ g '' A → lift A y ∈ A ∧ g (lift A y) = y := by
    intro A y hy
    have hex : ∃ z ∈ A, g z = y := hy
    dsimp only [lift]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  refine HasWinningSingleII.transfer (Set.image g) lift
    (fun _ hA ↦ hg.mem_closureFamiliesAt_iff.mp hA)
    (fun _ _ _ hy ↦ (hlift hy).1) (fun A _ y hy hcl ↦ ?_) hy
  rw [hg.mem_closureFamiliesAt_iff]
  have himg : g '' Set.range (fun n ↦ lift (A n) (y n)) = Set.range y := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun n ↦ (hlift (hy n)).2)
  rwa [himg]

/-- Player II winning strategies in $\mathsf{G}_{\mathrm{fin}}(\Omega_x, \Omega_x)$ pull back
along any topological inducing map. -/
theorem IsInducing.hasWinningFanTightnessStrategyIIAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g) {x : X}
    (hy : HasWinningFanTightnessStrategyIIAt Y (g x)) :
    HasWinningFanTightnessStrategyIIAt X x := by
  classical
  rw [hasWinningFanTightnessStrategyIIAt_iff] at hy ⊢
  let lift (A : Set X) (y : Y) : X :=
    if h : ∃ z ∈ A, g z = y then h.choose else x
  have hlift : ∀ {A : Set X} {y : Y}, y ∈ g '' A → lift A y ∈ A ∧ g (lift A y) = y := by
    intro A y hy
    have hex : ∃ z ∈ A, g z = y := hy
    dsimp only [lift]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  refine HasWinningFinII.transfer (Set.image g) (fun A F ↦ F.image (lift A))
    (fun _ hA ↦ hg.mem_closureFamiliesAt_iff.mp hA)
    (fun _ _ _ hF z hz ↦ by
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact (hlift (hF (Finset.mem_coe.mpr hyF))).1)
    (fun A _ F hF hcl ↦ ?_) hy
  rw [hg.mem_closureFamiliesAt_iff]
  have himg : g '' (⋃ n, ((F n).image (lift (A n)) : Set X)) = ⋃ n, (F n : Set Y) := by
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun n ↦ ?_
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hyF ↦ ⟨lift (A n) y, ⟨y, hyF, rfl⟩, (hlift (hF n hyF)).2⟩⟩
    rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    rwa [(hlift (hF n hy')).2]
  rwa [himg]

/-- Global Player II winning strategies in the strong countable fan tightness game pull back
along any topological inducing map. -/
theorem IsInducing.hasWinningStrongFanTightnessStrategyII {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g)
    (hY : HasWinningStrongFanTightnessStrategyII Y) :
    HasWinningStrongFanTightnessStrategyII X :=
  fun x ↦ IsInducing.hasWinningStrongFanTightnessStrategyIIAt hg (hY (g x))

/-- Global Player II winning strategies in the countable fan tightness game pull back along any
topological inducing map. -/
theorem IsInducing.hasWinningFanTightnessStrategyII {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g)
    (hY : HasWinningFanTightnessStrategyII Y) : HasWinningFanTightnessStrategyII X :=
  fun x ↦ IsInducing.hasWinningFanTightnessStrategyIIAt hg (hY (g x))

/-- Pointwise subspace heredity for
`PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt`. -/
theorem HasWinningStrongFanTightnessStrategyIIAt.subtype {X : Type*} [TopologicalSpace X]
    {S : Set X} {x : S} (h : HasWinningStrongFanTightnessStrategyIIAt X x.1) :
    HasWinningStrongFanTightnessStrategyIIAt S x :=
  IsInducing.hasWinningStrongFanTightnessStrategyIIAt IsInducing.subtypeVal h

/-- Pointwise subspace heredity for `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt`. -/
theorem HasWinningFanTightnessStrategyIIAt.subtype {X : Type*} [TopologicalSpace X] {S : Set X}
    {x : S} (h : HasWinningFanTightnessStrategyIIAt X x.1) :
    HasWinningFanTightnessStrategyIIAt S x :=
  IsInducing.hasWinningFanTightnessStrategyIIAt IsInducing.subtypeVal h

/-- Every subspace of a space where Player II wins the strong countable fan tightness game at
every point inherits this property. -/
theorem HasWinningStrongFanTightnessStrategyII.subtype {X : Type*} [TopologicalSpace X]
    (hX : HasWinningStrongFanTightnessStrategyII X) (S : Set X) :
    HasWinningStrongFanTightnessStrategyII S :=
  IsInducing.hasWinningStrongFanTightnessStrategyII IsInducing.subtypeVal hX

/-- Every subspace of a space where Player II wins the countable fan tightness game at every point
inherits this property. -/
theorem HasWinningFanTightnessStrategyII.subtype {X : Type*} [TopologicalSpace X]
    (hX : HasWinningFanTightnessStrategyII X) (S : Set X) :
    HasWinningFanTightnessStrategyII S :=
  IsInducing.hasWinningFanTightnessStrategyII IsInducing.subtypeVal hX

/-- Homeomorphisms preserve `PaperLib.Topology.HasWinningStrongFanTightnessStrategyIIAt`
pointwise. -/
theorem Homeomorph.hasWinningStrongFanTightnessStrategyIIAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} :
    HasWinningStrongFanTightnessStrategyIIAt X x ↔
      HasWinningStrongFanTightnessStrategyIIAt Y (e x) :=
  ⟨fun h ↦ IsInducing.hasWinningStrongFanTightnessStrategyIIAt e.symm.isInducing (by simpa using h),
    fun h ↦ IsInducing.hasWinningStrongFanTightnessStrategyIIAt e.isInducing h⟩

/-- Homeomorphisms preserve `PaperLib.Topology.HasWinningFanTightnessStrategyIIAt` pointwise. -/
theorem Homeomorph.hasWinningFanTightnessStrategyIIAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} :
    HasWinningFanTightnessStrategyIIAt X x ↔ HasWinningFanTightnessStrategyIIAt Y (e x) :=
  ⟨fun h ↦ IsInducing.hasWinningFanTightnessStrategyIIAt e.symm.isInducing (by simpa using h),
    fun h ↦ IsInducing.hasWinningFanTightnessStrategyIIAt e.isInducing h⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`PaperLib.Topology.HasWinningStrongFanTightnessStrategyII`. -/
theorem Homeomorph.hasWinningStrongFanTightnessStrategyII_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasWinningStrongFanTightnessStrategyII X ↔ HasWinningStrongFanTightnessStrategyII Y :=
  ⟨fun h ↦ IsInducing.hasWinningStrongFanTightnessStrategyII e.symm.isInducing h,
    fun h ↦ IsInducing.hasWinningStrongFanTightnessStrategyII e.isInducing h⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`PaperLib.Topology.HasWinningFanTightnessStrategyII`. -/
theorem Homeomorph.hasWinningFanTightnessStrategyII_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasWinningFanTightnessStrategyII X ↔ HasWinningFanTightnessStrategyII Y :=
  ⟨fun h ↦ IsInducing.hasWinningFanTightnessStrategyII e.symm.isInducing h,
    fun h ↦ IsInducing.hasWinningFanTightnessStrategyII e.isInducing h⟩

end Stability

/-! ### Scheepers' theorem for $\mathrm{C}_p(X)$ of compact spaces -/

section ScheepersCompactCp

private def cpTupleBall {X : Type*} [TopologicalSpace X] (f₀ : continuousRealFuns X) (n : ℕ)
    (g : continuousRealFuns X) : Set (Fin (n + 1) → X) :=
  {xs | ∀ i : Fin (n + 1), |g.1 (xs i) - f₀.1 (xs i)| < (1 : ℝ) / (n + 1)}

private theorem isOpen_cpTupleBall {X : Type*} [TopologicalSpace X] (f₀ : continuousRealFuns X)
    (n : ℕ) (g : continuousRealFuns X) : IsOpen (cpTupleBall f₀ n g) := by
  have heq : cpTupleBall f₀ n g =
      ⋂ i : Fin (n + 1),
        (fun xs : Fin (n + 1) → X ↦ g.1 (xs i) - f₀.1 (xs i)) ⁻¹'
          Set.Ioo (-((1 : ℝ) / (n + 1))) ((1 : ℝ) / (n + 1)) := by
    ext xs
    simp [cpTupleBall, abs_lt]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage ?_
  have hg_cont : Continuous g.1 := mem_continuousRealFuns_iff.mp g.2
  have hf₀_cont : Continuous f₀.1 := mem_continuousRealFuns_iff.mp f₀.2
  exact (hg_cont.comp (continuous_apply i)).sub (hf₀_cont.comp (continuous_apply i))

private theorem cpTupleBall_covers {X : Type*} [TopologicalSpace X] {f₀ : continuousRealFuns X}
    {A : Set (continuousRealFuns X)} (hA : f₀ ∈ closure A) (n : ℕ) :
    (Set.univ : Set (Fin (n + 1) → X)) ⊆ ⋃ g ∈ A, cpTupleBall f₀ n g := by
  intro xs _
  let W : Set (continuousRealFuns X) :=
    ⋂ i : Fin (n + 1),
      (fun h : continuousRealFuns X ↦ h.1 (xs i) - f₀.1 (xs i)) ⁻¹'
        Set.Ioo (-((1 : ℝ) / (n + 1))) ((1 : ℝ) / (n + 1))
  have hWo : IsOpen W := by
    refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage ?_
    exact ((continuous_apply (xs i)).comp continuous_subtype_val).sub continuous_const
  have hf₀W : f₀ ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_preimage, sub_self, Set.mem_Ioo]
    intro _
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  obtain ⟨g, hgW, hgA⟩ := mem_closure_iff.mp hA W hWo hf₀W
  refine Set.mem_iUnion₂.mpr ⟨g, hgA, fun i ↦ ?_⟩
  have hgi := Set.mem_iInter.mp hgW i
  simpa [abs_lt] using hgi

private theorem exists_finset_cpTupleBall_cover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f₀ : continuousRealFuns X} {A : Set (continuousRealFuns X)} (hA : f₀ ∈ closure A) (n : ℕ) :
    ∃ F : Finset (continuousRealFuns X),
      F.Nonempty ∧ (F : Set (continuousRealFuns X)) ⊆ A ∧
        (Set.univ : Set (Fin (n + 1) → X)) ⊆ ⋃ g ∈ F, cpTupleBall f₀ n g := by
  classical
  obtain ⟨g₀, _, hg₀A⟩ := mem_closure_iff.mp hA Set.univ isOpen_univ trivial
  obtain ⟨F₀, hF₀A, hF₀fin, hF₀cov⟩ :=
    isCompact_univ.elim_finite_subcover_image (b := A) (c := cpTupleBall f₀ n)
      (fun g _ ↦ isOpen_cpTupleBall f₀ n g) (cpTupleBall_covers hA n)
  refine ⟨insert g₀ hF₀fin.toFinset, Finset.insert_nonempty g₀ _, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with rfl | hg'
    · exact hg₀A
    · exact hF₀A (hF₀fin.mem_toFinset.mp hg')
  · intro xs hxs
    obtain ⟨g, hgF₀, hxs_g⟩ := Set.mem_iUnion₂.mp (hF₀cov hxs)
    exact Set.mem_iUnion₂.mpr
      ⟨g, Finset.mem_insert_of_mem (hF₀fin.mem_toFinset.mpr hgF₀), hxs_g⟩

/-- **Scheepers' theorem** (pointwise form): for every compact topological space $X$ and every
$f_0 \in \mathrm{C}_p(X)$, Player II has a winning strategy in the countable fan tightness game
$\mathsf{G}_{\mathrm{fin}}(\Omega_{f_0}, \Omega_{f_0})$. -/
theorem hasWinningFanTightnessStrategyIIAt_continuousRealFuns_of_compactSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (f₀ : continuousRealFuns X) :
    HasWinningFanTightnessStrategyIIAt (continuousRealFuns X) f₀ := by
  classical
  rw [hasWinningFanTightnessStrategyIIAt_iff_explicit]
  let pick (n : ℕ) (A : Set (continuousRealFuns X)) : Finset (continuousRealFuns X) :=
    if h : ∃ F : Finset (continuousRealFuns X),
        F.Nonempty ∧ (F : Set (continuousRealFuns X)) ⊆ A ∧
          (Set.univ : Set (Fin (n + 1) → X)) ⊆ ⋃ g ∈ F, cpTupleBall f₀ n g then
      h.choose
    else ∅
  let σ : List (Set (continuousRealFuns X)) → Set (continuousRealFuns X) →
      Finset (continuousRealFuns X) := fun s A ↦ pick s.length A
  refine ⟨σ, fun s A hA ↦ ?_, fun A hA ↦ ?_⟩
  · have hex := exists_finset_cpTupleBall_cover hA s.length
    dsimp only [σ, pick]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec.2.1
  · refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hV
    obtain ⟨S, hSf₀, hSV⟩ := hV
    have hS0 : (fun h : X → ℝ ↦ f₀.1 + h) ⁻¹' S ∈ nhds (0 : X → ℝ) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa [Pi.add_apply] using hSf₀)
    obtain ⟨K, ε, hε, hKsub⟩ := mem_nhds_zero_pi_iff.mp hS0
    have hclose_mem : ∀ g : continuousRealFuns X,
        (∀ x ∈ K, |g.1 x - f₀.1 x| < ε) → g ∈ V := fun g hg ↦ by
      apply hSV
      have hdiff : g.1 - f₀.1 ∈ prodZeroBasicNhds K ε := mem_prodZeroBasicNhds_iff.mpr hg
      have hadd := hKsub hdiff
      simpa only [Set.mem_preimage, add_sub_cancel] using hadd
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let n : ℕ := max N K.card
    have hn_eps : (1 : ℝ) / (n + 1) < ε :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_left N K.card) 1))
        hN
    have hex := exists_finset_cpTupleBall_cover (hA n) n
    have hFn_eq : σ (List.ofFn fun i : Fin n ↦ A i) (A n) = hex.choose := by
      dsimp only [σ, pick]
      rw [List.length_ofFn]
      simp only [hex, ↓reduceDIte]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · obtain ⟨g, hg⟩ := hex.choose_spec.1
      refine ⟨g, hclose_mem g fun _ hx ↦ absurd hx (Finset.notMem_empty _),
        Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
      rw [hFn_eq]
      exact Finset.mem_coe.mpr hg
    · obtain ⟨k₀, _hk₀⟩ := hKne
      let e : K ≃ Fin K.card := K.equivFin
      let xs : Fin (n + 1) → X := fun i ↦
        if hi : i.1 < K.card then (e.symm ⟨i.1, hi⟩).1 else k₀
      obtain ⟨g, hgF, hxs_g⟩ := Set.mem_iUnion₂.mp (hex.choose_spec.2.2 (Set.mem_univ xs))
      refine ⟨g, hclose_mem g fun x hx ↦ ?_, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
      · let j : Fin K.card := e ⟨x, hx⟩
        have hjlt : j.1 < n + 1 :=
          lt_of_lt_of_le j.2 (Nat.le_succ_of_le (le_max_right N K.card))
        let i : Fin (n + 1) := ⟨j.1, hjlt⟩
        have hxsi : xs i = x := by
          dsimp only [xs, i]
          simp only [j.2, ↓reduceDIte]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
        exact lt_trans (hxsi ▸ hxs_g i) hn_eps
      · rw [hFn_eq]
        exact Finset.mem_coe.mpr hgF

/-- **Scheepers' theorem**: for every compact topological space $X$, Player II has a winning
strategy in the countable fan tightness game on $\mathrm{C}_p(X)$. -/
theorem hasWinningFanTightnessStrategyII_continuousRealFuns_of_compactSpace (X : Type*)
    [TopologicalSpace X] [CompactSpace X] :
    HasWinningFanTightnessStrategyII (continuousRealFuns X) :=
  fun f₀ ↦ hasWinningFanTightnessStrategyIIAt_continuousRealFuns_of_compactSpace f₀

/-- For every index type $\iota$, Player II has a winning strategy in the countable fan tightness
game on $\mathrm{C}_p(\{0, 1\}^{\iota})$. -/
theorem hasWinningFanTightnessStrategyII_continuousRealFuns_cantorCube (ι : Type*) :
    HasWinningFanTightnessStrategyII (continuousRealFuns (ι → Bool)) :=
  hasWinningFanTightnessStrategyII_continuousRealFuns_of_compactSpace (ι → Bool)

end ScheepersCompactCp

/-! ### Separating witnesses -/

section Witnesses

/-- Player II has a winning strategy in the strong countable fan tightness game on $\mathbb{R}$. -/
theorem hasWinningStrongFanTightnessStrategyII_real :
    HasWinningStrongFanTightnessStrategyII ℝ :=
  hasWinningStrongFanTightnessStrategyII_of_firstCountableTopology ℝ

/-- Player II has a winning strategy in the countable fan tightness game on $\mathbb{R}$. -/
theorem hasWinningFanTightnessStrategyII_real : HasWinningFanTightnessStrategyII ℝ :=
  hasWinningStrongFanTightnessStrategyII_real.hasWinningFanTightnessStrategyII

/-- On any uncountable type $\alpha$, `TopologicalSpace.cocountableTopology α` fails to admit a
winning Player II strategy in the countable fan tightness game at every point $x \in \alpha$. -/
theorem not_hasWinningFanTightnessStrategyIIAt_cocountableTopology (α : Type*) [Uncountable α]
    (x : α) :
    ¬ @HasWinningFanTightnessStrategyIIAt α (TopologicalSpace.cocountableTopology α) x := by
  let : TopologicalSpace α := TopologicalSpace.cocountableTopology α
  exact fun h ↦ not_hasCountableFanTightnessAt_cocountableTopology α x h.hasCountableFanTightnessAt

/-- The cocountable topology on $\mathbb{R}$ fails to admit a winning Player II strategy in the
countable fan tightness game. -/
theorem not_hasWinningFanTightnessStrategyII_cocountableTopology_real :
    ¬ @HasWinningFanTightnessStrategyII ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  exact fun h ↦ not_hasCountableFanTightness_cocountableTopology_real h.hasCountableFanTightness

/-- The cocountable topology on $\mathbb{R}$ fails to admit a winning Player II strategy in the
strong countable fan tightness game. -/
theorem not_hasWinningStrongFanTightnessStrategyII_cocountableTopology_real :
    ¬ @HasWinningStrongFanTightnessStrategyII ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  exact fun h ↦
    not_hasWinningFanTightnessStrategyII_cocountableTopology_real
      h.hasWinningFanTightnessStrategyII

/-- Player II has a winning strategy in the countable fan tightness game on
$\mathrm{C}_p([0, 1])$. -/
theorem hasWinningFanTightnessStrategyII_continuousRealFuns_Icc_zero_one :
    HasWinningFanTightnessStrategyII (continuousRealFuns (Set.Icc (0 : ℝ) 1)) :=
  hasWinningFanTightnessStrategyII_continuousRealFuns_of_compactSpace (Set.Icc (0 : ℝ) 1)

end Witnesses

end PaperLib.Topology

end
