module

public import PaperLib.Topology.Compactness.SelectionGames.Transfer
public import PaperLib.Topology.SelectionPrinciples.Menger
public import PaperLib.Topology.SelectionPrinciples.StarSelection

/-!
# Player II Strategies in Rothberger and Menger Games

Foundational theory of Player II strategies in the topological Rothberger game
$\mathsf{G}_1(\mathcal{O}, \mathcal{O})$ and Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$ on unrestricted and proper open covers,
built on the canonical selection-game carriers `PaperLib.Topology.HasWinningSingleII` and
`PaperLib.Topology.HasWinningFinII` from
`PaperLib.Topology.Compactness.SelectionGames.Transfer` under standard Lean axioms:

- **Proper versus unrestricted cover bridges**
  (`PaperLib.Topology.hasWinningFinII_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasWinningSingleII_properCoversIn_iff_unrestricted`): Player II has a winning
  strategy on proper covers in $\mathcal{A}$ iff Player II has a winning strategy on unrestricted
  covers in $\mathcal{A}$ (with `[Nonempty X]` for $\mathsf{G}_1$).
- **Rothberger and Menger games for Player II**
  (`PaperLib.Topology.HasWinningRothbergerStrategyII`,
  `PaperLib.Topology.HasWinningMengerStrategyII`): defined directly as
  `HasWinningSingleII (openCovers X) (openCovers X)` and
  `HasWinningFinII (openCovers X) (openCovers X)`, with proper-cover and explicit open-cover
  characterizations.
- **Covering hierarchy and Player I exclusion**: winning Player II strategies witness
  `IsRothbergerSpace` and `IsMengerSpace` (hence `LindelofSpace`), lift from Rothberger to Menger,
  preclude winning Player I strategies (`HasWinningSingleStrategyOne` /
  `HasWinningFinStrategyOne`), and hold on compact, $\sigma$-compact, and countable spaces.
- **Structural stability and separating witnesses**: preservation under continuous surjections,
  homeomorphisms, and closed embeddings, plus separating witnesses on `Empty`, $\mathbb{N}$,
  $\mathbb{Q}$, $[0, 1]$, $\mathbb{R}$, and $\mathbb{N}^{\mathbb{N}}$.

## Main declarations

- `PaperLib.Topology.hasWinningFinII_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasWinningSingleII_properCoversIn_iff_unrestricted`.
- `PaperLib.Topology.HasWinningRothbergerStrategyII`,
  `PaperLib.Topology.HasWinningMengerStrategyII`,
  `PaperLib.Topology.hasWinningMengerStrategyII_iff_properOpenCovers`,
  `PaperLib.Topology.hasWinningRothbergerStrategyII_iff_properOpenCovers`,
  `PaperLib.Topology.hasWinningRothbergerStrategyII_iff_explicit`,
  `PaperLib.Topology.hasWinningMengerStrategyII_iff_explicit`.
- `PaperLib.Topology.HasWinningRothbergerStrategyII.isRothbergerSpace`,
  `PaperLib.Topology.HasWinningMengerStrategyII.isMengerSpace`,
  `PaperLib.Topology.HasWinningRothbergerStrategyII.hasWinningMengerStrategyII`,
  `PaperLib.Topology.HasWinningMengerStrategyII.lindelofSpace`,
  `PaperLib.Topology.HasWinningRothbergerStrategyII.not_hasWinningSingleStrategyOne`,
  `PaperLib.Topology.HasWinningMengerStrategyII.not_hasWinningFinStrategyOne`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_compactSpace`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_sigmaCompactSpace`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_isEmpty`,
  `PaperLib.Topology.HasWinningRothbergerStrategyII.of_countable`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_countable`.
- `PaperLib.Topology.HasWinningRothbergerStrategyII.of_continuous_surjective`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_continuous_surjective`,
  `PaperLib.Topology.Homeomorph.hasWinningRothbergerStrategyII_iff`,
  `PaperLib.Topology.Homeomorph.hasWinningMengerStrategyII_iff`,
  `PaperLib.Topology.IsClosedEmbedding.hasWinningMengerStrategyII`,
  `PaperLib.Topology.HasWinningMengerStrategyII.of_isClosed`,
  `PaperLib.Topology.IsClosedEmbedding.hasWinningRothbergerStrategyII`,
  `PaperLib.Topology.HasWinningRothbergerStrategyII.of_isClosed`.
- `PaperLib.Topology.hasWinningMengerStrategyII_empty`,
  `PaperLib.Topology.not_hasWinningRothbergerStrategyII_empty`,
  `PaperLib.Topology.hasWinningRothbergerStrategyII_nat`,
  `PaperLib.Topology.hasWinningRothbergerStrategyII_rat`,
  `PaperLib.Topology.hasWinningMengerStrategyII_Icc_zero_one`,
  `PaperLib.Topology.not_hasWinningRothbergerStrategyII_Icc_zero_one`,
  `PaperLib.Topology.hasWinningMengerStrategyII_real`,
  `PaperLib.Topology.not_hasWinningRothbergerStrategyII_real`,
  `PaperLib.Topology.not_hasWinningMengerStrategyII_baire`.

## Formalization notes

None.
-/

public section

open _root_.Topology

namespace PaperLib.Topology

/-! ### Proper versus unrestricted cover bridges for Player II -/

section ProperVsUnrestrictedII

variable {X : Type*} {𝒜 : Set (Set X)}

/-- Player II has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathcal{A}), \mathcal{O}(\mathcal{A}))$ iff Player II has a
winning strategy in $\mathsf{G}_{\mathrm{fin}}$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasWinningFinII_properCoversIn_iff_unrestricted :
    HasWinningFinII (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasWinningFinII (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  constructor
  · rintro ⟨σ, hσ_win⟩
    let τ : FinGameStrategyII (unrestrictedCoversIn 𝒜) :=
      { move := fun s A ↦
          if Set.univ ∈ A then {Set.univ}
          else if ∃ B ∈ s, Set.univ ∈ B then ∅
          else σ.move s A
        move_subset := fun s A hA ↦ by
          split_ifs with hAu hsu
          · simpa using hAu
          · simp
          · exact σ.move_subset s A (mem_properCoversIn_iff_unrestricted.mpr ⟨hA, hAu⟩) }
    refine ⟨τ, fun A hA ↦ ?_⟩
    by_cases hex : ∃ n, Set.univ ∈ A n
    · obtain ⟨n₀, hn₀⟩ := hex
      refine mem_unrestrictedCoversIn_iff.mpr ⟨?_, isUnrestrictedCover_iff.mpr ?_⟩
      · exact Set.iUnion_subset fun n ↦
          (τ.move_subset _ (A n) (hA n)).trans (mem_unrestrictedCoversIn_iff.mp (hA n)).1
      · refine Set.eq_univ_of_univ_subset fun x _ ↦
          Set.mem_sUnion.mpr ⟨Set.univ, Set.mem_iUnion.mpr ⟨n₀, ?_⟩, Set.mem_univ x⟩
        dsimp only [τ]
        simp [hn₀]
    · push Not at hex
      have hproper : ∀ n, A n ∈ properCoversIn 𝒜 := fun n ↦
        mem_properCoversIn_iff_unrestricted.mpr ⟨hA n, hex n⟩
      have hresp : ∀ n,
          τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) =
            σ.move (List.ofFn fun i : Fin n ↦ A i) (A n) := fun n ↦ by
        dsimp only [τ]
        simp [hex]
      have hun : (⋃ n, (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set (Set X))) =
          ⋃ n, (σ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set (Set X)) :=
        Set.iUnion_congr fun n ↦ by rw [hresp n]
      rw [hun]
      exact properCoversIn_subset_unrestrictedCoversIn 𝒜 (hσ_win A hproper)
  · rintro ⟨σ, hσ_win⟩
    refine ⟨σ.restrict (properCoversIn_subset_unrestrictedCoversIn 𝒜), fun A hA ↦ ?_⟩
    have hA_unr : ∀ n, A n ∈ unrestrictedCoversIn 𝒜 := fun n ↦
      properCoversIn_subset_unrestrictedCoversIn 𝒜 (hA n)
    refine mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_win A hA_unr, fun hu ↦ ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact (mem_properCoversIn_iff_unrestricted.mp (hA n)).2
      (σ.move_subset _ (A n) (hA_unr n) hn)

/-- On a nonempty type $X$, Player II has a winning strategy in
$\mathsf{G}_1(\mathcal{O}(\mathcal{A}), \mathcal{O}(\mathcal{A}))$ iff Player II has a winning
strategy in $\mathsf{G}_1$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasWinningSingleII_properCoversIn_iff_unrestricted [Nonempty X] :
    HasWinningSingleII (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasWinningSingleII (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  constructor
  · rintro ⟨σ, hσ_win⟩
    let fallback (A : Set (Set X)) : Set X :=
      if h : ∃ U ∈ A, x₀ ∈ U then h.choose else Set.univ
    have hfallback_mem : ∀ {A : Set (Set X)}, A ∈ unrestrictedCoversIn 𝒜 → fallback A ∈ A := by
      intro A hA
      have hex : ∃ U ∈ A, x₀ ∈ U :=
        Set.mem_sUnion.mp ((isUnrestrictedCover_iff.mp
          (mem_unrestrictedCoversIn_iff.mp hA).2).symm ▸ Set.mem_univ x₀)
      dsimp only [fallback]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    let τ : SingleGameStrategyII (unrestrictedCoversIn 𝒜) :=
      { move := fun s A ↦
          if Set.univ ∈ A then Set.univ
          else if ∃ B ∈ s, Set.univ ∈ B then fallback A
          else σ.move s A
        move_mem := fun s A hA ↦ by
          split_ifs with hAu hsu
          · exact hAu
          · exact hfallback_mem hA
          · exact σ.move_mem s A (mem_properCoversIn_iff_unrestricted.mpr ⟨hA, hAu⟩) }
    refine ⟨τ, fun A hA ↦ ?_⟩
    by_cases hex : ∃ n, Set.univ ∈ A n
    · obtain ⟨n₀, hn₀⟩ := hex
      refine mem_unrestrictedCoversIn_iff.mpr ⟨?_, isUnrestrictedCover_iff.mpr ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (mem_unrestrictedCoversIn_iff.mp (hA n)).1 (τ.move_mem _ (A n) (hA n))
      · refine Set.eq_univ_of_univ_subset fun x _ ↦
          Set.mem_sUnion.mpr ⟨Set.univ, ⟨n₀, ?_⟩, Set.mem_univ x⟩
        dsimp only [τ]
        simp [hn₀]
    · push Not at hex
      have hproper : ∀ n, A n ∈ properCoversIn 𝒜 := fun n ↦
        mem_properCoversIn_iff_unrestricted.mpr ⟨hA n, hex n⟩
      have hresp : (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) =
          fun n ↦ σ.move (List.ofFn fun i : Fin n ↦ A i) (A n) := funext fun n ↦ by
        dsimp only [τ]
        simp [hex]
      rw [hresp]
      exact properCoversIn_subset_unrestrictedCoversIn 𝒜 (hσ_win A hproper)
  · rintro ⟨σ, hσ_win⟩
    refine ⟨σ.restrict (properCoversIn_subset_unrestrictedCoversIn 𝒜), fun A hA ↦ ?_⟩
    have hA_unr : ∀ n, A n ∈ unrestrictedCoversIn 𝒜 := fun n ↦
      properCoversIn_subset_unrestrictedCoversIn 𝒜 (hA n)
    refine mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_win A hA_unr, fun ⟨n, hn⟩ ↦ ?_⟩
    exact (mem_properCoversIn_iff_unrestricted.mp (hA n)).2
      (hn ▸ σ.move_mem _ (A n) (hA_unr n))

end ProperVsUnrestrictedII

/-! ### Rothberger and Menger games for Player II -/

section RothbergerMengerGamesII

/-- Player II has a winning strategy in the **Rothberger game**
$\mathsf{G}_1(\mathcal{O}, \mathcal{O})$ on open covers of $X$. -/
def HasWinningRothbergerStrategyII (X : Type*) [TopologicalSpace X] : Prop :=
  HasWinningSingleII (openCovers X) (openCovers X)

theorem hasWinningRothbergerStrategyII_def (X : Type*) [TopologicalSpace X] :
    HasWinningRothbergerStrategyII X =
      HasWinningSingleII (openCovers X) (openCovers X) := by rfl

@[simp, grind =]
theorem hasWinningRothbergerStrategyII_iff {X : Type*} [TopologicalSpace X] :
    HasWinningRothbergerStrategyII X ↔
      HasWinningSingleII (openCovers X) (openCovers X) := by rfl

/-- Player II has a winning strategy in the **Menger game**
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$ on open covers of $X$. -/
def HasWinningMengerStrategyII (X : Type*) [TopologicalSpace X] : Prop :=
  HasWinningFinII (openCovers X) (openCovers X)

theorem hasWinningMengerStrategyII_def (X : Type*) [TopologicalSpace X] :
    HasWinningMengerStrategyII X = HasWinningFinII (openCovers X) (openCovers X) := by rfl

@[simp, grind =]
theorem hasWinningMengerStrategyII_iff {X : Type*} [TopologicalSpace X] :
    HasWinningMengerStrategyII X ↔ HasWinningFinII (openCovers X) (openCovers X) := by rfl

/-- Equivalence of `HasWinningMengerStrategyII X` with $\mathsf{G}_{\mathrm{fin}}$ on proper open
covers of $X$. -/
theorem hasWinningMengerStrategyII_iff_properOpenCovers {X : Type*} [TopologicalSpace X] :
    HasWinningMengerStrategyII X ↔
      HasWinningFinII (properOpenCovers X) (properOpenCovers X) := by
  rw [hasWinningMengerStrategyII_iff, openCovers_def, properOpenCovers_def]
  exact hasWinningFinII_properCoversIn_iff_unrestricted.symm

/-- On a nonempty topological space $X$, equivalence of `HasWinningRothbergerStrategyII X` with
$\mathsf{G}_1$ on proper open covers of $X$. -/
theorem hasWinningRothbergerStrategyII_iff_properOpenCovers {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    HasWinningRothbergerStrategyII X ↔
      HasWinningSingleII (properOpenCovers X) (properOpenCovers X) := by
  rw [hasWinningRothbergerStrategyII_iff, openCovers_def, properOpenCovers_def]
  exact hasWinningSingleII_properCoversIn_iff_unrestricted.symm

/-- Explicit open-cover characterization of
`PaperLib.Topology.HasWinningRothbergerStrategyII`. -/
theorem hasWinningRothbergerStrategyII_iff_explicit {X : Type*} [TopologicalSpace X] :
    HasWinningRothbergerStrategyII X ↔
      ∃ σ : List (Set (Set X)) → Set (Set X) → Set X,
        (∀ (s : List (Set (Set X))) (𝒰 : Set (Set X)),
          ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) → σ s 𝒰 ∈ 𝒰) ∧
        ∀ 𝒰 : ℕ → Set (Set X),
          (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ) →
          ⋃ n, σ (List.ofFn fun i : Fin n ↦ 𝒰 i) (𝒰 n) = Set.univ := by
  rw [hasWinningRothbergerStrategyII_iff, hasWinningSingleII_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.move, fun s 𝒰 h𝒰 ↦ τ.move_mem s 𝒰 (mem_openCovers_iff.mpr h𝒰), fun 𝒰 h𝒰 ↦ ?_⟩
    have hcov := hτ 𝒰 fun n ↦ mem_openCovers_iff.mpr (h𝒰 n)
    simpa only [Set.sUnion_range] using (mem_openCovers_iff.mp hcov).2
  · rintro ⟨σ, hstrat, hwin⟩
    let τ : SingleGameStrategyII (openCovers X) :=
      ⟨σ, fun s 𝒰 h𝒰 ↦ hstrat s 𝒰 (mem_openCovers_iff.mp h𝒰)⟩
    refine ⟨τ, fun 𝒰 h𝒰 ↦ mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact (mem_openCovers_iff.mp (h𝒰 n)).1 _ (τ.move_mem _ (𝒰 n) (h𝒰 n))
    · rw [Set.sUnion_range]
      exact hwin 𝒰 fun n ↦ mem_openCovers_iff.mp (h𝒰 n)

/-- Explicit open-cover characterization of
`PaperLib.Topology.HasWinningMengerStrategyII`. -/
theorem hasWinningMengerStrategyII_iff_explicit {X : Type*} [TopologicalSpace X] :
    HasWinningMengerStrategyII X ↔
      ∃ σ : List (Set (Set X)) → Set (Set X) → Finset (Set X),
        (∀ (s : List (Set (Set X))) (𝒰 : Set (Set X)),
          ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) → (σ s 𝒰 : Set (Set X)) ⊆ 𝒰) ∧
        ∀ 𝒰 : ℕ → Set (Set X),
          (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ) →
          ⋃ n, ⋃₀ (σ (List.ofFn fun i : Fin n ↦ 𝒰 i) (𝒰 n) : Set (Set X)) = Set.univ := by
  rw [hasWinningMengerStrategyII_iff, hasWinningFinII_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.move, fun s 𝒰 h𝒰 ↦ τ.move_subset s 𝒰 (mem_openCovers_iff.mpr h𝒰), fun 𝒰 h𝒰 ↦ ?_⟩
    have hcov := hτ 𝒰 fun n ↦ mem_openCovers_iff.mpr (h𝒰 n)
    simpa only [Set.sUnion_iUnion] using (mem_openCovers_iff.mp hcov).2
  · rintro ⟨σ, hstrat, hwin⟩
    let τ : FinGameStrategyII (openCovers X) :=
      ⟨σ, fun s 𝒰 h𝒰 ↦ hstrat s 𝒰 (mem_openCovers_iff.mp h𝒰)⟩
    refine ⟨τ, fun 𝒰 h𝒰 ↦ mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
    · intro U hU
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
      exact (mem_openCovers_iff.mp (h𝒰 n)).1 U (τ.move_subset _ (𝒰 n) (h𝒰 n) hn)
    · rw [Set.sUnion_iUnion]
      exact hwin 𝒰 fun n ↦ mem_openCovers_iff.mp (h𝒰 n)

/-! ### Covering hierarchy for Rothberger and Menger games -/

/-- If Player II has a winning strategy in the Rothberger game on $X$, then $X$ is a Rothberger
space. -/
theorem HasWinningRothbergerStrategyII.isRothbergerSpace {X : Type*} [TopologicalSpace X]
    (h : HasWinningRothbergerStrategyII X) : IsRothbergerSpace X := by
  rw [hasWinningRothbergerStrategyII_iff, openCovers_def] at h
  exact isRothbergerSpace_iff_hasSingleSelection.mpr (HasSingleSelection.of_hasWinningSingleII h)

/-- If Player II has a winning strategy in the Menger game on $X$, then $X$ is a Menger space. -/
theorem HasWinningMengerStrategyII.isMengerSpace {X : Type*} [TopologicalSpace X]
    (h : HasWinningMengerStrategyII X) : IsMengerSpace X := by
  rw [hasWinningMengerStrategyII_iff, openCovers_def] at h
  exact isMengerSpace_iff_hasFinSelection.mpr (HasFinSelection.of_hasWinningFinII h)

/-- Every winning strategy for Player II in the Rothberger game on $X$ induces a winning strategy
for Player II in the Menger game on $X$. -/
theorem HasWinningRothbergerStrategyII.hasWinningMengerStrategyII {X : Type*} [TopologicalSpace X]
    (h : HasWinningRothbergerStrategyII X) : HasWinningMengerStrategyII X :=
  HasWinningFinII.of_hasWinningSingleII h

/-- If Player II has a winning strategy in the Menger game on $X$, then $X$ is a Lindelöf space. -/
theorem HasWinningMengerStrategyII.lindelofSpace {X : Type*} [TopologicalSpace X]
    (h : HasWinningMengerStrategyII X) : LindelofSpace X :=
  h.isMengerSpace.toLindelofSpace

/-- If Player II has a winning strategy in the Rothberger game on $X$, then Player I has no winning
strategy in $\mathsf{G}_1$ on open covers of $X$. -/
theorem HasWinningRothbergerStrategyII.not_hasWinningSingleStrategyOne {X : Type*}
    [TopologicalSpace X] (h : HasWinningRothbergerStrategyII X) :
    ¬ HasWinningSingleStrategyOne (openCovers X) (openCovers X) :=
  fun hOne ↦ not_hasWinningSingleI_and_hasWinningSingleII (openCovers X) (openCovers X)
    ⟨hasWinningSingleI_iff_hasWinningSingleStrategyOne.mpr hOne, h⟩

/-- If Player II has a winning strategy in the Menger game on $X$, then Player I has no winning
strategy in $\mathsf{G}_{\mathrm{fin}}$ on open covers of $X$. -/
theorem HasWinningMengerStrategyII.not_hasWinningFinStrategyOne {X : Type*}
    [TopologicalSpace X] (h : HasWinningMengerStrategyII X) :
    ¬ HasWinningFinStrategyOne (openCovers X) (openCovers X) :=
  fun hOne ↦ not_hasWinningFinI_and_hasWinningFinII (openCovers X) (openCovers X)
    ⟨hasWinningFinI_iff_hasWinningFinStrategyOne.mpr hOne, h⟩

/-- On any compact topological space $X$, Player II has a winning strategy in the Menger game (by
selecting a finite subcover at round $0$ and $\emptyset$ thereafter). -/
theorem HasWinningMengerStrategyII.of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : HasWinningMengerStrategyII X := by
  classical
  rw [hasWinningMengerStrategyII_iff_explicit]
  have hsubcov : ∀ 𝒰 : Set (Set X), ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ Set.univ ⊆ ⋃ U ∈ ℱ, U := fun 𝒰 h𝒰 ↦
    isCompact_univ.elim_finite_subcover_image (b := 𝒰) (c := fun U ↦ U) h𝒰.1
      (fun x _ ↦ by simpa using Set.mem_sUnion.mp (h𝒰.2.symm ▸ Set.mem_univ x))
  let pick (𝒰 : Set (Set X)) : Finset (Set X) :=
    if h : ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ Set.univ ⊆ ⋃ U ∈ ℱ, U then h.choose_spec.2.1.toFinset else ∅
  refine ⟨fun s 𝒰 ↦ if s = [] then pick 𝒰 else ∅, fun s 𝒰 h𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ ?_⟩
  · dsimp only
    split_ifs with hs
    · have hex := hsubcov 𝒰 h𝒰
      dsimp only [pick]
      simp only [hex, ↓reduceDIte, Set.Finite.coe_toFinset]
      exact hex.choose_spec.1
    · simp
  · refine Set.eq_univ_of_univ_subset fun x hx ↦ ?_
    have hex := hsubcov (𝒰 0) (h𝒰 0)
    obtain ⟨U, hUℱ, hxU⟩ := Set.mem_iUnion₂.mp (hex.choose_spec.2.2 hx)
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_sUnion.mpr ⟨U, ?_, hxU⟩⟩
    simp only [List.ofFn_zero, ↓reduceIte, pick, hex, ↓reduceDIte, Set.Finite.coe_toFinset]
    exact hUℱ

/-- On any $\sigma$-compact topological space $X$, Player II has a winning strategy in the Menger
game (by selecting at round $n$ a finite subcover of the $n$-th compact piece). -/
theorem HasWinningMengerStrategyII.of_sigmaCompactSpace {X : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] : HasWinningMengerStrategyII X := by
  classical
  rw [hasWinningMengerStrategyII_iff_explicit]
  have hsubcov : ∀ (n : ℕ) (𝒰 : Set (Set X)), ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ compactCovering X n ⊆ ⋃ U ∈ ℱ, U := fun n 𝒰 h𝒰 ↦
    (isCompact_compactCovering X n).elim_finite_subcover_image (b := 𝒰) (c := fun U ↦ U) h𝒰.1
      (fun x _ ↦ by simpa using Set.mem_sUnion.mp (h𝒰.2.symm ▸ Set.mem_univ x))
  let pick (n : ℕ) (𝒰 : Set (Set X)) : Finset (Set X) :=
    if h : ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ compactCovering X n ⊆ ⋃ U ∈ ℱ, U then
      h.choose_spec.2.1.toFinset
    else ∅
  refine ⟨fun s 𝒰 ↦ pick s.length 𝒰, fun s 𝒰 h𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ ?_⟩
  · have hex := hsubcov s.length 𝒰 h𝒰
    dsimp only [pick]
    simp only [hex, ↓reduceDIte, Set.Finite.coe_toFinset]
    exact hex.choose_spec.1
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← iUnion_compactCovering X]
    refine Set.iUnion_subset fun n x hx ↦ ?_
    have hex := hsubcov n (𝒰 n) (h𝒰 n)
    obtain ⟨U, hUℱ, hxU⟩ := Set.mem_iUnion₂.mp (hex.choose_spec.2.2 hx)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_sUnion.mpr ⟨U, ?_, hxU⟩⟩
    simp only [List.length_ofFn, pick, hex, ↓reduceDIte, Set.Finite.coe_toFinset]
    exact hUℱ

/-- On any empty topological space $X$, Player II has a winning strategy in the Menger game. -/
theorem HasWinningMengerStrategyII.of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    HasWinningMengerStrategyII X :=
  HasWinningMengerStrategyII.of_compactSpace

/-- On any countable nonempty topological space $X$, Player II has a winning strategy in the
Rothberger game (by covering the $n$-th point of an enumeration of $X$ at round $n$). -/
theorem HasWinningRothbergerStrategyII.of_countable {X : Type*} [TopologicalSpace X]
    [Countable X] [Nonempty X] : HasWinningRothbergerStrategyII X := by
  classical
  rw [hasWinningRothbergerStrategyII_iff_explicit]
  obtain ⟨e, he_surj⟩ := exists_surjective_nat X
  let σ : List (Set (Set X)) → Set (Set X) → Set X := fun s 𝒰 ↦
    if h : ∃ U ∈ 𝒰, e s.length ∈ U then h.choose else Set.univ
  refine ⟨σ, fun s 𝒰 h𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · have hex : ∃ U ∈ 𝒰, e s.length ∈ U :=
      Set.mem_sUnion.mp (h𝒰.2.symm ▸ Set.mem_univ (e s.length))
    dsimp only [σ]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec.1
  · obtain ⟨n, rfl⟩ := he_surj x
    have hex : ∃ U ∈ 𝒰 n, e n ∈ U :=
      Set.mem_sUnion.mp ((h𝒰 n).2.symm ▸ Set.mem_univ (e n))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [List.length_ofFn, σ, hex, ↓reduceDIte]
    exact hex.choose_spec.2

/-- On any countable topological space $X$, Player II has a winning strategy in the Menger game. -/
theorem HasWinningMengerStrategyII.of_countable {X : Type*} [TopologicalSpace X] [Countable X] :
    HasWinningMengerStrategyII X := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact HasWinningMengerStrategyII.of_isEmpty
  · exact HasWinningRothbergerStrategyII.of_countable.hasWinningMengerStrategyII

/-! ### Stability under continuous surjections, homeomorphisms, and closed embeddings -/

private def pullCover {X Y : Type*} (f : X → Y) (𝒲 : Set (Set Y)) : Set (Set X) :=
  (fun W ↦ f ⁻¹' W) '' 𝒲

private theorem pullCover_mem_openCovers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {𝒲 : Set (Set Y)} (h𝒲 : 𝒲 ∈ openCovers Y) :
    pullCover f 𝒲 ∈ openCovers X := by
  obtain ⟨ho, hcov⟩ := mem_openCovers_iff.mp h𝒲
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    exact (ho W hW).preimage hf
  · obtain ⟨W, hW, hfxW⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (f x))
    exact Set.mem_sUnion.mpr ⟨f ⁻¹' W, ⟨W, hW, rfl⟩, hfxW⟩

private def pushClosedCover {X Y : Type*} [TopologicalSpace Y] (f : X → Y)
    (𝒰 : Set (Set X)) : Set (Set Y) :=
  {V : Set Y | IsOpen V ∧ f ⁻¹' V ∈ 𝒰} ∪ {(Set.range f)ᶜ}

private theorem pushClosedCover_mem_openCovers {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f) {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ openCovers X) : pushClosedCover f 𝒰 ∈ openCovers Y := by
  obtain ⟨ho, hcov⟩ := mem_openCovers_iff.mp h𝒰
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · rintro V (⟨hV, _⟩ | rfl)
    · exact hV
    · exact hf.isClosed_range.isOpen_compl
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
      obtain ⟨V, hVo, hVU⟩ := hf.isInducing.isOpen_iff.mp (ho U hU)
      exact Set.mem_sUnion.mpr ⟨V, Or.inl ⟨hVo, hVU.symm ▸ hU⟩,
        show x ∈ f ⁻¹' V from hVU.symm ▸ hxU⟩
    · exact Set.mem_sUnion.mpr ⟨(Set.range f)ᶜ, Or.inr rfl, hy⟩

/-- A continuous surjective image of a space in which Player II wins the Rothberger game also
admits a winning strategy for Player II in the Rothberger game. -/
theorem HasWinningRothbergerStrategyII.of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasWinningRothbergerStrategyII X) {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    HasWinningRothbergerStrategyII Y := by
  classical
  let lift (𝒱 : Set (Set Y)) (U : Set X) : Set Y :=
    if h : ∃ V ∈ 𝒱, f ⁻¹' V = U then h.choose else Set.univ
  have hlift : ∀ {𝒱 : Set (Set Y)} {U : Set X}, U ∈ pullCover f 𝒱 →
      lift 𝒱 U ∈ 𝒱 ∧ f ⁻¹' lift 𝒱 U = U := by
    intro 𝒱 U hU
    have hex : ∃ V ∈ 𝒱, f ⁻¹' V = U := hU
    dsimp only [lift]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  refine HasWinningSingleII.transfer (pullCover f) lift
    (fun _ h𝒱 ↦ pullCover_mem_openCovers hf_cont h𝒱)
    (fun _ _ _ hU ↦ (hlift hU).1) (fun 𝒱 h𝒱 U hU hcovX ↦ ?_) hX
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (mem_openCovers_iff.mp (h𝒱 n)).1 _ (hlift (hU n)).1
  · obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨_, ⟨n, rfl⟩, hxUn⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcovX).2.symm ▸ Set.mem_univ x)
    refine Set.mem_sUnion.mpr ⟨lift (𝒱 n) (U n), ⟨n, rfl⟩, ?_⟩
    change x ∈ f ⁻¹' lift (𝒱 n) (U n)
    rwa [(hlift (hU n)).2]

/-- A continuous surjective image of a space in which Player II wins the Menger game also admits a
winning strategy for Player II in the Menger game. -/
theorem HasWinningMengerStrategyII.of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasWinningMengerStrategyII X) {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    HasWinningMengerStrategyII Y := by
  classical
  let lift (𝒱 : Set (Set Y)) (U : Set X) : Set Y :=
    if h : ∃ V ∈ 𝒱, f ⁻¹' V = U then h.choose else Set.univ
  have hlift : ∀ {𝒱 : Set (Set Y)} {U : Set X}, U ∈ pullCover f 𝒱 →
      lift 𝒱 U ∈ 𝒱 ∧ f ⁻¹' lift 𝒱 U = U := by
    intro 𝒱 U hU
    have hex : ∃ V ∈ 𝒱, f ⁻¹' V = U := hU
    dsimp only [lift]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  refine HasWinningFinII.transfer (pullCover f) (fun 𝒱 F ↦ F.image (lift 𝒱))
    (fun _ h𝒱 ↦ pullCover_mem_openCovers hf_cont h𝒱)
    (fun _ _ _ hF V hV ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
      exact (hlift (hF (Finset.mem_coe.mpr hU))).1)
    (fun 𝒱 h𝒱 F hF hcovX ↦ ?_) hX
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · intro V hV
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hV
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
    exact (mem_openCovers_iff.mp (h𝒱 n)).1 _ (hlift (hF n (Finset.mem_coe.mpr hU))).1
  · obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨U, hUun, hxU⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcovX).2.symm ▸ Set.mem_univ x)
    obtain ⟨n, hUn⟩ := Set.mem_iUnion.mp hUun
    refine Set.mem_sUnion.mpr ⟨lift (𝒱 n) U, Set.mem_iUnion.mpr ⟨n, ?_⟩, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hUn))
    · change x ∈ f ⁻¹' lift (𝒱 n) U
      rwa [(hlift (hF n hUn)).2]

/-- Homeomorphic spaces simultaneously satisfy or fail
`PaperLib.Topology.HasWinningRothbergerStrategyII`. -/
theorem Homeomorph.hasWinningRothbergerStrategyII_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasWinningRothbergerStrategyII X ↔ HasWinningRothbergerStrategyII Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphic spaces simultaneously satisfy or fail
`PaperLib.Topology.HasWinningMengerStrategyII`. -/
theorem Homeomorph.hasWinningMengerStrategyII_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasWinningMengerStrategyII X ↔ HasWinningMengerStrategyII Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Every closed embedding into a space where Player II wins the Menger game has a domain where
Player II wins the Menger game. -/
theorem IsClosedEmbedding.hasWinningMengerStrategyII {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f)
    (hY : HasWinningMengerStrategyII Y) : HasWinningMengerStrategyII X := by
  classical
  let mapFin (𝒰 : Set (Set X)) (F : Finset (Set Y)) : Finset (Set X) :=
    F.biUnion fun V ↦ if f ⁻¹' V ∈ 𝒰 then {f ⁻¹' V} else ∅
  have hmapFin_sub : ∀ (𝒰 : Set (Set X)) (F : Finset (Set Y)),
      (mapFin 𝒰 F : Set (Set X)) ⊆ 𝒰 := fun 𝒰 F U hU ↦ by
    simp only [mapFin, Finset.mem_coe, Finset.mem_biUnion] at hU
    obtain ⟨V, _, hUV⟩ := hU
    split_ifs at hUV with hmem
    · rwa [Finset.mem_singleton.mp hUV]
    · simp at hUV
  refine HasWinningFinII.transfer (pushClosedCover f) mapFin
    (fun _ h𝒰 ↦ pushClosedCover_mem_openCovers hf h𝒰)
    (fun 𝒰 _ F _ ↦ hmapFin_sub 𝒰 F) (fun 𝒰 h𝒰 F hF hcovY ↦ ?_) hY
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · intro U hU
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
    exact (mem_openCovers_iff.mp (h𝒰 n)).1 U (hmapFin_sub (𝒰 n) (F n) hn)
  · obtain ⟨V, hVun, hfxV⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcovY).2.symm ▸ Set.mem_univ (f x))
    obtain ⟨n, hVn⟩ := Set.mem_iUnion.mp hVun
    rcases hF n hVn with ⟨_, hpre⟩ | rfl
    · refine Set.mem_sUnion.mpr ⟨f ⁻¹' V, Set.mem_iUnion.mpr ⟨n, ?_⟩, hfxV⟩
      simp only [mapFin, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨V, Finset.mem_coe.mp hVn, by simp [hpre]⟩
    · exact (hfxV ⟨x, rfl⟩).elim

/-- Every closed subspace of a space where Player II wins the Menger game also admits a winning
strategy for Player II in the Menger game. -/
theorem HasWinningMengerStrategyII.of_isClosed {X : Type*} [TopologicalSpace X]
    (hX : HasWinningMengerStrategyII X) {s : Set X} (hs : IsClosed s) :
    HasWinningMengerStrategyII s :=
  IsClosedEmbedding.hasWinningMengerStrategyII hs.isClosedEmbedding_subtypeVal hX

/-- Every nonempty closed embedding into a space where Player II wins the Rothberger game has a
domain where Player II wins the Rothberger game. -/
theorem IsClosedEmbedding.hasWinningRothbergerStrategyII {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} (hf : IsClosedEmbedding f)
    (hY : HasWinningRothbergerStrategyII Y) : HasWinningRothbergerStrategyII X := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let fallback (𝒰 : Set (Set X)) : Set X :=
    if h : ∃ U ∈ 𝒰, x₀ ∈ U then h.choose else Set.univ
  let mapElt (𝒰 : Set (Set X)) (V : Set Y) : Set X :=
    if f ⁻¹' V ∈ 𝒰 then f ⁻¹' V else fallback 𝒰
  have hmapElt_mem : ∀ {𝒰 : Set (Set X)}, 𝒰 ∈ openCovers X → ∀ V, mapElt 𝒰 V ∈ 𝒰 := by
    intro 𝒰 h𝒰 V
    dsimp only [mapElt]
    split_ifs with hmem
    · exact hmem
    · have hex : ∃ U ∈ 𝒰, x₀ ∈ U :=
        Set.mem_sUnion.mp ((mem_openCovers_iff.mp h𝒰).2.symm ▸ Set.mem_univ x₀)
      dsimp only [fallback]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
  refine HasWinningSingleII.transfer (pushClosedCover f) mapElt
    (fun _ h𝒰 ↦ pushClosedCover_mem_openCovers hf h𝒰)
    (fun _ h𝒰 V _ ↦ hmapElt_mem h𝒰 V) (fun 𝒰 h𝒰 V hV hcovY ↦ ?_) hY
  refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (mem_openCovers_iff.mp (h𝒰 n)).1 _ (hmapElt_mem (h𝒰 n) (V n))
  · obtain ⟨_, ⟨n, rfl⟩, hfxV⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcovY).2.symm ▸ Set.mem_univ (f x))
    rcases hV n with ⟨_, hpre⟩ | hEq
    · refine Set.mem_sUnion.mpr ⟨mapElt (𝒰 n) (V n), ⟨n, rfl⟩, ?_⟩
      dsimp only [mapElt]
      simp only [hpre, ↓reduceIte]
      exact hfxV
    · rw [hEq] at hfxV
      exact (hfxV ⟨x, rfl⟩).elim

/-- Every nonempty closed subspace of a space where Player II wins the Rothberger game also admits
a winning strategy for Player II in the Rothberger game. -/
theorem HasWinningRothbergerStrategyII.of_isClosed {X : Type*} [TopologicalSpace X]
    (hX : HasWinningRothbergerStrategyII X) {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) :
    HasWinningRothbergerStrategyII s :=
  let _ : Nonempty s := hne.to_subtype
  IsClosedEmbedding.hasWinningRothbergerStrategyII hs.isClosedEmbedding_subtypeVal hX

end RothbergerMengerGamesII

/-! ### Separating witnesses -/

section PlayerTwoWitnesses

/-- Player II has a winning strategy in the Menger game on `Empty`. -/
theorem hasWinningMengerStrategyII_empty : HasWinningMengerStrategyII Empty :=
  HasWinningMengerStrategyII.of_isEmpty

/-- Player II has no winning strategy in the Rothberger game on `Empty` (since `Empty` is not a
Rothberger space). -/
theorem not_hasWinningRothbergerStrategyII_empty : ¬ HasWinningRothbergerStrategyII Empty :=
  fun h ↦ not_isRothbergerSpace_empty h.isRothbergerSpace

/-- Player II has a winning strategy in the Rothberger game on $\mathbb{N}$. -/
theorem hasWinningRothbergerStrategyII_nat : HasWinningRothbergerStrategyII ℕ :=
  HasWinningRothbergerStrategyII.of_countable

/-- Player II has a winning strategy in the Rothberger game on $\mathbb{Q}$. -/
theorem hasWinningRothbergerStrategyII_rat : HasWinningRothbergerStrategyII ℚ :=
  HasWinningRothbergerStrategyII.of_countable

/-- Player II has a winning strategy in the Menger game on the compact unit interval $[0, 1]$. -/
theorem hasWinningMengerStrategyII_Icc_zero_one :
    HasWinningMengerStrategyII (Set.Icc (0 : ℝ) 1) :=
  HasWinningMengerStrategyII.of_compactSpace

/-- Player II has no winning strategy in the Rothberger game on $[0, 1]$. -/
theorem not_hasWinningRothbergerStrategyII_Icc_zero_one :
    ¬ HasWinningRothbergerStrategyII (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isRothbergerSpace_Icc_zero_one h.isRothbergerSpace

/-- Player II has a winning strategy in the Menger game on $\mathbb{R}$. -/
theorem hasWinningMengerStrategyII_real : HasWinningMengerStrategyII ℝ :=
  HasWinningMengerStrategyII.of_sigmaCompactSpace

/-- Player II has no winning strategy in the Rothberger game on $\mathbb{R}$. -/
theorem not_hasWinningRothbergerStrategyII_real : ¬ HasWinningRothbergerStrategyII ℝ :=
  fun h ↦ not_isRothbergerSpace_real h.isRothbergerSpace

/-- Player II has no winning strategy in the Menger game on the Baire space
$\mathbb{N}^{\mathbb{N}}$. -/
theorem not_hasWinningMengerStrategyII_baire : ¬ HasWinningMengerStrategyII (ℕ → ℕ) :=
  fun h ↦ not_isMengerSpace_baire h.isMengerSpace

end PlayerTwoWitnesses

end PaperLib.Topology

end
