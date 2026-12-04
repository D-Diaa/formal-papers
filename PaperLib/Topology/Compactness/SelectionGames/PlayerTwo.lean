module

public import PaperLib.Topology.Compactness.SelectionGames.Basic

/-!
# Player II Strategies, Sequence-Target Games, Injective Games, and Duality

This module extends `PaperLib.Topology.Compactness.SelectionGames.Basic` with:

- **Player II strategies in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$**:
  `PaperLib.Topology.IsSingleGameStrategyTwo`, `PaperLib.Topology.singlePlayTwo`,
  `PaperLib.Topology.IsWinningSingleTwo`, and `PaperLib.Topology.HasWinningSingleStrategyTwo`,
  together with the exclusivity bridge
  `PaperLib.Topology.HasWinningSingleStrategyOne.not_hasWinningSingleStrategyTwo`.
- **Sequence-target selection principles and games** $(\mathrm{S}_1)(\mathcal{F}, \mathcal{B})$
  and $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$ for $\mathcal{B} \subseteq Y^{\mathbb{N}}$:
  `PaperLib.Topology.HasSeqTargetSingleSelection`, `PaperLib.Topology.IsWinningSeqSingleOne`,
  `PaperLib.Topology.HasWinningSeqSingleStrategyOne`, `PaperLib.Topology.IsWinningSeqSingleTwo`,
  and `PaperLib.Topology.HasWinningSeqSingleStrategyTwo`, together with selection--game bridges.
- **Injective single-selection principles and games** $\mathrm{S}_1^*(\mathcal{F}, \mathcal{G})$
  and $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$:
  `PaperLib.Topology.HasInjectiveSingleSelection`, `PaperLib.Topology.IsLegalInjectivePlay`,
  `PaperLib.Topology.IsWinningInjectiveOne`, `PaperLib.Topology.HasWinningInjectiveStrategyOne`,
  `PaperLib.Topology.IsInjectiveGameStrategyTwo`, `PaperLib.Topology.IsWinningInjectiveTwo`, and
  `PaperLib.Topology.HasWinningInjectiveStrategyTwo`, together with selection--game bridges.
- **Aurichi--Dias game duality**: `PaperLib.Topology.AreDualGames`, symmetry, and concrete
  `[Nontrivial]` witnesses on $\mathbb{N}$.

## Main declarations

- `PaperLib.Topology.IsSingleGameStrategyTwo`, `PaperLib.Topology.singlePlayTwo`,
  `PaperLib.Topology.IsWinningSingleTwo`, `PaperLib.Topology.HasWinningSingleStrategyTwo`,
  `PaperLib.Topology.HasWinningSingleStrategyOne.not_hasWinningSingleStrategyTwo`.
- `PaperLib.Topology.HasSeqTargetSingleSelection`, `PaperLib.Topology.IsWinningSeqSingleOne`,
  `PaperLib.Topology.HasWinningSeqSingleStrategyOne`, `PaperLib.Topology.IsWinningSeqSingleTwo`,
  `PaperLib.Topology.HasWinningSeqSingleStrategyTwo`,
  `PaperLib.Topology.HasSeqTargetSingleSelection.of_not_hasWinningSeqSingleStrategyOne`,
  `PaperLib.Topology.HasWinningSeqSingleStrategyOne.not_hasWinningSeqSingleStrategyTwo`.
- `PaperLib.Topology.HasInjectiveSingleSelection`, `PaperLib.Topology.IsLegalInjectivePlay`,
  `PaperLib.Topology.IsWinningInjectiveOne`, `PaperLib.Topology.HasWinningInjectiveStrategyOne`,
  `PaperLib.Topology.IsInjectiveGameStrategyTwo`, `PaperLib.Topology.IsWinningInjectiveTwo`,
  `PaperLib.Topology.HasWinningInjectiveStrategyTwo`,
  `PaperLib.Topology.HasInjectiveSingleSelection.of_not_hasWinningInjectiveStrategyOne`,
  `PaperLib.Topology.HasWinningInjectiveStrategyOne.not_hasWinningInjectiveStrategyTwo`.
- `PaperLib.Topology.AreDualGames`, `PaperLib.Topology.AreDualGames.symm`,
  `PaperLib.Topology.hasWinningSingleStrategyTwo_properCoversIn_nat`,
  `PaperLib.Topology.not_hasInjectiveSingleSelection_cofinite_nat`,
  `PaperLib.Topology.hasWinningInjectiveStrategyOne_cofinite_finite_nat`.
-/

public section

open _root_.Topology

namespace PaperLib.Topology

/-! ### Player II in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ -/

section PlayerTwoSingleGame

variable {Y : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}

/-- A Player II strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$: given the history of
previous Player I moves `s : List (Set Y)` in $\mathcal{F}$ and the current move `A ∈ ℱ`, it
returns an element `μ s A ∈ A`. -/
def IsSingleGameStrategyTwo (ℱ : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) : Prop :=
  ∀ s : List (Set Y), (∀ B ∈ s, B ∈ ℱ) → ∀ A ∈ ℱ, μ s A ∈ A

theorem isSingleGameStrategyTwo_def (ℱ : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) :
    IsSingleGameStrategyTwo ℱ μ =
      (∀ s : List (Set Y), (∀ B ∈ s, B ∈ ℱ) → ∀ A ∈ ℱ, μ s A ∈ A) := by rfl

@[grind =]
theorem isSingleGameStrategyTwo_iff {ℱ : Set (Set Y)} {μ : List (Set Y) → Set Y → Y} :
    IsSingleGameStrategyTwo ℱ μ ↔
      ∀ s : List (Set Y), (∀ B ∈ s, B ∈ ℱ) → ∀ A ∈ ℱ, μ s A ∈ A := by rfl

/-- Evaluating a valid Player II strategy at a legal finite history and move in $\mathcal{F}$
yields an element of the current move. -/
theorem IsSingleGameStrategyTwo.mem {μ : List (Set Y) → Set Y → Y}
    (h : IsSingleGameStrategyTwo ℱ μ) {s : List (Set Y)} (hs : ∀ B ∈ s, B ∈ ℱ)
    {A : Set Y} (hA : A ∈ ℱ) : μ s A ∈ A :=
  h s hs A hA

/-- Shrinking $\mathcal{F}$ preserves validity of a Player II strategy. -/
theorem IsSingleGameStrategyTwo.mono {μ : List (Set Y) → Set Y → Y}
    (h : IsSingleGameStrategyTwo ℱ μ) (hℱ : ℱ' ⊆ ℱ) : IsSingleGameStrategyTwo ℱ' μ :=
  fun s hs A hA ↦ h s (fun B hB ↦ hℱ (hs B hB)) A (hℱ hA)

/-- The sequence of Player II moves produced by strategy `μ` against a sequence `A` of
Player I moves. -/
def singlePlayTwo (μ : List (Set Y) → Set Y → Y) (A : ℕ → Set Y) (n : ℕ) : Y :=
  μ (List.ofFn fun i : Fin n ↦ A i) (A n)

theorem singlePlayTwo_def (μ : List (Set Y) → Set Y → Y) (A : ℕ → Set Y) (n : ℕ) :
    singlePlayTwo μ A n = μ (List.ofFn fun i : Fin n ↦ A i) (A n) := by rfl

@[simp, grind =]
theorem singlePlayTwo_apply (μ : List (Set Y) → Set Y → Y) (A : ℕ → Set Y) (n : ℕ) :
    singlePlayTwo μ A n = μ (List.ofFn fun i : Fin n ↦ A i) (A n) := by rfl

/-- Every move in `singlePlayTwo μ A` belongs to `A n` when `μ` is a valid Player II strategy
and `A` takes values in $\mathcal{F}$. -/
theorem IsSingleGameStrategyTwo.play_mem {μ : List (Set Y) → Set Y → Y}
    (hμ : IsSingleGameStrategyTwo ℱ μ) {A : ℕ → Set Y} (hA : ∀ n, A n ∈ ℱ) (n : ℕ) :
    singlePlayTwo μ A n ∈ A n := by
  refine hμ _ (fun B hB ↦ ?_) (A n) (hA n)
  rw [List.mem_ofFn] at hB
  rcases hB with ⟨i, rfl⟩
  exact hA i

/-- A strategy `μ` is winning for Player II in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ if it
is a valid $\mathcal{F}$-strategy and every play against a sequence in $\mathcal{F}$ has range
in $\mathcal{G}$. -/
def IsWinningSingleTwo (ℱ 𝒢 : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) : Prop :=
  IsSingleGameStrategyTwo ℱ μ ∧
    ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢

theorem isWinningSingleTwo_def (ℱ 𝒢 : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) :
    IsWinningSingleTwo ℱ 𝒢 μ =
      (IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢) := by rfl

@[grind =]
theorem isWinningSingleTwo_iff {ℱ 𝒢 : Set (Set Y)} {μ : List (Set Y) → Set Y → Y} :
    IsWinningSingleTwo ℱ 𝒢 μ ↔
      IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢 := by rfl

/-- Monotonicity of `IsWinningSingleTwo`: shrinking $\mathcal{F}$ and enlarging $\mathcal{G}$
preserves winning strategies for Player II. -/
theorem IsWinningSingleTwo.mono {μ : List (Set Y) → Set Y → Y} (h : IsWinningSingleTwo ℱ 𝒢 μ)
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : IsWinningSingleTwo ℱ' 𝒢' μ :=
  ⟨h.1.mono hℱ, fun A hA ↦ h𝒢 (h.2 A fun n ↦ hℱ (hA n))⟩

/-- Player II has a winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$. -/
def HasWinningSingleStrategyTwo (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ μ, IsWinningSingleTwo ℱ 𝒢 μ

theorem hasWinningSingleStrategyTwo_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningSingleStrategyTwo ℱ 𝒢 = ∃ μ, IsWinningSingleTwo ℱ 𝒢 μ := by rfl

@[grind =]
theorem hasWinningSingleStrategyTwo_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSingleStrategyTwo ℱ 𝒢 ↔ ∃ μ, IsWinningSingleTwo ℱ 𝒢 μ := by rfl

/-- Monotonicity of `HasWinningSingleStrategyTwo`: shrinking $\mathcal{F}$ and enlarging
$\mathcal{G}$ preserves existence of a winning Player II strategy. -/
theorem HasWinningSingleStrategyTwo.mono (h : HasWinningSingleStrategyTwo ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ)
    (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningSingleStrategyTwo ℱ' 𝒢' :=
  let ⟨μ, hμ⟩ := h; ⟨μ, hμ.mono hℱ h𝒢⟩

/-- Simultaneous joint play of a Player I strategy `σ` against a Player II strategy `μ`. -/
private noncomputable def jointSinglePlay (σ : List Y → Set Y) (μ : List (Set Y) → Set Y → Y) :
    ℕ → Set Y × Y :=
  WellFounded.fix Nat.lt_wfRel.wf fun n prev ↦
    let A := σ (List.ofFn fun i : Fin n ↦ (prev i.1 i.2).2)
    let u := μ (List.ofFn fun i : Fin n ↦ (prev i.1 i.2).1) A
    (A, u)

private lemma jointSinglePlay_eq (σ : List Y → Set Y) (μ : List (Set Y) → Set Y → Y) (n : ℕ) :
    jointSinglePlay σ μ n =
      (σ (List.ofFn fun i : Fin n ↦ (jointSinglePlay σ μ i).2),
       μ (List.ofFn fun i : Fin n ↦ (jointSinglePlay σ μ i).1)
         (σ (List.ofFn fun i : Fin n ↦ (jointSinglePlay σ μ i).2))) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ n

/-- If Player I has a winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$, then Player II
does not have a winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$. -/
theorem HasWinningSingleStrategyOne.not_hasWinningSingleStrategyTwo
    (h : HasWinningSingleStrategyOne ℱ 𝒢) : ¬ HasWinningSingleStrategyTwo ℱ 𝒢 := by
  rintro ⟨μ, hμ_strat, hμ_win⟩
  obtain ⟨σ, hσ⟩ := hasWinningSingleStrategyOne_iff.mp h
  rw [isWinningSingleOne_iff] at hσ
  obtain ⟨hσ_strat, hσ_win⟩ := hσ
  let A : ℕ → Set Y := fun n ↦ (jointSinglePlay σ μ n).1
  let u : ℕ → Y := fun n ↦ (jointSinglePlay σ μ n).2
  have hA_mem : ∀ n, A n ∈ ℱ := fun n ↦ by
    dsimp only [A]
    rw [jointSinglePlay_eq]
    exact hσ_strat.mem _
  have hu_eq : u = singlePlayTwo μ A := funext fun n ↦ by
    dsimp only [u, A, singlePlayTwo]
    rw [jointSinglePlay_eq]
  have hu_legal : IsLegalSinglePlay σ u := isLegalSinglePlay_iff.mpr fun n ↦ by
    have hmem : u n ∈ A n := by
      rw [hu_eq]
      exact hμ_strat.play_mem hA_mem n
    dsimp only [A] at hmem
    rwa [jointSinglePlay_eq] at hmem
  exact hσ_win u hu_legal (hu_eq ▸ hμ_win A hA_mem)

end PlayerTwoSingleGame

/-! ### Sequence-target selection $(\mathrm{S}_1)(\mathcal{F}, \mathcal{B})$ and game
$(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$ -/

section SeqTargetSelection

variable {Y : Type*} {ℱ ℱ' : Set (Set Y)} {ℬ ℬ' : Set (ℕ → Y)}

/-- Sequence-target selection principle $(\mathrm{S}_1)(\mathcal{F}, \mathcal{B})$: for every
sequence $(U_n)_{n \in \mathbb{N}}$ in $\mathcal{F}$ there exists a sequence
$(u_n)_{n \in \mathbb{N}} \in \mathcal{B}$ with $u_n \in U_n$ for all $n$. -/
def HasSeqTargetSingleSelection (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) : Prop :=
  ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ u ∈ ℬ

theorem hasSeqTargetSingleSelection_def (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) :
    HasSeqTargetSingleSelection ℱ ℬ =
      (∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ u ∈ ℬ) := by rfl

@[grind =]
theorem hasSeqTargetSingleSelection_iff {ℱ : Set (Set Y)} {ℬ : Set (ℕ → Y)} :
    HasSeqTargetSingleSelection ℱ ℬ ↔
      ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) → ∃ u : ℕ → Y, (∀ n, u n ∈ U n) ∧ u ∈ ℬ := by rfl

/-- Monotonicity of `HasSeqTargetSingleSelection` in both parameters. -/
theorem HasSeqTargetSingleSelection.mono (h : HasSeqTargetSingleSelection ℱ ℬ) (hℱ : ℱ' ⊆ ℱ)
    (hℬ : ℬ ⊆ ℬ') : HasSeqTargetSingleSelection ℱ' ℬ' := fun U hU ↦
  let ⟨u, hu, hmem⟩ := h U fun n ↦ hℱ (hU n); ⟨u, hu, hℬ hmem⟩

/-- A strategy `σ` is winning for Player I in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$ if it
is a valid $\mathcal{F}$-strategy and every legal play `u` satisfies `u ∉ ℬ`. -/
def IsWinningSeqSingleOne (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) (σ : List Y → Set Y) : Prop :=
  IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → u ∉ ℬ

theorem isWinningSeqSingleOne_def (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) (σ : List Y → Set Y) :
    IsWinningSeqSingleOne ℱ ℬ σ =
      (IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → u ∉ ℬ) := by rfl

@[grind =]
theorem isWinningSeqSingleOne_iff {ℱ : Set (Set Y)} {ℬ : Set (ℕ → Y)} {σ : List Y → Set Y} :
    IsWinningSeqSingleOne ℱ ℬ σ ↔
      IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → u ∉ ℬ := by rfl

/-- Monotonicity of `IsWinningSeqSingleOne`: enlarging $\mathcal{F}$ and shrinking $\mathcal{B}$
preserves winning Player I strategies. -/
theorem IsWinningSeqSingleOne.mono {σ : List Y → Set Y} (h : IsWinningSeqSingleOne ℱ ℬ σ)
    (hℱ : ℱ ⊆ ℱ') (hℬ : ℬ' ⊆ ℬ) : IsWinningSeqSingleOne ℱ' ℬ' σ :=
  ⟨h.1.mono hℱ, fun u hu hmem ↦ h.2 u hu (hℬ hmem)⟩

/-- Player I has a winning strategy in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$. -/
def HasWinningSeqSingleStrategyOne (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) : Prop :=
  ∃ σ, IsWinningSeqSingleOne ℱ ℬ σ

theorem hasWinningSeqSingleStrategyOne_def (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) :
    HasWinningSeqSingleStrategyOne ℱ ℬ = ∃ σ, IsWinningSeqSingleOne ℱ ℬ σ := by rfl

@[grind =]
theorem hasWinningSeqSingleStrategyOne_iff {ℱ : Set (Set Y)} {ℬ : Set (ℕ → Y)} :
    HasWinningSeqSingleStrategyOne ℱ ℬ ↔ ∃ σ, IsWinningSeqSingleOne ℱ ℬ σ := by rfl

/-- Monotonicity of `HasWinningSeqSingleStrategyOne`. -/
theorem HasWinningSeqSingleStrategyOne.mono (h : HasWinningSeqSingleStrategyOne ℱ ℬ)
    (hℱ : ℱ ⊆ ℱ') (hℬ : ℬ' ⊆ ℬ) : HasWinningSeqSingleStrategyOne ℱ' ℬ' :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.mono hℱ hℬ⟩

/-- A strategy `μ` is winning for Player II in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$ if it
is a valid Player II $\mathcal{F}$-strategy and every play against a sequence in $\mathcal{F}$
belongs to $\mathcal{B}$. -/
def IsWinningSeqSingleTwo (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y))
    (μ : List (Set Y) → Set Y → Y) : Prop :=
  IsSingleGameStrategyTwo ℱ μ ∧
    ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → singlePlayTwo μ A ∈ ℬ

theorem isWinningSeqSingleTwo_def (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y))
    (μ : List (Set Y) → Set Y → Y) :
    IsWinningSeqSingleTwo ℱ ℬ μ =
      (IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → singlePlayTwo μ A ∈ ℬ) := by rfl

@[grind =]
theorem isWinningSeqSingleTwo_iff {ℱ : Set (Set Y)} {ℬ : Set (ℕ → Y)}
    {μ : List (Set Y) → Set Y → Y} :
    IsWinningSeqSingleTwo ℱ ℬ μ ↔
      IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → singlePlayTwo μ A ∈ ℬ := by rfl

/-- Monotonicity of `IsWinningSeqSingleTwo`. -/
theorem IsWinningSeqSingleTwo.mono {μ : List (Set Y) → Set Y → Y}
    (h : IsWinningSeqSingleTwo ℱ ℬ μ) (hℱ : ℱ' ⊆ ℱ) (hℬ : ℬ ⊆ ℬ') :
    IsWinningSeqSingleTwo ℱ' ℬ' μ :=
  ⟨h.1.mono hℱ, fun A hA ↦ hℬ (h.2 A fun n ↦ hℱ (hA n))⟩

/-- Player II has a winning strategy in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$. -/
def HasWinningSeqSingleStrategyTwo (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) : Prop :=
  ∃ μ, IsWinningSeqSingleTwo ℱ ℬ μ

theorem hasWinningSeqSingleStrategyTwo_def (ℱ : Set (Set Y)) (ℬ : Set (ℕ → Y)) :
    HasWinningSeqSingleStrategyTwo ℱ ℬ = ∃ μ, IsWinningSeqSingleTwo ℱ ℬ μ := by rfl

@[grind =]
theorem hasWinningSeqSingleStrategyTwo_iff {ℱ : Set (Set Y)} {ℬ : Set (ℕ → Y)} :
    HasWinningSeqSingleStrategyTwo ℱ ℬ ↔ ∃ μ, IsWinningSeqSingleTwo ℱ ℬ μ := by rfl

/-- Monotonicity of `HasWinningSeqSingleStrategyTwo`. -/
theorem HasWinningSeqSingleStrategyTwo.mono (h : HasWinningSeqSingleStrategyTwo ℱ ℬ)
    (hℱ : ℱ' ⊆ ℱ) (hℬ : ℬ ⊆ ℬ') : HasWinningSeqSingleStrategyTwo ℱ' ℬ' :=
  let ⟨μ, hμ⟩ := h; ⟨μ, hμ.mono hℱ hℬ⟩

/-- If Player I has no winning strategy in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$, then
$(\mathrm{S}_1)(\mathcal{F}, \mathcal{B})$ holds. -/
theorem HasSeqTargetSingleSelection.of_not_hasWinningSeqSingleStrategyOne
    (h : ¬ HasWinningSeqSingleStrategyOne ℱ ℬ) : HasSeqTargetSingleSelection ℱ ℬ := by
  rw [hasSeqTargetSingleSelection_iff]
  intro U hU
  let σ : List Y → Set Y := fun s ↦ U s.length
  have hσ_strat : IsSingleGameStrategy ℱ σ := isSingleGameStrategy_iff.mpr fun s ↦ hU s.length
  have hnot : ¬ IsWinningSeqSingleOne ℱ ℬ σ := fun hwin ↦ h ⟨σ, hwin⟩
  rw [isWinningSeqSingleOne_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu_legal, hu_mem⟩ := hnot hσ_strat
  refine ⟨u, fun n ↦ ?_, hu_mem⟩
  simpa [σ, List.length_ofFn] using hu_legal.mem n

/-- If Player I has a winning strategy in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$, then
Player II does not have a winning strategy in $(\mathsf{G}_1)(\mathcal{F}, \mathcal{B})$. -/
theorem HasWinningSeqSingleStrategyOne.not_hasWinningSeqSingleStrategyTwo
    (h : HasWinningSeqSingleStrategyOne ℱ ℬ) : ¬ HasWinningSeqSingleStrategyTwo ℱ ℬ := by
  rintro ⟨μ, hμ_strat, hμ_win⟩
  obtain ⟨σ, hσ_strat, hσ_win⟩ := h
  let A : ℕ → Set Y := fun n ↦ (jointSinglePlay σ μ n).1
  let u : ℕ → Y := fun n ↦ (jointSinglePlay σ μ n).2
  have hA_mem : ∀ n, A n ∈ ℱ := fun n ↦ by
    dsimp only [A]; rw [jointSinglePlay_eq]; exact hσ_strat.mem _
  have hu_eq : u = singlePlayTwo μ A := funext fun n ↦ by
    dsimp only [u, A, singlePlayTwo]; rw [jointSinglePlay_eq]
  have hu_legal : IsLegalSinglePlay σ u := isLegalSinglePlay_iff.mpr fun n ↦ by
    have hmem : u n ∈ A n := by rw [hu_eq]; exact hμ_strat.play_mem hA_mem n
    dsimp only [A] at hmem; rwa [jointSinglePlay_eq] at hmem
  exact hσ_win u hu_legal (hu_eq ▸ hμ_win A hA_mem)

end SeqTargetSelection

/-! ### Injective selection $\mathrm{S}_1^*(\mathcal{F}, \mathcal{G})$ and game
$\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$ -/

section InjectiveSelection

variable {Y : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}

/-- Injective single-selection principle $\mathrm{S}_1^*(\mathcal{F}, \mathcal{G})$: for every
sequence $(U_n)_{n \in \mathbb{N}}$ in $\mathcal{F}$ there exists an injective sequence
$(u_n)_{n \in \mathbb{N}}$ with $u_n \in U_n$ for all $n$ and $\{u_n : n \in \mathbb{N}\} \in
\mathcal{G}$. -/
def HasInjectiveSingleSelection (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) →
    ∃ u : ℕ → Y, Function.Injective u ∧ (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢

theorem hasInjectiveSingleSelection_def (ℱ 𝒢 : Set (Set Y)) :
    HasInjectiveSingleSelection ℱ 𝒢 =
      (∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) →
        ∃ u : ℕ → Y, Function.Injective u ∧ (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢) := by rfl

@[grind =]
theorem hasInjectiveSingleSelection_iff {ℱ 𝒢 : Set (Set Y)} :
    HasInjectiveSingleSelection ℱ 𝒢 ↔
      ∀ U : ℕ → Set Y, (∀ n, U n ∈ ℱ) →
        ∃ u : ℕ → Y, Function.Injective u ∧ (∀ n, u n ∈ U n) ∧ Set.range u ∈ 𝒢 := by rfl

/-- Monotonicity of `HasInjectiveSingleSelection`. -/
theorem HasInjectiveSingleSelection.mono (h : HasInjectiveSingleSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ)
    (h𝒢 : 𝒢 ⊆ 𝒢') : HasInjectiveSingleSelection ℱ' 𝒢' := fun U hU ↦
  let ⟨u, hinj, hu, hr⟩ := h U fun n ↦ hℱ (hU n); ⟨u, hinj, hu, h𝒢 hr⟩

/-- Every injective single-selection property implies the unrestricted single-selection property.
-/
theorem HasInjectiveSingleSelection.hasSingleSelection (h : HasInjectiveSingleSelection ℱ 𝒢) :
    HasSingleSelection ℱ 𝒢 := hasSingleSelection_iff.mpr fun U hU ↦
  let ⟨u, _, hu, hr⟩ := h U hU; ⟨u, hu, hr⟩

/-- A sequence $u : \mathbb{N} \to Y$ is a legal Player II play against $\sigma$ in
$\mathsf{G}_1^*$ if it is a legal $\mathsf{G}_1$ play against $\sigma$ and injective. -/
def IsLegalInjectivePlay (σ : List Y → Set Y) (u : ℕ → Y) : Prop :=
  IsLegalSinglePlay σ u ∧ Function.Injective u

theorem isLegalInjectivePlay_def (σ : List Y → Set Y) (u : ℕ → Y) :
    IsLegalInjectivePlay σ u = (IsLegalSinglePlay σ u ∧ Function.Injective u) := by rfl

@[simp, grind =]
theorem isLegalInjectivePlay_iff {σ : List Y → Set Y} {u : ℕ → Y} :
    IsLegalInjectivePlay σ u ↔ IsLegalSinglePlay σ u ∧ Function.Injective u := by rfl

/-- A legal play in $\mathsf{G}_1^*$ against a pointwise smaller strategy $\tau$ remains legal
against $\sigma$. -/
theorem IsLegalInjectivePlay.of_subset {σ τ : List Y → Set Y} {u : ℕ → Y}
    (h : IsLegalInjectivePlay τ u) (hsub : ∀ s, τ s ⊆ σ s) : IsLegalInjectivePlay σ u :=
  ⟨h.1.of_subset hsub, h.2⟩

/-- A strategy `σ` is winning for Player I in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$ if it
is a valid $\mathcal{F}$-strategy and every injective legal play `u` has
$\mathrm{range}(u) \notin \mathcal{G}$. -/
def IsWinningInjectiveOne (ℱ 𝒢 : Set (Set Y)) (σ : List Y → Set Y) : Prop :=
  IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalInjectivePlay σ u → Set.range u ∉ 𝒢

theorem isWinningInjectiveOne_def (ℱ 𝒢 : Set (Set Y)) (σ : List Y → Set Y) :
    IsWinningInjectiveOne ℱ 𝒢 σ =
      (IsSingleGameStrategy ℱ σ ∧
        ∀ u : ℕ → Y, IsLegalInjectivePlay σ u → Set.range u ∉ 𝒢) := by rfl

@[grind =]
theorem isWinningInjectiveOne_iff {ℱ 𝒢 : Set (Set Y)} {σ : List Y → Set Y} :
    IsWinningInjectiveOne ℱ 𝒢 σ ↔
      IsSingleGameStrategy ℱ σ ∧
        ∀ u : ℕ → Y, IsLegalInjectivePlay σ u → Set.range u ∉ 𝒢 := by rfl

/-- Monotonicity of `IsWinningInjectiveOne`. -/
theorem IsWinningInjectiveOne.mono {σ : List Y → Set Y} (h : IsWinningInjectiveOne ℱ 𝒢 σ)
    (hℱ : ℱ ⊆ ℱ') (h𝒢 : 𝒢' ⊆ 𝒢) : IsWinningInjectiveOne ℱ' 𝒢' σ :=
  ⟨h.1.mono hℱ, fun u hu hmem ↦ h.2 u hu (h𝒢 hmem)⟩

/-- Player I has a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
def HasWinningInjectiveStrategyOne (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ σ, IsWinningInjectiveOne ℱ 𝒢 σ

theorem hasWinningInjectiveStrategyOne_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningInjectiveStrategyOne ℱ 𝒢 = ∃ σ, IsWinningInjectiveOne ℱ 𝒢 σ := by rfl

@[grind =]
theorem hasWinningInjectiveStrategyOne_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningInjectiveStrategyOne ℱ 𝒢 ↔ ∃ σ, IsWinningInjectiveOne ℱ 𝒢 σ := by rfl

/-- Monotonicity of `HasWinningInjectiveStrategyOne`. -/
theorem HasWinningInjectiveStrategyOne.mono (h : HasWinningInjectiveStrategyOne ℱ 𝒢)
    (hℱ : ℱ ⊆ ℱ') (h𝒢 : 𝒢' ⊆ 𝒢) : HasWinningInjectiveStrategyOne ℱ' 𝒢' :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.mono hℱ h𝒢⟩

/-- Every winning Player I strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ is also winning in
$\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
theorem IsWinningSingleOne.isWinningInjectiveOne {σ : List Y → Set Y}
    (h : IsWinningSingleOne ℱ 𝒢 σ) : IsWinningInjectiveOne ℱ 𝒢 σ := by
  rw [isWinningSingleOne_iff] at h
  exact ⟨h.1, fun u hu ↦ h.2 u hu.1⟩

/-- If Player I has a winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$, then Player I
has a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
theorem HasWinningSingleStrategyOne.hasWinningInjectiveStrategyOne
    (h : HasWinningSingleStrategyOne ℱ 𝒢) : HasWinningInjectiveStrategyOne ℱ 𝒢 := by
  obtain ⟨σ, hσ⟩ := hasWinningSingleStrategyOne_iff.mp h
  exact ⟨σ, hσ.isWinningInjectiveOne⟩

/-- A valid Player II strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$: a Player II
strategy in $\mathcal{F}$ whose responses along any sequence in $\mathcal{F}$ are injective. -/
def IsInjectiveGameStrategyTwo (ℱ : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) : Prop :=
  IsSingleGameStrategyTwo ℱ μ ∧
    ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Function.Injective (singlePlayTwo μ A)

theorem isInjectiveGameStrategyTwo_def (ℱ : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) :
    IsInjectiveGameStrategyTwo ℱ μ =
      (IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Function.Injective (singlePlayTwo μ A)) := by rfl

@[grind =]
theorem isInjectiveGameStrategyTwo_iff {ℱ : Set (Set Y)} {μ : List (Set Y) → Set Y → Y} :
    IsInjectiveGameStrategyTwo ℱ μ ↔
      IsSingleGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Function.Injective (singlePlayTwo μ A) := by rfl

/-- Shrinking $\mathcal{F}$ preserves validity of an injective Player II strategy. -/
theorem IsInjectiveGameStrategyTwo.mono {μ : List (Set Y) → Set Y → Y}
    (h : IsInjectiveGameStrategyTwo ℱ μ) (hℱ : ℱ' ⊆ ℱ) : IsInjectiveGameStrategyTwo ℱ' μ :=
  ⟨h.1.mono hℱ, fun A hA ↦ h.2 A fun n ↦ hℱ (hA n)⟩

/-- A strategy `μ` is winning for Player II in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$ if it
is a valid injective Player II $\mathcal{F}$-strategy and every play against a sequence in
$\mathcal{F}$ has range in $\mathcal{G}$. -/
def IsWinningInjectiveTwo (ℱ 𝒢 : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) : Prop :=
  IsInjectiveGameStrategyTwo ℱ μ ∧
    ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢

theorem isWinningInjectiveTwo_def (ℱ 𝒢 : Set (Set Y)) (μ : List (Set Y) → Set Y → Y) :
    IsWinningInjectiveTwo ℱ 𝒢 μ =
      (IsInjectiveGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢) := by rfl

@[grind =]
theorem isWinningInjectiveTwo_iff {ℱ 𝒢 : Set (Set Y)} {μ : List (Set Y) → Set Y → Y} :
    IsWinningInjectiveTwo ℱ 𝒢 μ ↔
      IsInjectiveGameStrategyTwo ℱ μ ∧
        ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) → Set.range (singlePlayTwo μ A) ∈ 𝒢 := by rfl

/-- Monotonicity of `IsWinningInjectiveTwo`. -/
theorem IsWinningInjectiveTwo.mono {μ : List (Set Y) → Set Y → Y}
    (h : IsWinningInjectiveTwo ℱ 𝒢 μ) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    IsWinningInjectiveTwo ℱ' 𝒢' μ :=
  ⟨h.1.mono hℱ, fun A hA ↦ h𝒢 (h.2 A fun n ↦ hℱ (hA n))⟩

/-- Player II has a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
def HasWinningInjectiveStrategyTwo (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ μ, IsWinningInjectiveTwo ℱ 𝒢 μ

theorem hasWinningInjectiveStrategyTwo_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningInjectiveStrategyTwo ℱ 𝒢 = ∃ μ, IsWinningInjectiveTwo ℱ 𝒢 μ := by rfl

@[grind =]
theorem hasWinningInjectiveStrategyTwo_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningInjectiveStrategyTwo ℱ 𝒢 ↔ ∃ μ, IsWinningInjectiveTwo ℱ 𝒢 μ := by rfl

/-- Monotonicity of `HasWinningInjectiveStrategyTwo`. -/
theorem HasWinningInjectiveStrategyTwo.mono (h : HasWinningInjectiveStrategyTwo ℱ 𝒢)
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningInjectiveStrategyTwo ℱ' 𝒢' :=
  let ⟨μ, hμ⟩ := h; ⟨μ, hμ.mono hℱ h𝒢⟩

/-- If Player I has no winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$, then
$\mathrm{S}_1^*(\mathcal{F}, \mathcal{G})$ holds. -/
theorem HasInjectiveSingleSelection.of_not_hasWinningInjectiveStrategyOne
    (h : ¬ HasWinningInjectiveStrategyOne ℱ 𝒢) : HasInjectiveSingleSelection ℱ 𝒢 := by
  rw [hasInjectiveSingleSelection_iff]
  intro U hU
  let σ : List Y → Set Y := fun s ↦ U s.length
  have hσ_strat : IsSingleGameStrategy ℱ σ := isSingleGameStrategy_iff.mpr fun s ↦ hU s.length
  have hnot : ¬ IsWinningInjectiveOne ℱ 𝒢 σ := fun hwin ↦ h ⟨σ, hwin⟩
  rw [isWinningInjectiveOne_iff] at hnot
  push Not at hnot
  obtain ⟨u, ⟨hu_legal, hu_inj⟩, hu_mem⟩ := hnot hσ_strat
  refine ⟨u, hu_inj, fun n ↦ ?_, hu_mem⟩
  simpa [σ, List.length_ofFn] using hu_legal.mem n

/-- If Player I has a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$, then
Player II does not have a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
theorem HasWinningInjectiveStrategyOne.not_hasWinningInjectiveStrategyTwo
    (h : HasWinningInjectiveStrategyOne ℱ 𝒢) : ¬ HasWinningInjectiveStrategyTwo ℱ 𝒢 := by
  rintro ⟨μ, hμ_strat, hμ_win⟩
  obtain ⟨σ, hσ_strat, hσ_win⟩ := h
  let A : ℕ → Set Y := fun n ↦ (jointSinglePlay σ μ n).1
  let u : ℕ → Y := fun n ↦ (jointSinglePlay σ μ n).2
  have hA_mem : ∀ n, A n ∈ ℱ := fun n ↦ by
    dsimp only [A]; rw [jointSinglePlay_eq]; exact hσ_strat.mem _
  have hu_eq : u = singlePlayTwo μ A := funext fun n ↦ by
    dsimp only [u, A, singlePlayTwo]; rw [jointSinglePlay_eq]
  have hu_legal : IsLegalSinglePlay σ u := isLegalSinglePlay_iff.mpr fun n ↦ by
    have hmem : u n ∈ A n := by rw [hu_eq]; exact hμ_strat.1.play_mem hA_mem n
    dsimp only [A] at hmem; rwa [jointSinglePlay_eq] at hmem
  have hu_inj : Function.Injective u := hu_eq ▸ hμ_strat.2 A hA_mem
  exact hσ_win u ⟨hu_legal, hu_inj⟩ (hu_eq ▸ hμ_win A hA_mem)

end InjectiveSelection

/-! ### Aurichi--Dias duality for two-player topological games -/

section GameDuality

/-- Two two-player games represented by `(I₁, II₁)` and `(I₂, II₂)` (existence of winning
strategies for Players I and II respectively) are *dual* in the sense of Aurichi--Dias if
`I₁ ↔ II₂` and `II₁ ↔ I₂`. -/
def AreDualGames (I₁ II₁ I₂ II₂ : Prop) : Prop :=
  (I₁ ↔ II₂) ∧ (II₁ ↔ I₂)

theorem areDualGames_def (I₁ II₁ I₂ II₂ : Prop) :
    AreDualGames I₁ II₁ I₂ II₂ = ((I₁ ↔ II₂) ∧ (II₁ ↔ I₂)) := by rfl

@[simp, grind =]
theorem areDualGames_iff {I₁ II₁ I₂ II₂ : Prop} :
    AreDualGames I₁ II₁ I₂ II₂ ↔ (I₁ ↔ II₂) ∧ (II₁ ↔ I₂) := by rfl

/-- Duality of games is symmetric. -/
theorem AreDualGames.symm {I₁ II₁ I₂ II₂ : Prop} (h : AreDualGames I₁ II₁ I₂ II₂) :
    AreDualGames I₂ II₂ I₁ II₁ :=
  ⟨h.2.symm, h.1.symm⟩

end GameDuality

/-! ### Concrete witnesses on `ℕ` -/

section PlayerTwoWitnesses

/-- Positive witness on `ℕ`: Player II has a winning strategy in
$\mathsf{G}_1(\mathcal{O}(\mathcal{P}(\mathbb{N})), \mathcal{O}(\mathcal{P}(\mathbb{N})))$
(even using a single blind choice at each move). -/
theorem hasWinningSingleStrategyTwo_properCoversIn_nat :
    HasWinningSingleStrategyTwo (properCoversIn (Set.univ : Set (Set ℕ)))
      (properCoversIn (Set.univ : Set (Set ℕ))) := by
  classical
  have hpick : ∀ (n : ℕ) (𝒰 : Set (Set ℕ)),
      𝒰 ∈ properCoversIn (Set.univ : Set (Set ℕ)) → ∃ U ∈ 𝒰, n ∈ U := fun n 𝒰 h𝒰 ↦
    (mem_properCoversIn_iff.mp h𝒰).2.exists_mem n
  let μ : List (Set (Set ℕ)) → Set (Set ℕ) → Set ℕ := fun s 𝒰 ↦
    if h : 𝒰 ∈ properCoversIn (Set.univ : Set (Set ℕ)) then Classical.choose (hpick s.length 𝒰 h)
    else ∅
  refine ⟨μ, fun s _ 𝒰 h𝒰 ↦ ?_, fun A hA ↦ mem_properCoversIn_iff.mpr ⟨Set.subset_univ _, ?_⟩⟩
  · dsimp only [μ]
    simp only [h𝒰, ↓reduceDIte]
    exact (Classical.choose_spec (hpick s.length 𝒰 h𝒰)).1
  · refine isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun n ↦ ?_, ?_⟩
    · refine Set.mem_sUnion.mpr ⟨singlePlayTwo μ A n, ⟨n, rfl⟩, ?_⟩
      dsimp only [singlePlayTwo, μ]
      simp only [hA n, ↓reduceDIte, List.length_ofFn]
      exact (Classical.choose_spec (hpick n (A n) (hA n))).2
    · rintro ⟨n, hn⟩
      have hmem : singlePlayTwo μ A n ∈ A n := by
        dsimp only [singlePlayTwo, μ]
        simp only [hA n, ↓reduceDIte]
        exact (Classical.choose_spec (hpick _ (A n) (hA n))).1
      exact (isProperCover_iff.mp (mem_properCoversIn_iff.mp (hA n)).2).2 (hn ▸ hmem)

/-- Negative witness on `ℕ`: $\mathrm{S}_1^*(\mathcal{F}, \mathcal{G})$ fails when $\mathcal{F}$
consists of cofinite subsets of `ℕ` and $\mathcal{G}$ consists of finite subsets of `ℕ`, so
Player I has a winning strategy in $\mathsf{G}_1^*(\mathcal{F}, \mathcal{G})$. -/
theorem not_hasInjectiveSingleSelection_cofinite_nat :
    ¬ HasInjectiveSingleSelection {U : Set ℕ | Uᶜ.Finite} {A : Set ℕ | A.Finite} := by
  intro h
  obtain ⟨u, hu_inj, _, hu_fin⟩ :=
    h (fun _ ↦ Set.univ) fun _ ↦ by simp
  exact Set.infinite_range_of_injective hu_inj hu_fin

/-- Positive witness on `ℕ`: Player I has a winning strategy in the injective game
$\mathsf{G}_1^*(\{U \subseteq \mathbb{N} \mid U^c \text{ finite}\},
\{A \subseteq \mathbb{N} \mid A \text{ finite}\})$. -/
theorem hasWinningInjectiveStrategyOne_cofinite_finite_nat :
    HasWinningInjectiveStrategyOne {U : Set ℕ | Uᶜ.Finite} {A : Set ℕ | A.Finite} :=
  ⟨fun _ ↦ Set.univ, isSingleGameStrategy_iff.mpr fun _ ↦ by simp,
    fun _ hu hfin ↦ Set.infinite_range_of_injective hu.2 hfin⟩

end PlayerTwoWitnesses

end PaperLib.Topology

end
