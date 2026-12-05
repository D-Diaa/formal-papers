module

public import PaperLib.Topology.Compactness.SelectionGames.Basic

/-!
# Selection Game Strategies, Sequence Targets, and Transfer

Structured Player I and Player II strategies for the single
(`PaperLib.Topology.SingleGameStrategyI`, `PaperLib.Topology.SingleGameStrategyII`), finite
(`PaperLib.Topology.FinGameStrategyI`, `PaperLib.Topology.FinGameStrategyII`), and sequence-target
(`PaperLib.Topology.HasSeqTargetFinSelection`, `PaperLib.Topology.HasWinningSeqFinI`,
`PaperLib.Topology.HasWinningSeqFinII`) selection games, together with mutual exclusion,
game-selection duality, nonempty defeating plays under upward closure, equivalences with
`PaperLib.Topology.HasWinningSingleStrategyOne` and `PaperLib.Topology.HasWinningFinStrategyOne`,
and strategy/selection-principle transfer across refinement correspondences
(`PaperLib.Topology.SingleTransferPreserves`, `PaperLib.Topology.FinTransferPreserves`).

## Main declarations

- `PaperLib.Topology.SingleGameStrategyI`, `PaperLib.Topology.SingleGameStrategyII`,
  `PaperLib.Topology.HasWinningSingleI`, `PaperLib.Topology.HasWinningSingleII`,
  `PaperLib.Topology.SingleGamesEquivalent`
- `PaperLib.Topology.FinGameStrategyI`, `PaperLib.Topology.FinGameStrategyII`,
  `PaperLib.Topology.HasWinningFinI`, `PaperLib.Topology.HasWinningFinII`,
  `PaperLib.Topology.FinGamesEquivalent`
- `PaperLib.Topology.FinGameStrategyI.IsSeqWinning`, `PaperLib.Topology.HasWinningSeqFinI`,
  `PaperLib.Topology.FinGameStrategyII.IsSeqWinning`, `PaperLib.Topology.HasWinningSeqFinII`,
  `PaperLib.Topology.HasSeqTargetFinSelection`
- `PaperLib.Topology.hasWinningSingleI_iff_hasWinningSingleStrategyOne`,
  `PaperLib.Topology.hasWinningFinI_iff_hasWinningFinStrategyOne`
- `PaperLib.Topology.HasSingleSelection.of_not_hasWinningSingleI`,
  `PaperLib.Topology.HasFinSelection.of_not_hasWinningFinI`,
  `PaperLib.Topology.HasSeqTargetFinSelection.of_not_hasWinningSeqFinI`,
  `PaperLib.Topology.exists_nonempty_defeating_play_of_not_hasWinningFinI`
- `PaperLib.Topology.SingleTransferPreserves`, `PaperLib.Topology.FinTransferPreserves`,
  `PaperLib.Topology.HasSingleSelection.transfer`,
  `PaperLib.Topology.singleGamesEquivalent_of_transfer`,
  `PaperLib.Topology.HasFinSelection.transfer`,
  `PaperLib.Topology.finGamesEquivalent_of_transfer`
-/

public section
open _root_.Topology
namespace PaperLib.Topology

section Helpers
private lemma list_ofFn_succ_append {α : Type*} {f : ℕ → α} (n : ℕ) :
    List.ofFn (fun i : Fin (n + 1) ↦ f i) = (List.ofFn fun i : Fin n ↦ f i) ++ [f n] := by
  rw [List.ofFn_succ', List.concat_eq_append]; rfl

private lemma foldl_append_ofFn {α β : Type*} (g : List β → α → β) (f : ℕ → α) :
    ∀ n, (List.ofFn fun i : Fin n ↦ f i).foldl (fun acc x ↦ acc ++ [g acc x]) [] =
      List.ofFn fun i : Fin n ↦
        g ((List.ofFn fun j : Fin i.1 ↦ f j).foldl (fun acc x ↦ acc ++ [g acc x]) []) (f i)
  | 0 => rfl
  | n + 1 => by
      have ih := foldl_append_ofFn g f n
      let h : ℕ → β := fun k ↦
        g ((List.ofFn fun j : Fin k ↦ f j).foldl (fun acc x ↦ acc ++ [g acc x]) []) (f k)
      change _ = List.ofFn fun i : Fin (n + 1) ↦ h i
      rw [list_ofFn_succ_append (f := f), List.foldl_append, List.foldl_cons, List.foldl_nil,
        list_ofFn_succ_append (f := h)]
      exact congrArg (· ++ [h n]) ih

private def twoStatePlay {α β : Type*} (stepA : List β → α) (stepB : List α → α → β) :
    ℕ → List β × List α
  | 0 => ([], [])
  | n + 1 => let p := twoStatePlay stepA stepB n; let a := stepA p.1
      (p.1 ++ [stepB p.2 a], p.2 ++ [a])

private lemma exists_twoStatePlay {α β : Type*} (stepA : List β → α) (stepB : List α → α → β) :
    ∃ (a : ℕ → α) (b : ℕ → β), ∀ n, a n = stepA (List.ofFn fun i : Fin n ↦ b i) ∧
      b n = stepB (List.ofFn fun i : Fin n ↦ a i) (a n) := by
  let a : ℕ → α := fun n ↦ stepA (twoStatePlay stepA stepB n).1
  let b : ℕ → β := fun n ↦ stepB (twoStatePlay stepA stepB n).2 (a n)
  have hplay : ∀ n, twoStatePlay stepA stepB n =
      (List.ofFn fun i : Fin n ↦ b i, List.ofFn fun i : Fin n ↦ a i) := fun n ↦ by induction n with
    | zero => rfl
    | succ n ih =>
        rw [twoStatePlay]; refine Prod.ext ?_ ?_
        · dsimp only; rw [list_ofFn_succ_append]; exact congrArg (· ++ [b n]) (congrArg Prod.fst ih)
        · dsimp only; rw [list_ofFn_succ_append]; exact congrArg (· ++ [a n]) (congrArg Prod.snd ih)
  refine ⟨a, b, fun n ↦ ⟨?_, ?_⟩⟩
  · have h1 := congrArg Prod.fst (hplay n); dsimp only at h1; dsimp only [a]; rw [h1]
  · have h2 := congrArg Prod.snd (hplay n); dsimp only at h2; dsimp only [b]; rw [h2]
end Helpers

section SingleGames
variable {Y : Type*}
/-- Player I strategy in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[ext] structure SingleGameStrategyI (ℱ : Set (Set Y)) where
  /-- Player I's move given Player II's selection history `[y_0, ..., y_{n-1}]`. -/
  move : List Y → Set Y
  /-- Every move prescribed by Player I belongs to $\mathcal{F}$. -/
  move_mem : ∀ h : List Y, move h ∈ ℱ
namespace SingleGameStrategyI
/-- Player I has a strategy in $G_1(\mathcal{F}, \mathcal{G})$ iff $\mathcal{F}$ is nonempty. -/
theorem nonempty_iff {ℱ : Set (Set Y)} : Nonempty (SingleGameStrategyI ℱ) ↔ ℱ.Nonempty :=
  ⟨fun ⟨σ⟩ ↦ ⟨σ.move [], σ.move_mem []⟩, fun ⟨A, hA⟩ ↦ ⟨⟨fun _ ↦ A, fun _ ↦ hA⟩⟩⟩

/-- Viewing a Player I strategy for $\mathcal{F}'$ as a strategy for any superset $\mathcal{F}$. -/
@[expose] def mono {ℱ' ℱ : Set (Set Y)} (σ : SingleGameStrategyI ℱ') (h : ℱ' ⊆ ℱ) :
    SingleGameStrategyI ℱ :=
  ⟨σ.move, fun l ↦ h (σ.move_mem l)⟩

theorem mono_def {ℱ' ℱ : Set (Set Y)} (σ : SingleGameStrategyI ℱ') (h : ℱ' ⊆ ℱ) :
    σ.mono h = ⟨σ.move, fun l ↦ h (σ.move_mem l)⟩ := rfl

@[simp, grind =] theorem mono_move {ℱ' ℱ : Set (Set Y)} (σ : SingleGameStrategyI ℱ')
    (h : ℱ' ⊆ ℱ) (l : List Y) : (σ.mono h).move l = σ.move l := rfl

/-- Winning condition for a Player I strategy $\sigma$ in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[expose] def IsWinning {ℱ : Set (Set Y)} (σ : SingleGameStrategyI ℱ) (𝒢 : Set (Set Y)) : Prop :=
  ∀ y : ℕ → Y, (∀ n, y n ∈ σ.move (List.ofFn fun i : Fin n ↦ y i)) → Set.range y ∉ 𝒢

theorem isWinning_def {ℱ : Set (Set Y)} (σ : SingleGameStrategyI ℱ) (𝒢 : Set (Set Y)) :
    σ.IsWinning 𝒢 = (∀ y : ℕ → Y,
      (∀ n, y n ∈ σ.move (List.ofFn fun i : Fin n ↦ y i)) → Set.range y ∉ 𝒢) := rfl

@[grind =] theorem isWinning_iff {ℱ : Set (Set Y)} {σ : SingleGameStrategyI ℱ}
    {𝒢 : Set (Set Y)} : σ.IsWinning 𝒢 ↔ ∀ y : ℕ → Y,
      (∀ n, y n ∈ σ.move (List.ofFn fun i : Fin n ↦ y i)) → Set.range y ∉ 𝒢 := Iff.rfl

/-- A Player I strategy winning for $\mathcal{G}'$ also wins for any subset $\mathcal{G}$. -/
theorem IsWinning.anti {ℱ 𝒢 𝒢' : Set (Set Y)} {σ : SingleGameStrategyI ℱ}
    (h : σ.IsWinning 𝒢') (h𝒢 : 𝒢 ⊆ 𝒢') : σ.IsWinning 𝒢 := fun y hy hr ↦ h y hy (h𝒢 hr)
end SingleGameStrategyI
/-- Player I has a winning strategy in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[expose] def HasWinningSingleI (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ σ : SingleGameStrategyI ℱ, σ.IsWinning 𝒢

theorem hasWinningSingleI_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningSingleI ℱ 𝒢 = ∃ σ : SingleGameStrategyI ℱ, σ.IsWinning 𝒢 := rfl

@[grind =] theorem hasWinningSingleI_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSingleI ℱ 𝒢 ↔ ∃ σ : SingleGameStrategyI ℱ, σ.IsWinning 𝒢 := Iff.rfl

/-- Monotonicity of `HasWinningSingleI`. -/
theorem HasWinningSingleI.mono {ℱ' ℱ 𝒢 𝒢' : Set (Set Y)} (h : HasWinningSingleI ℱ' 𝒢')
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningSingleI ℱ 𝒢 :=
  let ⟨σ, hσ⟩ := h; ⟨σ.mono hℱ, fun y hy ↦ (hσ.anti h𝒢) y hy⟩

/-- Player II strategy in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[ext] structure SingleGameStrategyII (ℱ : Set (Set Y)) where
  /-- Player II's selected element in response to history `h` and current move `A`. -/
  move : List (Set Y) → Set Y → Y
  /-- Whenever `A ∈ ℱ`, Player II's choice lies in `A`. -/
  move_mem : ∀ (h : List (Set Y)) (A : Set Y), A ∈ ℱ → move h A ∈ A
namespace SingleGameStrategyII
/-- Restricting a Player II strategy on $\mathcal{F}$ to a subfamily $\mathcal{F}'$. -/
@[expose] def restrict {ℱ' ℱ : Set (Set Y)} (τ : SingleGameStrategyII ℱ) (h : ℱ' ⊆ ℱ) :
    SingleGameStrategyII ℱ' := ⟨τ.move, fun l A hA ↦ τ.move_mem l A (h hA)⟩

theorem restrict_def {ℱ' ℱ : Set (Set Y)} (τ : SingleGameStrategyII ℱ) (h : ℱ' ⊆ ℱ) :
    τ.restrict h = ⟨τ.move, fun l A hA ↦ τ.move_mem l A (h hA)⟩ := rfl

@[simp, grind =] theorem restrict_move {ℱ' ℱ : Set (Set Y)} (τ : SingleGameStrategyII ℱ)
    (h : ℱ' ⊆ ℱ) (l : List (Set Y)) (A : Set Y) : (τ.restrict h).move l A = τ.move l A := rfl

/-- Winning condition for a Player II strategy $\tau$ in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[expose] def IsWinning {ℱ : Set (Set Y)} (τ : SingleGameStrategyII ℱ) (𝒢 : Set (Set Y)) : Prop :=
  ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
    Set.range (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) ∈ 𝒢

theorem isWinning_def {ℱ : Set (Set Y)} (τ : SingleGameStrategyII ℱ) (𝒢 : Set (Set Y)) :
    τ.IsWinning 𝒢 = (∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      Set.range (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) ∈ 𝒢) := rfl

@[grind =] theorem isWinning_iff {ℱ : Set (Set Y)} {τ : SingleGameStrategyII ℱ}
    {𝒢 : Set (Set Y)} : τ.IsWinning 𝒢 ↔ ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      Set.range (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) ∈ 𝒢 := Iff.rfl

/-- A Player II strategy winning for $\mathcal{G}$ also wins for any superset $\mathcal{G}'$. -/
theorem IsWinning.mono {ℱ 𝒢 𝒢' : Set (Set Y)} {τ : SingleGameStrategyII ℱ}
    (h : τ.IsWinning 𝒢) (h𝒢 : 𝒢 ⊆ 𝒢') : τ.IsWinning 𝒢' := fun A hA ↦ h𝒢 (h A hA)
end SingleGameStrategyII
/-- Player II has a winning strategy in $G_1(\mathcal{F}, \mathcal{G})$. -/
@[expose] def HasWinningSingleII (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ τ : SingleGameStrategyII ℱ, τ.IsWinning 𝒢

theorem hasWinningSingleII_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningSingleII ℱ 𝒢 = ∃ τ : SingleGameStrategyII ℱ, τ.IsWinning 𝒢 := rfl

@[grind =] theorem hasWinningSingleII_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSingleII ℱ 𝒢 ↔ ∃ τ : SingleGameStrategyII ℱ, τ.IsWinning 𝒢 := Iff.rfl

/-- Monotonicity of `HasWinningSingleII`. -/
theorem HasWinningSingleII.mono {ℱ' ℱ 𝒢 𝒢' : Set (Set Y)} (h : HasWinningSingleII ℱ 𝒢)
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningSingleII ℱ' 𝒢' :=
  let ⟨τ, hτ⟩ := h; ⟨τ.restrict hℱ, fun A hA ↦ h𝒢 (hτ A fun n ↦ hℱ (hA n))⟩

/-- Strategic equivalence of $G_1(\mathcal{F}_1, \mathcal{G}_1)$ and $G_1(\mathcal{F}_2,
\mathcal{G}_2)$. -/
@[expose] def SingleGamesEquivalent {Y₁ Y₂ : Type*} (ℱ₁ 𝒢₁ : Set (Set Y₁))
    (ℱ₂ 𝒢₂ : Set (Set Y₂)) : Prop :=
  (HasWinningSingleI ℱ₁ 𝒢₁ ↔ HasWinningSingleI ℱ₂ 𝒢₂) ∧
    (HasWinningSingleII ℱ₁ 𝒢₁ ↔ HasWinningSingleII ℱ₂ 𝒢₂)

theorem singleGamesEquivalent_def {Y₁ Y₂ : Type*} (ℱ₁ 𝒢₁ : Set (Set Y₁))
    (ℱ₂ 𝒢₂ : Set (Set Y₂)) : SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ =
      ((HasWinningSingleI ℱ₁ 𝒢₁ ↔ HasWinningSingleI ℱ₂ 𝒢₂) ∧
        (HasWinningSingleII ℱ₁ 𝒢₁ ↔ HasWinningSingleII ℱ₂ 𝒢₂)) := rfl

@[simp, grind =] theorem singleGamesEquivalent_iff {Y₁ Y₂ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} : SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ ↔
      (HasWinningSingleI ℱ₁ 𝒢₁ ↔ HasWinningSingleI ℱ₂ 𝒢₂) ∧
        (HasWinningSingleII ℱ₁ 𝒢₁ ↔ HasWinningSingleII ℱ₂ 𝒢₂) := Iff.rfl

/-- Reflexivity of `SingleGamesEquivalent`. -/
theorem SingleGamesEquivalent.refl (ℱ 𝒢 : Set (Set Y)) : SingleGamesEquivalent ℱ 𝒢 ℱ 𝒢 :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Symmetry of `SingleGamesEquivalent`. -/
theorem SingleGamesEquivalent.symm {Y₁ Y₂ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} (h : SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂) :
    SingleGamesEquivalent ℱ₂ 𝒢₂ ℱ₁ 𝒢₁ := ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `SingleGamesEquivalent`. -/
theorem SingleGamesEquivalent.trans {Y₁ Y₂ Y₃ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} {ℱ₃ 𝒢₃ : Set (Set Y₃)}
    (h₁₂ : SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂) (h₂₃ : SingleGamesEquivalent ℱ₂ 𝒢₂ ℱ₃ 𝒢₃) :
    SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₃ 𝒢₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Player I and Player II strategies cannot simultaneously win $G_1(\mathcal{F}, \mathcal{G})$. -/
theorem SingleGameStrategyI.IsWinning.not_isWinning {ℱ 𝒢 : Set (Set Y)}
    {σ : SingleGameStrategyI ℱ} {τ : SingleGameStrategyII ℱ} (hσ : σ.IsWinning 𝒢) :
    ¬ τ.IsWinning 𝒢 := fun hτ ↦ by
  obtain ⟨A, y, hplay⟩ := exists_twoStatePlay σ.move τ.move
  exact hσ y (fun n ↦ (hplay n).1 ▸ (hplay n).2 ▸ τ.move_mem _ (A n) ((hplay n).1 ▸ σ.move_mem _))
    ((funext fun n ↦ (hplay n).2.symm :
      (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) = y) ▸
      hτ A fun n ↦ (hplay n).1 ▸ σ.move_mem _)

/-- Player I and Player II cannot both win $G_1(\mathcal{F}, \mathcal{G})$. -/
theorem not_hasWinningSingleI_and_hasWinningSingleII (ℱ 𝒢 : Set (Set Y)) :
    ¬ (HasWinningSingleI ℱ 𝒢 ∧ HasWinningSingleII ℱ 𝒢) :=
  fun ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩ ↦ hσ.not_isWinning hτ

/-- A winning Player II strategy in $G_1(\mathcal{F}, \mathcal{G})$ implies $S_1(\mathcal{F},
\mathcal{G})$. -/
theorem HasSingleSelection.of_hasWinningSingleII {ℱ 𝒢 : Set (Set Y)}
    (h : HasWinningSingleII ℱ 𝒢) : HasSingleSelection ℱ 𝒢 :=
  hasSingleSelection_iff.mpr fun U hU ↦ let ⟨τ, hτ⟩ := h
    ⟨fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ U i) (U n),
      fun n ↦ τ.move_mem _ (U n) (hU n), hτ U hU⟩

/-- If Player I has no winning strategy in $G_1(\mathcal{F}, \mathcal{G})$, then $S_1(\mathcal{F},
\mathcal{G})$ holds. -/
theorem HasSingleSelection.of_not_hasWinningSingleI {ℱ 𝒢 : Set (Set Y)}
    (h : ¬ HasWinningSingleI ℱ 𝒢) : HasSingleSelection ℱ 𝒢 :=
  hasSingleSelection_iff.mpr fun U hU ↦ by
    by_contra hno; exact h ⟨⟨fun l ↦ U l.length, fun l ↦ hU l.length⟩,
      fun y hy hr ↦ hno ⟨y, fun n ↦ by simpa using hy n, hr⟩⟩
end SingleGames

section FinGames
variable {Y : Type*}
/-- Player I strategy in $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
@[ext] structure FinGameStrategyI (ℱ : Set (Set Y)) where
  /-- Player I's move given Player II's finite-set history `[F_0, ..., F_{n-1}]`. -/
  move : List (Finset Y) → Set Y
  /-- Every move prescribed by Player I belongs to $\mathcal{F}$. -/
  move_mem : ∀ h : List (Finset Y), move h ∈ ℱ
namespace FinGameStrategyI
/-- `FinGameStrategyI ℱ` is nonempty iff `ℱ` is nonempty. -/
theorem nonempty_iff {ℱ : Set (Set Y)} : Nonempty (FinGameStrategyI ℱ) ↔ ℱ.Nonempty :=
  ⟨fun ⟨σ⟩ ↦ ⟨σ.move [], σ.move_mem []⟩, fun ⟨A, hA⟩ ↦ ⟨⟨fun _ ↦ A, fun _ ↦ hA⟩⟩⟩

/-- Viewing a Player I strategy for $\mathcal{F}'$ as a strategy for any superset $\mathcal{F}$. -/
@[expose] def mono {ℱ' ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ') (h : ℱ' ⊆ ℱ) :
    FinGameStrategyI ℱ :=
  ⟨σ.move, fun l ↦ h (σ.move_mem l)⟩

theorem mono_def {ℱ' ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ') (h : ℱ' ⊆ ℱ) :
    σ.mono h = ⟨σ.move, fun l ↦ h (σ.move_mem l)⟩ := rfl

@[simp, grind =] theorem mono_move {ℱ' ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ')
    (h : ℱ' ⊆ ℱ) (l : List (Finset Y)) : (σ.mono h).move l = σ.move l := rfl

/-- Winning condition for a Player I strategy $\sigma$ in $G_{\mathrm{fin}}(\mathcal{F},
\mathcal{G})$. -/
@[expose] def IsWinning {ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ) (𝒢 : Set (Set Y)) : Prop :=
  ∀ F : ℕ → Finset Y,
    (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) → (⋃ n, (F n : Set Y)) ∉ 𝒢

theorem isWinning_def {ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ) (𝒢 : Set (Set Y)) :
    σ.IsWinning 𝒢 = (∀ F : ℕ → Finset Y,
      (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) →
      (⋃ n, (F n : Set Y)) ∉ 𝒢) := rfl

@[grind =] theorem isWinning_iff {ℱ : Set (Set Y)} {σ : FinGameStrategyI ℱ}
    {𝒢 : Set (Set Y)} : σ.IsWinning 𝒢 ↔ ∀ F : ℕ → Finset Y,
      (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) →
      (⋃ n, (F n : Set Y)) ∉ 𝒢 := Iff.rfl

/-- A Player I strategy winning for $\mathcal{G}'$ also wins for any subset $\mathcal{G}$. -/
theorem IsWinning.anti {ℱ 𝒢 𝒢' : Set (Set Y)} {σ : FinGameStrategyI ℱ}
    (h : σ.IsWinning 𝒢') (h𝒢 : 𝒢 ⊆ 𝒢') : σ.IsWinning 𝒢 := fun F hF hun ↦ h F hF (h𝒢 hun)
end FinGameStrategyI
/-- Player I has a winning strategy in $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
@[expose] def HasWinningFinI (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ σ : FinGameStrategyI ℱ, σ.IsWinning 𝒢

theorem hasWinningFinI_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningFinI ℱ 𝒢 = ∃ σ : FinGameStrategyI ℱ, σ.IsWinning 𝒢 := rfl

@[grind =] theorem hasWinningFinI_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningFinI ℱ 𝒢 ↔ ∃ σ : FinGameStrategyI ℱ, σ.IsWinning 𝒢 := Iff.rfl

/-- Monotonicity of `HasWinningFinI`. -/
theorem HasWinningFinI.mono {ℱ' ℱ 𝒢 𝒢' : Set (Set Y)} (h : HasWinningFinI ℱ' 𝒢')
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningFinI ℱ 𝒢 :=
  let ⟨σ, hσ⟩ := h; ⟨σ.mono hℱ, fun F hF ↦ (hσ.anti h𝒢) F hF⟩

/-- Player II strategy in $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
@[ext] structure FinGameStrategyII (ℱ : Set (Set Y)) where
  /-- Player II's finite-set selection in response to history `h` and current move `A`. -/
  move : List (Set Y) → Set Y → Finset Y
  /-- Whenever `A ∈ ℱ`, Player II's choice is a subset of `A`. -/
  move_subset : ∀ (h : List (Set Y)) (A : Set Y), A ∈ ℱ → (move h A : Set Y) ⊆ A
namespace FinGameStrategyII
/-- The empty-selection Player II strategy is always legal. -/
instance instInhabited {ℱ : Set (Set Y)} : Inhabited (FinGameStrategyII ℱ) :=
  ⟨⟨fun _ _ ↦ ∅, fun _ _ _ ↦ by simp⟩⟩

/-- Restricting a Player II strategy on $\mathcal{F}$ to a subfamily $\mathcal{F}'$. -/
@[expose] def restrict {ℱ' ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ) (h : ℱ' ⊆ ℱ) :
    FinGameStrategyII ℱ' := ⟨τ.move, fun l A hA ↦ τ.move_subset l A (h hA)⟩

theorem restrict_def {ℱ' ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ) (h : ℱ' ⊆ ℱ) :
    τ.restrict h = ⟨τ.move, fun l A hA ↦ τ.move_subset l A (h hA)⟩ := rfl

@[simp, grind =] theorem restrict_move {ℱ' ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ)
    (h : ℱ' ⊆ ℱ) (l : List (Set Y)) (A : Set Y) : (τ.restrict h).move l A = τ.move l A := rfl

/-- Winning condition for a Player II strategy $\tau$ in $G_{\mathrm{fin}}(\mathcal{F},
\mathcal{G})$. -/
@[expose] def IsWinning {ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ) (𝒢 : Set (Set Y)) : Prop :=
  ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
    (⋃ n, (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒢

theorem isWinning_def {ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ) (𝒢 : Set (Set Y)) :
    τ.IsWinning 𝒢 = (∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      (⋃ n, (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒢) := rfl

@[grind =] theorem isWinning_iff {ℱ : Set (Set Y)} {τ : FinGameStrategyII ℱ}
    {𝒢 : Set (Set Y)} : τ.IsWinning 𝒢 ↔ ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      (⋃ n, (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒢 := Iff.rfl

/-- A Player II strategy winning for $\mathcal{G}$ also wins for any superset $\mathcal{G}'$. -/
theorem IsWinning.mono {ℱ 𝒢 𝒢' : Set (Set Y)} {τ : FinGameStrategyII ℱ}
    (h : τ.IsWinning 𝒢) (h𝒢 : 𝒢 ⊆ 𝒢') : τ.IsWinning 𝒢' := fun A hA ↦ h𝒢 (h A hA)
end FinGameStrategyII
/-- Player II has a winning strategy in $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
@[expose] def HasWinningFinII (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ τ : FinGameStrategyII ℱ, τ.IsWinning 𝒢

theorem hasWinningFinII_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningFinII ℱ 𝒢 = ∃ τ : FinGameStrategyII ℱ, τ.IsWinning 𝒢 := rfl

@[grind =] theorem hasWinningFinII_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningFinII ℱ 𝒢 ↔ ∃ τ : FinGameStrategyII ℱ, τ.IsWinning 𝒢 := Iff.rfl

/-- Monotonicity of `HasWinningFinII`. -/
theorem HasWinningFinII.mono {ℱ' ℱ 𝒢 𝒢' : Set (Set Y)} (h : HasWinningFinII ℱ 𝒢)
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasWinningFinII ℱ' 𝒢' :=
  let ⟨τ, hτ⟩ := h; ⟨τ.restrict hℱ, fun A hA ↦ h𝒢 (hτ A fun n ↦ hℱ (hA n))⟩

/-- Strategic equivalence of two finite selection games. -/
@[expose] def FinGamesEquivalent {Y₁ Y₂ : Type*} (ℱ₁ 𝒢₁ : Set (Set Y₁))
    (ℱ₂ 𝒢₂ : Set (Set Y₂)) : Prop :=
  (HasWinningFinI ℱ₁ 𝒢₁ ↔ HasWinningFinI ℱ₂ 𝒢₂) ∧
    (HasWinningFinII ℱ₁ 𝒢₁ ↔ HasWinningFinII ℱ₂ 𝒢₂)

theorem finGamesEquivalent_def {Y₁ Y₂ : Type*} (ℱ₁ 𝒢₁ : Set (Set Y₁))
    (ℱ₂ 𝒢₂ : Set (Set Y₂)) : FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ =
      ((HasWinningFinI ℱ₁ 𝒢₁ ↔ HasWinningFinI ℱ₂ 𝒢₂) ∧
        (HasWinningFinII ℱ₁ 𝒢₁ ↔ HasWinningFinII ℱ₂ 𝒢₂)) := rfl

@[simp, grind =] theorem finGamesEquivalent_iff {Y₁ Y₂ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} : FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ ↔
      (HasWinningFinI ℱ₁ 𝒢₁ ↔ HasWinningFinI ℱ₂ 𝒢₂) ∧
        (HasWinningFinII ℱ₁ 𝒢₁ ↔ HasWinningFinII ℱ₂ 𝒢₂) := Iff.rfl

/-- Reflexivity of `FinGamesEquivalent`. -/
theorem FinGamesEquivalent.refl (ℱ 𝒢 : Set (Set Y)) : FinGamesEquivalent ℱ 𝒢 ℱ 𝒢 :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Symmetry of `FinGamesEquivalent`. -/
theorem FinGamesEquivalent.symm {Y₁ Y₂ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} (h : FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂) :
    FinGamesEquivalent ℱ₂ 𝒢₂ ℱ₁ 𝒢₁ := ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `FinGamesEquivalent`. -/
theorem FinGamesEquivalent.trans {Y₁ Y₂ Y₃ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)}
    {ℱ₂ 𝒢₂ : Set (Set Y₂)} {ℱ₃ 𝒢₃ : Set (Set Y₃)}
    (h₁₂ : FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂) (h₂₃ : FinGamesEquivalent ℱ₂ 𝒢₂ ℱ₃ 𝒢₃) :
    FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₃ 𝒢₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- In $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$, Player I and Player II cannot both win. -/
theorem FinGameStrategyI.IsWinning.not_isWinning {ℱ 𝒢 : Set (Set Y)}
    {σ : FinGameStrategyI ℱ} {τ : FinGameStrategyII ℱ} (hσ : σ.IsWinning 𝒢) :
    ¬ τ.IsWinning 𝒢 := fun hτ ↦ by
  obtain ⟨A, F, hplay⟩ := exists_twoStatePlay σ.move τ.move
  exact hσ F
    (fun n ↦ (hplay n).1 ▸ (hplay n).2 ▸ τ.move_subset _ (A n) ((hplay n).1 ▸ σ.move_mem _))
    ((funext fun n ↦ (hplay n).2.symm :
      (fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n)) = F) ▸
      hτ A fun n ↦ (hplay n).1 ▸ σ.move_mem _)

/-- Player I and Player II cannot both win $G_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
theorem not_hasWinningFinI_and_hasWinningFinII (ℱ 𝒢 : Set (Set Y)) :
    ¬ (HasWinningFinI ℱ 𝒢 ∧ HasWinningFinII ℱ 𝒢) := fun ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩ ↦ hσ.not_isWinning hτ

/-- `HasWinningFinII ℱ 𝒢` implies `HasFinSelection ℱ 𝒢`. -/
theorem HasFinSelection.of_hasWinningFinII {ℱ 𝒢 : Set (Set Y)} (h : HasWinningFinII ℱ 𝒢) :
    HasFinSelection ℱ 𝒢 := hasFinSelection_iff.mpr fun U hU ↦ let ⟨τ, hτ⟩ := h
    ⟨fun n ↦ (τ.move (List.ofFn fun i : Fin n ↦ U i) (U n) : Set Y),
      fun n ↦ ⟨τ.move_subset _ (U n) (hU n), Finset.finite_toSet _⟩, hτ U hU⟩

/-- Failure of `HasWinningFinI ℱ 𝒢` implies `HasFinSelection ℱ 𝒢`. -/
theorem HasFinSelection.of_not_hasWinningFinI {ℱ 𝒢 : Set (Set Y)} (h : ¬ HasWinningFinI ℱ 𝒢) :
    HasFinSelection ℱ 𝒢 := hasFinSelection_iff.mpr fun U hU ↦ by
    by_contra hno; exact h ⟨⟨fun l ↦ U l.length, fun l ↦ hU l.length⟩, fun F hF hun ↦
      hno ⟨fun n ↦ (F n : Set Y), fun n ↦ ⟨by simpa using hF n, Finset.finite_toSet _⟩, hun⟩⟩

/-- `HasWinningFinI ℱ 𝒢` implies `HasWinningSingleI ℱ 𝒢`. -/
theorem HasWinningSingleI.of_hasWinningFinI {ℱ 𝒢 : Set (Set Y)} (h : HasWinningFinI ℱ 𝒢) :
    HasWinningSingleI ℱ 𝒢 := let ⟨σ, hσ⟩ := h
  ⟨⟨fun l ↦ σ.move (l.map fun y ↦ ({y} : Finset Y)), fun l ↦ σ.move_mem _⟩,
    fun y hy hr ↦ hσ (fun n ↦ ({y n} : Finset Y))
      (fun n ↦ by rw [List.ofFn_comp', Finset.coe_singleton, Set.singleton_subset_iff]; exact hy n)
      (by simpa [Set.iUnion_singleton_eq_range] using hr)⟩

/-- `HasWinningSingleII ℱ 𝒢` implies `HasWinningFinII ℱ 𝒢`. -/
theorem HasWinningFinII.of_hasWinningSingleII {ℱ 𝒢 : Set (Set Y)} (h : HasWinningSingleII ℱ 𝒢) :
    HasWinningFinII ℱ 𝒢 := let ⟨τ, hτ⟩ := h
  ⟨⟨fun l A ↦ {τ.move l A}, fun l A hA ↦ by simpa using τ.move_mem l A hA⟩,
    fun A hA ↦ by simpa [Set.iUnion_singleton_eq_range] using hτ A hA⟩

/-- Nonempty defeating counterplay against any `FinGameStrategyI ℱ` under upward closure. -/
theorem exists_nonempty_defeating_play_of_not_hasWinningFinI {ℱ 𝒢 : Set (Set Y)}
    (hne : ∀ A ∈ ℱ, A.Nonempty) (hup : ∀ ⦃S T : Set Y⦄, S ∈ 𝒢 → S ⊆ T → T ∈ 𝒢)
    (hno : ¬ HasWinningFinI ℱ 𝒢) (σ : FinGameStrategyI ℱ) : ∃ F : ℕ → Finset Y,
      (∀ n, (F n).Nonempty ∧ (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) ∧
        (⋃ n, (F n : Set Y)) ∈ 𝒢 := by
  classical
  let g : List (Finset Y) → Finset Y → Finset Y := fun acc G ↦
    if G.Nonempty then G else {(hne (σ.move acc) (σ.move_mem acc)).some}
  let σ' : FinGameStrategyI ℱ :=
    ⟨fun h ↦ σ.move (h.foldl (fun acc G ↦ acc ++ [g acc G]) []), fun h ↦ σ.move_mem _⟩
  have hnot : ¬ σ'.IsWinning 𝒢 := fun hwin ↦ hno ⟨σ', hwin⟩
  rw [FinGameStrategyI.isWinning_iff] at hnot; push Not at hnot; obtain ⟨G, hG_sub, hG_mem⟩ := hnot
  let F : ℕ → Finset Y := fun n ↦
    g ((List.ofFn fun i : Fin n ↦ G i).foldl (fun acc x ↦ acc ++ [g acc x]) []) (G n)
  have hprefix : ∀ n, (List.ofFn fun i : Fin n ↦ G i).foldl (fun acc x ↦ acc ++ [g acc x]) [] =
      List.ofFn fun i : Fin n ↦ F i := fun n ↦ foldl_append_ofFn g G n
  refine ⟨F, fun n ↦ ?_, hup hG_mem (Set.iUnion_mono fun n ↦ ?_)⟩
  · dsimp only [F, g]; split_ifs with hneG
    · exact ⟨hneG, by simpa [σ', hprefix n] using hG_sub n⟩
    · exact ⟨Finset.singleton_nonempty _, by
        rw [Finset.coe_singleton, Set.singleton_subset_iff, ← hprefix n]
        exact (hne _ (σ.move_mem _)).some_mem⟩
  · dsimp only [F, g]; split_ifs with hneG
    · exact Set.Subset.rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneG, Finset.coe_empty]; exact Set.empty_subset _
end FinGames

section SeqFinGames
variable {Y : Type*}
namespace FinGameStrategyI
/-- Sequence-target winning condition for a Player I strategy $\sigma$ against $\mathcal{T}$. -/
@[expose] def IsSeqWinning {ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ)
    (𝒯 : Set (ℕ → Set Y)) : Prop :=
  ∀ F : ℕ → Finset Y,
    (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) → (fun n ↦ (F n : Set Y)) ∉ 𝒯

theorem isSeqWinning_def {ℱ : Set (Set Y)} (σ : FinGameStrategyI ℱ) (𝒯 : Set (ℕ → Set Y)) :
    σ.IsSeqWinning 𝒯 = (∀ F : ℕ → Finset Y,
      (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) →
      (fun n ↦ (F n : Set Y)) ∉ 𝒯) := rfl

@[grind =] theorem isSeqWinning_iff {ℱ : Set (Set Y)} {σ : FinGameStrategyI ℱ}
    {𝒯 : Set (ℕ → Set Y)} : σ.IsSeqWinning 𝒯 ↔ ∀ F : ℕ → Finset Y,
      (∀ n, (F n : Set Y) ⊆ σ.move (List.ofFn fun i : Fin n ↦ F i)) →
      (fun n ↦ (F n : Set Y)) ∉ 𝒯 := Iff.rfl

/-- Sequence-target winning is antitone in $\mathcal{T}$. -/
theorem IsSeqWinning.anti {ℱ : Set (Set Y)} {𝒯 𝒯' : Set (ℕ → Set Y)}
    {σ : FinGameStrategyI ℱ} (h : σ.IsSeqWinning 𝒯') (h𝒯 : 𝒯 ⊆ 𝒯') : σ.IsSeqWinning 𝒯 :=
  fun F hF hmem ↦ h F hF (h𝒯 hmem)

/-- Recovering `FinGameStrategyI.IsWinning` from `IsSeqWinning` for the union target. -/
theorem isSeqWinning_iUnion_iff {ℱ 𝒢 : Set (Set Y)} {σ : FinGameStrategyI ℱ} :
    σ.IsSeqWinning {S : ℕ → Set Y | (⋃ n, S n) ∈ 𝒢} ↔ σ.IsWinning 𝒢 := Iff.rfl
end FinGameStrategyI
/-- Player I has a sequence-winning strategy for $(\mathcal{F}, \mathcal{T})$. -/
@[expose] def HasWinningSeqFinI (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) : Prop :=
  ∃ σ : FinGameStrategyI ℱ, σ.IsSeqWinning 𝒯

theorem hasWinningSeqFinI_def (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) :
    HasWinningSeqFinI ℱ 𝒯 = ∃ σ : FinGameStrategyI ℱ, σ.IsSeqWinning 𝒯 := rfl

@[grind =] theorem hasWinningSeqFinI_iff {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)} :
    HasWinningSeqFinI ℱ 𝒯 ↔ ∃ σ : FinGameStrategyI ℱ, σ.IsSeqWinning 𝒯 := Iff.rfl

/-- Monotonicity of `HasWinningSeqFinI`. -/
theorem HasWinningSeqFinI.mono {ℱ' ℱ : Set (Set Y)} {𝒯 𝒯' : Set (ℕ → Set Y)}
    (h : HasWinningSeqFinI ℱ' 𝒯') (hℱ : ℱ' ⊆ ℱ) (h𝒯 : 𝒯 ⊆ 𝒯') : HasWinningSeqFinI ℱ 𝒯 :=
  let ⟨σ, hσ⟩ := h; ⟨σ.mono hℱ, fun F hF ↦ (hσ.anti h𝒯) F hF⟩

/-- Recovering `HasWinningFinI` from `HasWinningSeqFinI` for the union target. -/
theorem hasWinningSeqFinI_iUnion_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSeqFinI ℱ {S : ℕ → Set Y | (⋃ n, S n) ∈ 𝒢} ↔ HasWinningFinI ℱ 𝒢 := Iff.rfl
namespace FinGameStrategyII
/-- Sequence-target winning condition for a Player II strategy $\tau$ against $\mathcal{T}$. -/
@[expose] def IsSeqWinning {ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ)
    (𝒯 : Set (ℕ → Set Y)) : Prop :=
  ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
    (fun n ↦ (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒯

theorem isSeqWinning_def {ℱ : Set (Set Y)} (τ : FinGameStrategyII ℱ) (𝒯 : Set (ℕ → Set Y)) :
    τ.IsSeqWinning 𝒯 = (∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      (fun n ↦ (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒯) := rfl

@[grind =] theorem isSeqWinning_iff {ℱ : Set (Set Y)} {τ : FinGameStrategyII ℱ}
    {𝒯 : Set (ℕ → Set Y)} : τ.IsSeqWinning 𝒯 ↔ ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      (fun n ↦ (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) ∈ 𝒯 := Iff.rfl

/-- Sequence-target winning for Player II is monotone in $\mathcal{T}$. -/
theorem IsSeqWinning.mono {ℱ : Set (Set Y)} {𝒯 𝒯' : Set (ℕ → Set Y)}
    {τ : FinGameStrategyII ℱ} (h : τ.IsSeqWinning 𝒯) (h𝒯 : 𝒯 ⊆ 𝒯') : τ.IsSeqWinning 𝒯' :=
  fun A hA ↦ h𝒯 (h A hA)

/-- Recovering `FinGameStrategyII.IsWinning` from `IsSeqWinning` for the union target. -/
theorem isSeqWinning_iUnion_iff {ℱ 𝒢 : Set (Set Y)} {τ : FinGameStrategyII ℱ} :
    τ.IsSeqWinning {S : ℕ → Set Y | (⋃ n, S n) ∈ 𝒢} ↔ τ.IsWinning 𝒢 := Iff.rfl
end FinGameStrategyII
/-- Player II has a sequence-winning strategy for $(\mathcal{F}, \mathcal{T})$. -/
@[expose] def HasWinningSeqFinII (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) : Prop :=
  ∃ τ : FinGameStrategyII ℱ, τ.IsSeqWinning 𝒯

theorem hasWinningSeqFinII_def (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) :
    HasWinningSeqFinII ℱ 𝒯 = ∃ τ : FinGameStrategyII ℱ, τ.IsSeqWinning 𝒯 := rfl

@[grind =] theorem hasWinningSeqFinII_iff {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)} :
    HasWinningSeqFinII ℱ 𝒯 ↔ ∃ τ : FinGameStrategyII ℱ, τ.IsSeqWinning 𝒯 := Iff.rfl

/-- Monotonicity of `HasWinningSeqFinII`. -/
theorem HasWinningSeqFinII.mono {ℱ' ℱ : Set (Set Y)} {𝒯 𝒯' : Set (ℕ → Set Y)}
    (h : HasWinningSeqFinII ℱ 𝒯) (hℱ : ℱ' ⊆ ℱ) (h𝒯 : 𝒯 ⊆ 𝒯') : HasWinningSeqFinII ℱ' 𝒯' :=
  let ⟨τ, hτ⟩ := h; ⟨τ.restrict hℱ, fun A hA ↦ h𝒯 (hτ A fun n ↦ hℱ (hA n))⟩

/-- Recovering `HasWinningFinII` from `HasWinningSeqFinII` for the union target. -/
theorem hasWinningSeqFinII_iUnion_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSeqFinII ℱ {S : ℕ → Set Y | (⋃ n, S n) ∈ 𝒢} ↔ HasWinningFinII ℱ 𝒢 := Iff.rfl

/-- Sequence-target finite selection principle for $(\mathcal{F}, \mathcal{T})$. -/
@[expose] def HasSeqTargetFinSelection (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) : Prop :=
  ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
    ∃ F : ℕ → Finset Y, (∀ n, (F n : Set Y) ⊆ A n) ∧ (fun n ↦ (F n : Set Y)) ∈ 𝒯

theorem hasSeqTargetFinSelection_def (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) :
    HasSeqTargetFinSelection ℱ 𝒯 = (∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      ∃ F : ℕ → Finset Y, (∀ n, (F n : Set Y) ⊆ A n) ∧ (fun n ↦ (F n : Set Y)) ∈ 𝒯) := rfl

@[grind =] theorem hasSeqTargetFinSelection_iff {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)} :
    HasSeqTargetFinSelection ℱ 𝒯 ↔ ∀ A : ℕ → Set Y, (∀ n, A n ∈ ℱ) →
      ∃ F : ℕ → Finset Y, (∀ n, (F n : Set Y) ⊆ A n) ∧ (fun n ↦ (F n : Set Y)) ∈ 𝒯 := Iff.rfl

/-- Monotonicity of `HasSeqTargetFinSelection`. -/
theorem HasSeqTargetFinSelection.mono {ℱ' ℱ : Set (Set Y)} {𝒯 𝒯' : Set (ℕ → Set Y)}
    (h : HasSeqTargetFinSelection ℱ 𝒯) (hℱ : ℱ' ⊆ ℱ) (h𝒯 : 𝒯 ⊆ 𝒯') :
    HasSeqTargetFinSelection ℱ' 𝒯' :=
  fun A hA ↦ let ⟨F, hF, hmem⟩ := h A fun n ↦ hℱ (hA n); ⟨F, hF, h𝒯 hmem⟩

/-- Sequence-target finite selection for the union target reduces to `HasFinSelection`. -/
theorem hasSeqTargetFinSelection_iUnion_iff {ℱ 𝒢 : Set (Set Y)} :
    HasSeqTargetFinSelection ℱ {S : ℕ → Set Y | (⋃ n, S n) ∈ 𝒢} ↔ HasFinSelection ℱ 𝒢 := by
  rw [hasSeqTargetFinSelection_iff, hasFinSelection_iff]
  exact ⟨fun h U hU ↦ let ⟨F, hF, hun⟩ := h U hU
    ⟨fun n ↦ (F n : Set Y), fun n ↦ ⟨hF n, Finset.finite_toSet _⟩, hun⟩,
    fun h A hA ↦ let ⟨V, hV, hun⟩ := h A hA
    ⟨fun n ↦ (hV n).2.toFinset, fun n ↦ by simpa using (hV n).1, by simpa using hun⟩⟩

/-- In the sequence-target finite selection game, Player I and Player II cannot both win. -/
theorem FinGameStrategyI.IsSeqWinning.not_isSeqWinning {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)}
    {σ : FinGameStrategyI ℱ} {τ : FinGameStrategyII ℱ} (hσ : σ.IsSeqWinning 𝒯) :
    ¬ τ.IsSeqWinning 𝒯 := fun hτ ↦ by
  obtain ⟨A, F, hplay⟩ := exists_twoStatePlay σ.move τ.move
  exact hσ F
    (fun n ↦ (hplay n).1 ▸ (hplay n).2 ▸ τ.move_subset _ (A n) ((hplay n).1 ▸ σ.move_mem _))
    ((funext fun n ↦ congrArg (fun s : Finset Y ↦ (s : Set Y)) (hplay n).2.symm :
      (fun n ↦ (τ.move (List.ofFn fun i : Fin n ↦ A i) (A n) : Set Y)) =
        fun n ↦ (F n : Set Y)) ▸ hτ A fun n ↦ (hplay n).1 ▸ σ.move_mem _)

/-- Player I and Player II cannot both sequence-win for $(\mathcal{F}, \mathcal{T})$. -/
theorem not_hasWinningSeqFinI_and_hasWinningSeqFinII (ℱ : Set (Set Y)) (𝒯 : Set (ℕ → Set Y)) :
    ¬ (HasWinningSeqFinI ℱ 𝒯 ∧ HasWinningSeqFinII ℱ 𝒯) :=
  fun ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩ ↦ hσ.not_isSeqWinning hτ

/-- A winning Player II sequence strategy implies `HasSeqTargetFinSelection`. -/
theorem HasSeqTargetFinSelection.of_hasWinningSeqFinII {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)}
    (h : HasWinningSeqFinII ℱ 𝒯) : HasSeqTargetFinSelection ℱ 𝒯 :=
  hasSeqTargetFinSelection_iff.mpr fun A hA ↦ let ⟨τ, hτ⟩ := h
    ⟨fun n ↦ τ.move (List.ofFn fun i : Fin n ↦ A i) (A n),
      fun n ↦ τ.move_subset _ (A n) (hA n), hτ A hA⟩

/-- If Player I has no sequence-winning strategy, then `HasSeqTargetFinSelection` holds. -/
theorem HasSeqTargetFinSelection.of_not_hasWinningSeqFinI {ℱ : Set (Set Y)} {𝒯 : Set (ℕ → Set Y)}
    (h : ¬ HasWinningSeqFinI ℱ 𝒯) : HasSeqTargetFinSelection ℱ 𝒯 :=
  hasSeqTargetFinSelection_iff.mpr fun A hA ↦ by
    by_contra hno; exact h ⟨⟨fun l ↦ A l.length, fun l ↦ hA l.length⟩,
      fun F hF hmem ↦ hno ⟨F, fun n ↦ by simpa using hF n, hmem⟩⟩
end SeqFinGames

section Transfer
variable {Y₁ Y₂ : Type*} {ℱ₁ 𝒢₁ : Set (Set Y₁)} {ℱ₂ 𝒢₂ : Set (Set Y₂)}
/-- Target preservation along `(mapCov, mapElt)` for single selection games. -/
abbrev SingleTransferPreserves (ℱ₂ : Set (Set Y₂)) (𝒢₁ : Set (Set Y₁))
    (𝒢₂ : Set (Set Y₂)) (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) : Prop :=
  ∀ B : ℕ → Set Y₂, (∀ n, B n ∈ ℱ₂) → ∀ x : ℕ → Y₁, (∀ n, x n ∈ mapCov (B n)) →
    Set.range x ∈ 𝒢₁ → Set.range (fun n ↦ mapElt (B n) (x n)) ∈ 𝒢₂

/-- Target preservation along `(mapCov, mapFin)` for finite selection games. -/
abbrev FinTransferPreserves (ℱ₂ : Set (Set Y₂)) (𝒢₁ : Set (Set Y₁)) (𝒢₂ : Set (Set Y₂))
    (mapCov : Set Y₂ → Set Y₁) (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) : Prop :=
  ∀ B : ℕ → Set Y₂, (∀ n, B n ∈ ℱ₂) → ∀ F : ℕ → Finset Y₁,
    (∀ n, (F n : Set Y₁) ⊆ mapCov (B n)) → (⋃ n, (F n : Set Y₁)) ∈ 𝒢₁ →
    (⋃ n, (mapFin (B n) (F n) : Set Y₂)) ∈ 𝒢₂

/-- Selection principle $S_1$ transfer along a cover-refinement correspondence. -/
theorem HasSingleSelection.transfer (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B)
    (h𝒢 : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapElt) (h₁ : HasSingleSelection ℱ₁ 𝒢₁) :
    HasSingleSelection ℱ₂ 𝒢₂ := hasSingleSelection_iff.mpr fun B hB ↦
    let ⟨x, hx, hxr⟩ := (hasSingleSelection_iff.mp h₁) (fun n ↦ mapCov (B n)) fun n ↦
      hcov (B n) (hB n)
    ⟨fun n ↦ mapElt (B n) (x n), fun n ↦ helt (B n) (hB n) (x n) (hx n), h𝒢 B hB x hx hxr⟩

/-- Transferring `SingleGameStrategyII ℱ₁` to `SingleGameStrategyII ℱ₂`. -/
@[expose] def SingleGameStrategyII.transfer (τ₁ : SingleGameStrategyII ℱ₁)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B) : SingleGameStrategyII ℱ₂ :=
  ⟨fun h B ↦ mapElt B (τ₁.move (h.map mapCov) (mapCov B)),
    fun h B hB ↦ helt B hB _ (τ₁.move_mem (h.map mapCov) (mapCov B) (hcov B hB))⟩

theorem SingleGameStrategyII.transfer_def (τ₁ : SingleGameStrategyII ℱ₁)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B) : τ₁.transfer mapCov mapElt hcov helt =
      ⟨fun h B ↦ mapElt B (τ₁.move (h.map mapCov) (mapCov B)),
        fun h B hB ↦ helt B hB _ (τ₁.move_mem (h.map mapCov) (mapCov B) (hcov B hB))⟩ := rfl

@[simp, grind =] theorem SingleGameStrategyII.transfer_move (τ₁ : SingleGameStrategyII ℱ₁)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B) (h : List (Set Y₂)) (B : Set Y₂) :
    (τ₁.transfer mapCov mapElt hcov helt).move h B =
      mapElt B (τ₁.move (h.map mapCov) (mapCov B)) := rfl

/-- Winning preservation under `SingleGameStrategyII.transfer`. -/
theorem SingleGameStrategyII.IsWinning.transfer {τ₁ : SingleGameStrategyII ℱ₁}
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B)
    (h𝒢 : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapElt) (hτ₁ : τ₁.IsWinning 𝒢₁) :
    (τ₁.transfer mapCov mapElt hcov helt).IsWinning 𝒢₂ := fun B hB ↦ by
  have hx : ∀ n, τ₁.move (List.ofFn fun i : Fin n ↦ mapCov (B i)) (mapCov (B n)) ∈
      mapCov (B n) := fun n ↦ τ₁.move_mem _ _ (hcov (B n) (hB n))
  have hres := h𝒢 B hB _ hx (hτ₁ (fun n ↦ mapCov (B n)) fun n ↦ hcov (B n) (hB n))
  simp only [SingleGameStrategyII.transfer_move]; simpa only [← List.ofFn_comp'] using hres

/-- Transferring `HasWinningSingleII` along a cover-refinement correspondence. -/
theorem HasWinningSingleII.transfer (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B)
    (h𝒢 : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapElt) (h₁ : HasWinningSingleII ℱ₁ 𝒢₁) :
    HasWinningSingleII ℱ₂ 𝒢₂ :=
  let ⟨τ₁, hτ₁⟩ := h₁
  ⟨τ₁.transfer mapCov mapElt hcov helt, hτ₁.transfer mapCov mapElt hcov helt h𝒢⟩

/-- Transferring a Player I strategy from $G_1(\mathcal{F}_2, \mathcal{G}_2)$ to $G_1(\mathcal{F}_1,
\mathcal{G}_1)$. -/
@[expose] def SingleGameStrategyI.transfer (σ₂ : SingleGameStrategyI ℱ₂)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) :
    SingleGameStrategyI ℱ₁ :=
  ⟨fun h ↦ mapCov (σ₂.move (h.foldl (fun acc x ↦ acc ++ [mapElt (σ₂.move acc) x]) [])),
    fun _ ↦ hcov _ (σ₂.move_mem _)⟩

theorem SingleGameStrategyI.transfer_def (σ₂ : SingleGameStrategyI ℱ₂)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) :
    σ₂.transfer mapCov mapElt hcov =
      ⟨fun h ↦ mapCov (σ₂.move (h.foldl (fun acc x ↦ acc ++ [mapElt (σ₂.move acc) x]) [])),
        fun _ ↦ hcov _ (σ₂.move_mem _)⟩ := rfl

@[simp, grind =] theorem SingleGameStrategyI.transfer_move (σ₂ : SingleGameStrategyI ℱ₂)
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (h : List Y₁) : (σ₂.transfer mapCov mapElt hcov).move h =
      mapCov (σ₂.move (h.foldl (fun acc x ↦ acc ++ [mapElt (σ₂.move acc) x]) [])) := rfl

/-- Winning preservation under `SingleGameStrategyI.transfer`. -/
theorem SingleGameStrategyI.IsWinning.transfer {σ₂ : SingleGameStrategyI ℱ₂}
    (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B)
    (h𝒢 : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapElt) (hσ₂ : σ₂.IsWinning 𝒢₂) :
    (σ₂.transfer mapCov mapElt hcov).IsWinning 𝒢₁ := fun x hx hxr ↦ by
  let g : List Y₂ → Y₁ → Y₂ := fun acc z ↦ mapElt (σ₂.move acc) z
  let B : ℕ → Set Y₂ := fun n ↦ σ₂.move ((List.ofFn fun i : Fin n ↦ x i).foldl
    (fun acc z ↦ acc ++ [g acc z]) [])
  have hrep := foldl_append_ofFn g x
  have hx' : ∀ n, x n ∈ mapCov (B n) := fun n ↦ by simpa [B, g] using hx n
  exact hσ₂ (fun n ↦ mapElt (B n) (x n))
    (fun n ↦ (hrep n : _ = List.ofFn fun i : Fin n ↦ mapElt (B i) (x i)) ▸
      helt (B n) (σ₂.move_mem _) (x n) (hx' n)) (h𝒢 B (fun _ ↦ σ₂.move_mem _) x hx' hxr)

/-- Transferring `HasWinningSingleI` along a cover-refinement correspondence. -/
theorem HasWinningSingleI.transfer (mapCov : Set Y₂ → Set Y₁) (mapElt : Set Y₂ → Y₁ → Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (helt : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov B, mapElt B x ∈ B)
    (h𝒢 : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapElt) (h₂ : HasWinningSingleI ℱ₂ 𝒢₂) :
    HasWinningSingleI ℱ₁ 𝒢₁ :=
  let ⟨σ₂, hσ₂⟩ := h₂; ⟨σ₂.transfer mapCov mapElt hcov, hσ₂.transfer mapCov mapElt hcov helt h𝒢⟩

/-- Bidirectional strategic equivalence for $G_1$ under back-and-forth correspondences. -/
theorem singleGamesEquivalent_of_transfer (mapCov₁₂ : Set Y₂ → Set Y₁)
    (mapElt₁₂ : Set Y₂ → Y₁ → Y₂) (hcov₁₂ : ∀ B ∈ ℱ₂, mapCov₁₂ B ∈ ℱ₁)
    (helt₁₂ : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov₁₂ B, mapElt₁₂ B x ∈ B)
    (h𝒢₁₂ : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov₁₂ mapElt₁₂)
    (mapCov₂₁ : Set Y₁ → Set Y₂) (mapElt₂₁ : Set Y₁ → Y₂ → Y₁)
    (hcov₂₁ : ∀ A ∈ ℱ₁, mapCov₂₁ A ∈ ℱ₂) (helt₂₁ : ∀ A ∈ ℱ₁, ∀ y ∈ mapCov₂₁ A, mapElt₂₁ A y ∈ A)
    (h𝒢₂₁ : SingleTransferPreserves ℱ₁ 𝒢₂ 𝒢₁ mapCov₂₁ mapElt₂₁) :
    SingleGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ :=
  ⟨⟨HasWinningSingleI.transfer mapCov₂₁ mapElt₂₁ hcov₂₁ helt₂₁ h𝒢₂₁,
      HasWinningSingleI.transfer mapCov₁₂ mapElt₁₂ hcov₁₂ helt₁₂ h𝒢₁₂⟩,
    ⟨HasWinningSingleII.transfer mapCov₁₂ mapElt₁₂ hcov₁₂ helt₁₂ h𝒢₁₂,
      HasWinningSingleII.transfer mapCov₂₁ mapElt₂₁ hcov₂₁ helt₂₁ h𝒢₂₁⟩⟩

/-- Equivalence of `HasSingleSelection` under back-and-forth correspondences. -/
theorem hasSingleSelection_iff_of_transfer (mapCov₁₂ : Set Y₂ → Set Y₁)
    (mapElt₁₂ : Set Y₂ → Y₁ → Y₂) (hcov₁₂ : ∀ B ∈ ℱ₂, mapCov₁₂ B ∈ ℱ₁)
    (helt₁₂ : ∀ B ∈ ℱ₂, ∀ x ∈ mapCov₁₂ B, mapElt₁₂ B x ∈ B)
    (h𝒢₁₂ : SingleTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov₁₂ mapElt₁₂)
    (mapCov₂₁ : Set Y₁ → Set Y₂) (mapElt₂₁ : Set Y₁ → Y₂ → Y₁)
    (hcov₂₁ : ∀ A ∈ ℱ₁, mapCov₂₁ A ∈ ℱ₂) (helt₂₁ : ∀ A ∈ ℱ₁, ∀ y ∈ mapCov₂₁ A, mapElt₂₁ A y ∈ A)
    (h𝒢₂₁ : SingleTransferPreserves ℱ₁ 𝒢₂ 𝒢₁ mapCov₂₁ mapElt₂₁) :
    HasSingleSelection ℱ₁ 𝒢₁ ↔ HasSingleSelection ℱ₂ 𝒢₂ :=
  ⟨HasSingleSelection.transfer mapCov₁₂ mapElt₁₂ hcov₁₂ helt₁₂ h𝒢₁₂,
    HasSingleSelection.transfer mapCov₂₁ mapElt₂₁ hcov₂₁ helt₂₁ h𝒢₂₁⟩

/-- Selection principle $S_{\mathrm{fin}}$ transfer along a finite-refinement correspondence. -/
theorem HasFinSelection.transfer (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h𝒢 : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapFin) (h₁ : HasFinSelection ℱ₁ 𝒢₁) :
    HasFinSelection ℱ₂ 𝒢₂ := hasFinSelection_iff.mpr fun B hB ↦
    let ⟨_, hV, hun⟩ := (hasFinSelection_iff.mp h₁) (fun n ↦ mapCov (B n)) fun n ↦ hcov (B n) (hB n)
    let F : ℕ → Finset Y₁ := fun n ↦ (hV n).2.toFinset
    have hFs : ∀ n, (F n : Set Y₁) ⊆ mapCov (B n) := fun n ↦ by simpa [F] using (hV n).1
    ⟨fun n ↦ (mapFin (B n) (F n) : Set Y₂),
      fun n ↦ ⟨hfin (B n) (hB n) (F n) (hFs n), Finset.finite_toSet _⟩,
      h𝒢 B hB F hFs (by simpa [F] using hun)⟩

/-- Transferring `FinGameStrategyII ℱ₁` to `FinGameStrategyII ℱ₂`. -/
@[expose] def FinGameStrategyII.transfer (τ₁ : FinGameStrategyII ℱ₁) (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B) :
    FinGameStrategyII ℱ₂ := ⟨fun h B ↦ mapFin B (τ₁.move (h.map mapCov) (mapCov B)),
    fun h B hB ↦ hfin B hB _ (τ₁.move_subset (h.map mapCov) (mapCov B) (hcov B hB))⟩

theorem FinGameStrategyII.transfer_def (τ₁ : FinGameStrategyII ℱ₁) (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B) :
    τ₁.transfer mapCov mapFin hcov hfin = ⟨fun h B ↦ mapFin B (τ₁.move (h.map mapCov) (mapCov B)),
        fun h B hB ↦ hfin B hB _ (τ₁.move_subset (h.map mapCov) (mapCov B) (hcov B hB))⟩ := rfl

@[simp, grind =] theorem FinGameStrategyII.transfer_move (τ₁ : FinGameStrategyII ℱ₁)
    (mapCov : Set Y₂ → Set Y₁) (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h : List (Set Y₂)) (B : Set Y₂) : (τ₁.transfer mapCov mapFin hcov hfin).move h B =
      mapFin B (τ₁.move (h.map mapCov) (mapCov B)) := rfl

/-- Winning preservation under `FinGameStrategyII.transfer`. -/
theorem FinGameStrategyII.IsWinning.transfer {τ₁ : FinGameStrategyII ℱ₁}
    (mapCov : Set Y₂ → Set Y₁) (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h𝒢 : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapFin) (hτ₁ : τ₁.IsWinning 𝒢₁) :
    (τ₁.transfer mapCov mapFin hcov hfin).IsWinning 𝒢₂ := fun B hB ↦ by
  have hF : ∀ n, (τ₁.move (List.ofFn fun i : Fin n ↦ mapCov (B i)) (mapCov (B n)) : Set Y₁) ⊆
      mapCov (B n) := fun n ↦ τ₁.move_subset _ _ (hcov (B n) (hB n))
  have hres := h𝒢 B hB _ hF (hτ₁ (fun n ↦ mapCov (B n)) fun n ↦ hcov (B n) (hB n))
  simp only [FinGameStrategyII.transfer_move]; simpa only [← List.ofFn_comp'] using hres

/-- Transferring `HasWinningFinII` along a finite-refinement correspondence. -/
theorem HasWinningFinII.transfer (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h𝒢 : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapFin) (h₁ : HasWinningFinII ℱ₁ 𝒢₁) :
    HasWinningFinII ℱ₂ 𝒢₂ :=
  let ⟨τ₁, hτ₁⟩ := h₁
  ⟨τ₁.transfer mapCov mapFin hcov hfin, hτ₁.transfer mapCov mapFin hcov hfin h𝒢⟩

/-- Transferring `FinGameStrategyI ℱ₂` to `FinGameStrategyI ℱ₁`. -/
@[expose] def FinGameStrategyI.transfer (σ₂ : FinGameStrategyI ℱ₂) (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) :
    FinGameStrategyI ℱ₁ :=
  ⟨fun h ↦ mapCov (σ₂.move (h.foldl (fun acc F ↦ acc ++ [mapFin (σ₂.move acc) F]) [])),
    fun _ ↦ hcov _ (σ₂.move_mem _)⟩

theorem FinGameStrategyI.transfer_def (σ₂ : FinGameStrategyI ℱ₂) (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) :
    σ₂.transfer mapCov mapFin hcov =
      ⟨fun h ↦ mapCov (σ₂.move (h.foldl (fun acc F ↦ acc ++ [mapFin (σ₂.move acc) F]) [])),
        fun _ ↦ hcov _ (σ₂.move_mem _)⟩ := rfl

@[simp, grind =] theorem FinGameStrategyI.transfer_move (σ₂ : FinGameStrategyI ℱ₂)
    (mapCov : Set Y₂ → Set Y₁) (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁) (h : List (Finset Y₁)) :
    (σ₂.transfer mapCov mapFin hcov).move h =
      mapCov (σ₂.move (h.foldl (fun acc F ↦ acc ++ [mapFin (σ₂.move acc) F]) [])) := rfl

/-- Winning preservation under `FinGameStrategyI.transfer`. -/
theorem FinGameStrategyI.IsWinning.transfer {σ₂ : FinGameStrategyI ℱ₂}
    (mapCov : Set Y₂ → Set Y₁) (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂)
    (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h𝒢 : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapFin) (hσ₂ : σ₂.IsWinning 𝒢₂) :
    (σ₂.transfer mapCov mapFin hcov).IsWinning 𝒢₁ := fun F hF hFun ↦ by
  let g : List (Finset Y₂) → Finset Y₁ → Finset Y₂ := fun acc H ↦ mapFin (σ₂.move acc) H
  let B : ℕ → Set Y₂ := fun n ↦ σ₂.move ((List.ofFn fun i : Fin n ↦ F i).foldl
    (fun acc H ↦ acc ++ [g acc H]) [])
  have hrep := foldl_append_ofFn g F
  have hF' : ∀ n, (F n : Set Y₁) ⊆ mapCov (B n) := fun n ↦ by simpa [B, g] using hF n
  exact hσ₂ (fun n ↦ mapFin (B n) (F n))
    (fun n ↦ (hrep n : _ = List.ofFn fun i : Fin n ↦ mapFin (B i) (F i)) ▸
      hfin (B n) (σ₂.move_mem _) (F n) (hF' n)) (h𝒢 B (fun _ ↦ σ₂.move_mem _) F hF' hFun)

/-- Transferring `HasWinningFinI` along a finite-refinement correspondence. -/
theorem HasWinningFinI.transfer (mapCov : Set Y₂ → Set Y₁)
    (mapFin : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov : ∀ B ∈ ℱ₂, mapCov B ∈ ℱ₁)
    (hfin : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov B → (mapFin B F : Set Y₂) ⊆ B)
    (h𝒢 : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov mapFin) (h₂ : HasWinningFinI ℱ₂ 𝒢₂) :
    HasWinningFinI ℱ₁ 𝒢₁ :=
  let ⟨σ₂, hσ₂⟩ := h₂; ⟨σ₂.transfer mapCov mapFin hcov, hσ₂.transfer mapCov mapFin hcov hfin h𝒢⟩

/-- Bidirectional strategic equivalence for $G_{\mathrm{fin}}$ under back-and-forth maps. -/
theorem finGamesEquivalent_of_transfer (mapCov₁₂ : Set Y₂ → Set Y₁)
    (mapFin₁₂ : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov₁₂ : ∀ B ∈ ℱ₂, mapCov₁₂ B ∈ ℱ₁)
    (hfin₁₂ : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov₁₂ B → (mapFin₁₂ B F : Set Y₂) ⊆ B)
    (h𝒢₁₂ : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov₁₂ mapFin₁₂)
    (mapCov₂₁ : Set Y₁ → Set Y₂) (mapFin₂₁ : Set Y₁ → Finset Y₂ → Finset Y₁)
    (hcov₂₁ : ∀ A ∈ ℱ₁, mapCov₂₁ A ∈ ℱ₂)
    (hfin₂₁ : ∀ A ∈ ℱ₁, ∀ G : Finset Y₂, (G : Set Y₂) ⊆ mapCov₂₁ A → (mapFin₂₁ A G : Set Y₁) ⊆ A)
    (h𝒢₂₁ : FinTransferPreserves ℱ₁ 𝒢₂ 𝒢₁ mapCov₂₁ mapFin₂₁) : FinGamesEquivalent ℱ₁ 𝒢₁ ℱ₂ 𝒢₂ :=
  ⟨⟨HasWinningFinI.transfer mapCov₂₁ mapFin₂₁ hcov₂₁ hfin₂₁ h𝒢₂₁,
      HasWinningFinI.transfer mapCov₁₂ mapFin₁₂ hcov₁₂ hfin₁₂ h𝒢₁₂⟩,
    ⟨HasWinningFinII.transfer mapCov₁₂ mapFin₁₂ hcov₁₂ hfin₁₂ h𝒢₁₂,
      HasWinningFinII.transfer mapCov₂₁ mapFin₂₁ hcov₂₁ hfin₂₁ h𝒢₂₁⟩⟩

/-- Equivalence of `HasFinSelection` under back-and-forth correspondences. -/
theorem hasFinSelection_iff_of_transfer (mapCov₁₂ : Set Y₂ → Set Y₁)
    (mapFin₁₂ : Set Y₂ → Finset Y₁ → Finset Y₂) (hcov₁₂ : ∀ B ∈ ℱ₂, mapCov₁₂ B ∈ ℱ₁)
    (hfin₁₂ : ∀ B ∈ ℱ₂, ∀ F : Finset Y₁, (F : Set Y₁) ⊆ mapCov₁₂ B → (mapFin₁₂ B F : Set Y₂) ⊆ B)
    (h𝒢₁₂ : FinTransferPreserves ℱ₂ 𝒢₁ 𝒢₂ mapCov₁₂ mapFin₁₂)
    (mapCov₂₁ : Set Y₁ → Set Y₂) (mapFin₂₁ : Set Y₁ → Finset Y₂ → Finset Y₁)
    (hcov₂₁ : ∀ A ∈ ℱ₁, mapCov₂₁ A ∈ ℱ₂)
    (hfin₂₁ : ∀ A ∈ ℱ₁, ∀ G : Finset Y₂, (G : Set Y₂) ⊆ mapCov₂₁ A → (mapFin₂₁ A G : Set Y₁) ⊆ A)
    (h𝒢₂₁ : FinTransferPreserves ℱ₁ 𝒢₂ 𝒢₁ mapCov₂₁ mapFin₂₁) :
    HasFinSelection ℱ₁ 𝒢₁ ↔ HasFinSelection ℱ₂ 𝒢₂ :=
  ⟨HasFinSelection.transfer mapCov₁₂ mapFin₁₂ hcov₁₂ hfin₁₂ h𝒢₁₂,
    HasFinSelection.transfer mapCov₂₁ mapFin₂₁ hcov₂₁ hfin₂₁ h𝒢₂₁⟩
end Transfer

section StrategyBridges

variable {Y : Type*}

/-- Structured Player I single-selection winning strategies coincide with predicate-based winning
strategies (`PaperLib.Topology.HasWinningSingleStrategyOne`). -/
theorem hasWinningSingleI_iff_hasWinningSingleStrategyOne {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSingleI ℱ 𝒢 ↔ HasWinningSingleStrategyOne ℱ 𝒢 := by
  simp only [HasWinningSingleI, SingleGameStrategyI.IsWinning, hasWinningSingleStrategyOne_iff,
    isWinningSingleOne_iff, isSingleGameStrategy_iff, isLegalSinglePlay_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.move, σ.move_mem, fun u hu ↦ hσ u hu⟩
  · rintro ⟨σ, hσ, hwin⟩
    exact ⟨⟨σ, hσ⟩, fun y hy ↦ hwin y hy⟩

/-- Structured Player I finite-selection winning strategies coincide with predicate-based winning
strategies (`PaperLib.Topology.HasWinningFinStrategyOne`). -/
theorem hasWinningFinI_iff_hasWinningFinStrategyOne {ℱ 𝒢 : Set (Set Y)} :
    HasWinningFinI ℱ 𝒢 ↔ HasWinningFinStrategyOne ℱ 𝒢 := by
  simp only [HasWinningFinI, FinGameStrategyI.IsWinning, hasWinningFinStrategyOne_iff,
    isWinningFinOne_iff, isFinGameStrategy_iff, isLegalFinPlay_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.move, σ.move_mem, fun F hF ↦ hσ F hF⟩
  · rintro ⟨σ, hσ, hwin⟩
    exact ⟨⟨σ, hσ⟩, fun F hF ↦ hwin F hF⟩

end StrategyBridges

end PaperLib.Topology
