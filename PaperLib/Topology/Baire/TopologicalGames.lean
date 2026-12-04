module

public import PaperLib.Topology.Baire.BanachCategory
public import PaperLib.Topology.Baire.ChoquetGame
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Order.Filter.Ultrafilter.Defs

import PaperLib.Topology.Compactification.StoneCechChar
import PaperLib.Topology.Separation.ZEmbedded

/-!
# Generalized Banach--Mazur Games, Open-Dense Games, and Sequential Classes

This module develops generalized Banach--Mazur games $BM(X, \mathfrak{V})$ and
$MB(X, \mathfrak{V})$, open-dense games $OD(X, \mathcal{N}, \mathfrak{W})$ and
$DO(X, \mathcal{N}, \mathfrak{W})$, the Banach--Oxtoby game characterization of Baire and
nonmeager spaces, the standard classes $\Gamma_r^{\mathrm{BM}}$ ($r \in \{o, p, f, k\}$) and
$\Gamma_{t,q}^{\mathrm{OD}}$ ($t \in \{o, p\}$, $q \in \{l, k\}$), $q_t$-points, and Baire
inheritance for $\Gamma$-spaces.

## Main declarations

- `TopologicalSpace.IsPiNet`, `TopologicalSpace.IsOuterBase`,
  `TopologicalSpace.seqLimsup`, `TopologicalSpace.mem_seqLimsup_of_tendsto`,
  `TopologicalSpace.exists_tendsto_of_compactSpace_t2Space`,
  `TopologicalSpace.IsCDense`: auxiliary topological notions for sequential games (building on
  `TopologicalSpace.seqSetLimsup`).
- `TopologicalSpace.OpenDescSeq`, `TopologicalSpace.OpenAndSetSeq`,
  `TopologicalSpace.IsBMNonmeager`, `TopologicalSpace.IsBMBaire`, `TopologicalSpace.IsBMSpace`,
  `TopologicalSpace.ODAlphaStrategy`, `TopologicalSpace.ODBetaStrategy`,
  `TopologicalSpace.IsODNonmeager`, `TopologicalSpace.IsODBaire`, `TopologicalSpace.IsODSpace`:
  generalized Banach--Mazur and open-dense games and their favorability predicates.
- `TopologicalSpace.bmOpenSeqSet`, `TopologicalSpace.bmPointSeqSet`,
  `TopologicalSpace.bmFirstCountableSeqSet`, `TopologicalSpace.bmCompactOuterBaseSeqSet`,
  `TopologicalSpace.odEmptySeqSet`, `TopologicalSpace.odLimsupSeqSet`,
  `TopologicalSpace.odUltrafilterSeqSet`: standard sequence classes and $\pi$-nets.
- `TopologicalSpace.baireSpace_iff_isBMBaire_nonemptyInterSeqSet`,
  `TopologicalSpace.not_isMeagre_univ_iff_isBMNonmeager_nonemptyInterSeqSet`,
  `TopologicalSpace.exists_isQPointType_of_isBMNonmeager`,
  `TopologicalSpace.dense_isQPointType_of_isBMBaire`,
  `TopologicalSpace.isBMBaire_of_isBMSpace_of_baireSpace`: Banach--Oxtoby theorem, $q_t$-point
  existence, and Baire inheritance.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology

namespace TopologicalSpace

/-! ### Auxiliary topological notions for sequential games -/

section AuxNotions

variable {X : Type*} [TopologicalSpace X]

/-- A family $\nu$ of subsets of $X$ is a *$\pi$-net* if every member of $\nu$ is nonempty and every
nonempty open subset of $X$ contains a member of $\nu$. -/
@[expose] def IsPiNet (ν : Set (Set X)) : Prop :=
  (∀ M ∈ ν, M.Nonempty) ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ M ∈ ν, M ⊆ U

lemma isPiNet_def (ν : Set (Set X)) :
    IsPiNet ν = ((∀ M ∈ ν, M.Nonempty) ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ M ∈ ν, M ⊆ U) :=
  rfl

@[simp, grind =]
lemma isPiNet_iff {ν : Set (Set X)} :
    IsPiNet ν ↔ (∀ M ∈ ν, M.Nonempty) ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ M ∈ ν, M ⊆ U :=
  Iff.rfl

/-- A family $\mathcal{B}$ of subsets of $X$ is an *outer base* of $M \subseteq X$ if every
$U \in \mathcal{B}$ is nonempty open with $M \subseteq U$, and every open $W \supseteq M$ contains
some $U \in \mathcal{B}$. -/
@[expose] def IsOuterBase (ℬ : Set (Set X)) (M : Set X) : Prop :=
  (∀ U ∈ ℬ, IsOpen U ∧ U.Nonempty ∧ M ⊆ U) ∧ ∀ W : Set X, IsOpen W → M ⊆ W → ∃ U ∈ ℬ, U ⊆ W

lemma isOuterBase_def (ℬ : Set (Set X)) (M : Set X) :
    IsOuterBase ℬ M =
      ((∀ U ∈ ℬ, IsOpen U ∧ U.Nonempty ∧ M ⊆ U) ∧ ∀ W : Set X, IsOpen W → M ⊆ W → ∃ U ∈ ℬ, U ⊆ W) :=
  rfl

@[simp, grind =]
lemma isOuterBase_iff {ℬ : Set (Set X)} {M : Set X} :
    IsOuterBase ℬ M ↔
      (∀ U ∈ ℬ, IsOpen U ∧ U.Nonempty ∧ M ⊆ U) ∧ ∀ W : Set X, IsOpen W → M ⊆ W → ∃ U ∈ ℬ, U ⊆ W :=
  Iff.rfl

/-- The topological upper limit $\overline{\mathrm{lt}}_{n \in \mathbb{N}} x_n$ of a sequence of
points in $X$, defined as $\overline{\mathrm{lt}}_{n \in \mathbb{N}} \{x_n\}$. -/
@[expose] def seqLimsup (x : ℕ → X) : Set X :=
  seqSetLimsup fun n ↦ {x n}

lemma seqLimsup_def (x : ℕ → X) :
    seqLimsup x = seqSetLimsup fun n ↦ {x n} := rfl

@[simp, grind =]
lemma mem_seqLimsup_iff {x : ℕ → X} {y : X} :
    y ∈ seqLimsup x ↔ ∀ U ∈ 𝓝 y, {n : ℕ | x n ∈ U}.Infinite := by
  simp [seqLimsup, mem_seqSetLimsup_iff, Nat.frequently_atTop_iff_infinite]

/-- If $l$ is a $p$-limit of $x$ along a nonprincipal ultrafilter $p$ ($p \in \omega^*$, i.e.
`∀ n, p ≠ pure n`), then $l \in \overline{\mathrm{lt}}_{n \in \mathbb{N}} x_n$. -/
theorem mem_seqLimsup_of_tendsto {p : Ultrafilter ℕ} (hp : ∀ n : ℕ, p ≠ pure n)
    {x : ℕ → X} {l : X} (hl : Tendsto x p (𝓝 l)) : l ∈ seqLimsup x := by
  rw [mem_seqLimsup_iff]
  intro U hU hfin
  have hmem : {n : ℕ | x n ∈ U} ∈ p := hl hU
  obtain ⟨n, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hmem
  exact hp n rfl

/-- In a compact Hausdorff space, every sequence admits a $p$-limit along any ultrafilter $p$. -/
theorem exists_tendsto_of_compactSpace_t2Space [CompactSpace X] [T2Space X]
    (p : Ultrafilter ℕ) (x : ℕ → X) : ∃ l : X, Tendsto x p (𝓝 l) := by
  refine ⟨ultrafilterPointLim x p, fun U hU ↦ ?_⟩
  have hle : (p.map x : Filter X) ≤ 𝓝 (ultrafilterPointLim x p) :=
    (ultrafilterPointLim_eq_iff (x := x) (U := p) (y := ultrafilterPointLim x p)).mp rfl
  exact hle hU

/-- A subset $Y \subseteq X$ is *$C$-dense* in $X$ if $\overline{Y} = X$ and every countable family
of open subsets of $X$ is locally finite in $X$ if and only if its trace on $Y$ is locally finite
in $Y$. -/
@[expose] def IsCDense (Y : Set X) : Prop :=
  Dense Y ∧ ∀ γ : ℕ → Set X, (∀ n, IsOpen (γ n)) →
    (LocallyFinite γ ↔ LocallyFinite fun n ↦ ((↑) : Y → X) ⁻¹' γ n)

lemma isCDense_def (Y : Set X) :
    IsCDense Y = (Dense Y ∧ ∀ γ : ℕ → Set X, (∀ n, IsOpen (γ n)) →
      (LocallyFinite γ ↔ LocallyFinite fun n ↦ ((↑) : Y → X) ⁻¹' γ n)) := rfl

@[simp, grind =]
lemma isCDense_iff {Y : Set X} :
    IsCDense Y ↔ Dense Y ∧ ∀ γ : ℕ → Set X, (∀ n, IsOpen (γ n)) →
      (LocallyFinite γ ↔ LocallyFinite fun n ↦ ((↑) : Y → X) ⁻¹' γ n) := Iff.rfl

end AuxNotions

/-! ### Generalized Banach--Mazur and Open-Dense Games -/

section Games

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A decreasing sequence $V_0 \supseteq V_1 \supseteq \cdots$ of nonempty open subsets of $X$,
representing an element of $\mathfrak{V}(X)$. -/
@[ext]
structure OpenDescSeq where
  /-- The $n$-th open set in the descending sequence. -/
  sets : ℕ → Opens X
  /-- Each open set $V_n$ is nonempty. -/
  nonempty : ∀ n, (sets n : Set X).Nonempty
  /-- The sequence is descending: $V_{n+1} \subseteq V_n$. -/
  antitone_step : ∀ n, sets (n + 1) ≤ sets n

namespace OpenDescSeq

lemma antitone (V : OpenDescSeq X) : Antitone V.sets :=
  antitone_nat_of_succ_le V.antitone_step

lemma mem_of_le (V : OpenDescSeq X) {m n : ℕ} (hmn : m ≤ n) {x : X} (hx : x ∈ V.sets n) :
    x ∈ V.sets m :=
  V.antitone hmn hx

end OpenDescSeq

variable (X) in
/-- A pair $((V_n)_{n \in \mathbb{N}}, (M_n)_{n \in \mathbb{N}}) \in \mathfrak{W}(X)$ consisting
of a descending sequence of nonempty open sets $V_n$ and a sequence of nonempty subsets $M_n$. -/
@[ext]
structure OpenAndSetSeq where
  /-- The descending sequence of nonempty open sets $V_n$. -/
  openSeq : OpenDescSeq X
  /-- The companion sequence of nonempty subsets $M_n$. -/
  subSeq : ℕ → Set X
  /-- Each subset $M_n$ is nonempty. -/
  subSeq_nonempty : ∀ n, (subSeq n).Nonempty

/-- Player $\alpha$ has a winning strategy in $BM(X, \mathcal{V})$: a Choquet Player I strategy
starting at $U_0 = \top$ whose legal counterplays all land in $\mathcal{V}$. -/
@[expose] def IsBMAlphaFavorable (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ∃ σ : ChoquetPlayerOneStrategy X, σ.move [] = ⊤ ∧
    ∀ V : OpenDescSeq X,
      (∀ n, V.sets n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V.sets i))) → V ∈ 𝒱

/-- Player $\alpha$ has a winning strategy in $MB(X, \mathcal{V})$: a Choquet Player I strategy
with arbitrary nonempty open $U_0$ whose legal counterplays all land in $\mathcal{V}$. -/
@[expose] def IsMBAlphaFavorable (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ∃ σ : ChoquetPlayerOneStrategy X,
    ∀ V : OpenDescSeq X,
      (∀ n, V.sets n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V.sets i))) → V ∈ 𝒱

/-- Player $\beta$ has a winning strategy in $BM(X, \mathcal{V})$: a Choquet Player II strategy
such that for every legal Player $\alpha$ sequence $U$ starting with $U_0 = \top$, the resulting
sequence $V_n = \tau([U_0, \ldots, U_n])$ does not belong to $\mathcal{V}$. -/
@[expose] def IsBMBetaFavorable (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ∃ τ : ChoquetPlayerTwoStrategy X,
    ∀ U : ℕ → Opens X, U 0 = ⊤ →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      ∀ V : OpenDescSeq X,
        (∀ n, V.sets n = τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) → V ∉ 𝒱

/-- Player $\beta$ has a winning strategy in $MB(X, \mathcal{V})$: a Choquet Player II strategy
such that for every legal Player $\alpha$ sequence $U$ with $U_0 \neq \emptyset$, the resulting
sequence $V_n = \tau([U_0, \ldots, U_n])$ does not belong to $\mathcal{V}$. -/
@[expose] def IsMBBetaFavorable (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ∃ τ : ChoquetPlayerTwoStrategy X,
    ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      ∀ V : OpenDescSeq X,
        (∀ n, V.sets n = τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) → V ∉ 𝒱

end Games

section GamesExplicit

variable {X : Type*}

/-- The family $\mathfrak{V}_{BM}(X)$ of descending open sequences with nonempty intersection. -/
@[expose] def nonemptyInterSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  {V : OpenDescSeq X | (⋂ n, (V.sets n : Set X)).Nonempty}

/-- The family $\mathfrak{V}_{BM}^*(X) = \mathfrak{V}(X) \setminus \mathfrak{V}_{BM}(X)$ of
descending open sequences with empty intersection. -/
@[expose] def emptyInterSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  {V : OpenDescSeq X | (⋂ n, (V.sets n : Set X)) = ∅}

/-- A space $X$ is *$\Gamma(\mathcal{V})$-nonmeager* if
$MB(X, \mathcal{V})$ is $\beta$-unfavorable. -/
@[expose] def IsBMNonmeager (X : Type*) [TopologicalSpace X] (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ¬ @IsMBBetaFavorable X _ 𝒱

/-- A space $X$ is *$\Gamma(\mathcal{V})$-Baire* if $BM(X, \mathcal{V})$ is
$\beta$-unfavorable. -/
@[expose] def IsBMBaire (X : Type*) [TopologicalSpace X] (𝒱 : Set (OpenDescSeq X)) : Prop :=
  ¬ @IsBMBetaFavorable X _ 𝒱

/-- A space $X$ is a *$\Gamma(\mathcal{V})$-space* if
$BM(X, \mathcal{V} \cup \mathfrak{V}_{BM}^*(X))$ is $\alpha$-favorable. -/
@[expose] def IsBMSpace (X : Type*) [TopologicalSpace X] (𝒱 : Set (OpenDescSeq X)) : Prop :=
  @IsBMAlphaFavorable X _ (𝒱 ∪ emptyInterSeqSet X)

end GamesExplicit

section Games

variable {X : Type*} [TopologicalSpace X]

private noncomputable def bmValidTail
    (σ : ChoquetPlayerOneStrategy X) (rest : List (Opens X)) : List (Opens X) :=
  rest.foldl
    (fun (acc : List (Opens X)) (U : Opens X) ↦
      @ite _ ((U : Set X).Nonempty ∧ U ≤ σ.move acc) (Classical.propDecidable _)
        (acc ++ [U]) acc) []

private lemma bmValidTail_nil (σ : ChoquetPlayerOneStrategy X) :
    bmValidTail σ [] = [] := rfl

private lemma bmValidTail_append_singleton
    (σ : ChoquetPlayerOneStrategy X) (h : List (Opens X)) (U : Opens X) :
    bmValidTail σ (h ++ [U]) =
      @ite _ ((U : Set X).Nonempty ∧ U ≤ σ.move (bmValidTail σ h)) (Classical.propDecidable _)
        (bmValidTail σ h ++ [U]) (bmValidTail σ h) := by
  simp only [bmValidTail, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hcond : (U : Set X).Nonempty ∧
      U ≤ σ.move (List.foldl
        (fun (acc : List (Opens X)) (U : Opens X) ↦
          @ite _ ((U : Set X).Nonempty ∧ U ≤ σ.move acc) (Classical.propDecidable _)
            (acc ++ [U]) acc) [] h) <;>
    simp only [hcond, ↓reduceIte]

private noncomputable def choquetOneToBMTwo
    (σ : ChoquetPlayerOneStrategy X) : ChoquetPlayerTwoStrategy X where
  move l := match l with
    | [] => ⊥
    | U₀ :: rest => match rest.getLast? with
      | none =>
        @ite _ (((σ.move [] ⊓ U₀ : Opens X) : Set X).Nonempty) (Classical.propDecidable _)
          (σ.move [] ⊓ U₀) U₀
      | some U =>
        let acc := bmValidTail σ rest.dropLast
        @ite _ ((U : Set X).Nonempty ∧ U ≤ σ.move acc) (Classical.propDecidable _)
          (σ.move (acc ++ [U])) U
  move_concat_nonempty h U hUne := by
    cases h with
    | nil =>
      simp only [List.nil_append]
      split_ifs with hne
      · exact hne
      · exact hUne
    | cons U₀ rest =>
      simp only [List.cons_append, List.getLast?_concat]
      rw [List.dropLast_concat]
      split_ifs with hcond
      · exact σ.move_concat_nonempty _ U hcond.1 hcond.2
      · exact hUne
  move_concat_le h U hUne := by
    cases h with
    | nil =>
      simp only [List.nil_append]
      split_ifs
      · exact inf_le_right
      · exact le_rfl
    | cons U₀ rest =>
      simp only [List.cons_append, List.getLast?_concat]
      rw [List.dropLast_concat]
      split_ifs with hcond
      · exact σ.move_concat_le _ U hcond.1 hcond.2
      · exact le_rfl

/-- Banach--Oxtoby theorem (part 1): a nonempty space $X$ is a Baire space if and only if the
classical Banach--Mazur game $BM(X, \mathfrak{V}_{BM}(X))$ is $\beta$-unfavorable. -/
theorem baireSpace_iff_isBMBaire_nonemptyInterSeqSet [Nonempty X] :
    BaireSpace X ↔ IsBMBaire X (nonemptyInterSeqSet X) := by
  classical
  rw [baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy, IsBMBaire, IsBMBetaFavorable]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨choquetOneToBMTwo σ, fun U hU0 hUstep V hV hVmem ↦ ?_⟩
    let W : ℕ → Opens X := fun n ↦ U (n + 1)
    have hW_joint : ∀ n, ((W n : Set X).Nonempty ∧
        W n ≤ σ.move (List.ofFn (fun i : Fin n ↦ W i))) ∧
        (∀ m ≤ n + 1, bmValidTail σ (List.ofFn (fun i : Fin m ↦ W i)) =
          List.ofFn (fun i : Fin m ↦ W i)) := by
      intro n
      induction n with
      | zero =>
        have hW0 : (W 0 : Set X).Nonempty ∧ W 0 ≤ σ.move [] := by
          refine ⟨(hUstep 0).1, ?_⟩
          have hle := (hUstep 0).2
          rw [List.ofFn_succ', List.ofFn_zero, List.concat_eq_append] at hle
          change W 0 ≤
            @ite _ (((σ.move [] ⊓ U 0 : Opens X) : Set X).Nonempty) (Classical.propDecidable _)
              (σ.move [] ⊓ U 0) (U 0) at hle
          rw [hU0, inf_top_eq,
            ite_eq_left_iff.mpr (fun hnot ↦ absurd σ.move_nil_nonempty hnot)] at hle
          exact hle
        refine ⟨hW0, fun m hm ↦ ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · rfl
        · rw [List.ofFn_succ', List.ofFn_zero, List.concat_eq_append,
            bmValidTail_append_singleton, bmValidTail_nil]
          simp [hW0]
      | succ k ih =>
        have hprev_eq : bmValidTail σ (List.ofFn (fun i : Fin k ↦ W i)) =
            List.ofFn (fun i : Fin k ↦ W i) := ih.2 k (Nat.le_succ k)
        have hVk_eq : V.sets (k + 1) = σ.move (List.ofFn (fun i : Fin (k + 1) ↦ W i)) := by
          have hk := hV (k + 1)
          rw [List.ofFn_succ, List.ofFn_succ' (n := k), List.concat_eq_append] at hk
          change V.sets (k + 1) =
            (choquetOneToBMTwo σ).move (U 0 :: ((List.ofFn fun i : Fin k ↦ W i) ++ [W k])) at hk
          simp only [choquetOneToBMTwo, List.getLast?_concat, List.dropLast_concat] at hk
          have hprev : (W k : Set X).Nonempty ∧
              W k ≤ σ.move (bmValidTail σ (List.ofFn (fun i : Fin k ↦ W i))) := by
            rw [hprev_eq]; exact ih.1
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hprev hnot), hprev_eq,
            ← List.concat_eq_append] at hk
          exact hk.trans (congrArg σ.move (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ W i)).symm)
        have hWk1 : (W (k + 1) : Set X).Nonempty ∧
            W (k + 1) ≤ σ.move (List.ofFn (fun i : Fin (k + 1) ↦ W i)) := by
          refine ⟨(hUstep (k + 1)).1, ?_⟩
          have hle := (hUstep (k + 1)).2
          rw [← hV (k + 1), hVk_eq] at hle
          exact hle
        refine ⟨hWk1, fun m hm ↦ ?_⟩
        rcases Nat.of_le_succ hm with hm' | rfl
        · exact ih.2 m hm'
        · rw [List.ofFn_succ' (n := k + 1), List.concat_eq_append, bmValidTail_append_singleton]
          have htail_eq : bmValidTail σ (List.ofFn fun i : Fin (k + 1) ↦ W ↑i.castSucc) =
              List.ofFn fun i : Fin (k + 1) ↦ W ↑i.castSucc := ih.2 (k + 1) (le_refl _)
          rw [htail_eq]
          simp only [Fin.val_last, Fin.val_castSucc, hWk1, and_self, ↓reduceIte]
    have hW_legal : ∀ n, (W n : Set X).Nonempty ∧
        W n ≤ σ.move (List.ofFn (fun i : Fin n ↦ W i)) := fun n ↦ (hW_joint n).1
    have hinter_sub : (⋂ n, (V.sets n : Set X)) ⊆ ⋂ n, (W n : Set X) := fun x hx ↦
      mem_iInter.mpr fun n ↦ by
        have hVn : V.sets (n + 1) ≤ U (n + 1) := by
          rw [hV (n + 1), List.ofFn_succ', List.concat_eq_append]
          exact (choquetOneToBMTwo σ).move_concat_le _ (U (n + 1)) (hUstep n).1
        exact hVn (mem_iInter.mp hx (n + 1))
    obtain ⟨x, hx⟩ := hVmem
    exact Set.Nonempty.ne_empty ⟨x, hinter_sub hx⟩ (hσ W hW_legal)
  · rintro ⟨τ, hτ⟩
    let σ : ChoquetPlayerOneStrategy X :=
      { move := fun l ↦ τ.move (⊤ :: l)
        move_nil_nonempty := τ.move_concat_nonempty [] ⊤ univ_nonempty
        move_concat_nonempty := fun h W hW _ ↦ τ.move_concat_nonempty (⊤ :: h) W hW
        move_concat_le := fun h W hW _ ↦ τ.move_concat_le (⊤ :: h) W hW }
    refine ⟨σ, fun W hW ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    let U : ℕ → Opens X := fun n ↦ Nat.casesOn n ⊤ W
    have hUstep : ∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
      refine ⟨(hW n).1, ?_⟩
      have hlist : List.ofFn (fun i : Fin (n + 1) ↦ U i) =
          ⊤ :: List.ofFn (fun i : Fin n ↦ W i) := by
        rw [List.ofFn_succ]; rfl
      rw [hlist]
      exact (hW n).2
    let V : OpenDescSeq X :=
      { sets := fun n ↦ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))
        nonempty := fun n ↦ by
          rw [List.ofFn_succ', List.concat_eq_append]
          exact τ.move_concat_nonempty _ (U n) (Nat.casesOn n univ_nonempty fun k ↦ (hW k).1)
        antitone_step := fun n ↦ by
          have hle1 : τ.move (List.ofFn (fun i : Fin (n + 2) ↦ U i)) ≤ U (n + 1) := by
            rw [List.ofFn_succ', List.concat_eq_append]
            exact τ.move_concat_le _ (U (n + 1)) (hW n).1
          exact hle1.trans (hUstep n).2 }
    have hxV : x ∈ ⋂ n, (V.sets n : Set X) := mem_iInter.mpr fun n ↦
      (hW n).2 (mem_iInter.mp hx n) |> fun hxσ ↦ by
        have hlist : List.ofFn (fun i : Fin (n + 1) ↦ U i) =
            ⊤ :: List.ofFn (fun i : Fin n ↦ W i) := by
          rw [List.ofFn_succ]; rfl
        dsimp only [V]; rw [hlist]; exact hxσ
    exact hτ U rfl hUstep V (fun _ ↦ rfl) ⟨x, hxV⟩

private lemma isNowhereDense_subtypeVal_image {U : Opens X} {s : Set U}
    (hs : IsNowhereDense s) : IsNowhereDense (Subtype.val '' s) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem] at hs ⊢
  intro x hx
  obtain ⟨_, hz_int, ⟨y, hys, rfl⟩⟩ :=
    (mem_closure_iff.mp (interior_subset hx)) _ isOpen_interior hx
  let W : Set U := Subtype.val ⁻¹' interior (closure (Subtype.val '' s))
  have hWo : IsOpen W := isOpen_interior.preimage continuous_subtype_val
  have hW_sub : W ⊆ closure s := by
    intro w hw
    rw [mem_closure_iff]
    intro O hOo hwO
    obtain ⟨O', hO'o, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨_, ⟨hzO', hz_int'⟩, ⟨u, hus, rfl⟩⟩ :=
      (mem_closure_iff.mp (interior_subset hw)) (O' ∩ interior (closure (Subtype.val '' s)))
        (hO'o.inter isOpen_interior) ⟨hwO, hw⟩
    exact ⟨u, hzO', hus⟩
  exact hs y (interior_maximal hW_sub hWo hz_int)

/-- Banach--Oxtoby theorem (part 2): a nonempty space $X$ is nonmeager in itself if and only if
the modified Banach--Mazur game $MB(X, \mathfrak{V}_{BM}(X))$ is $\beta$-unfavorable. -/
theorem not_isMeagre_univ_iff_isBMNonmeager_nonemptyInterSeqSet [Nonempty X] :
    ¬ IsMeagre (univ : Set X) ↔ IsBMNonmeager X (nonemptyInterSeqSet X) := by
  classical
  constructor
  · intro hnm ⟨τ, hτ⟩
    let M₀ : Set X := meagreInterior (univ : Set X)
    have hM₀_open : IsOpen M₀ := isOpen_meagreInterior (s := univ)
    have hM₀_meagre : IsMeagre M₀ := by
      simpa [M₀] using isMeagre_meagreInterior_inter (univ : Set X)
    let U₀ : Opens X := ⟨(closure M₀)ᶜ, isClosed_closure.isOpen_compl⟩
    have hU₀_ne : (U₀ : Set X).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hempty
      have hcl_univ : closure M₀ = univ := compl_empty_iff.mp hempty
      have hfr_nd : IsNowhereDense (frontier M₀) := by
        rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
        exact interior_frontier hM₀_open.isClosed_compl
      have hcl_meagre : IsMeagre (closure M₀) := by
        have hunion : closure M₀ = M₀ ∪ frontier M₀ := by
          rw [frontier, hM₀_open.interior_eq, union_sdiff_cancel subset_closure]
        rw [hunion]
        exact hM₀_meagre.union hfr_nd.isMeagre
      exact hnm (hcl_univ ▸ hcl_meagre)
    have : Nonempty U₀ := hU₀_ne.to_subtype
    have openImage : ∀ w : Opens U₀, IsOpen (Subtype.val '' (w : Set U₀)) := fun w ↦ by
      obtain ⟨V, hVo, hVw⟩ := isOpen_induced_iff.mp w.2
      have heq : Subtype.val '' (w : Set U₀) = (U₀ : Set X) ∩ V := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' : y ∈ Subtype.val ⁻¹' V := by rwa [hVw]
          exact ⟨y.2, hy'⟩
        · rintro ⟨hxU, hxV⟩
          refine ⟨⟨x, hxU⟩, ?_, rfl⟩
          change ⟨x, hxU⟩ ∈ w.carrier
          rw [← hVw]
          exact hxV
      rw [heq]; exact U₀.2.inter hVo
    have hU₀_baire : BaireSpace U₀ := by
      rw [baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
      intro W hWo hWne hmW
      have hW_X_open : IsOpen (Subtype.val '' W) := openImage ⟨W, hWo⟩
      have hW_X_meagre : IsMeagre (Subtype.val '' W) := by
        rw [isMeagre_iff_countable_union_isNowhereDense] at hmW ⊢
        obtain ⟨S, hSnd, hScnt, hWsub⟩ := hmW
        refine ⟨(fun s ↦ Subtype.val '' s) '' S, ?_, hScnt.image _, ?_⟩
        · rintro _ ⟨s, hsS, rfl⟩
          exact isNowhereDense_subtypeVal_image (hSnd s hsS)
        · rintro _ ⟨y, hyW, rfl⟩
          obtain ⟨s, hsS, hys⟩ := mem_sUnion.mp (hWsub hyW)
          exact mem_sUnion.mpr ⟨Subtype.val '' s, ⟨s, hsS, rfl⟩, ⟨y, hys, rfl⟩⟩
      have hsub_M₀ : Subtype.val '' W ⊆ M₀ :=
        subset_meagreInterior_of_isOpen hW_X_open (by simpa using hW_X_meagre)
      obtain ⟨y, hyW⟩ := hWne
      exact y.2 (subset_closure (hsub_M₀ ⟨y, hyW, rfl⟩))
    let valMap : C(U₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let pushOpen : Opens U₀ → Opens X := fun w ↦ ⟨Subtype.val '' (w : Set U₀), openImage w⟩
    have hpush_top : pushOpen ⊤ = U₀ := Opens.ext (by simp [pushOpen])
    let τ₀ : ChoquetPlayerTwoStrategy U₀ :=
      { move := fun l ↦ match l with
          | [] => ⊥
          | [w] =>
            let base := Opens.comap valMap (τ.move [U₀])
            if ((base ⊓ w : Opens U₀) : Set U₀).Nonempty then base ⊓ w else w
          | _ :: r₁ :: rest => Opens.comap valMap (τ.move (U₀ :: (r₁ :: rest).map pushOpen))
        move_concat_nonempty := fun h w hwne ↦ by
          cases h with
          | nil =>
            simp only [List.nil_append]
            split_ifs with hne
            · exact hne
            · exact hwne
          | cons a rest =>
            cases rest with
            | nil =>
              obtain ⟨z, hz⟩ := τ.move_concat_nonempty [U₀] (pushOpen w) (hwne.image _)
              obtain ⟨y, _, rfl⟩ := τ.move_concat_le [U₀] (pushOpen w) (hwne.image _) hz
              exact ⟨y, hz⟩
            | cons b tail =>
              rw [List.cons_append, List.cons_append]
              dsimp only
              rw [List.map_cons, List.map_append, List.map_singleton,
                ← List.cons_append, ← List.cons_append]
              obtain ⟨z, hz⟩ :=
                τ.move_concat_nonempty (U₀ :: (b :: tail).map pushOpen) (pushOpen w) (hwne.image _)
              obtain ⟨y, _, rfl⟩ :=
                τ.move_concat_le (U₀ :: (b :: tail).map pushOpen) (pushOpen w) (hwne.image _) hz
              exact ⟨y, hz⟩
        move_concat_le := fun h w hwne y hy ↦ by
          cases h with
          | nil =>
            simp only [List.nil_append] at hy
            split_ifs at hy
            · exact hy.2
            · exact hy
          | cons a rest =>
            cases rest with
            | nil =>
              obtain ⟨y', hy', hy_eq⟩ := τ.move_concat_le [U₀] (pushOpen w) (hwne.image _) hy
              exact Subtype.val_injective hy_eq ▸ hy'
            | cons b tail =>
              rw [List.cons_append, List.cons_append] at hy
              dsimp only at hy
              rw [List.map_cons, List.map_append, List.map_singleton,
                ← List.cons_append, ← List.cons_append] at hy
              obtain ⟨y', hy', hy_eq⟩ :=
                τ.move_concat_le (U₀ :: (b :: tail).map pushOpen) (pushOpen w) (hwne.image _) hy
              exact Subtype.val_injective hy_eq ▸ hy' }
    have hnot_beta : ¬ IsBMBetaFavorable (nonemptyInterSeqSet U₀) :=
      baireSpace_iff_isBMBaire_nonemptyInterSeqSet.mp hU₀_baire
    rw [IsBMBetaFavorable] at hnot_beta; push Not at hnot_beta
    obtain ⟨w, hw0, hwstep, v, hv, hvne⟩ := hnot_beta τ₀
    let U : ℕ → Opens X := fun n ↦ pushOpen (w n)
    have hU0 : (U 0 : Set X).Nonempty := by
      simpa [U, hw0, hpush_top] using hU₀_ne
    have hτ₀_ofFn : ∀ n, τ₀.move (List.ofFn (fun i : Fin (n + 1) ↦ w i)) =
        Opens.comap valMap (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) := fun n ↦ by
      cases n with
      | zero =>
        have hbase_ne : ((Opens.comap valMap (τ.move [U₀]) : Opens U₀) : Set U₀).Nonempty := by
          obtain ⟨z, hz⟩ := τ.move_concat_nonempty [] U₀ hU₀_ne
          exact ⟨⟨z, τ.move_concat_le [] U₀ hU₀_ne hz⟩, hz⟩
        have hhd : U 0 = U₀ := by simp [U, hw0, hpush_top]
        change (if ((Opens.comap valMap (τ.move [U₀]) ⊓ w 0 : Opens U₀) : Set U₀).Nonempty then
          Opens.comap valMap (τ.move [U₀]) ⊓ w 0 else w 0) = Opens.comap valMap (τ.move [U 0])
        rw [hw0, inf_top_eq, ite_eq_left_iff.mpr (fun hnot ↦ absurd hbase_ne hnot)]
        exact congrArg (Opens.comap valMap) (congrArg τ.move (congrArg₂ List.cons hhd.symm rfl))
      | succ k =>
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := fun i : Fin (k + 2) ↦ U i),
          List.ofFn_succ (f := fun i : Fin (k + 1) ↦ U i.succ)]
        dsimp only [τ₀]
        rw [List.map_cons, List.map_ofFn]
        have hhd : U₀ = U 0 := by simp [U, hw0, hpush_top]
        exact congrArg (Opens.comap valMap)
          (congrArg τ.move (congrArg₂ List.cons hhd (congrArg₂ List.cons rfl
            (congrArg List.ofFn (funext fun _ ↦ rfl)))))
    have hUstep : ∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
      refine ⟨(hwstep n).1.image _, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hyv : y ∈ (v.sets n : Set U₀) := by rw [hv n]; exact (hwstep n).2 hy
      rw [hv n, hτ₀_ofFn n] at hyv
      exact hyv
    let V : OpenDescSeq X :=
      { sets := fun n ↦ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))
        nonempty := fun n ↦ by
          rw [List.ofFn_succ', List.concat_eq_append]
          exact τ.move_concat_nonempty _ (U n) (Nat.casesOn n hU0 fun k ↦ (hUstep k).1)
        antitone_step := fun n ↦ by
          have hle1 : τ.move (List.ofFn (fun i : Fin (n + 2) ↦ U i)) ≤ U (n + 1) := by
            rw [List.ofFn_succ', List.concat_eq_append]
            exact τ.move_concat_le _ (U (n + 1)) (hUstep n).1
          exact hle1.trans (hUstep n).2 }
    obtain ⟨y, hy⟩ := hvne
    have hyV : y.1 ∈ ⋂ n, (V.sets n : Set X) := mem_iInter.mpr fun n ↦ by
      have hyn : y ∈ (v.sets n : Set U₀) := mem_iInter.mp hy n
      rw [hv n, hτ₀_ofFn n] at hyn
      exact hyn
    exact hτ U hU0 hUstep V (fun _ ↦ rfl) ⟨y.1, hyV⟩
  · intro hnm hm
    rw [isMeagre_iff_countable_union_isNowhereDense] at hm
    obtain ⟨S, hSnd, hScnt, huniv⟩ := hm
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at huniv
    obtain ⟨F, rfl⟩ := hScnt.exists_eq_range hSne
    let D : ℕ → Opens X := fun n ↦ ⟨(closure (F n))ᶜ, isClosed_closure.isOpen_compl⟩
    have hD_dense : ∀ n, Dense (D n : Set X) := fun n ↦
      dense_iff_closure_eq.mpr (by
        dsimp [D]; rw [closure_compl, hSnd (F n) ⟨n, rfl⟩, compl_empty])
    let τ : ChoquetPlayerTwoStrategy X :=
      { move := fun l ↦ match l.getLast? with
          | none => ⊥
          | some U => U ⊓ D (l.length - 1)
        move_concat_nonempty := fun h U hUne ↦ by
          simp only [List.getLast?_concat, List.length_append, List.length_singleton,
            Nat.add_sub_cancel, Opens.coe_inf]
          exact (hD_dense h.length).inter_open_nonempty U U.isOpen hUne
        move_concat_le := fun _ _ _ ↦ by simp }
    exact hnm ⟨τ, fun U _ _ V hV hVmem ↦ by
      obtain ⟨x, hx⟩ := hVmem
      obtain ⟨_, ⟨n, rfl⟩, hxFn⟩ := mem_sUnion.mp (huniv trivial)
      have hxn : x ∈ V.sets n := mem_iInter.mp hx n
      rw [hV n, List.ofFn_succ', List.concat_eq_append] at hxn
      have hnot : x ∈ (closure (F n))ᶜ := (by simpa [τ] using hxn : x ∈ U n ⊓ D n).2
      exact hnot (subset_closure hxFn)⟩

variable (X) in
/-- Player $\alpha$ strategy in $OD(X, \mathcal{N}, \mathfrak{W})$: at round $n$, given Player
$\beta$'s previous pairs $((V_0, M_0), \ldots, (V_{n-1}, M_{n-1}))$, Player $\alpha$ chooses a
nonempty open set $U_n \subseteq V_{n-1}$ ($U_0 = \top$). -/
structure ODAlphaStrategy where
  /-- Player $\alpha$'s open move $U_n$ given the history of Player $\beta$'s pairs `(V_i, M_i)`. -/
  move : List (Opens X × Set X) → Opens X
  /-- Player $\alpha$'s initial open move is $\top$. -/
  move_nil : move [] = ⊤
  /-- After Player $\beta$ plays $(V, M)$ with $V \subseteq U_n$ nonempty, Player $\alpha$'s next
  open move is nonempty. -/
  move_concat_nonempty : ∀ (h : List (Opens X × Set X)) (V : Opens X) (M : Set X),
    (V : Set X).Nonempty → V ≤ move h → (move (h ++ [(V, M)]) : Set X).Nonempty
  /-- Player $\alpha$'s next open move is contained in $V$. -/
  move_concat_le : ∀ (h : List (Opens X × Set X)) (V : Opens X) (M : Set X),
    (V : Set X).Nonempty → V ≤ move h → move (h ++ [(V, M)]) ≤ V

variable (X) in
/-- Player $\beta$ strategy in $OD(X, \mathcal{N}, \mathfrak{W})$ and
$DO(X, \mathcal{N}, \mathfrak{W})$: given Player $\alpha$'s nonempty open moves
$[U_0, \ldots, U_n]$, Player $\beta$ selects $(V_n, M_n)$ with $V_n \subseteq U_n$ nonempty open,
$M_n \in \mathcal{N}$, and $M_n \subseteq U_n$. -/
structure ODBetaStrategy (𝒩 : Set (Set X)) where
  /-- Player $\beta$'s move `(V_n, M_n)` given the history of Player $\alpha$'s open moves. -/
  move : List (Opens X) → Opens X × Set X
  /-- Player $\beta$'s open component $V_n$ is nonempty. -/
  move_concat_fst_nonempty : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → ((move (h ++ [U])).1 : Set X).Nonempty
  /-- Player $\beta$'s open component $V_n$ is contained in $U_n$. -/
  move_concat_fst_le : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → (move (h ++ [U])).1 ≤ U
  /-- Player $\beta$'s $\pi$-net component $M_n$ belongs to $\mathcal{N}$. -/
  move_concat_snd_mem : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → (move (h ++ [U])).2 ∈ 𝒩
  /-- Player $\beta$'s $\pi$-net component $M_n$ is contained in $U_n$. -/
  move_concat_snd_subset : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → (move (h ++ [U])).2 ⊆ (U : Set X)

end Games

section GamesExplicitTwo

/-- Player $\alpha$ has a winning strategy in $OD(X, \mathcal{N}, \mathfrak{W})$ (starting with
$U_0 = \top$). -/
@[expose] def IsODAlphaFavorable (X : Type*) [TopologicalSpace X]
    (𝒩 : Set (Set X)) (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  ∃ σ : ODAlphaStrategy X,
    ∀ (V : OpenDescSeq X) (M : ℕ → Set X),
      (∀ n, M n ∈ 𝒩) →
      (∀ n, M n ⊆ (σ.move (List.ofFn (fun i : Fin n ↦ (V.sets i, M i))) : Set X)) →
      (∀ n, V.sets n ≤ σ.move (List.ofFn (fun i : Fin n ↦ (V.sets i, M i)))) →
      ∀ hM : ∀ n, (M n).Nonempty,
        ({ openSeq := V, subSeq := M, subSeq_nonempty := hM } : OpenAndSetSeq X) ∈ 𝒲

/-- Player $\beta$ has a winning strategy in $OD(X, \mathcal{N}, \mathfrak{W})$ (starting with
$U_0 = \top$). -/
@[expose] def IsODBetaFavorable (X : Type*) [TopologicalSpace X]
    (𝒩 : Set (Set X)) (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  ∃ τ : ODBetaStrategy X 𝒩,
    ∀ U : ℕ → Opens X, U 0 = ⊤ →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).1) →
      ∀ W : OpenAndSetSeq X,
        (∀ n, W.openSeq.sets n = (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).1) →
        (∀ n, W.subSeq n = (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).2) →
        W ∉ 𝒲

/-- Player $\beta$ has a winning strategy in $DO(X, \mathcal{N}, \mathfrak{W})$ (starting inside
an arbitrary nonempty open set $U_0$). -/
@[expose] def IsMBODBetaFavorable (X : Type*) [TopologicalSpace X]
    (𝒩 : Set (Set X)) (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  ∃ τ : ODBetaStrategy X 𝒩,
    ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).1) →
      ∀ W : OpenAndSetSeq X,
        (∀ n, W.openSeq.sets n = (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).1) →
        (∀ n, W.subSeq n = (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))).2) →
        W ∉ 𝒲

/-- A space $X$ is *$\Gamma(\mathcal{N}, \mathfrak{W})$-nonmeager* if
$DO(X, \mathcal{N}, \mathfrak{W})$ is $\beta$-unfavorable. -/
@[expose] def IsODNonmeager (X : Type*) [TopologicalSpace X] (𝒩 : Set (Set X))
    (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  ¬ IsMBODBetaFavorable X 𝒩 𝒲

/-- A space $X$ is *$\Gamma(\mathcal{N}, \mathfrak{W})$-Baire* if
$OD(X, \mathcal{N}, \mathfrak{W})$ is $\beta$-unfavorable. -/
@[expose] def IsODBaire (X : Type*) [TopologicalSpace X] (𝒩 : Set (Set X))
    (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  ¬ IsODBetaFavorable X 𝒩 𝒲

/-- The family $\mathfrak{W}_\emptyset(X)$ of pairs $((V_n), (M_n))$ with
$\bigcap_{n \in \mathbb{N}} V_n = \emptyset$. -/
@[expose] def odEmptySeqSet (X : Type*) [TopologicalSpace X] : Set (OpenAndSetSeq X) :=
  {W : OpenAndSetSeq X | (⋂ n, (W.openSeq.sets n : Set X)) = ∅}

/-- A space $X$ is a *$\Gamma(\mathcal{N}, \mathfrak{W})$-space* if
$OD(X, \mathcal{N}, \mathfrak{W} \cup \mathfrak{W}_\emptyset(X))$ is $\alpha$-favorable. -/
@[expose] def IsODSpace (X : Type*) [TopologicalSpace X] (𝒩 : Set (Set X))
    (𝒲 : Set (OpenAndSetSeq X)) : Prop :=
  IsODAlphaFavorable X 𝒩 (𝒲 ∪ odEmptySeqSet X)

end GamesExplicitTwo

/-! ### Standard sequential classes, hierarchy, and inheritance -/

section StandardClassesExplicit

variable {X : Type*}

/-- The $\pi$-net $\pi_o(X)$ of all nonempty open subsets of $X$. -/
@[expose] def openNonemptyPiNet (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {U : Set X | IsOpen U ∧ U.Nonempty}

/-- The $\pi$-net $\pi_p(X)$ of all singletons $\{x\}$ ($x \in X$). -/
@[expose] def singletonPiNet (X : Type*) : Set (Set X) :=
  {M : Set X | ∃ x : X, M = {x}}

end StandardClassesExplicit

section StandardClasses

variable {X : Type*} [TopologicalSpace X]

/-- Lifting $\mathfrak{W} \subseteq \mathfrak{W}(X)$ to
$\mathfrak{V}_w(X, \mathcal{N}, \mathfrak{W}) \subseteq \mathfrak{V}(X)$: descending open sequences
$(V_n)$ such that every companion sequence $M_n \in \mathcal{N}$ with $M_n \subseteq V_n$ yields
$((V_n), (M_n)) \in \mathfrak{W}$. -/
@[expose] def bmSeqSetOfOD (𝒩 : Set (Set X)) (𝒲 : Set (OpenAndSetSeq X)) :
    Set (OpenDescSeq X) :=
  {V : OpenDescSeq X | ∀ M : ℕ → Set X, (∀ n, M n ∈ 𝒩) → (∀ n, M n ⊆ V.sets n) →
    ∀ hM : ∀ n, (M n).Nonempty,
      ({ openSeq := V, subSeq := M, subSeq_nonempty := hM } : OpenAndSetSeq X) ∈ 𝒲}

end StandardClasses

section StandardClassesExplicitTwo

variable {X : Type*}

/-- The class $\mathfrak{W}_l(X)$ of pairs $((V_n), (M_n))$ whose upper limit meets
$\bigcap_{n \in \mathbb{N}} V_n$. -/
@[expose] def odLimsupSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenAndSetSeq X) :=
  {W : OpenAndSetSeq X | (seqSetLimsup W.subSeq ∩ ⋂ n, (W.openSeq.sets n : Set X)).Nonempty}

/-- The class $\mathfrak{W}_k(X)$ of pairs $((V_n), (M_n))$ admitting a selection
$x_n \in M_n$ that has a $p$-limit in $\bigcap_{n \in \mathbb{N}} V_n$ for every nonprincipal
ultrafilter $p \in \omega^*$. -/
@[expose] def odUltrafilterSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenAndSetSeq X) :=
  {W : OpenAndSetSeq X | ∃ x : ℕ → X, (∀ n, x n ∈ W.subSeq n) ∧
    ∀ p : Ultrafilter ℕ, (∀ n : ℕ, p ≠ pure n) →
      ∃ l ∈ ⋂ n, (W.openSeq.sets n : Set X), Tendsto x p (𝓝 l)}

/-- The class $\mathfrak{V}_o(X) = \mathfrak{V}_w(X, \pi_o(X), \mathfrak{W}_l(X))$. -/
@[expose] def bmOpenSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  bmSeqSetOfOD (openNonemptyPiNet X) (odLimsupSeqSet X)

/-- The class $\mathfrak{V}_p(X) = \mathfrak{V}_w(X, \pi_p(X), \mathfrak{W}_l(X))$. -/
@[expose] def bmPointSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  bmSeqSetOfOD (singletonPiNet X) (odLimsupSeqSet X)

/-- The class $\mathfrak{V}_f(X)$ of descending open sequences $(U_n) \in \mathfrak{V}_{BM}(X)$
that form a neighborhood base at some $x \in \bigcap_{n \in \mathbb{N}} U_n$. -/
@[expose] def bmFirstCountableSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  {U : OpenDescSeq X | ∃ x ∈ ⋂ n, (U.sets n : Set X),
    ∀ W ∈ 𝓝 x, ∃ n, (U.sets n : Set X) ⊆ W}

/-- The class $\mathfrak{V}_k(X)$ of descending open sequences $(U_n) \in \mathfrak{V}_{BM}(X)$
whose intersection $M = \bigcap_{n \in \mathbb{N}} U_n$ is nonempty, compact, and admits
$\{U_n : n \in \mathbb{N}\}$ as an outer base. -/
@[expose] def bmCompactOuterBaseSeqSet (X : Type*) [TopologicalSpace X] : Set (OpenDescSeq X) :=
  {U : OpenDescSeq X | (⋂ n, (U.sets n : Set X)).Nonempty ∧
    IsCompact (⋂ n, (U.sets n : Set X)) ∧
    IsOuterBase (range fun n ↦ (U.sets n : Set X)) (⋂ n, (U.sets n : Set X))}

end StandardClassesExplicitTwo

section StandardClasses

variable {X : Type*} [TopologicalSpace X]

theorem odUltrafilterSeqSet_subset_odLimsupSeqSet :
    odUltrafilterSeqSet X ⊆ odLimsupSeqSet X := by
  rintro W ⟨x, hxM, hlim⟩
  let p : Ultrafilter ℕ := hyperfilter ℕ
  have hp_np : ∀ n : ℕ, p ≠ pure n := by
    intro n hpeq
    have hmem : ({n}ᶜ : Set ℕ) ∈ (p : Filter ℕ) :=
      mem_hyperfilter_of_finite_compl (by simp)
    rw [hpeq, Ultrafilter.coe_pure, mem_pure] at hmem
    exact hmem rfl
  obtain ⟨l, hl_inter, hl_lim⟩ := hlim p hp_np
  refine ⟨l, ?_, hl_inter⟩
  rw [mem_seqSetLimsup_iff]
  intro U hU
  have hseq : {n : ℕ | x n ∈ U}.Infinite := (mem_seqLimsup_iff.mp
    (mem_seqLimsup_of_tendsto hp_np hl_lim)) U hU
  rw [Nat.frequently_atTop_iff_infinite]
  exact hseq.mono fun n hxn ↦ ⟨x n, hxn, hxM n⟩

theorem bmOpenSeqSet_subset_nonemptyInterSeqSet :
    bmOpenSeqSet X ⊆ nonemptyInterSeqSet X := by
  intro V hV
  obtain ⟨_, _, hl⟩ := hV (fun n ↦ (V.sets n : Set X))
    (fun n ↦ ⟨(V.sets n).2, V.nonempty n⟩) (fun _ ↦ Subset.rfl) V.nonempty
  exact ⟨_, hl⟩

theorem bmPointSeqSet_subset_bmOpenSeqSet :
    bmPointSeqSet X ⊆ bmOpenSeqSet X := by
  intro V hV M hM hMV hMne
  let x : ℕ → X := fun n ↦ (hMne n).some
  have hxM : ∀ n, x n ∈ M n := fun n ↦ (hMne n).some_mem
  obtain ⟨l, hl_seq, hl_inter⟩ := hV (fun n ↦ {x n}) (fun n ↦ ⟨x n, rfl⟩)
    (fun n ↦ singleton_subset_iff.mpr (hMV n (hxM n))) (fun n ↦ singleton_nonempty (x n))
  refine ⟨l, ?_, hl_inter⟩
  rw [mem_seqSetLimsup_iff] at hl_seq ⊢
  intro U hU
  exact (hl_seq U hU).mono fun n hxn ↦ ⟨x n, by simpa using hxn, hxM n⟩

theorem bmCompactOuterBaseSeqSet_subset_bmPointSeqSet :
    bmCompactOuterBaseSeqSet X ⊆ bmPointSeqSet X := by
  classical
  rintro U ⟨hKne, hKcomp, _, hKbase⟩ M hM hMU hMne
  let x : ℕ → X := fun n ↦ (hMne n).some
  have hxM : ∀ n, x n ∈ M n := fun n ↦ (hMne n).some_mem
  have hMeq : M = fun n ↦ {x n} := funext fun n ↦ by
    obtain ⟨y, hy⟩ := hM n
    have hxy : x n = y := eq_of_mem_singleton (hy ▸ hxM n)
    rw [hy, hxy]
  by_contra hempty
  simp only [odLimsupSeqSet, mem_ofPred_eq, hMeq] at hempty
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hempty
  have hnot_lim : ∀ y ∈ ⋂ n, (U.sets n : Set X),
      ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ {n : ℕ | x n ∈ W}.Finite := by
    intro y hy
    have hy_not : y ∉ seqSetLimsup fun n ↦ {x n} := fun hy_lim ↦ hempty y ⟨hy_lim, hy⟩
    rw [mem_seqSetLimsup_iff, not_forall] at hy_not
    obtain ⟨N, hnotfreq⟩ := hy_not
    rw [Classical.not_imp] at hnotfreq
    obtain ⟨hN, hnotfreq⟩ := hnotfreq
    have hfin : {n : ℕ | (N ∩ {x n}).Nonempty}.Finite :=
      Set.not_infinite.mp (Nat.frequently_atTop_iff_infinite.not.mp hnotfreq)
    obtain ⟨W, hWN, hWo, hyW⟩ := mem_nhds_iff.mp hN
    exact ⟨W, hWo, hyW, hfin.subset fun n hxn ↦ ⟨x n, hWN hxn, rfl⟩⟩
  choose W hWo hyW hWfin using fun y (hy : y ∈ ⋂ n, (U.sets n : Set X)) ↦ hnot_lim y hy
  let Wcov : X → Set X := fun y ↦ if hy : y ∈ ⋂ n, (U.sets n : Set X) then W y hy else univ
  obtain ⟨t, ht_sub, ht_cover⟩ := hKcomp.elim_nhds_subcover Wcov fun y hy ↦ by
    simp only [Wcov, hy, dite_true]
    exact (hWo y hy).mem_nhds (hyW y hy)
  let G : Set X := ⋃ y ∈ t, Wcov y
  have hGo : IsOpen G := isOpen_biUnion fun y hy ↦ by
    simp only [Wcov, ht_sub y hy, dite_true]
    exact hWo y (ht_sub y hy)
  obtain ⟨_, ⟨N, rfl⟩, hUN_sub⟩ := hKbase G hGo ht_cover
  have hG_fin : {n : ℕ | x n ∈ G}.Finite := by
    have heq : {n : ℕ | x n ∈ G} = ⋃ y ∈ t, {n : ℕ | x n ∈ Wcov y} := by
      ext n; simp [G]
    rw [heq]
    exact t.finite_toSet.biUnion fun y hy ↦ by
      simp only [Wcov, ht_sub y hy, dite_true]
      exact hWfin y (ht_sub y hy)
  obtain ⟨m, hm_ge, hm_not⟩ := ((Ici_infinite N).exists_notMem_finite hG_fin)
  have hxm_in : x m ∈ G := hUN_sub (U.antitone hm_ge (hMU m (hxM m)))
  exact hm_not hxm_in

/-- Baire inheritance for $\Gamma(\mathcal{V})$-spaces (Proposition 15(1)): if $X$ is both a
Baire space and a $\Gamma(\mathcal{V})$-space, then $X$ is $\Gamma(\mathcal{V})$-Baire. -/
theorem isBMBaire_of_isBMSpace_of_baireSpace [BaireSpace X] {𝒱 : Set (OpenDescSeq X)}
    (hsp : IsBMSpace X 𝒱) : IsBMBaire X 𝒱 := by
  rintro ⟨τ, hτ⟩
  obtain ⟨σ, hσ0, hσ⟩ := hsp
  have : Nonempty X := ⟨(by simpa [hσ0] using σ.move_nil_nonempty : (univ : Set X).Nonempty).some⟩
  let V₀ : Opens X := τ.move [⊤]
  have hV₀_ne : (V₀ : Set X).Nonempty := τ.move_concat_nonempty [] ⊤ univ_nonempty
  have hV₀_le : V₀ ≤ σ.move [] := by
    rw [hσ0]; exact τ.move_concat_le [] ⊤ univ_nonempty
  let nextMove (hα : List (Opens X)) (W : Opens X) : Opens X :=
    τ.move ((⊤ :: hα) ++ [W])
  have hnext_ne : ∀ hα (W : Opens X), (W : Set X).Nonempty → (nextMove hα W : Set X).Nonempty :=
    fun hα W hWne ↦ τ.move_concat_nonempty (⊤ :: hα) W hWne
  have hnext_le : ∀ hα (W : Opens X), (W : Set X).Nonempty → nextMove hα W ≤ W :=
    fun hα W hWne ↦ τ.move_concat_le (⊤ :: hα) W hWne
  let admissible (hα hβ : List (Opens X)) (S : Set (Opens X)) : Prop :=
    (∀ W ∈ S, (W : Set X).Nonempty ∧ W ≤ σ.move hβ) ∧
      S.PairwiseDisjoint (fun W ↦ (σ.move (hβ ++ [nextMove hα W]) : Set X))
  have hex_max : ∀ hα hβ : List (Opens X),
      ∃ C : Set (Opens X), Maximal (admissible hα hβ) C := fun hα hβ ↦ by
    refine zorn_subset {S | admissible hα hβ S} fun c hc hchain ↦
      ⟨⋃₀ c, ⟨fun W ⟨s, hsc, hWs⟩ ↦ (hc hsc).1 W hWs, ?_⟩, fun _ hs ↦ subset_sUnion_of_mem hs⟩
    rintro W₁ ⟨s₁, hs₁c, hW₁⟩ W₂ ⟨s₂, hs₂c, hW₂⟩ hne
    rcases hchain.total hs₁c hs₂c with hle | hle
    · exact (hc hs₂c).2 (hle hW₁) hW₂ hne
    · exact (hc hs₁c).2 hW₁ (hle hW₂) hne
  choose C hC using hex_max
  have hmax_inter : ∀ (hα hβ : List (Opens X)) {O : Opens X},
      (O : Set X).Nonempty → O ≤ σ.move hβ →
      ((O : Set X) ∩ ⋃ W ∈ C hα hβ, (σ.move (hβ ++ [nextMove hα W]) : Set X)).Nonempty := by
    intro hα hβ O hOne hOle
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hdisj : ∀ W ∈ C hα hβ,
        Disjoint (O : Set X) (σ.move (hβ ++ [nextMove hα W]) : Set X) :=
      fun W hWC ↦ disjoint_iff_inter_eq_empty.mpr <| eq_empty_of_subset
        (inter_subset_inter_right _ (subset_biUnion_of_mem (u := fun W ↦
          (σ.move (hβ ++ [nextMove hα W]) : Set X)) hWC)) hempty
    have hVO_ne : (nextMove hα O : Set X).Nonempty := hnext_ne hα O hOne
    have hVO_le : nextMove hα O ≤ σ.move hβ := (hnext_le hα O hOne).trans hOle
    have hUO_ne : (σ.move (hβ ++ [nextMove hα O]) : Set X).Nonempty :=
      σ.move_concat_nonempty hβ (nextMove hα O) hVO_ne hVO_le
    have hUO_le : σ.move (hβ ++ [nextMove hα O]) ≤ O :=
      (σ.move_concat_le hβ (nextMove hα O) hVO_ne hVO_le).trans (hnext_le hα O hOne)
    have hO_notMem : O ∉ C hα hβ := fun hOC ↦
      let ⟨y, hy⟩ := hUO_ne; disjoint_left.mp ((hdisj O hOC).mono_left hUO_le) hy hy
    have hins : admissible hα hβ (insert O (C hα hβ)) :=
      ⟨fun W hW ↦ hW.elim (fun hEq ↦ hEq ▸ ⟨hOne, hOle⟩) ((hC hα hβ).prop.1 W),
        pairwiseDisjoint_insert.mpr
          ⟨(hC hα hβ).prop.2, fun W hWC _ ↦ (hdisj W hWC).mono_left hUO_le⟩⟩
    exact hO_notMem ((hC hα hβ).eq_of_subset hins (subset_insert O (C hα hβ)) ▸ mem_insert O _)
  let State := (List (Opens X) × List (Opens X)) × Opens X
  let T : ℕ → Set State := fun n ↦
    Nat.rec {(([], [V₀]), σ.move [V₀])} (fun _ Tn ↦
      {s' | ∃ s ∈ Tn, ∃ W ∈ C s.1.1 s.1.2,
        s' = ((s.1.1 ++ [W], s.1.2 ++ [nextMove s.1.1 W]),
          σ.move (s.1.2 ++ [nextMove s.1.1 W]))}) n
  have hT_props : ∀ n,
      (∀ s ∈ T n, s.1.1.length = n ∧ s.1.2.length = n + 1 ∧ (s.2 : Set X).Nonempty ∧
        s.2 = σ.move s.1.2 ∧
        (∀ k (hk : k < s.1.2.length),
          (s.1.2[k] : Set X).Nonempty ∧ s.1.2[k] ≤ σ.move (s.1.2.take k))) ∧
      (T n).PairwiseDisjoint (fun s ↦ (s.2 : Set X)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s hs ↦ ?_, pairwiseDisjoint_singleton _ _⟩
      have hseq : s = (([], [V₀]), σ.move [V₀]) := mem_singleton_iff.mp hs
      rw [hseq]
      refine ⟨rfl, rfl, σ.move_concat_nonempty [] V₀ hV₀_ne hV₀_le, rfl, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact ⟨hV₀_ne, hV₀_le⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rintro _ ⟨⟨⟨hα, hβ⟩, B⟩, hs, W, hWC, rfl⟩
        obtain ⟨hlenα, hlenβ, _, _, hvalid⟩ := ih.1 ((hα, hβ), B) hs
        obtain ⟨hWne, hWle⟩ := (hC hα hβ).prop.1 W hWC
        have hVne : (nextMove hα W : Set X).Nonempty := hnext_ne hα W hWne
        have hVle : nextMove hα W ≤ σ.move hβ := (hnext_le hα W hWne).trans hWle
        refine ⟨by simp [hlenα], by simp [hlenβ],
          σ.move_concat_nonempty hβ (nextMove hα W) hVne hVle, rfl, fun k hk ↦ ?_⟩
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [List.getElem_append_left hlt, List.take_append_of_le_length (le_of_lt hlt)]
          exact hvalid k hlt
        · simp only [le_refl, List.getElem_append_right, tsub_self, List.getElem_cons_zero,
            List.take_left']
          exact ⟨hVne, hVle⟩
      · rintro _ ⟨s₁, hs₁, W₁, hW₁C, rfl⟩ _ ⟨s₂, hs₂, W₂, hW₂C, rfl⟩ hne
        by_cases hs : s₁ = s₂
        · subst hs
          exact (hC s₁.1.1 s₁.1.2).prop.2 hW₁C hW₂C fun hW ↦ hne (by rw [hW])
        · obtain ⟨_, _, _, hB₁_eq, _⟩ := ih.1 s₁ hs₁
          obtain ⟨_, _, _, hB₂_eq, _⟩ := ih.1 s₂ hs₂
          obtain ⟨hW₁ne, hW₁le⟩ := (hC s₁.1.1 s₁.1.2).prop.1 W₁ hW₁C
          obtain ⟨hW₂ne, hW₂le⟩ := (hC s₂.1.1 s₂.1.2).prop.1 W₂ hW₂C
          have hV₁ne : (nextMove s₁.1.1 W₁ : Set X).Nonempty := hnext_ne s₁.1.1 W₁ hW₁ne
          have hV₂ne : (nextMove s₂.1.1 W₂ : Set X).Nonempty := hnext_ne s₂.1.1 W₂ hW₂ne
          have hV₁le : nextMove s₁.1.1 W₁ ≤ σ.move s₁.1.2 :=
            (hnext_le s₁.1.1 W₁ hW₁ne).trans hW₁le
          have hV₂le : nextMove s₂.1.1 W₂ ≤ σ.move s₂.1.2 :=
            (hnext_le s₂.1.1 W₂ hW₂ne).trans hW₂le
          have hsub₁ : σ.move (s₁.1.2 ++ [nextMove s₁.1.1 W₁]) ≤ s₁.2 :=
            (σ.move_concat_le s₁.1.2 _ hV₁ne hV₁le).trans (hV₁le.trans (le_of_eq hB₁_eq.symm))
          have hsub₂ : σ.move (s₂.1.2 ++ [nextMove s₂.1.1 W₂]) ≤ s₂.2 :=
            (σ.move_concat_le s₂.1.2 _ hV₂ne hV₂le).trans (hV₂le.trans (le_of_eq hB₂_eq.symm))
          exact (ih.2 hs₁ hs₂ hs).mono hsub₁ hsub₂
  let G : ℕ → Set X := fun n ↦ ⋃ s ∈ T n, (s.2 : Set X)
  have hG_open : ∀ n, IsOpen (G n) := fun n ↦ isOpen_biUnion fun s _ ↦ s.2.2
  have hG0_eq : G 0 = (σ.move [V₀] : Set X) := by simp [G, T]
  have hG0_ne : (G 0).Nonempty := by
    rw [hG0_eq]; exact σ.move_concat_nonempty [] V₀ hV₀_ne hV₀_le
  have hG_dense_G0 : ∀ n, G 0 ⊆ closure (G n) := fun n ↦ by
    induction n with
    | zero => exact subset_closure
    | succ n ih =>
      intro y hyG0
      rw [mem_closure_iff]
      intro O hO hyO
      obtain ⟨z, hzO, hzGn⟩ := mem_closure_iff.mp (ih hyG0) O hO hyO
      obtain ⟨s, hs, hzBs⟩ := mem_iUnion₂.mp hzGn
      obtain ⟨_, _, _, hB_eq, _⟩ := (hT_props n).1 s hs
      obtain ⟨w, ⟨hwO, _⟩, hwU⟩ := hmax_inter s.1.1 s.1.2 (O := ⟨O, hO⟩ ⊓ s.2)
        ⟨z, hzO, hzBs⟩ (inf_le_right.trans (le_of_eq hB_eq))
      obtain ⟨W, hWC, hwW⟩ := mem_iUnion₂.mp hwU
      exact ⟨w, hwO, mem_iUnion₂.mpr ⟨((s.1.1 ++ [W], s.1.2 ++ [nextMove s.1.1 W]),
        σ.move (s.1.2 ++ [nextMove s.1.1 W])), ⟨s, hs, W, hWC, rfl⟩, hwW⟩⟩
  have hInter_ne : (⋂ n, G n).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hG0_sub : G 0 ⊆ ⋃ n, (G 0 \ G n) := by
      have hdiff : G 0 \ ⋂ n, G n = ⋃ n, (G 0 \ G n) := sdiff_iInter (G 0) G
      rw [hempty, sdiff_empty] at hdiff
      exact hdiff.subset
    have hmeag : IsMeagre (G 0) :=
      (isMeagre_iUnion fun n ↦ by
        have hnd : IsNowhereDense (frontier (G n)) := by
          rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
          exact interior_frontier (hG_open n).isClosed_compl
        exact hnd.isMeagre.mono fun x hx ↦
          show x ∈ closure (G n) \ interior (G n) from
            ⟨hG_dense_G0 n hx.1, by rw [(hG_open n).interior_eq]; exact hx.2⟩).mono hG0_sub
    exact (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mp ‹BaireSpace X›)
      (G 0) (hG_open 0) hG0_ne hmeag
  obtain ⟨x, hxG⟩ := hInter_ne
  have hxT : ∀ n, ∃ s, s ∈ T n ∧ x ∈ s.2 := fun n ↦
    let ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (mem_iInter.mp hxG n); ⟨s, hs, hxs⟩
  choose sSeq hsSeq using hxT
  have hsSeq_uniq : ∀ n {s : State}, s ∈ T n → x ∈ s.2 → s = sSeq n :=
    fun n s hs hxs ↦ by_contra fun hne ↦
      disjoint_left.mp ((hT_props n).2 hs (hsSeq n).1 hne) hxs (hsSeq n).2
  have hStep : ∀ n, ∃ W₀ ∈ C (sSeq n).1.1 (sSeq n).1.2,
      sSeq (n + 1) = (((sSeq n).1.1 ++ [W₀], (sSeq n).1.2 ++ [nextMove (sSeq n).1.1 W₀]),
        σ.move ((sSeq n).1.2 ++ [nextMove (sSeq n).1.1 W₀])) := fun n ↦ by
    obtain ⟨s', hs', W₀, hW₀C, hEq⟩ := (hsSeq (n + 1)).1
    have hxs' : x ∈ s'.2 := by
      have hx1 : x ∈ σ.move (s'.1.2 ++ [nextMove s'.1.1 W₀]) := by
        have := (hsSeq (n + 1)).2; rw [hEq] at this; exact this
      obtain ⟨hW₀ne, hW₀le⟩ := (hC s'.1.1 s'.1.2).prop.1 W₀ hW₀C
      obtain ⟨_, _, _, hB'_eq, _⟩ := (hT_props n).1 s' hs'
      have hV₀ne : (nextMove s'.1.1 W₀ : Set X).Nonempty := hnext_ne s'.1.1 W₀ hW₀ne
      have hV₀le : nextMove s'.1.1 W₀ ≤ σ.move s'.1.2 := (hnext_le s'.1.1 W₀ hW₀ne).trans hW₀le
      have hle1 : σ.move (s'.1.2 ++ [nextMove s'.1.1 W₀]) ≤ s'.2 :=
        (σ.move_concat_le s'.1.2 _ hV₀ne hV₀le).trans (hV₀le.trans (le_of_eq hB'_eq.symm))
      exact hle1 hx1
    have hs'_eq : s' = sSeq n := hsSeq_uniq n hs' hxs'
    subst hs'_eq
    exact ⟨W₀, hW₀C, hEq⟩
  choose Wseq hWseqC hsSeq_succ using hStep
  let U : ℕ → Opens X := fun n ↦ Nat.casesOn n ⊤ Wseq
  let V : ℕ → Opens X := fun n ↦ Nat.casesOn n V₀ (fun k ↦ nextMove (sSeq k).1.1 (Wseq k))
  have hsSeq1_succ : ∀ n, (sSeq (n + 1)).1.1 = (sSeq n).1.1 ++ [Wseq n] := fun n ↦ by
    rw [hsSeq_succ n]
  have hsSeq2_succ : ∀ n, (sSeq (n + 1)).1.2 = (sSeq n).1.2 ++ [V (n + 1)] := fun n ↦ by
    rw [hsSeq_succ n]
  have hsSeq1_ofFn : ∀ n, (sSeq n).1.1 = List.ofFn (fun i : Fin n ↦ Wseq i) := fun n ↦ by
    induction n with
    | zero =>
      have h0 := mem_singleton_iff.mp (hsSeq 0).1
      simp [h0]
    | succ n ih => rw [hsSeq1_succ n, ih, List.ofFn_succ', List.concat_eq_append]; rfl
  have hsSeq2_ofFn : ∀ n, (sSeq n).1.2 = List.ofFn (fun i : Fin (n + 1) ↦ V i) := fun n ↦ by
    induction n with
    | zero =>
      have h0 := mem_singleton_iff.mp (hsSeq 0).1
      simp [h0]; rfl
    | succ n ih =>
      rw [hsSeq2_succ n, ih, List.ofFn_succ' (n := n + 1), List.concat_eq_append]; rfl
  have hU_ofFn_succ : ∀ n, List.ofFn (fun i : Fin (n + 1) ↦ U i) =
      ⊤ :: List.ofFn (fun i : Fin n ↦ Wseq i) := fun n ↦ by
    rw [List.ofFn_succ]; rfl
  have hV_eq_τ : ∀ n, V n = τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
    cases n with
    | zero => rfl
    | succ k =>
      have hcast : (List.ofFn fun i : Fin k ↦ Wseq ↑i.castSucc) = (sSeq k).1.1 :=
        (hsSeq1_ofFn k).symm
      rw [hU_ofFn_succ (k + 1), List.ofFn_succ', List.concat_eq_append, hcast, ← List.cons_append]
      rfl
  have hV_legal : ∀ n, (V n).carrier.Nonempty ∧
      V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i)) := fun n ↦ by
    cases n with
    | zero =>
      simp only [List.ofFn_zero, V]
      exact ⟨hV₀_ne, hV₀_le⟩
    | succ k =>
      rw [← hsSeq2_ofFn k]
      obtain ⟨_, _, _, _, hvalid⟩ := (hT_props (k + 1)).1 (sSeq (k + 1)) (hsSeq (k + 1)).1
      have hlen_eq : (sSeq k).1.2.length = k + 1 := ((hT_props k).1 (sSeq k) (hsSeq k).1).2.1
      have hlen : (sSeq k).1.2.length < (sSeq (k + 1)).1.2.length := by
        rw [hlen_eq, ((hT_props (k + 1)).1 (sSeq (k + 1)) (hsSeq (k + 1)).1).2.1]
        exact Nat.lt_succ_self (k + 1)
      have hv := hvalid (sSeq k).1.2.length hlen
      have h_get : (sSeq (k + 1)).1.2[(sSeq k).1.2.length] = V (k + 1) := by
        simp [hsSeq2_succ k]
      have h_take : List.take (sSeq k).1.2.length (sSeq (k + 1)).1.2 = (sSeq k).1.2 := by
        simp [hsSeq2_succ k]
      have h2 : V (k + 1) ≤ σ.move (sSeq k).1.2 := by
        calc V (k + 1) = (sSeq (k + 1)).1.2[(sSeq k).1.2.length] := h_get.symm
          _ ≤ σ.move (List.take (sSeq k).1.2.length (sSeq (k + 1)).1.2) := hv.2
          _ = σ.move (sSeq k).1.2 := congrArg σ.move h_take
      exact ⟨h_get ▸ hv.1, h2⟩
  have hUstep : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
    refine ⟨((hC (sSeq n).1.1 (sSeq n).1.2).prop.1 (Wseq n) (hWseqC n)).1, ?_⟩
    rw [← hV_eq_τ n]
    have hW_le_σ : Wseq n ≤ σ.move (sSeq n).1.2 :=
      ((hC (sSeq n).1.1 (sSeq n).1.2).prop.1 (Wseq n) (hWseqC n)).2
    rw [hsSeq2_ofFn n] at hW_le_σ
    have hV_tail : σ.move (List.ofFn (fun i : Fin (n + 1) ↦ V i)) ≤ V n := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact σ.move_concat_le _ (V n) (hV_legal n).1 (hV_legal n).2
    exact hW_le_σ.trans hV_tail
  let Vseq : OpenDescSeq X :=
    { sets := V
      nonempty := fun n ↦ (hV_legal n).1
      antitone_step := fun n ↦ by
        have h1 : V (n + 1) ≤ U (n + 1) :=
          hnext_le _ _ ((hC (sSeq n).1.1 (sSeq n).1.2).prop.1 (Wseq n) (hWseqC n)).1
        have h2 : U (n + 1) ≤ V n := by
          have h := (hUstep n).2; rw [← hV_eq_τ n] at h; exact h
        exact h1.trans h2 }
  have hx_inter : ∀ n, x ∈ V n := fun n ↦ by
    cases n with
    | zero =>
      have h0 := mem_singleton_iff.mp (hsSeq 0).1
      have hx0 : x ∈ σ.move [V₀] := by
        have := (hsSeq 0).2; rwa [h0] at this
      exact σ.move_concat_le [] V₀ hV₀_ne hV₀_le hx0
    | succ k =>
      have hx1 : x ∈ σ.move ((sSeq k).1.2 ++ [V (k + 1)]) := by
        have := (hsSeq (k + 1)).2; rw [hsSeq_succ k] at this; exact this
      have hV_le' : V (k + 1) ≤ σ.move (sSeq k).1.2 := by
        rw [hsSeq2_ofFn k]; exact (hV_legal (k + 1)).2
      exact σ.move_concat_le (sSeq k).1.2 (V (k + 1)) (hV_legal (k + 1)).1 hV_le' hx1
  rcases hσ Vseq (fun n ↦ (hV_legal n).2) with hV_in | hV_empty
  · exact hτ U rfl hUstep Vseq hV_eq_τ hV_in
  · exact Set.Nonempty.ne_empty ⟨x, mem_iInter.mpr hx_inter⟩ hV_empty

/-- A point $x \in X$ is a *$q_t$-point* (with respect to a sequence class
$\mathcal{V} \subseteq \mathfrak{V}(X)$) if there exists $(V_n)_{n \in \mathbb{N}} \in \mathcal{V}$
with $x \in \bigcap_{n \in \mathbb{N}} V_n$. -/
@[expose] def IsQPointType (𝒱 : Set (OpenDescSeq X)) (x : X) : Prop :=
  ∃ V ∈ 𝒱, x ∈ ⋂ n, (V.sets n : Set X)

/-- Proposition 12(1): if $X$ is $\Gamma(\mathcal{V})$-nonmeager and
$\mathcal{V} \subseteq \mathfrak{V}_{BM}(X)$, then there exists a $q_t$-point in $X$. -/
theorem exists_isQPointType_of_isBMNonmeager {𝒱 : Set (OpenDescSeq X)}
    (hsub : 𝒱 ⊆ nonemptyInterSeqSet X) (hnm : IsBMNonmeager X 𝒱) :
    ∃ x : X, IsQPointType 𝒱 x := by
  by_contra hno; push Not at hno
  refine hnm ⟨default, fun U hU0 hUstep V hV hVmem ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsub hVmem
  exact hno x ⟨V, hVmem, hx⟩

/-- Proposition 12(2): if $X$ is $\Gamma(\mathcal{V})$-Baire and
$\mathcal{V} \subseteq \mathfrak{V}_{BM}(X)$, then the set of $q_t$-points is dense in $X$. -/
theorem dense_isQPointType_of_isBMBaire {𝒱 : Set (OpenDescSeq X)}
    (hsub : 𝒱 ⊆ nonemptyInterSeqSet X) (hb : IsBMBaire X 𝒱) :
    Dense {x : X | IsQPointType 𝒱 x} := by
  classical
  rw [dense_iff_inter_open]
  intro U₀s hU₀o hU₀ne
  have : Nonempty X := ⟨hU₀ne.some⟩
  let U₀ : Opens X := ⟨U₀s, hU₀o⟩
  by_contra hno
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
  let τ : ChoquetPlayerTwoStrategy X :=
    { move := fun l ↦ match l with
        | [] => ⊥
        | [U] => if ((U ⊓ U₀ : Opens X) : Set X).Nonempty then U ⊓ U₀ else U
        | _ :: rest => rest.getLastD ⊥
      move_concat_nonempty := fun h U hUne ↦ by
        cases h with
        | nil =>
          simp only [List.nil_append]
          split_ifs with hne; exacts [hne, hUne]
        | cons a rest => simp [hUne]
      move_concat_le := fun h U _ ↦ by
        cases h with
        | nil =>
          simp only [List.nil_append]
          split_ifs; exacts [inf_le_left, le_rfl]
        | cons a rest => simp }
  refine hb ⟨τ, fun U hU0 hUstep V hV hVmem ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsub hVmem
  have hxU₀ : x ∈ U₀s := by
    have hx0 : x ∈ V.sets 0 := mem_iInter.mp hx 0
    rw [hV 0, List.ofFn_succ, List.ofFn_zero] at hx0
    have h0 : (U 0 ⊓ U₀ : Opens X) = U₀ := by simp [hU0]
    have hne0 : ((U 0 ⊓ U₀ : Opens X) : Set X).Nonempty := by
      rw [h0]; exact hU₀ne
    have hmem : x ∈ (if ((U 0 ⊓ U₀ : Opens X) : Set X).Nonempty then U 0 ⊓ U₀ else U 0) :=
      hx0
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hne0 hnot), h0] at hmem
    exact hmem
  exact hno x ⟨hxU₀, V, hVmem, hx⟩

end StandardClasses

end TopologicalSpace
