module

public import PaperLib.Topology.Compactness.SelectionGames.Transfer

import PaperLib.SetTheory.Descriptive.StrongMeasureZero
import Mathlib.Analysis.Real.Cardinality

/-!
# Dense Open Covers and Selection Game Witnesses

Formalizes dense open covers $\mathcal{D}_o(X)$ (`PaperLib.Topology.denseOpenCovers`), their
superset closure and intersection characterization, Player II winning strategies on
second-countable spaces
(`PaperLib.Topology.HasWinningSingleII.denseOpenCovers_of_secondCountableTopology`,
`PaperLib.Topology.HasWinningFinII.denseOpenCovers_of_secondCountableTopology`), and concrete
positive and negative results on $\mathbb{N}$ and $\mathbb{R}$.

## Main declarations

- `PaperLib.Topology.denseOpenCovers`, `PaperLib.Topology.denseOpenCovers_def`,
  `PaperLib.Topology.mem_denseOpenCovers_iff`, `PaperLib.Topology.mem_denseOpenCovers_of_subset`,
  `PaperLib.Topology.mem_denseOpenCovers_iff_inter_nonempty`,
  `PaperLib.Topology.properOpenCovers_subset_denseOpenCovers`
- `PaperLib.Topology.HasWinningSingleII.denseOpenCovers_of_secondCountableTopology`,
  `PaperLib.Topology.HasWinningFinII.denseOpenCovers_of_secondCountableTopology`
- `PaperLib.Topology.hasWinningSingleII_gammaCoversIn_univ_nat`,
  `PaperLib.Topology.hasWinningFinII_gammaCoversIn_univ_nat`,
  `PaperLib.Topology.not_hasWinningSingleI_gammaCoversIn_univ_nat`,
  `PaperLib.Topology.not_hasWinningFinI_gammaCoversIn_univ_nat`,
  `PaperLib.Topology.hasWinningSingleII_denseOpenCovers_real`,
  `PaperLib.Topology.hasWinningFinII_properOpenCovers_real`,
  `PaperLib.Topology.hasWinningSingleI_properOpenCovers_real`,
  `PaperLib.Topology.hasWinningFinI_denseOpenCovers_discrete_real`,
  `PaperLib.Topology.exists_hasWinningSingleI_and_hasSingleSelection_nat`,
  `PaperLib.Topology.hasWinningSeqFinII_denseOpenCovers_real`,
  `PaperLib.Topology.hasWinningSeqFinI_properOpenCovers_real`
-/

public section
open _root_.Topology
namespace PaperLib.Topology

section DenseOpenCovers
/-- Nonempty families of open sets in `X` with dense union (`𝒟_o(X)`). -/
@[expose] def denseOpenCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | 𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsOpen U) ∧ Dense (⋃₀ 𝒰)}

theorem denseOpenCovers_def (X : Type*) [TopologicalSpace X] :
    denseOpenCovers X = {𝒰 | 𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsOpen U) ∧ Dense (⋃₀ 𝒰)} := rfl

@[grind =] theorem mem_denseOpenCovers_iff {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} :
    𝒰 ∈ denseOpenCovers X ↔ 𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsOpen U) ∧ Dense (⋃₀ 𝒰) := Iff.rfl

/-- Superset closure of $\mathcal{D}_o(X)$ among open families. -/
theorem mem_denseOpenCovers_of_subset {X : Type*} [TopologicalSpace X] {𝒰 𝒱 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ denseOpenCovers X) (hsub : 𝒰 ⊆ 𝒱) (hopen : ∀ V ∈ 𝒱, IsOpen V) :
    𝒱 ∈ denseOpenCovers X :=
  mem_denseOpenCovers_iff.mpr ⟨h𝒰.1.mono hsub, hopen, h𝒰.2.2.mono (Set.sUnion_subset_sUnion hsub)⟩

/-- Characterization of $\mathcal{D}_o(X)$ by meeting every nonempty open set. -/
theorem mem_denseOpenCovers_iff_inter_nonempty {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} : 𝒰 ∈ denseOpenCovers X ↔ 𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → ∃ U ∈ 𝒰, (U ∩ V).Nonempty := by
  rw [mem_denseOpenCovers_iff, dense_iff_inter_open]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦
    ⟨fun ⟨x, hxV, U, hU, hxU⟩ ↦ ⟨U, hU, x, hxU, hxV⟩,
      fun ⟨U, hU, x, hxU, hxV⟩ ↦ ⟨x, hxV, U, hU, hxU⟩⟩

/-- Every proper open cover of a nonempty topological space is a dense open cover. -/
theorem properOpenCovers_subset_denseOpenCovers (X : Type*) [TopologicalSpace X] [Nonempty X] :
    properOpenCovers X ⊆ denseOpenCovers X := fun 𝒰 h𝒰 ↦
  let ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
  let ⟨U, hU, _⟩ := hprop.exists_mem (Classical.arbitrary X)
  mem_denseOpenCovers_iff.mpr
    ⟨⟨U, hU⟩, hopen, by rw [(isProperCover_iff.mp hprop).1]; exact dense_univ⟩

/-- On any second-countable space $X$, Player II wins $G_1(\mathcal{D}_o(X), \mathcal{D}_o(X))$. -/
theorem HasWinningSingleII.denseOpenCovers_of_secondCountableTopology (X : Type*)
    [TopologicalSpace X] [SecondCountableTopology X] :
    HasWinningSingleII (denseOpenCovers X) (denseOpenCovers X) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨ℬ, hℬcnt, hℬempty, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
    have hℬne : ℬ.Nonempty := by_contra fun hempty ↦ by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hℬbasis
      have hsub := hℬbasis.sUnion_eq; rw [Set.sUnion_empty] at hsub
      exact Set.notMem_empty (Classical.arbitrary X) (hsub.symm ▸ Set.mem_univ _)
    obtain ⟨B, hBrng⟩ := hℬcnt.exists_eq_range hℬne
    let pick : List (Set (Set X)) → Set (Set X) → Set X := fun h 𝒰 ↦
      if hcond : ∃ U ∈ 𝒰, (U ∩ B h.length).Nonempty then hcond.choose else ∅
    have hpick_spec : ∀ h 𝒰, 𝒰 ∈ denseOpenCovers X →
        pick h 𝒰 ∈ 𝒰 ∧ (pick h 𝒰 ∩ B h.length).Nonempty := fun h 𝒰 h𝒰 ↦ by
      have hex := (mem_denseOpenCovers_iff_inter_nonempty.mp h𝒰).2.2 (B h.length)
        (hℬbasis.isOpen (hBrng ▸ ⟨h.length, rfl⟩))
        (Set.nonempty_iff_ne_empty.mpr fun hEq ↦ hℬempty (hBrng ▸ ⟨h.length, hEq⟩))
      simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
    refine ⟨⟨pick, fun h 𝒰 h𝒰 ↦ (hpick_spec h 𝒰 h𝒰).1⟩, fun A hA ↦
      mem_denseOpenCovers_iff_inter_nonempty.mpr ⟨⟨_, ⟨0, rfl⟩⟩,
        fun _ ⟨n, hn⟩ ↦ hn ▸ (mem_denseOpenCovers_iff.mp (hA n)).2.1 _ (hpick_spec _ _ (hA n)).1,
        fun V hV ⟨x, hxV⟩ ↦ ?_⟩⟩
    obtain ⟨W, hWℬ, _, hWV⟩ := hℬbasis.exists_subset_of_mem_open hxV hV
    rw [hBrng] at hWℬ; obtain ⟨n, rfl⟩ := hWℬ
    have hlen : (List.ofFn fun i : Fin n ↦ A i).length = n := List.length_ofFn
    obtain ⟨y, hyU, hyB⟩ := (hpick_spec (List.ofFn fun i : Fin n ↦ A i) (A n) (hA n)).2
    exact ⟨pick (List.ofFn fun i : Fin n ↦ A i) (A n), ⟨n, rfl⟩, y, hyU, hWV (hlen ▸ hyB)⟩
  · let pick : List (Set (Set X)) → Set (Set X) → Set X := fun _ 𝒰 ↦
      if hne : 𝒰.Nonempty then hne.some else ∅
    have hpick : ∀ h 𝒰, 𝒰 ∈ denseOpenCovers X → pick h 𝒰 ∈ 𝒰 := fun _ 𝒰 h𝒰 ↦ by
      have hne := (mem_denseOpenCovers_iff.mp h𝒰).1
      simp only [pick, hne, ↓reduceDIte]; exact hne.some_mem
    exact ⟨⟨pick, hpick⟩, fun A hA ↦ mem_denseOpenCovers_iff.mpr ⟨⟨_, ⟨0, rfl⟩⟩,
      fun _ ⟨n, hn⟩ ↦ hn ▸ (mem_denseOpenCovers_iff.mp (hA n)).2.1 _
        (hpick (List.ofFn fun i : Fin n ↦ A i) (A n) (hA n)), fun x ↦ (hX ⟨x⟩).elim⟩⟩

/-- Second-countable spaces satisfy `HasWinningFinII (denseOpenCovers X) (denseOpenCovers X)`. -/
theorem HasWinningFinII.denseOpenCovers_of_secondCountableTopology (X : Type*)
    [TopologicalSpace X] [SecondCountableTopology X] :
    HasWinningFinII (denseOpenCovers X) (denseOpenCovers X) := HasWinningFinII.of_hasWinningSingleII
    (HasWinningSingleII.denseOpenCovers_of_secondCountableTopology X)
end DenseOpenCovers

section Witnesses
/-- Positive witness on `ℕ`: Player II wins the single `Γ`-cover game. -/
theorem hasWinningSingleII_gammaCoversIn_univ_nat :
    HasWinningSingleII (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) := by
  classical
  let pick : List (Set (Set ℕ)) → Set (Set ℕ) → Set ℕ := fun h 𝒰 ↦
    if hcond : ∃ U ∈ 𝒰, (Finset.range (h.length + 1) : Set ℕ) ⊆ U then hcond.choose else ∅
  have hpick_spec : ∀ h 𝒰, 𝒰 ∈ gammaCoversIn (Set.univ : Set (Set ℕ)) →
      pick h 𝒰 ∈ 𝒰 ∧ (Finset.range (h.length + 1) : Set ℕ) ⊆ pick h 𝒰 := fun h 𝒰 h𝒰 ↦ by
    have hex := (isOmegaCover_iff.mp (mem_gammaCoversIn_iff.mp h𝒰).2.isOmegaCover).2
      (Finset.range (h.length + 1))
    simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
  refine ⟨⟨pick, fun h 𝒰 h𝒰 ↦ (hpick_spec h 𝒰 h𝒰).1⟩, fun A hA ↦
    mem_gammaCoversIn_iff.mpr ⟨Set.subset_univ _, isGammaCover_range_of_eventually_mem
      (fun n hEq ↦ (isProperCover_iff.mp
        (isGammaCover_iff.mp (mem_gammaCoversIn_iff.mp (hA n)).2).1).2
        (hEq ▸ (hpick_spec _ _ (hA n)).1)) fun x ↦ Filter.eventually_atTop.mpr ⟨x, fun n hn ↦ ?_⟩⟩⟩
  have hsub := (hpick_spec (List.ofFn fun i : Fin n ↦ A i) (A n) (hA n)).2
  rw [List.length_ofFn] at hsub
  exact hsub (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- Player II wins the finite `Γ`-cover game on `ℕ`. -/
theorem hasWinningFinII_gammaCoversIn_univ_nat :
    HasWinningFinII (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  HasWinningFinII.of_hasWinningSingleII hasWinningSingleII_gammaCoversIn_univ_nat

/-- Player I has no winning strategy in the single `Γ`-cover game on `ℕ`. -/
theorem not_hasWinningSingleI_gammaCoversIn_univ_nat :
    ¬ HasWinningSingleI (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  fun h ↦ not_hasWinningSingleI_and_hasWinningSingleII _ _
    ⟨h, hasWinningSingleII_gammaCoversIn_univ_nat⟩

/-- Player I has no winning strategy in the finite `Γ`-cover game on `ℕ`. -/
theorem not_hasWinningFinI_gammaCoversIn_univ_nat :
    ¬ HasWinningFinI (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  fun h ↦ not_hasWinningFinI_and_hasWinningFinII _ _
    ⟨h, hasWinningFinII_gammaCoversIn_univ_nat⟩

/-- Positive witness on `ℝ`: Player II wins `G_1(denseOpenCovers ℝ, denseOpenCovers ℝ)`. -/
theorem hasWinningSingleII_denseOpenCovers_real :
    HasWinningSingleII (denseOpenCovers ℝ) (denseOpenCovers ℝ) :=
  HasWinningSingleII.denseOpenCovers_of_secondCountableTopology ℝ

/-- Positive witness on `ℝ`: Player II wins `G_fin(properOpenCovers ℝ, properOpenCovers ℝ)`. -/
theorem hasWinningFinII_properOpenCovers_real :
    HasWinningFinII (properOpenCovers ℝ) (properOpenCovers ℝ) := by
  classical
  let pick : List (Set (Set ℝ)) → Set (Set ℝ) → Finset (Set ℝ) := fun h 𝒰 ↦
    if hcond : ∃ F : Finset (Set ℝ),
        (F : Set (Set ℝ)) ⊆ 𝒰 ∧ Set.Icc (-(h.length : ℝ)) (h.length : ℝ) ⊆ ⋃ U ∈ F, U then
      hcond.choose else ∅
  have hpick_spec : ∀ h 𝒰, 𝒰 ∈ properOpenCovers ℝ → (pick h 𝒰 : Set (Set ℝ)) ⊆ 𝒰 ∧
      Set.Icc (-(h.length : ℝ)) (h.length : ℝ) ⊆ ⋃ U ∈ pick h 𝒰, U := fun h 𝒰 h𝒰 ↦ by
    obtain ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
    obtain ⟨b', hb'sub, hb'fin, hb'cov⟩ := isCompact_Icc.elim_finite_subcover_image hopen
      (by rw [← Set.sUnion_eq_biUnion, (isProperCover_iff.mp hprop).1]; exact Set.subset_univ _)
    have hex : ∃ F : Finset (Set ℝ),
        (F : Set (Set ℝ)) ⊆ 𝒰 ∧ Set.Icc (-(h.length : ℝ)) (h.length : ℝ) ⊆ ⋃ U ∈ F, U :=
      ⟨hb'fin.toFinset, fun U hU ↦ hb'sub (hb'fin.mem_toFinset.mp hU),
        by simpa [hb'fin.mem_toFinset] using hb'cov⟩
    simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
  refine ⟨⟨pick, fun h 𝒰 h𝒰 ↦ (hpick_spec h 𝒰 h𝒰).1⟩, fun A hA ↦
    mem_properOpenCovers_iff.mpr ⟨fun U hU ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hU
      (mem_properOpenCovers_iff.mp (hA n)).1 U ((hpick_spec _ _ (hA n)).1 hn),
      isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun huniv ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp huniv
        (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hA n)).2).2
          ((hpick_spec _ _ (hA n)).1 hn)⟩⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have hsub := (hpick_spec (List.ofFn fun i : Fin n ↦ A i) (A n) (hA n)).2
  rw [List.length_ofFn] at hsub; obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hsub (abs_le.mp hn))
  exact Set.mem_sUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨n, hU⟩, hxU⟩

private lemma ball_radius_properOpenCover {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (Set.range fun c : ℝ ↦ Metric.ball c r) ∈ properOpenCovers ℝ := by
  refine mem_properOpenCovers_iff.mpr ⟨fun _ ⟨c, hc⟩ ↦ hc ▸ Metric.isOpen_ball,
    isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦
      Set.mem_sUnion.mpr ⟨Metric.ball x r, ⟨x, rfl⟩, Metric.mem_ball_self hr0⟩, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  dsimp only at hc; have hmem : c + 2 ∈ Metric.ball c r := hc ▸ Set.mem_univ _
  rw [Metric.mem_ball, Real.dist_eq] at hmem
  simp only [add_sub_cancel_left, show |(2 : ℝ)| = 2 by norm_num] at hmem; linarith

/-- Negative witness on `ℝ`: Player I wins `G_1(properOpenCovers ℝ, properOpenCovers ℝ)`. -/
theorem hasWinningSingleI_properOpenCovers_real :
    HasWinningSingleI (properOpenCovers ℝ) (properOpenCovers ℝ) := by
  refine by_contra fun hnot ↦ Descriptive.not_isStrongMeasureZeroReal_univ <|
    Descriptive.isStrongMeasureZeroReal_iff_ball.mpr fun ε hε ↦ ?_
  let r : ℕ → ℝ := fun n ↦ min 1 (ε n / 3)
  have hr0 : ∀ n, 0 < r n := fun n ↦ lt_min one_pos (by linarith [hε n])
  obtain ⟨U, hU, hcov⟩ := (hasSingleSelection_iff.mp
    (HasSingleSelection.of_not_hasWinningSingleI hnot))
    (fun n ↦ Set.range fun c : ℝ ↦ Metric.ball c (r n))
    fun n ↦ ball_radius_properOpenCover (hr0 n) (min_le_left _ _)
  choose c hc using hU
  refine ⟨c, r, hr0, fun n ↦ ?_, fun x _ ↦ ?_⟩
  · have : r n ≤ ε n / 3 := min_le_right _ _; linarith [hε n]
  · obtain ⟨W, ⟨n, rfl⟩, hxW⟩ := (mem_properOpenCovers_iff.mp hcov).2.exists_mem x
    rw [← hc n] at hxW; exact Set.mem_iUnion.mpr ⟨n, hxW⟩

/-- On discrete `ℝ`, Player I wins $G_{\mathrm{fin}}(\mathcal{D}_o, \mathcal{D}_o)$. -/
theorem hasWinningFinI_denseOpenCovers_discrete_real :
    HasWinningFinI (@denseOpenCovers ℝ ⊥) (@denseOpenCovers ℝ ⊥) := by
  let _inst : TopologicalSpace ℝ := ⊥
  let 𝒰₀ : Set (Set ℝ) := Set.range fun x : ℝ ↦ ({x} : Set ℝ)
  have h𝒰₀ : 𝒰₀ ∈ @denseOpenCovers ℝ ⊥ := mem_denseOpenCovers_iff.mpr
    ⟨⟨{0}, 0, rfl⟩, fun _ _ ↦ trivial, by
      rw [show ⋃₀ 𝒰₀ = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩]
      exact dense_univ⟩
  refine ⟨⟨fun _ ↦ 𝒰₀, fun _ ↦ h𝒰₀⟩, fun F hF hdense ↦ ?_⟩
  have hcnt : (⋃₀ (⋃ n, (F n : Set (Set ℝ)))).Countable :=
    Set.Countable.sUnion (Set.countable_iUnion fun n ↦ (F n).countable_toSet) fun U hU ↦
      let ⟨n, hn⟩ := Set.mem_iUnion.mp hU; let ⟨x, hx⟩ := hF n hn; hx ▸ Set.countable_singleton x
  have huniv : ⋃₀ (⋃ n, (F n : Set (Set ℝ))) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨_, hyx, hyU⟩ :=
      (mem_denseOpenCovers_iff.mp hdense).2.2.inter_open_nonempty {x} trivial ⟨x, rfl⟩
    (Set.mem_singleton_iff.mp hyx) ▸ hyU
  exact Cardinal.not_countable_real (huniv ▸ hcnt)

/-- Separation on `ℕ`: `HasWinningSingleI ℱ 𝒢` and `HasSingleSelection ℱ 𝒢` can both hold. -/
theorem exists_hasWinningSingleI_and_hasSingleSelection_nat :
    ∃ ℱ 𝒢 : Set (Set ℕ), ℱ.Nonempty ∧ 𝒢.Nonempty ∧
      HasWinningSingleI ℱ 𝒢 ∧ HasSingleSelection ℱ 𝒢 ∧ ¬ HasWinningSingleII ℱ 𝒢 := by
  let ℱ : Set (Set ℕ) := {({0, 1} : Set ℕ), {2}, {3}}
  let 𝒢 : Set (Set ℕ) := {S : Set ℕ | S ≠ {0, 2} ∧ S ≠ {1, 3}}
  have hI : HasWinningSingleI ℱ 𝒢 := by
    refine ⟨⟨fun l ↦ match l.head? with | none => {0, 1} | some y₀ => if y₀ = 0 then {2} else {3},
      fun l ↦ by cases l.head? <;> [simp [ℱ]; (dsimp only; split_ifs <;> simp [ℱ])]⟩,
      fun y hy hG ↦ ?_⟩
    have hy0 : y 0 = 0 ∨ y 0 = 1 := by simpa using hy 0
    have hy_succ : ∀ n, y (n + 1) = if y 0 = 0 then 2 else 3 := fun n ↦ by
      have hn := hy (n + 1); rw [List.ofFn_succ] at hn
      by_cases h0 : y 0 = 0 <;>
        · simp only [List.head?_cons, Fin.val_zero, h0, ↓reduceIte, Set.mem_singleton_iff] at hn ⊢
          exact hn
    have hrng : Set.range y = {y 0, if y 0 = 0 then 2 else 3} := Set.ext fun x ↦ by
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ match n with | 0 => Or.inl rfl | n + 1 => Or.inr (hy_succ n),
        fun hx ↦ hx.elim (fun hx0 ↦ ⟨0, hx0.symm⟩) fun hxs ↦ ⟨1, (hy_succ 0).trans hxs.symm⟩⟩
    exact hy0.elim (fun h0 ↦ hG.1 (by simpa [h0] using hrng))
      fun h1 ↦ hG.2 (by simpa [h1] using hrng)
  have hS1 : HasSingleSelection ℱ 𝒢 := by classical
    refine hasSingleSelection_iff.mpr fun U hU ↦ ?_
    let y : ℕ → ℕ := fun n ↦
      if 2 ∈ U n then 2 else if 3 ∈ U n then 3 else if ∃ m, 2 ∈ U m then 1 else 0
    refine ⟨y, fun n ↦ ?_, ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩⟩
    · rcases (by simpa [ℱ] using hU n : U n = {0, 1} ∨ U n = {2} ∨ U n = {3}) with h | h | h
      · simp only [y, h]; split_ifs <;> simp_all
      · simp [y, h]
      · simp [y, h]
    · obtain ⟨m, hm⟩ : 2 ∈ Set.range y := hEq ▸ by simp
      have hm2 : 2 ∈ U m := by
        by_contra hne; simp only [y, hne, ↓reduceIte] at hm; split_ifs at hm <;> omega
      obtain ⟨k, hk⟩ : 0 ∈ Set.range y := hEq ▸ by simp
      have hex : ∃ m, 2 ∈ U m := ⟨m, hm2⟩
      simp only [y, hex, ↓reduceIte] at hk; split_ifs at hk
    · obtain ⟨k, hk⟩ : 1 ∈ Set.range y := hEq ▸ by simp
      have hex : ∃ m, 2 ∈ U m := by
        by_contra hno; simp only [y, hno, ↓reduceIte] at hk; split_ifs at hk <;> omega
      obtain ⟨m, hm⟩ := hex; have h2r : 2 ∈ Set.range y := ⟨m, by simp [y, hm]⟩
      rw [hEq] at h2r; simp at h2r
  have h0ne : (∅ : Set ℕ) ∈ 𝒢 :=
    ⟨fun h ↦ by have hm : (0 : ℕ) ∈ (∅ : Set ℕ) := h ▸ Or.inl rfl; simp at hm,
     fun h ↦ by have hm : (1 : ℕ) ∈ (∅ : Set ℕ) := h ▸ Or.inl rfl; simp at hm⟩
  exact ⟨ℱ, 𝒢, ⟨{0, 1}, by simp [ℱ]⟩, ⟨∅, h0ne⟩, hI, hS1,
    fun hII ↦ not_hasWinningSingleI_and_hasWinningSingleII ℱ 𝒢 ⟨hI, hII⟩⟩

/-- Sequence-target Player II winning strategy on `ℝ` for dense open covers. -/
theorem hasWinningSeqFinII_denseOpenCovers_real :
    HasWinningSeqFinII (denseOpenCovers ℝ) {S : ℕ → Set (Set ℝ) | Dense (⋃ n, ⋃₀ S n)} :=
  let ⟨τ, hτ⟩ := hasWinningSingleII_denseOpenCovers_real
  ⟨⟨fun l A ↦ {τ.move l A}, fun l A hA ↦ by simpa using τ.move_mem l A hA⟩, fun A hA ↦ by
    simpa [Set.sUnion_range] using (mem_denseOpenCovers_iff.mp (hτ A hA)).2.2⟩

/-- Sequence-target Player I winning strategy on `ℝ` for proper open covers. -/
theorem hasWinningSeqFinI_properOpenCovers_real :
    HasWinningSeqFinI (properOpenCovers ℝ) {S : ℕ → Set (Set ℝ) | ∃ n, ⋃₀ S n = Set.univ} := by
  classical
  refine ⟨⟨fun _ ↦ Set.range fun c : ℝ ↦ Metric.ball c 1,
    fun _ ↦ ball_radius_properOpenCover one_pos le_rfl⟩, fun F hF ⟨n, hn⟩ ↦ ?_⟩
  have hsub : (F n : Set (Set ℝ)) ⊆ Set.range fun c : ℝ ↦ Metric.ball c 1 := by simpa using hF n
  let centers : Finset ℝ := (F n).image fun U ↦
    if h : ∃ c : ℝ, Metric.ball c 1 = U then h.choose else 0
  have hcov : ∀ x : ℝ, ∃ c ∈ centers, x ∈ Metric.ball c 1 := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hn.symm ▸ Set.mem_univ x)
    obtain ⟨c, hc⟩ := hsub hU; have hex : ∃ c' : ℝ, Metric.ball c' 1 = U := ⟨c, hc⟩
    refine ⟨if h : ∃ c' : ℝ, Metric.ball c' 1 = U then h.choose else 0,
      Finset.mem_image.mpr ⟨U, hU, rfl⟩, ?_⟩
    simpa only [hex, ↓reduceDIte, hex.choose_spec] using hxU
  obtain ⟨c₀, _, hmax⟩ := centers.exists_max_image id ⟨(hcov 0).choose, (hcov 0).choose_spec.1⟩
  obtain ⟨c, hc, hx⟩ := hcov (c₀ + 2)
  have hle : c ≤ c₀ := hmax c hc
  rw [Metric.mem_ball, Real.dist_eq] at hx; linarith [le_abs_self (c₀ + 2 - c)]
end Witnesses
end PaperLib.Topology
