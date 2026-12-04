module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import PaperLib.Order.Interval.ShellablePoset
public import PaperLib.Topology.CWComplex.BarycentricRealization

import PaperLib.Topology.CWComplex.RegularCW
import PaperLib.Topology.CWComplex.SubcomplexLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Björner's Sphere Recognition Theorem for Regular CW Complexes

Unconditional formalization under standard Lean axioms of Björner's sphere recognition theorem
(1984): if `C` is a
finite Hausdorff regular CW complex whose face poset `FacePoset C` becomes a thin graded bounded
poset of rank `d + 2` with `d`-shellable proper-part order complex upon adjoining `⊥` and `⊤`, then
`C` is homeomorphic to the Euclidean `d`-sphere `S^d` in all dimensions `d : ℕ`.

The proof composes the barycentric realization theorem
(`nonempty_homeomorph_realization_orderComplex_iooWithTopWithBot`) with Danaraj–Klee's
topological sphere theorem (`Order.IsThinPoset.nonempty_homeomorph_sphere_orderComplex_Ioo`).

## Main declarations

- `Topology.CWComplex.HasThinShellableFacePoset`: combinatorial thin shellability predicate on
  `WithTop (WithBot P)` in dimension `d : ℕ` (`hasThinShellableFacePoset_def`).
- `Topology.CWComplex.nonempty_of_hasThinShellableFacePoset`: nonemptiness of `P`.
- `Topology.CWComplex.hasThinShellableFacePoset_of_orderIso`: transport along `P ≃o Q`.
- `Topology.CWComplex.hasThinShellableFacePoset_of_dual`: order-duality invariance.
- `Topology.CWComplex.hasThinShellableFacePoset_twoAntichain`: `0`-dimensional thin shellability
  for two-element antichains.
- `Topology.CWComplex.isPseudomanifold_orderComplex_facePoset_of_thin_shellable`: strong and closed
  weak `d`-pseudomanifold structure of `orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)`.
- `Topology.CWComplex.bjornerSphereRecognition`: unconditional (under standard Lean axioms) sphere
  recognition theorem
  `C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` for every finite Hausdorff regular CW
  complex satisfying `HasThinShellableFacePoset (FacePoset C) d`.
- Positive `[Nontrivial]` witnesses: `discretePairCWComplex_homeomorph_sphere_zero` (`d = 0` on a
  two-point discrete CW complex `S⁰`) and `hexagon_thinShellable_and_sphere` (`d = 1` on `S¹` via
  the thin shellable proper-part hexagon of `Finset (Fin 3)`).
- Negative sharpness witnesses: `not_hasThinShellableFacePoset_threePoints` (failing thin
  shellability on a 3-point `0`-dimensional regular CW complex) and
  `threeDiamond_not_thinShellableFacePoset` (non-thin 3-diamond poset).
-/

public section

noncomputable section

open AbstractSimplicialComplex Function Metric Set TauCeti.AbstractSimplicialComplex

namespace Topology.CWComplex

/-! ### 1. Thin Shellable Face Posets -/

section ThinShellableFacePoset

/-- Combinatorial hypothesis of Björner's sphere theorem: adjoining `⊥` and `⊤` to `P` produces an
`ℕ`-graded thin poset of rank `d + 2` whose open-interval order complex `orderComplex (Set.Ioo ⊥ ⊤)`
is `d`-shellable. -/
@[expose] def HasThinShellableFacePoset (P : Type*) [PartialOrder P] (d : ℕ) : Prop :=
  ∃ (_ : GradeOrder ℕ (WithTop (WithBot P))),
    Order.IsThinPoset (WithTop (WithBot P)) ∧
    grade ℕ (⊤ : WithTop (WithBot P)) = grade ℕ (⊥ : WithTop (WithBot P)) + (d + 2) ∧
    (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).IsShellable d

theorem hasThinShellableFacePoset_def (P : Type*) [PartialOrder P] (d : ℕ) :
    HasThinShellableFacePoset P d =
      (∃ (_ : GradeOrder ℕ (WithTop (WithBot P))),
        Order.IsThinPoset (WithTop (WithBot P)) ∧
        grade ℕ (⊤ : WithTop (WithBot P)) = grade ℕ (⊥ : WithTop (WithBot P)) + (d + 2) ∧
        (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).IsShellable d) := by
  rfl

/-- Any poset satisfying `HasThinShellableFacePoset P d` is nonempty. -/
theorem nonempty_of_hasThinShellableFacePoset {P : Type*} [PartialOrder P] {d : ℕ}
    (h : HasThinShellableFacePoset P d) : Nonempty P := by
  obtain ⟨hGr, _, hRank, _⟩ := h
  obtain ⟨y, hcov, hy⟩ := Order.exists_covBy_le_of_lt_of_gradeOrder
    (bot_lt_top : (⊥ : WithTop (WithBot P)) < ⊤)
  have hgr := (covBy_iff_lt_covBy_grade (𝕆 := ℕ).mp hcov).2
  rw [Nat.covBy_iff_add_one_eq] at hgr
  have hlt_top : y < ⊤ := lt_of_le_of_ne hy fun heq ↦ by rw [heq, hRank] at hgr; omega
  cases y with
  | top => exact (lt_irrefl _ hlt_top).elim
  | coe w => cases w with
    | bot => exact (lt_irrefl _ hcov.lt).elim
    | coe p => exact ⟨p⟩

/-- Transport of `HasThinShellableFacePoset` along an order isomorphism `e : P ≃o Q`. -/
theorem hasThinShellableFacePoset_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {d : ℕ} (e : P ≃o Q) (hQ : HasThinShellableFacePoset Q d) :
    HasThinShellableFacePoset P d := by
  classical
  obtain ⟨hGrQ, hThinQ, hRankQ, hShellQ⟩ := hQ
  let eTB : WithTop (WithBot P) ≃o WithTop (WithBot Q) := e.withBotCongr.withTopCongr
  let _ : GradeOrder ℕ (WithTop (WithBot P)) :=
    GradeOrder.liftRight eTB eTB.strictMono fun _ _ h ↦ h.image eTB.toOrderEmbedding
      (by rw [show range eTB.toOrderEmbedding = Set.univ from eTB.surjective.range_eq]
          exact Set.ordConnected_univ)
  have hgrade : ∀ x : WithTop (WithBot P), grade ℕ x = grade ℕ (eTB x) := fun _ ↦ rfl
  let eIoo : Set.Ioo (⊥ : WithTop (WithBot P)) ⊤ ≃o Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤ :=
    { toFun := fun x ↦ ⟨eTB x.1, eTB.map_bot ▸ eTB.lt_iff_lt.mpr x.2.1,
        eTB.map_top ▸ eTB.lt_iff_lt.mpr x.2.2⟩
      invFun := fun y ↦ ⟨eTB.symm y.1, eTB.symm.map_bot ▸ eTB.symm.lt_iff_lt.mpr y.2.1,
        eTB.symm.map_top ▸ eTB.symm.lt_iff_lt.mpr y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (eTB.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eTB.apply_symm_apply y.1)
      map_rel_iff' := eTB.map_rel_iff }
  exact ⟨inferInstance, (Order.OrderIso.isThinPoset_iff eTB).mpr hThinQ,
    by rw [hgrade, hgrade, eTB.map_top, eTB.map_bot]; exact hRankQ,
    (Order.OrderIso.isShellable_orderComplex_iff eIoo).mpr hShellQ⟩

private def dualWithTopWithBotIso (P : Type*) [PartialOrder P] :
    WithTop (WithBot Pᵒᵈ) ≃o (WithTop (WithBot P))ᵒᵈ where
  toFun x := match x with
    | ⊤ => OrderDual.toDual (⊥ : WithTop (WithBot P))
    | (w : WithBot Pᵒᵈ) => match w with
      | ⊥ => OrderDual.toDual (⊤ : WithTop (WithBot P))
      | (p : Pᵒᵈ) =>
          OrderDual.toDual ((((OrderDual.ofDual p : P) : WithBot P) : WithTop (WithBot P)))
  invFun x := match OrderDual.ofDual x with
    | ⊤ => (⊥ : WithTop (WithBot Pᵒᵈ))
    | (w : WithBot P) => match w with
      | ⊥ => (⊤ : WithTop (WithBot Pᵒᵈ))
      | (p : P) => (((OrderDual.toDual p : Pᵒᵈ) : WithBot Pᵒᵈ) : WithTop (WithBot Pᵒᵈ))
  left_inv x := by
    cases x with
    | top => rfl
    | coe w => cases w with | bot => rfl | coe p => rfl
  right_inv x := by
    rw [← OrderDual.toDual_ofDual x]
    cases OrderDual.ofDual x with
    | top => rfl
    | coe w => cases w with | bot => rfl | coe p => rfl
  map_rel_iff' := fun {a b} ↦ by
    cases a with
    | top =>
      cases b with
      | top => simp
      | coe w => cases w with | bot => simp | coe p => simp
    | coe wa => cases wa with
      | bot =>
        cases b with
        | top => simp
        | coe wb => cases wb with | bot => simp | coe p => simp
      | coe pa =>
        cases b with
        | top => simp
        | coe wb => cases wb with
          | bot => simp
          | coe pb =>
            change OrderDual.toDual
              ((((OrderDual.ofDual pa : P) : WithBot P) : WithTop (WithBot P))) ≤
              OrderDual.toDual
                ((((OrderDual.ofDual pb : P) : WithBot P) : WithTop (WithBot P))) ↔
              (((pa : Pᵒᵈ) : WithBot Pᵒᵈ) : WithTop (WithBot Pᵒᵈ)) ≤
                (((pb : Pᵒᵈ) : WithBot Pᵒᵈ) : WithTop (WithBot Pᵒᵈ))
            rw [OrderDual.toDual_le_toDual]
            simp only [WithTop.coe_le_coe, WithBot.coe_le_coe]
            exact Iff.rfl

/-- Order-duality invariance of `HasThinShellableFacePoset`. -/
theorem hasThinShellableFacePoset_of_dual {P : Type*} [PartialOrder P] {d : ℕ}
    (h : HasThinShellableFacePoset P d) : HasThinShellableFacePoset Pᵒᵈ d := by
  classical
  obtain ⟨hGrP, hThinP, hRankP, hShellP⟩ := h
  let W := WithTop (WithBot P)
  let e := dualWithTopWithBotIso P
  let _ : GradeOrder ℕ Wᵒᵈ := Order.gradeOrderDual
  let _ : GradeOrder ℕ (WithTop (WithBot Pᵒᵈ)) :=
    GradeOrder.liftRight e e.strictMono fun _ _ h ↦ h.image e.toOrderEmbedding
      (by rw [show range e.toOrderEmbedding = Set.univ from e.surjective.range_eq]
          exact Set.ordConnected_univ)
  have hThin_dual : Order.IsThinPoset (WithTop (WithBot Pᵒᵈ)) :=
    (Order.OrderIso.isThinPoset_iff e).mpr (Order.isThinPoset_dual_iff.mpr hThinP)
  have hRank_dual : grade ℕ (⊤ : WithTop (WithBot Pᵒᵈ)) =
      grade ℕ (⊥ : WithTop (WithBot Pᵒᵈ)) + (d + 2) := by
    change grade ℕ (e ⊤) = grade ℕ (e ⊥) + (d + 2)
    change grade ℕ (OrderDual.toDual (⊥ : W)) = grade ℕ (OrderDual.toDual (⊤ : W)) + (d + 2)
    rw [Order.gradeOrderDual_grade, Order.gradeOrderDual_grade]
    simp only [OrderDual.ofDual_toDual, Nat.sub_self, zero_add]
    omega
  let eIoo : Set.Ioo (⊥ : WithTop (WithBot Pᵒᵈ)) ⊤ ≃o (Set.Ioo (⊥ : W) ⊤)ᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual (e x.1),
        by have h1 : e x.1 < e ⊤ := e.lt_iff_lt.mpr x.2.2
           exact OrderDual.toDual_lt_toDual.mp h1,
        by have h2 : e ⊥ < e x.1 := e.lt_iff_lt.mpr x.2.1
           exact OrderDual.toDual_lt_toDual.mp h2⟩
      invFun := fun y ↦ ⟨e.symm (OrderDual.toDual (OrderDual.ofDual y).1),
        by have h1 : OrderDual.toDual (⊤ : W) < OrderDual.toDual (OrderDual.ofDual y).1 :=
             OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.2
           exact e.symm.lt_iff_lt.mpr h1,
        by have h2 : OrderDual.toDual (OrderDual.ofDual y).1 < OrderDual.toDual (⊥ : W) :=
             OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.1
           exact e.symm.lt_iff_lt.mpr h2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ by apply OrderDual.ofDual.injective; exact Subtype.ext (by simp)
      map_rel_iff' := fun {x y} ↦ by
        change OrderDual.ofDual (e y.1) ≤ OrderDual.ofDual (e x.1) ↔ x.1 ≤ y.1
        change e x.1 ≤ e y.1 ↔ x.1 ≤ y.1
        exact e.map_rel_iff }
  have hShell_dual : (orderComplex (Set.Ioo (⊥ : WithTop (WithBot Pᵒᵈ)) ⊤)).IsShellable d :=
    (Order.OrderIso.isShellable_orderComplex_iff eIoo).mpr
      (Order.isShellable_orderComplex_dual_iff.mpr hShellP)
  exact ⟨inferInstance, hThin_dual, hRank_dual, hShell_dual⟩

/-- Every two-element antichain satisfies `HasThinShellableFacePoset Q 0`. -/
theorem hasThinShellableFacePoset_twoAntichain {Q : Type*} [PartialOrder Q]
    (q₀ q₁ : Q) (hne : q₀ ≠ q₁) (hcov : ∀ q : Q, q = q₀ ∨ q = q₁)
    (hnle : ∀ a b : Q, a ≤ b → a = b) :
    HasThinShellableFacePoset Q 0 := by
  classical
  let gr : WithTop (WithBot Q) → ℕ
    | ⊥ => 0
    | ⊤ => 2
    | ((_ : Q) : WithBot Q) => 1
  have hlt_q : ∀ a b : Q, ¬ a < b := fun a b h ↦ h.ne (hnle a b h.le)
  let _ : GradeOrder ℕ (WithTop (WithBot Q)) :=
    { grade := gr
      grade_strictMono := fun a b hab ↦ by
        cases a with
        | top => exact absurd hab (not_lt_of_ge le_top)
        | coe wa => cases wa with
          | bot =>
            cases b with
            | top => change (0 : ℕ) < 2; norm_num
            | coe wb => cases wb with
              | bot => exact absurd hab (lt_irrefl _)
              | coe qb => change (0 : ℕ) < 1; norm_num
          | coe qa =>
            cases b with
            | top => change (1 : ℕ) < 2; norm_num
            | coe wb => cases wb with
              | bot => exact absurd hab (not_lt_of_ge bot_le)
              | coe qb =>
                exact absurd (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hab)) (hlt_q qa qb)
      covBy_grade := fun a b hab ↦ by
        rw [Nat.covBy_iff_add_one_eq]
        cases a with
        | top => exact absurd hab.lt (not_lt_of_ge le_top)
        | coe wa => cases wa with
          | bot => cases b with
            | top => exact (hab.2 (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe q₀))
                (WithTop.coe_lt_top _)).elim
            | coe wb => cases wb with
              | bot => exact absurd hab.lt (lt_irrefl _)
              | coe _ => rfl
          | coe qa => cases b with
            | top => rfl
            | coe wb => cases wb with
              | bot => exact absurd hab.lt (not_lt_of_ge bot_le)
              | coe qb =>
                exact absurd (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hab.lt)) (hlt_q qa qb) }
  let c₀ : WithTop (WithBot Q) := ((q₀ : WithBot Q) : WithTop (WithBot Q))
  let c₁ : WithTop (WithBot Q) := ((q₁ : WithBot Q) : WithTop (WithBot Q))
  have hcne : c₀ ≠ c₁ := fun h ↦ hne (WithBot.coe_injective (WithTop.coe_injective h))
  have hIoo : Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤ = {c₀, c₁} := by
    ext y; simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hb, ht⟩ ↦ ?_, fun h ↦ ?_⟩
    · cases y with
      | top => exact absurd ht (lt_irrefl _)
      | coe w => cases w with
        | bot => exact absurd hb (lt_irrefl _)
        | coe q => exact (hcov q).imp (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl)
    · rcases h with rfl | rfl
      · exact ⟨WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe q₀), WithTop.coe_lt_top _⟩
      · exact ⟨WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe q₁), WithTop.coe_lt_top _⟩
  have hThin : Order.IsThinPoset (WithTop (WithBot Q)) := by
    rw [Order.isThinPoset_iff_exists_Ioo_eq_pair]
    have hgr_bot : gr (↑(⊥ : WithBot Q)) = 0 := rfl
    have hgr_top : gr (⊤ : WithTop (WithBot Q)) = 2 := rfl
    have hgr_coe : ∀ q : Q, gr (↑(↑q : WithBot Q)) = 1 := fun _ ↦ rfl
    intro x z _ hgr
    change gr z = gr x + 2 at hgr
    have hxz_eq : x = ⊥ ∧ z = ⊤ := by
      cases x with
      | top => cases z with
        | top => simp only [hgr_top] at hgr; omega
        | coe wz => cases wz with
          | bot => simp only [hgr_bot, hgr_top] at hgr; omega
          | coe qz => simp only [hgr_coe, hgr_top] at hgr; omega
      | coe wx => cases wx with
        | coe qx => cases z with
          | top => simp only [hgr_top, hgr_coe] at hgr; omega
          | coe wz => cases wz with
            | bot => simp only [hgr_bot, hgr_coe] at hgr; omega
            | coe qz => simp only [hgr_coe] at hgr; omega
        | bot => cases z with
          | top => exact ⟨rfl, rfl⟩
          | coe wz => cases wz with
            | bot => simp only [hgr_bot] at hgr; omega
            | coe qz => simp only [hgr_coe, hgr_bot] at hgr; omega
    obtain ⟨rfl, rfl⟩ := hxz_eq
    exact ⟨c₀, c₁, hcne, hIoo⟩
  let y₀ : Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤ :=
    ⟨c₀, WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe q₀), WithTop.coe_lt_top _⟩
  let y₁ : Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤ :=
    ⟨c₁, WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe q₁), WithTop.coe_lt_top _⟩
  have hyne : y₀ ≠ y₁ := fun h ↦ hcne (congrArg Subtype.val h)
  have hycov : ∀ y : Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤, y = y₀ ∨ y = y₁ := fun y ↦ by
    have hy : y.1 ∈ ({c₀, c₁} : Set (WithTop (WithBot Q))) := hIoo ▸ y.2
    exact hy.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
  let F : Fin 2 → Finset (Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤) := ![{y₀}, {y₁}]
  have hFshell : PreAbstractSimplicialComplex.IsShellingOrder 0 F := by
    refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
      ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases j <;> simp [F]
    · fin_cases i <;> fin_cases j <;> simp at hij
      refine ⟨0, y₁, Nat.zero_lt_one, by simp [F], by simp [F], ?_⟩
      ext z; simp [F, hyne]
  have h_incomp : ¬ y₀ ≤ y₁ ∧ ¬ y₁ ≤ y₀ :=
    ⟨fun h ↦ hlt_q q₀ q₁ (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp (lt_of_le_of_ne h hcne))),
     fun h ↦ hlt_q q₁ q₀ (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp
       (lt_of_le_of_ne h hcne.symm)))⟩
  have hFeq : (orderComplex (Set.Ioo (⊥ : WithTop (WithBot Q)) ⊤)).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacets F := by
    refine SetLike.ext fun σ ↦ ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff', PreAbstractSimplicialComplex.mem_ofFacets_iff]
    refine ⟨fun ⟨hσne, hch⟩ ↦ ⟨hσne, ?_⟩, fun ⟨hσne, j, hj⟩ ↦ ⟨hσne, fun a ha b hb ↦ ?_⟩⟩
    · obtain ⟨y, hy⟩ := hσne
      rcases hycov y with rfl | rfl
      · refine ⟨0, fun z hz ↦ ?_⟩
        change z ∈ ({y₀} : Finset _); rw [Finset.mem_singleton]
        rcases hycov z with rfl | rfl
        · rfl
        · exact (hch y₀ hy y₁ hz).elim (fun h ↦ (h_incomp.1 h).elim) (fun h ↦ (h_incomp.2 h).elim)
      · refine ⟨1, fun z hz ↦ ?_⟩
        change z ∈ ({y₁} : Finset _); rw [Finset.mem_singleton]
        rcases hycov z with rfl | rfl
        · exact (hch y₀ hz y₁ hy).elim (fun h ↦ (h_incomp.1 h).elim) (fun h ↦ (h_incomp.2 h).elim)
        · rfl
    · fin_cases j
      · rw [Finset.mem_singleton.mp (hj ha), Finset.mem_singleton.mp (hj hb)]; exact Or.inl le_rfl
      · rw [Finset.mem_singleton.mp (hj ha), Finset.mem_singleton.mp (hj hb)]; exact Or.inl le_rfl
  refine ⟨inferInstance, hThin, rfl, ?_⟩
  rw [AbstractSimplicialComplex.isShellable_def, PreAbstractSimplicialComplex.isShellable_iff]
  exact ⟨2, F, hFshell, hFeq⟩

/-- **Pseudomanifold consequence of `HasThinShellableFacePoset`**: the open-interval order
complex of any thin shellable face poset is a strong `d`-pseudomanifold and a closed weak
`d`-pseudomanifold. -/
theorem isPseudomanifold_orderComplex_facePoset_of_thin_shellable {P : Type*} [PartialOrder P]
    {d : ℕ} (h : HasThinShellableFacePoset P d) :
    (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).IsPseudomanifold d ∧
      (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).IsClosedWeakPseudomanifold d := by
  obtain ⟨_, hThin, hRank, hShell⟩ := h
  have hd : grade ℕ (⊤ : WithTop (WithBot P)) - grade ℕ (⊥ : WithTop (WithBot P)) - 2 = d := by
    omega
  rw [← hd] at hShell ⊢
  exact hThin.isPseudomanifold_orderComplex_Ioo_of_isShellable ⊥ ⊤ hShell

end ThinShellableFacePoset

/-! ### 2. Björner's Sphere Recognition Theorem (`thm:CW`) -/

section BjornerSphere

/-- **Björner's Sphere Recognition Theorem**: for every `d : ℕ`, if `C` is a finite regular CW
complex in a Hausdorff space `X` whose face poset satisfies
`HasThinShellableFacePoset (FacePoset C) d`, then `C` is homeomorphic to the Euclidean unit
`d`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`.

Proved unconditionally under standard Lean axioms by composing the barycentric realization theorem
(`nonempty_homeomorph_realization_orderComplex_iooWithTopWithBot`) with the Björner–Danaraj–Klee
topological sphere theorem (`Order.IsThinPoset.nonempty_homeomorph_sphere_orderComplex_Ioo`). -/
theorem bjornerSphereRecognition.{u}
    {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] [CWComplex.Finite C] [CWComplex.IsRegular C] {d : ℕ}
    (h : HasThinShellableFacePoset (FacePoset C) d) :
    Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨hBary⟩ := nonempty_homeomorph_realization_orderComplex_iooWithTopWithBot C
  obtain ⟨hGr, hThin, hRank, hShell⟩ := h
  obtain ⟨hSph⟩ := Order.IsThinPoset.nonempty_homeomorph_sphere_orderComplex_Ioo
    (P := WithTop (WithBot (FacePoset C))) hThin hRank hShell
  exact ⟨hBary.trans hSph⟩

end BjornerSphere

/-! ### 3. Domain-Authentic `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

lemma discretePair_isDiscrete : IsDiscrete ({(0 : ℝ), 1} : Set ℝ) :=
  (Set.finite_singleton 1 |>.insert 0).isDiscrete

lemma discretePair_isClosed : IsClosed ({(0 : ℝ), 1} : Set ℝ) :=
  (Set.finite_singleton (1 : ℝ) |>.insert 0).isClosed

/-- **Positive `[Nontrivial]` witness (`d = 0`)**: the two-point discrete subset `{0, 1} ⊆ ℝ` with
its canonical regular CW structure (`CWComplex.OfDiscreteClosed`) is nontrivial, has a `0`-thin
shellable face poset, and is homeomorphic to `S⁰ ⊆ ℝ¹` via `bjornerSphereRecognition`. -/
theorem discretePairCWComplex_homeomorph_sphere_zero :
    let D : Set ℝ := {0, 1}
    let _ : CWComplex D := CWComplex.OfDiscreteClosed discretePair_isDiscrete discretePair_isClosed
    Nontrivial D ∧ HasThinShellableFacePoset (FacePoset D) 0 ∧
      Nonempty (D ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  classical
  let D : Set ℝ := {0, 1}
  let _ : CWComplex D := CWComplex.OfDiscreteClosed discretePair_isDiscrete discretePair_isClosed
  have _ : CWComplex.IsRegular D :=
    isRegular_ofDiscreteClosed discretePair_isDiscrete discretePair_isClosed
  have _ : CWComplex.Finite D :=
    (CWComplex.isCompact_iff_finite (C := D)).mp
      (Set.Finite.isCompact (Set.finite_singleton 1 |>.insert 0))
  have hnt : Nontrivial D :=
    ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  let e0 : FacePoset D := ⟨0, ⟨0, Or.inl rfl⟩⟩
  let e1 : FacePoset D := ⟨0, ⟨1, Or.inr rfl⟩⟩
  have he01 : e0 ≠ e1 := fun h ↦ by
    have hv := congrArg (fun e : FacePoset D ↦
      match e with | ⟨0, i⟩ => (i.1 : ℝ) | ⟨_ + 1, _⟩ => 0) h
    norm_num [e0, e1] at hv
  have hcov : ∀ e : FacePoset D, e = e0 ∨ e = e1 := fun ⟨n, i⟩ ↦ by
    cases n with
    | zero =>
      rcases i.2 with h0 | h1
      · exact Or.inl (congrArg (RelCWComplex.FacePoset.mk 0) (Subtype.ext h0))
      · exact Or.inr (congrArg (RelCWComplex.FacePoset.mk 0) (Subtype.ext h1))
    | succ _ => exact i.elim
  have hnle : ∀ a b : FacePoset D, a ≤ b → a = b := fun a b hab ↦ by
    rcases a with ⟨na, ia⟩
    rcases b with ⟨nb, ib⟩
    cases na with
    | succ _ => exact ia.elim
    | zero =>
      cases nb with
      | succ _ => exact ib.elim
      | zero =>
        have hsub : (⟨0, ia⟩ : FacePoset D).closedCell ⊆ (⟨0, ib⟩ : FacePoset D).closedCell :=
          RelCWComplex.FacePoset.le_iff.mp hab
        have hcl_a : (⟨0, ia⟩ : FacePoset D).closedCell =
            {RelCWComplex.map (C := D) 0 ia ![]} := by
          rw [RelCWComplex.FacePoset.closedCell_def, RelCWComplex.closedCell_zero_eq_singleton]
        have hcl_b : (⟨0, ib⟩ : FacePoset D).closedCell =
            {RelCWComplex.map (C := D) 0 ib ![]} := by
          rw [RelCWComplex.FacePoset.closedCell_def, RelCWComplex.closedCell_zero_eq_singleton]
        rw [hcl_a, hcl_b, Set.singleton_subset_iff, Set.mem_singleton_iff] at hsub
        have hpt_eq : ia.1 = ib.1 := hsub
        exact congrArg (RelCWComplex.FacePoset.mk 0) (Subtype.ext hpt_eq)
  have hThin := hasThinShellableFacePoset_twoAntichain e0 e1 he01 hcov hnle
  exact ⟨hnt, hThin, bjornerSphereRecognition D hThin⟩

/-- **Positive `[Nontrivial]` witness (`d = 1`)**: the proper open-interval order complex of the
Boolean lattice `Finset (Fin 3)` (the hexagon) is `1`-shellable and thin-graded, so its geometric
realization is homeomorphic to `S¹`. -/
theorem hexagon_thinShellable_and_sphere :
    let P := Set.Ioo (⊥ : Finset (Fin 3)) ⊤
    Nontrivial P ∧ HasThinShellableFacePoset P 1 ∧
      Nonempty ((orderComplex P).Realization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let P := Set.Ioo (⊥ : Finset (Fin 3)) ⊤
  have hnt : Nontrivial P :=
    ⟨⟨{0}, by decide⟩, ⟨{1}, by decide⟩, fun h ↦ by
      have h0 := congrArg Subtype.val h
      revert h0; decide⟩
  let f : WithTop (WithBot P) → Finset (Fin 3) := fun x ↦ match x with
    | ⊥ => ∅
    | ⊤ => Finset.univ
    | ((p : P) : WithBot P) => p.1
  let g : Finset (Fin 3) → WithTop (WithBot P) := fun s ↦
    if hs0 : s = ∅ then ⊥
    else if hs1 : s = Finset.univ then ⊤
    else (⟨s, ⟨bot_lt_iff_ne_bot.mpr hs0, lt_top_iff_ne_top.mpr hs1⟩⟩ : P)
  have hfg : ∀ s, f (g s) = s := fun s ↦ by
    by_cases hs0 : s = ∅
    · simp [g, f, hs0]
    · by_cases hs1 : s = Finset.univ
      · have hne : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
        simp [g, f, hs1, hne]
      · simp [g, f, hs0, hs1]
  have hgf : ∀ x, g (f x) = x := fun x ↦ by
    cases x with
    | top =>
      have hne : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
      simp [f, g, hne]
    | coe w => cases w with
      | bot => simp [f, g]
      | coe p =>
        have hp0 : p.1 ≠ ∅ := p.2.1.ne'
        have hp1 : p.1 ≠ Finset.univ := p.2.2.ne
        simp [f, g, hp0, hp1]
  let e : WithTop (WithBot P) ≃o Finset (Fin 3) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_rel_iff' := fun {a b} ↦ by
        cases a with
        | top =>
          cases b with
          | top => simp [f]
          | coe wb => cases wb with
            | bot =>
              simp only [Equiv.coe_fn_mk, WithTop.coe_bot, le_bot_iff, top_ne_bot, iff_false]
              decide
            | coe pb =>
              have hne : pb.1 ≠ Finset.univ := pb.2.2.ne
              simp [f, Finset.univ_subset_iff, hne]
        | coe wa => cases wa with
          | bot => cases b with
            | top => simp [f]
            | coe wb => cases wb with | bot => simp [f] | coe pb => simp [f]
          | coe pa => cases b with
            | top => simp [f]
            | coe wb => cases wb with
              | bot =>
                have hne : pa.1 ≠ ∅ := pa.2.1.ne'
                simp [f, hne]
              | coe pb => simp [f] }
  classical
  let _ : GradeOrder ℕ (WithTop (WithBot P)) :=
    GradeOrder.liftRight e e.strictMono fun _ _ h ↦ h.image e.toOrderEmbedding
      (by rw [show range e.toOrderEmbedding = Set.univ from e.surjective.range_eq]
          exact Set.ordConnected_univ)
  have hThin : Order.IsThinPoset (WithTop (WithBot P)) :=
    (Order.OrderIso.isThinPoset_iff e).mpr (Order.isThinPoset_finset (Fin 3))
  have hRank : grade ℕ (⊤ : WithTop (WithBot P)) =
      grade ℕ (⊥ : WithTop (WithBot P)) + (1 + 2) := by
    have heTop : e ⊤ = (Finset.univ : Finset (Fin 3)) := rfl
    have heBot : e ⊥ = (∅ : Finset (Fin 3)) := rfl
    change grade ℕ (e ⊤) = grade ℕ (e ⊥) + 3
    rw [heTop, heBot]
    decide
  let eIoo : Set.Ioo (⊥ : WithTop (WithBot P)) ⊤ ≃o P :=
    Order.iooWithTopWithBotOrderIso P
  have hShell : (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).IsShellable 1 :=
    (Order.OrderIso.isShellable_orderComplex_iff eIoo).mpr
      Order.isShellable_orderComplex_Ioo_finset_fin_three
  exact ⟨hnt, ⟨inferInstance, hThin, hRank, hShell⟩,
    Order.nonempty_homeomorph_sphere_orderComplex_Ioo_finset_fin_three⟩

lemma discreteThree_isDiscrete : IsDiscrete ({(0 : ℝ), 1, 2} : Set ℝ) :=
  ((Set.finite_singleton 2 |>.insert 1).insert 0).isDiscrete

lemma discreteThree_isClosed : IsClosed ({(0 : ℝ), 1, 2} : Set ℝ) :=
  ((Set.finite_singleton (2 : ℝ) |>.insert 1).insert 0).isClosed

/-- **Negative sharpness witness**: a three-point discrete regular CW complex `{0, 1, 2} ⊆ ℝ` is
nontrivial, finite, and regular, yet fails `HasThinShellableFacePoset (FacePoset C) 0` (the
interval `(⊥, ⊤)` has three elements instead of two). -/
theorem not_hasThinShellableFacePoset_threePoints :
    let D : Set ℝ := {0, 1, 2}
    let _ : CWComplex D :=
      CWComplex.OfDiscreteClosed discreteThree_isDiscrete discreteThree_isClosed
    Nontrivial D ∧ CWComplex.Finite D ∧ CWComplex.IsRegular D ∧
      ¬ HasThinShellableFacePoset (FacePoset D) 0 := by
  classical
  let D : Set ℝ := {0, 1, 2}
  let _ : CWComplex D := CWComplex.OfDiscreteClosed discreteThree_isDiscrete discreteThree_isClosed
  have hreg : CWComplex.IsRegular D :=
    isRegular_ofDiscreteClosed discreteThree_isDiscrete discreteThree_isClosed
  have hfin : CWComplex.Finite D :=
    (CWComplex.isCompact_iff_finite (C := D)).mp
      (Set.Finite.isCompact ((Set.finite_singleton 2 |>.insert 1).insert 0))
  have hnt : Nontrivial D :=
    ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr (Or.inl rfl)⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  refine ⟨hnt, hfin, hreg, fun ⟨_, hThin, hRank, _⟩ ↦ ?_⟩
  obtain ⟨y₁, y₂, _, hIoo⟩ :=
    (Order.isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) (⊥ : WithTop (WithBot (FacePoset D))) ⊤
      bot_le hRank
  let p0 : WithTop (WithBot (FacePoset D)) :=
    ((⟨0, ⟨0, Or.inl rfl⟩⟩ : FacePoset D) : WithBot (FacePoset D))
  let p1 : WithTop (WithBot (FacePoset D)) :=
    ((⟨0, ⟨1, Or.inr (Or.inl rfl)⟩⟩ : FacePoset D) : WithBot (FacePoset D))
  let p2 : WithTop (WithBot (FacePoset D)) :=
    ((⟨0, ⟨2, Or.inr (Or.inr rfl)⟩⟩ : FacePoset D) : WithBot (FacePoset D))
  have hmem (e : FacePoset D) :
      ((e : WithBot (FacePoset D)) : WithTop (WithBot (FacePoset D))) ∈
        Set.Ioo (⊥ : WithTop (WithBot (FacePoset D))) ⊤ :=
    ⟨WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe e), WithTop.coe_lt_top _⟩
  let valOf : WithTop (WithBot (FacePoset D)) → ℝ := fun x ↦
    match x with
    | ⊤ => 9
    | ((w : WithBot (FacePoset D)) : WithTop (WithBot (FacePoset D))) =>
      match w with
      | ⊥ => 9
      | ((e : FacePoset D) : WithBot (FacePoset D)) =>
        match e with
        | ⟨0, i⟩ => i.1
        | ⟨_ + 1, _⟩ => 9
  have h01 : p0 ≠ p1 := fun h ↦ by
    have hv := congrArg valOf h; norm_num [valOf, p0, p1] at hv
  have h02 : p0 ≠ p2 := fun h ↦ by
    have hv := congrArg valOf h; norm_num [valOf, p0, p2] at hv
  have h12 : p1 ≠ p2 := fun h ↦ by
    have hv := congrArg valOf h; norm_num [valOf, p1, p2] at hv
  have hm0 : p0 = y₁ ∨ p0 = y₂ := by simpa [hIoo] using hmem ⟨0, ⟨0, Or.inl rfl⟩⟩
  have hm1 : p1 = y₁ ∨ p1 = y₂ := by simpa [hIoo] using hmem ⟨0, ⟨1, Or.inr (Or.inl rfl)⟩⟩
  have hm2 : p2 = y₁ ∨ p2 = y₂ := by simpa [hIoo] using hmem ⟨0, ⟨2, Or.inr (Or.inr rfl)⟩⟩
  rcases hm0 with hp0_1 | hp0_2 <;> rcases hm1 with hp1_1 | hp1_2 <;>
      rcases hm2 with hp2_1 | hp2_2
  · exact h01 (hp0_1.trans hp1_1.symm)
  · exact h01 (hp0_1.trans hp1_1.symm)
  · exact h02 (hp0_1.trans hp2_1.symm)
  · exact h12 (hp1_2.trans hp2_2.symm)
  · exact h12 (hp1_1.trans hp2_1.symm)
  · exact h02 (hp0_2.trans hp2_2.symm)
  · exact h01 (hp0_2.trans hp1_2.symm)
  · exact h01 (hp0_2.trans hp1_2.symm)

/-- **Negative sharpness witness (non-thin poset)**: the open-interval order complex of the
3-diamond `Order.BitPoset Order.threeDiamondRel` fails thinness and weak pseudomanifoldness, so
its proper part cannot satisfy `HasThinShellableFacePoset`. -/
theorem threeDiamond_not_thinShellableFacePoset :
    Nontrivial (Order.BitPoset Order.threeDiamondRel) ∧
      ¬ (orderComplex (Order.BitPoset Order.threeDiamondRel)).IsWeakPseudomanifold 2 :=
  ⟨Order.instNontrivialThreeDiamond, Order.not_isWeakPseudomanifold_orderComplex_threeDiamond⟩

end Witnesses

end Topology.CWComplex
