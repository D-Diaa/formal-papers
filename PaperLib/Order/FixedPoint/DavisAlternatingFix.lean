module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Davis's Converse, Bekić's Lemma, Rolling Fusion, and Alternating Fixed Points

This module develops four classical pillars of fixed-point theory on lattices under standard
Lean axioms:

1. **Anne C. Davis's Converse to Knaster–Tarski (1955)**: a lattice `L` is complete if and
   only if every monotone self-map `f : L →o L` has a fixed point.
2. **Bekić's Simultaneous Fixed-Point Theorem (1984)**: decomposing least and greatest fixed
   points on product complete lattices `α × β` into nested one-dimensional fixed points.
3. **Park's Rolling Rule and Plotkin's Strictness Fusion Law**: dinaturality of `lfp`/`gfp`
   under composition (`parkRollingRule_lfp`, `parkRollingRule_gfp`) and fusion along
   `sSup`-preserving, `sInf`-preserving, and Galois-adjoint morphisms.
4. **Emerson–Jutla / Kozen Alternating `μ/ν` Fixed Points and Finite Stabilization**: binary
   alternation inequality `μ x. ν y. F (x, y) ≤ ν y. μ x. F (x, y)` with a strict example on
   `Set Bool`, `d`-level nested alternating fixed points, parity-rank collapse, and exact
   finite-lattice stabilization bounds.

## Main definitions

* `PaperLib.Order.FixedPoint.Lattice.IsCompleteLattice`: lattice completeness predicate
  requiring least upper bounds and greatest lower bounds for all subsets.
* `PaperLib.Order.FixedPoint.Lattice.completeLatticeOfFixedPointProp`: `CompleteLattice`
  instance constructed from the monotone fixed-point property via Davis's theorem.
* `PaperLib.Order.FixedPoint.Lattice.bekicReducedFst`, `bekicReducedSnd`,
  `bekicReducedFstGfp`, `bekicReducedSndGfp`: reduced coordinate operators for Bekić's
  least and greatest fixed-point decompositions.
* `PaperLib.Order.FixedPoint.Lattice.alternatingMuNu`, `alternatingNuMu`: binary alternating
  fixed points `μ x. ν y. F (x, y)` and `ν y. μ x. F (x, y)`.
* `PaperLib.Order.FixedPoint.Lattice.alternatingFix`, `alternatingIter`, `parityRank`:
  `d`-level nested alternating fixed points, bounded iteration unroller, and block parity rank.

## Main results

* `PaperLib.Order.FixedPoint.Lattice.davisTheorem_fixedPointProp_iff_complete`: Davis's
  converse characterizing complete lattices by the fixed-point property.
* `PaperLib.Order.FixedPoint.Lattice.bekicLemma_simultaneousLeastFixedPoint`,
  `bekicLemma_simultaneousGreatestFixedPoint`: Bekić's simultaneous `lfp` and `gfp` theorems.
* `PaperLib.Order.FixedPoint.Lattice.parkRollingRule_lfp`, `parkRollingRule_gfp`,
  `plotkinStrictnessFusion_lfp`, `plotkinStrictnessFusion_gfp`: rolling rule and strictness /
  Galois fusion laws (`rollingRule_dinaturalFixedPoint_fusion`).
* `PaperLib.Order.FixedPoint.Lattice.alternatingMuNu_le_alternatingNuMu`,
  `isFixedPt_alternatingFix`, `alternatingFix_mono_pol`,
  `alternatingIter_card_eq_alternatingFix`, `banachMazur_alternatingMuNu_parityRank`:
  alternation inequality, nested fixed-point verification, and finite-lattice stabilization.

## References

* [Anne C. Davis, *A characterization of complete lattices*, Pacific Journal of Mathematics,
  1955, doi:10.2140/pjm.1955.5.311][Davis1955]
* [Hans Bekić, *Definable operations in general algebras, and the theory of automata and
  flowcharts*, Lecture Notes in Computer Science, Springer, 1984,
  doi:10.1007/BFb0048939][Bekic1984]
* [Stephen L. Bloom and Zoltán Ésik, *Iteration Theories*, Springer, 1993,
  doi:10.1007/978-3-642-78034-9][BloomEsik1993]
* [André Arnold and Damian Niwiński, *Rudiments of μ-Calculus*, Studies in Logic and the
  Foundations of Mathematics, Elsevier, 2001, doi:10.1016/s0049-237x(01)x8001-4][ArnoldNiwinski2001]
* [Patrick Cousot and Radhia Cousot, *Constructive Versions of Tarski's Fixed Point Theorems*,
  Pacific Journal of Mathematics 81 (1979), 43–57][Cousot1979]
-/

public section

namespace PaperLib.Order.FixedPoint.Lattice

open scoped Cardinal

universe u v

/-! ## Section 1: Anne C. Davis's Converse to Knaster–Tarski (1955) -/

/-- A lattice `L` is complete when every subset `s : Set L` has both a LUB and a GLB in `L`. -/
def IsCompleteLattice (L : Type u) [Lattice L] : Prop :=
  (∀ s : Set L, ∃ u : L, IsLUB s u) ∧ (∀ s : Set L, ∃ l : L, IsGLB s l)

/-- Equivalence characterizing `IsCompleteLattice L` by existence of LUBs and GLBs. -/
theorem isCompleteLattice_iff (L : Type u) [Lattice L] :
    IsCompleteLattice L ↔
      (∀ s : Set L, ∃ u : L, IsLUB s u) ∧ (∀ s : Set L, ∃ l : L, IsGLB s l) := by
  unfold IsCompleteLattice; exact Iff.rfl

/-- Every subset of `L` has both LUB and GLB iff every subset has a LUB (via `lowerBounds s`). -/
theorem isCompleteLattice_iff_forall_exists_isLUB (L : Type u) [Lattice L] :
    IsCompleteLattice L ↔ ∀ s : Set L, ∃ u : L, IsLUB s u := by
  rw [isCompleteLattice_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun s => ?_⟩⟩
  obtain ⟨l, hl⟩ := h (lowerBounds s); exact ⟨l, isLUB_lowerBounds.mp hl⟩

/-- Any `CompleteLattice` satisfies `IsCompleteLattice`. -/
theorem isCompleteLattice_of_completeLattice (L : Type u) [CompleteLattice L] :
    IsCompleteLattice L := by
  rw [isCompleteLattice_iff]
  exact ⟨fun s => ⟨sSup s, isLUB_sSup s⟩, fun s => ⟨sInf s, isGLB_sInf s⟩⟩

private theorem exists_isLUB_finite_of_bot {L : Type u} [Lattice L] {b₀ : L}
    (hb₀ : ∀ x : L, b₀ ≤ x) {s : Set L} (hs : s.Finite) : ∃ u : L, IsLUB s u := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨b₀, fun _ hx => False.elim hx, fun x _ => hb₀ x⟩
  | insert _ _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨_ ⊔ u, hu.insert _⟩

/-- **Chain-Completeness ⇒ Completeness**: if every chain (including `∅`) in a lattice `L`
has a least upper bound, then every subset `s : Set L` has a least upper bound (cardinal
induction on `#s` via `Cardinal.ord`). -/
theorem forall_exists_isLUB_of_chainComplete {L : Type u} [Lattice L]
    (hchain : ∀ C : Set L, IsChain (· ≤ ·) C → ∃ u : L, IsLUB C u) :
    ∀ s : Set L, ∃ u : L, IsLUB s u := by
  have hmain : ∀ κ : Cardinal.{u}, ∀ s : Set L, #s = κ → ∃ u : L, IsLUB s u := by
    intro κ; induction κ using WellFoundedLT.induction with
    | ind κ ih =>
      intro s hs
      by_cases hsEmpty : s = ∅
      · subst hsEmpty; exact hchain ∅ IsChain.empty
      · by_cases hsFin : s.Finite
        · obtain ⟨b₀, hb₀⟩ := hchain ∅ IsChain.empty
          exact exists_isLUB_finite_of_bot (fun x => hb₀.2 (fun _ h => False.elim h)) hsFin
        · let I : Type u := κ.ord.ToType
          have hcardI : #I = #s := by rw [Cardinal.mk_ord_toType, hs]
          obtain ⟨e⟩ := Cardinal.eq.mp hcardI
          let g : I → L := fun i => (e i).1
          have hseg_lt : ∀ i : I, #(g '' Set.Iio i) < κ := fun i => by
            have h2 : #(Set.Iio i) < #I :=
              Cardinal.mk_Iio_lt i (by rw [Ordinal.type_toType, Cardinal.mk_ord_toType])
            rw [hcardI, hs] at h2; exact lt_of_le_of_lt Cardinal.mk_image_le h2
          have hv : ∀ i : I, ∃ v : L, IsLUB (g '' Set.Iio i) v :=
            fun i => ih #(g '' Set.Iio i) (hseg_lt i) (g '' Set.Iio i) rfl
          let v : I → L := fun i => Classical.choose (hv i)
          have hv_lub : ∀ i : I, IsLUB (g '' Set.Iio i) (v i) :=
            fun i => Classical.choose_spec (hv i)
          let u : I → L := fun i => g i ⊔ v i
          have hu_lub : ∀ i : I, IsLUB (g '' Set.Iic i) (u i) := fun i => by
            have hIic : Set.Iic i = insert i (Set.Iio i) := by
              ext j; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio]; exact le_iff_eq_or_lt
            rw [hIic, Set.image_insert_eq]; exact (hv_lub i).insert (g i)
          have hrange_chain : IsChain (· ≤ ·) (Set.range u) := by
            rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
            rcases le_total i j with hij | hji
            · left; exact (hu_lub i).mono (hu_lub j) (Set.image_mono (Set.Iic_subset_Iic.mpr hij))
            · right; exact (hu_lub j).mono (hu_lub i) (Set.image_mono (Set.Iic_subset_Iic.mpr hji))
          obtain ⟨w, hw⟩ := hchain (Set.range u) hrange_chain
          refine ⟨w, fun x hx => ?_, fun b hb => ?_⟩
          · let i : I := e.symm ⟨x, hx⟩
            have hgi : g i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
            exact ((hu_lub i).1 ⟨i, Set.mem_Iic.mpr le_rfl, hgi⟩).trans (hw.1 ⟨i, rfl⟩)
          · apply hw.2; rintro _ ⟨i, rfl⟩; apply (hu_lub i).2
            rintro _ ⟨j, _, rfl⟩; exact hb (e j).2
  exact fun s => hmain #s s rfl

private lemma exists_isWF_cofinal_subset_of_isChain {L : Type u} [PartialOrder L]
    {S : Set L} (hS : IsChain (· ≤ ·) S) :
    ∃ W ⊆ S, W.IsWF ∧ ∀ a ∈ S, ∃ w ∈ W, a ≤ w := by
  let WSet := { W : Set L // W ⊆ S ∧ W.IsWF }
  let r : WSet → WSet → Prop :=
    fun X Y => X.1 ⊆ Y.1 ∧ ∀ x ∈ X.1, ∀ y ∈ Y.1, y ∉ X.1 → x < y
  have hr_trans : ∀ {X Y Z : WSet}, r X Y → r Y Z → r X Z := fun {X Y Z} hXY hYZ =>
    ⟨hXY.1.trans hYZ.1, fun x hx z hz hzx => by
      by_cases hzy : z ∈ Y.1
      · exact hXY.2 x hx z hzy hzx
      · exact hYZ.2 x (hXY.1 hx) z hz hzy⟩
  have hr_chain_ub : ∀ c : Set WSet, IsChain r c → ∃ ub : WSet, ∀ X ∈ c, r X ub := by
    intro c hc
    let U : Set L := ⋃ X ∈ c, X.1
    have hU_sub : U ⊆ S := fun _ hx =>
      let ⟨X, _, hxX⟩ := Set.mem_iUnion₂.mp hx; X.2.1 hxX
    have hU_wf : U.IsWF := by
      rw [Set.isWF_iff_no_descending_seq]; intro f hf hmem
      rcases Set.mem_iUnion₂.mp (hmem 0) with ⟨X₀, hX₀c, hf0⟩
      refine Set.isWF_iff_no_descending_seq.mp X₀.2.2 f hf fun n => ?_
      rcases Set.mem_iUnion₂.mp (hmem n) with ⟨Xn, hXnc, hfn⟩
      by_cases heq : X₀ = Xn
      · exact heq ▸ hfn
      · rcases hc hX₀c hXnc heq with h0n | hn0
        · by_contra hnot
          have hlt := h0n.2 (f 0) hf0 (f n) hfn hnot
          rcases Nat.eq_zero_or_pos n with rfl | _
          · exact lt_irrefl _ hlt
          · exact not_le_of_gt hlt (hf.antitone (Nat.zero_le n))
        · exact hn0.1 hfn
    refine ⟨⟨U, hU_sub, hU_wf⟩,
      fun X hXc => ⟨Set.subset_biUnion_of_mem hXc, fun x hx y hy hyX => ?_⟩⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨Y, hYc, hyY⟩
    by_cases heq : X = Y
    · exact absurd (heq ▸ hyY) hyX
    · rcases hc hXc hYc heq with hXY | hYX
      · exact hXY.2 x hx y hyY hyX
      · exact absurd (hYX.1 hyY) hyX
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hr_chain_ub hr_trans
  refine ⟨m.1, m.2.1, m.2.2, fun a ha => ?_⟩
  by_contra hnocof; push Not at hnocof
  have hlt : ∀ w ∈ m.1, w < a := fun w hw => by
    rcases hS.total (m.2.1 hw) ha with hwa | haw
    · exact lt_of_le_of_ne hwa (fun heq => by subst heq; exact absurd le_rfl (hnocof w hw))
    · exact False.elim (hnocof w hw haw)
  let m' : WSet := ⟨insert a m.1, Set.insert_subset_iff.mpr ⟨ha, m.2.1⟩, m.2.2.insert a⟩
  have hrm : r m m' := ⟨Set.subset_insert a m.1, fun x hx y hy hy_nmem => by
    rcases Set.mem_insert_iff.mp hy with rfl | hym
    · exact hlt x hx
    · exact False.elim (hy_nmem hym)⟩
  exact absurd le_rfl (hnocof a ((hm m' hrm).1 (Set.mem_insert a m.1)))

private lemma chain_exists_isLUB_of_fixedPointProp {L : Type u} [Lattice L]
    (hfix : ∀ f : L →o L, ∃ x : L, Function.IsFixedPt f x)
    (C : Set L) (hC : IsChain (· ≤ ·) C) : ∃ u : L, IsLUB C u := by
  by_contra hno
  obtain ⟨M, hM, hCM⟩ := hC.exists_maxChain
  have hM_chain : IsChain (· ≤ ·) M := hM.isChain
  let B : Set L := M ∩ upperBounds C
  let A : Set L := M \ B
  have hA_sub : A ⊆ M := Set.sdiff_subset
  have hB_sub : B ⊆ M := Set.inter_subset_left
  have hAB_lt : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb => by
    rcases hM_chain.total (hA_sub ha) (hB_sub hb) with hab | hba
    · exact lt_of_le_of_ne hab (fun heq => ha.2 (heq ▸ hb))
    · exact False.elim (ha.2 ⟨hA_sub ha, upperBounds_mono_mem hba hb.2⟩)
  have hA_no_max : ∀ a₀ ∈ A, ∃ a ∈ A, a₀ < a := fun a₀ ha₀ => by
    have hnu : a₀ ∉ upperBounds C := fun hub => ha₀.2 ⟨hA_sub ha₀, hub⟩
    rw [mem_upperBounds] at hnu; push Not at hnu; obtain ⟨c, hcC, hnc⟩ := hnu
    exact ⟨c, ⟨hCM hcC, fun hcB => hno ⟨c, fun _ hx => hcB.2 hx, fun _ hy => hy hcC⟩⟩,
      hM_chain.lt_of_not_ge (hCM hcC) (hA_sub ha₀) hnc⟩
  have hB_no_min : ∀ b₀ ∈ B, ∃ b ∈ B, b < b₀ := fun b₀ hb₀ => by
    by_contra hmin; push Not at hmin
    have hex_u : ∃ u ∈ upperBounds C, ¬ b₀ ≤ u := by
      by_contra hall; push Not at hall; exact hno ⟨b₀, hb₀.2, fun _ hy => hall _ hy⟩
    obtain ⟨u, hu_ub, hnbu⟩ := hex_u
    let u' : L := b₀ ⊓ u
    have hu'_lt : u' < b₀ := lt_of_le_of_ne inf_le_left (fun heq => hnbu (heq ▸ inf_le_right))
    have hu'_ub : u' ∈ upperBounds C := fun _ hc => le_inf (hb₀.2 hc) (hu_ub hc)
    have hu'_comp : ∀ m ∈ M, u' ≤ m ∨ m ≤ u' := fun m hm => by
      by_cases hmB : m ∈ B
      · exact Or.inl (hu'_lt.le.trans (hM_chain.le_of_not_gt hm (hB_sub hb₀) (hmin m hmB)))
      · have hnu : m ∉ upperBounds C := fun hub => hmB ⟨hm, hub⟩
        rw [mem_upperBounds] at hnu; push Not at hnu; obtain ⟨c, hcC, hnc⟩ := hnu
        exact Or.inr ((hM_chain.lt_of_not_ge (hCM hcC) hm hnc).le.trans (hu'_ub hcC))
    let fl : Flag L := Flag.ofIsMaxChain M hM
    have hu'_M : u' ∈ M := by
      change u' ∈ (fl : Set L); rw [Flag.mem_coe_iff, Flag.mem_iff_forall_le_or_ge]
      exact fun m hm => hu'_comp m hm
    exact hmin u' ⟨hu'_M, hu'_ub⟩ hu'_lt
  have hA_chain : IsChain (· ≤ ·) A := hM_chain.mono hA_sub
  obtain ⟨W, hWA, hW_wf, hW_cof⟩ := exists_isWF_cofinal_subset_of_isChain hA_chain
  have hW_chain : IsChain (· ≤ ·) W := hA_chain.mono hWA
  let Bdual : Set Lᵒᵈ := OrderDual.toDual '' B
  have hBdual_chain : IsChain (· ≤ ·) Bdual := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ _
    rcases hM_chain.total (hB_sub hb₁) (hB_sub hb₂) with h12 | h21
    · exact Or.inr h12
    · exact Or.inl h21
  obtain ⟨D', hD'B, hD'_wf, hD'_cof⟩ := exists_isWF_cofinal_subset_of_isChain hBdual_chain
  have hD'_chain : IsChain (· ≤ ·) D' := hBdual_chain.mono hD'B
  let D : Set L := OrderDual.ofDual '' D'
  have hDB : D ⊆ B := fun _ ⟨_, hd', hdd⟩ => by
    rcases hD'B hd' with ⟨b, hb, hbd⟩; exact hdd ▸ (congrArg OrderDual.ofDual hbd ▸ hb)
  have hD_coinit : ∀ b ∈ B, ∃ d ∈ D, d ≤ b := fun b hb =>
    let ⟨d', hd', hbd'⟩ := hD'_cof (OrderDual.toDual b) ⟨b, hb, rfl⟩
    ⟨OrderDual.ofDual d', ⟨d', hd', rfl⟩, hbd'⟩
  have hno_sep : ∀ x : L, ¬ (x ∈ upperBounds W ∧ x ∈ lowerBounds D) := fun x ⟨hxW, hxD⟩ => by
    have hx_comp : ∀ m ∈ M, x ≤ m ∨ m ≤ x := fun m hm => by
      by_cases hmB : m ∈ B
      · obtain ⟨d, hd, hdm⟩ := hD_coinit m hmB; exact Or.inl ((hxD hd).trans hdm)
      · obtain ⟨w, hw, hmw⟩ := hW_cof m ⟨hm, hmB⟩; exact Or.inr (hmw.trans (hxW hw))
    let fl : Flag L := Flag.ofIsMaxChain M hM
    have hxM : x ∈ M := by
      change x ∈ (fl : Set L); rw [Flag.mem_coe_iff, Flag.mem_iff_forall_le_or_ge]
      exact fun m hm => hx_comp m hm
    by_cases hxB : x ∈ B
    · obtain ⟨b, hb, hbx⟩ := hB_no_min x hxB; obtain ⟨d, hd, hdb⟩ := hD_coinit b hb
      exact not_le_of_gt (lt_of_le_of_lt hdb hbx) (hxD hd)
    · obtain ⟨a, ha, hxa⟩ := hA_no_max x ⟨hxM, hxB⟩; obtain ⟨w, hw, haw⟩ := hW_cof a ha
      exact not_le_of_gt (lt_of_lt_of_le hxa haw) (hxW hw)
  classical
  let SW : L → Set L := fun x => { w ∈ W | ¬ w ≤ x }
  let SD : L → Set L := fun x => { d ∈ D | ¬ x ≤ d }
  have hSW_wf : ∀ x, (SW x).IsWF := fun x => hW_wf.mono (fun _ hw => hw.1)
  have hSW_ne : ∀ x, x ∉ upperBounds W → (SW x).Nonempty := fun x hx => by
    rw [mem_upperBounds] at hx; push Not at hx; exact hx
  have hSD_wf : ∀ x, (OrderDual.toDual '' SD x).IsWF := fun x =>
    hD'_wf.mono (fun _ ⟨_, ⟨⟨_, hd'D', rfl⟩, _⟩, rfl⟩ => hd'D')
  have hSD_ne : ∀ x, x ∈ upperBounds W → (OrderDual.toDual '' SD x).Nonempty := fun x hxW => by
    have hxD : x ∉ lowerBounds D := fun h => hno_sep x ⟨hxW, h⟩
    rw [mem_lowerBounds] at hxD; push Not at hxD
    obtain ⟨d, hdD, hnd⟩ := hxD; exact ⟨OrderDual.toDual d, ⟨d, ⟨hdD, hnd⟩, rfl⟩⟩
  let f : L → L := fun x =>
    if hx : x ∈ upperBounds W then OrderDual.ofDual ((hSD_wf x).min (hSD_ne x hx))
    else (hSW_wf x).min (hSW_ne x hx)
  have hf_mem_W : ∀ x, x ∉ upperBounds W → f x ∈ SW x := fun x hx => by
    dsimp only [f]; split_ifs; exact (hSW_wf x).min_mem (hSW_ne x hx)
  have hf_mem_D : ∀ x, x ∈ upperBounds W → f x ∈ SD x := fun x hx => by
    dsimp only [f]; split_ifs
    rcases (hSD_wf x).min_mem (hSD_ne x hx) with ⟨d, hd, hdeq⟩
    have : OrderDual.ofDual ((hSD_wf x).min (hSD_ne x hx)) = d :=
      congrArg OrderDual.ofDual hdeq.symm
    simpa [this] using hd
  have hf_mono : Monotone f := fun x y hxy => by
    by_cases hx : x ∈ upperBounds W
    · have hy : y ∈ upperBounds W := upperBounds_mono_mem hxy hx
      have hSD_sub : OrderDual.toDual '' SD x ⊆ OrderDual.toDual '' SD y :=
        fun _ ⟨d, hd, hdeq⟩ => ⟨d, ⟨hd.1, fun hyfx => hd.2 (hxy.trans hyfx)⟩, hdeq⟩
      have hnlt := Set.IsWF.min_of_subset_not_lt_min (hs := hSD_wf x) (hsn := hSD_ne x hx)
        (ht := hSD_wf y) (htn := hSD_ne y hy) hSD_sub
      have hxD' : (hSD_wf x).min (hSD_ne x hx) ∈ D' := by
        rcases (hSD_wf x).min_mem (hSD_ne x hx) with ⟨_, ⟨⟨_, hd'D', rfl⟩, _⟩, hdeq⟩
        exact hdeq ▸ hd'D'
      have hyD' : (hSD_wf y).min (hSD_ne y hy) ∈ D' := by
        rcases (hSD_wf y).min_mem (hSD_ne y hy) with ⟨_, ⟨⟨_, hd'D', rfl⟩, _⟩, hdeq⟩
        exact hdeq ▸ hd'D'
      dsimp only [f]; split_ifs; exact hD'_chain.le_of_not_gt hxD' hyD' hnlt
    · by_cases hy : y ∈ upperBounds W
      · exact (hAB_lt (f x) (hWA (hf_mem_W x hx).1) (f y) (hDB (hf_mem_D y hy).1)).le
      · have hSW_sub : SW y ⊆ SW x := fun _ hw => ⟨hw.1, fun hwx => hw.2 (hwx.trans hxy)⟩
        have hnlt := Set.IsWF.min_of_subset_not_lt_min (hs := hSW_wf y) (hsn := hSW_ne y hy)
          (ht := hSW_wf x) (htn := hSW_ne x hx) hSW_sub
        dsimp only [f]; split_ifs; exact hW_chain.le_of_not_gt
          ((hSW_wf y).min_mem (hSW_ne y hy)).1 ((hSW_wf x).min_mem (hSW_ne x hx)).1 hnlt
  obtain ⟨x₀, hx₀⟩ := hfix ⟨f, hf_mono⟩
  by_cases hx : x₀ ∈ upperBounds W
  · exact (hf_mem_D x₀ hx).2 (le_of_eq hx₀.symm)
  · exact (hf_mem_W x₀ hx).2 (le_of_eq hx₀)

/-- **Anne C. Davis's Converse to Knaster–Tarski (1955)**: a lattice `L` is complete if and
only if every monotone self-map `f : L →o L` possesses a fixed point. -/
theorem davisTheorem_fixedPointProp_iff_complete (L : Type u) [Lattice L] :
    (∀ f : L →o L, ∃ x : L, Function.IsFixedPt f x) ↔ IsCompleteLattice L := by
  refine ⟨fun hfix => ?_, fun hcomp f => ?_⟩
  · rw [isCompleteLattice_iff_forall_exists_isLUB]
    exact forall_exists_isLUB_of_chainComplete (chain_exists_isLUB_of_fixedPointProp hfix)
  · have hsup := (isCompleteLattice_iff_forall_exists_isLUB L).mp hcomp
    let cl : CompleteLattice L := @completeLatticeOfSup L inferInstance
      ⟨fun s => Classical.choose (hsup s)⟩ (fun s => Classical.choose_spec (hsup s))
    exact ⟨@OrderHom.lfp L cl f, @OrderHom.isFixedPt_lfp L cl f⟩

/-- Construct a `CompleteLattice L` extending a given lattice `L` from the fixed-point
property via Davis's theorem and `completeLatticeOfSup`. -/
@[instance_reducible]
noncomputable def completeLatticeOfFixedPointProp (L : Type u) [Lattice L]
    (h : ∀ f : L →o L, ∃ x : L, Function.IsFixedPt f x) : CompleteLattice L :=
  let hsup := (isCompleteLattice_iff_forall_exists_isLUB L).mp
    ((davisTheorem_fixedPointProp_iff_complete L).mp h)
  let cl : CompleteLattice L := @completeLatticeOfSup L inferInstance
    ⟨fun s => Classical.choose (hsup s)⟩ (fun s => Classical.choose_spec (hsup s))
  { ‹Lattice L› with
    toSupSet := cl.toSupSet, isLUB_sSup := cl.isLUB_sSup, toInfSet := cl.toInfSet,
    isGLB_sInf := cl.isGLB_sInf, toTop := cl.toTop, le_top := cl.le_top,
    toBot := cl.toBot, bot_le := cl.bot_le }

/-- The finite linear order `Fin 3` satisfies `IsCompleteLattice`. -/
theorem isCompleteLattice_fin_three : IsCompleteLattice (Fin 3) :=
  isCompleteLattice_of_completeLattice (Fin 3)

/-- Every monotone self-map on `Fin 3` has a fixed point. -/
theorem fixedPointProp_fin_three : ∀ f : Fin 3 →o Fin 3, ∃ x : Fin 3, Function.IsFixedPt f x :=
  (davisTheorem_fixedPointProp_iff_complete (Fin 3)).mpr isCompleteLattice_fin_three

/-- `ℕ` admits a fixed-point-free monotone self-map (namely `Nat.succ`). -/
theorem not_fixedPointProp_nat : ¬ ∀ f : ℕ →o ℕ, ∃ x : ℕ, Function.IsFixedPt f x := fun h =>
  let ⟨n, hn⟩ := h ⟨Nat.succ, fun _ _ hab => Nat.succ_le_succ hab⟩
  Nat.succ_ne_self n hn

/-- `ℕ` is not a complete lattice (via Davis's theorem). -/
theorem not_isCompleteLattice_nat : ¬ IsCompleteLattice ℕ := by
  rw [← davisTheorem_fixedPointProp_iff_complete]; exact not_fixedPointProp_nat

/-! ## Section 2: Bekić's Simultaneous Fixed-Point Theorem -/

section Bekic

variable {α : Type u} {β : Type v}

/-- Fix the first coordinate `x : α` of a monotone map `G : α × β →o β`. -/
def bekicParamSnd [Preorder α] [Preorder β] (G : α × β →o β) (x : α) : β →o β where
  toFun y := G (x, y)
  monotone' _ _ hy := G.mono ⟨le_rfl, hy⟩

/-- Evaluation of the second-coordinate slice `bekicParamSnd G x` at `y`. -/
@[simp]
theorem bekicParamSnd_apply [Preorder α] [Preorder β] (G : α × β →o β) (x : α) (y : β) :
    bekicParamSnd G x y = G (x, y) := by unfold bekicParamSnd; rfl

/-- Parameterized inner least fixed point in the second coordinate: `x ↦ μ y. G (x, y)`. -/
def bekicInnerSndLfp [Preorder α] [CompleteLattice β] (G : α × β →o β) : α →o β where
  toFun x := (bekicParamSnd G x).lfp
  monotone' _ _ hx := OrderHom.lfp.mono (fun _ => G.mono ⟨hx, le_rfl⟩)

/-- Evaluation of `bekicInnerSndLfp G` at `x` as `(bekicParamSnd G x).lfp`. -/
@[simp]
theorem bekicInnerSndLfp_apply [Preorder α] [CompleteLattice β] (G : α × β →o β) (x : α) :
    bekicInnerSndLfp G x = (bekicParamSnd G x).lfp := by unfold bekicInnerSndLfp; rfl

/-- Reduced first-coordinate monotone operator `x ↦ F (x, μ y. G (x, y))`. -/
def bekicReducedFst [Preorder α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) : α →o α where
  toFun x := F (x, bekicInnerSndLfp G x)
  monotone' _ _ hx := F.mono ⟨hx, (bekicInnerSndLfp G).mono hx⟩

/-- Evaluation of `bekicReducedFst F G` at `x` as `F (x, bekicInnerSndLfp G x)`. -/
@[simp]
theorem bekicReducedFst_apply [Preorder α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) (x : α) :
    bekicReducedFst F G x = F (x, bekicInnerSndLfp G x) := by unfold bekicReducedFst; rfl

/-- **Bekić's Simultaneous Least Fixed-Point Theorem**: `(F.prod G).lfp` decomposes into
`x₀ = μ x. F (x, μ y. G (x, y))` and `y₀ = μ y. G (x₀, y)`. -/
theorem bekicLemma_simultaneousLeastFixedPoint [CompleteLattice α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) :
    (OrderHom.prod F G).lfp =
      ((bekicReducedFst F G).lfp, bekicInnerSndLfp G (bekicReducedFst F G).lfp) := by
  set x₀ := (bekicReducedFst F G).lfp; set y₀ := bekicInnerSndLfp G x₀
  apply le_antisymm
  · refine OrderHom.lfp_le _ ⟨(bekicReducedFst F G).map_lfp.le, ?_⟩
    change bekicParamSnd G x₀ (bekicParamSnd G x₀).lfp ≤ y₀
    exact (bekicParamSnd G x₀).map_lfp.le
  · rcases h : (OrderHom.prod F G).lfp with ⟨p, q⟩
    have hpq : (F (p, q), G (p, q)) = (p, q) := by simpa [h] using (OrderHom.prod F G).map_lfp
    have hy : bekicInnerSndLfp G p ≤ q := by
      rw [bekicInnerSndLfp_apply]; exact (bekicParamSnd G p).lfp_le (congrArg Prod.snd hpq).le
    have hx : x₀ ≤ p := (bekicReducedFst F G).lfp_le (by
      rw [bekicReducedFst_apply]
      exact (F.mono (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)).trans_eq (congrArg Prod.fst hpq))
    exact ⟨hx, ((bekicInnerSndLfp G).mono hx).trans hy⟩

/-- Fix the second coordinate `y : β` of a monotone map `F : α × β →o α`. -/
def bekicParamFst [Preorder α] [Preorder β] (F : α × β →o α) (y : β) : α →o α where
  toFun x := F (x, y)
  monotone' _ _ hx := F.mono ⟨hx, le_rfl⟩

/-- Evaluation of the first-coordinate slice `bekicParamFst F y` at `x`. -/
@[simp]
theorem bekicParamFst_apply [Preorder α] [Preorder β] (F : α × β →o α) (y : β) (x : α) :
    bekicParamFst F y x = F (x, y) := by unfold bekicParamFst; rfl

/-- Parameterized inner least fixed point in the first coordinate: `y ↦ μ x. F (x, y)`. -/
def bekicInnerFstLfp [CompleteLattice α] [Preorder β] (F : α × β →o α) : β →o α where
  toFun y := (bekicParamFst F y).lfp
  monotone' _ _ hy := OrderHom.lfp.mono (fun _ => F.mono ⟨le_rfl, hy⟩)

/-- Evaluation of `bekicInnerFstLfp F` at `y` as `(bekicParamFst F y).lfp`. -/
@[simp]
theorem bekicInnerFstLfp_apply [CompleteLattice α] [Preorder β] (F : α × β →o α) (y : β) :
    bekicInnerFstLfp F y = (bekicParamFst F y).lfp := by unfold bekicInnerFstLfp; rfl

/-- Reduced second-coordinate monotone operator `y ↦ G (μ x. F (x, y), y)`. -/
def bekicReducedSnd [CompleteLattice α] [Preorder β]
    (F : α × β →o α) (G : α × β →o β) : β →o β where
  toFun y := G (bekicInnerFstLfp F y, y)
  monotone' _ _ hy := G.mono ⟨(bekicInnerFstLfp F).mono hy, hy⟩

/-- Evaluation of `bekicReducedSnd F G` at `y` as `G (bekicInnerFstLfp F y, y)`. -/
@[simp]
theorem bekicReducedSnd_apply [CompleteLattice α] [Preorder β]
    (F : α × β →o α) (G : α × β →o β) (y : β) :
    bekicReducedSnd F G y = G (bekicInnerFstLfp F y, y) := by unfold bekicReducedSnd; rfl

/-- Symmetric first-coordinate reduction of Bekić's simultaneous least fixed-point theorem. -/
theorem bekicLemma_simultaneousLeastFixedPoint_symm [CompleteLattice α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) :
    (OrderHom.prod F G).lfp =
      (bekicInnerFstLfp F (bekicReducedSnd F G).lfp, (bekicReducedSnd F G).lfp) := by
  set y₀ := (bekicReducedSnd F G).lfp; set x₀ := bekicInnerFstLfp F y₀
  apply le_antisymm
  · refine OrderHom.lfp_le _ ⟨?_, (bekicReducedSnd F G).map_lfp.le⟩
    change bekicParamFst F y₀ (bekicParamFst F y₀).lfp ≤ x₀
    exact (bekicParamFst F y₀).map_lfp.le
  · rcases h : (OrderHom.prod F G).lfp with ⟨p, q⟩
    have hpq : (F (p, q), G (p, q)) = (p, q) := by simpa [h] using (OrderHom.prod F G).map_lfp
    have hx : bekicInnerFstLfp F q ≤ p := by
      rw [bekicInnerFstLfp_apply]; exact (bekicParamFst F q).lfp_le (congrArg Prod.fst hpq).le
    have hy : y₀ ≤ q := (bekicReducedSnd F G).lfp_le (by
      rw [bekicReducedSnd_apply]
      exact (G.mono (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)).trans_eq (congrArg Prod.snd hpq))
    exact ⟨((bekicInnerFstLfp F).mono hy).trans hx, hy⟩

/-- Parameterized inner greatest fixed point in the second coordinate: `x ↦ ν y. G (x, y)`. -/
def bekicInnerSndGfp [Preorder α] [CompleteLattice β] (G : α × β →o β) : α →o β where
  toFun x := (bekicParamSnd G x).gfp
  monotone' _ _ hx := OrderHom.gfp.mono (fun _ => G.mono ⟨hx, le_rfl⟩)

/-- Evaluation of `bekicInnerSndGfp G` at `x` as `(bekicParamSnd G x).gfp`. -/
@[simp]
theorem bekicInnerSndGfp_apply [Preorder α] [CompleteLattice β] (G : α × β →o β) (x : α) :
    bekicInnerSndGfp G x = (bekicParamSnd G x).gfp := by unfold bekicInnerSndGfp; rfl

/-- Reduced first-coordinate monotone operator for `gfp`: `x ↦ F (x, ν y. G (x, y))`. -/
def bekicReducedFstGfp [Preorder α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) : α →o α where
  toFun x := F (x, bekicInnerSndGfp G x)
  monotone' _ _ hx := F.mono ⟨hx, (bekicInnerSndGfp G).mono hx⟩

/-- Evaluation of `bekicReducedFstGfp F G` at `x` as `F (x, bekicInnerSndGfp G x)`. -/
@[simp]
theorem bekicReducedFstGfp_apply [Preorder α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) (x : α) :
    bekicReducedFstGfp F G x = F (x, bekicInnerSndGfp G x) := by unfold bekicReducedFstGfp; rfl

/-- Dual **Bekić's Simultaneous Greatest Fixed-Point Theorem**. -/
theorem bekicLemma_simultaneousGreatestFixedPoint [CompleteLattice α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) :
    (OrderHom.prod F G).gfp =
      ((bekicReducedFstGfp F G).gfp, bekicInnerSndGfp G (bekicReducedFstGfp F G).gfp) := by
  set x₀ := (bekicReducedFstGfp F G).gfp; set y₀ := bekicInnerSndGfp G x₀
  apply le_antisymm
  · rcases h : (OrderHom.prod F G).gfp with ⟨p, q⟩
    have hpq : (F (p, q), G (p, q)) = (p, q) := by simpa [h] using (OrderHom.prod F G).map_gfp
    have hy : q ≤ bekicInnerSndGfp G p := by
      rw [bekicInnerSndGfp_apply]; exact (bekicParamSnd G p).le_gfp (congrArg Prod.snd hpq).symm.le
    have hx : p ≤ x₀ := (bekicReducedFstGfp F G).le_gfp (by
      rw [bekicReducedFstGfp_apply]
      exact (congrArg Prod.fst hpq).symm.le.trans (F.mono (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)))
    exact ⟨hx, hy.trans ((bekicInnerSndGfp G).mono hx)⟩
  · refine OrderHom.le_gfp _ ⟨(bekicReducedFstGfp F G).map_gfp.symm.le, ?_⟩
    change y₀ ≤ bekicParamSnd G x₀ (bekicParamSnd G x₀).gfp
    exact (bekicParamSnd G x₀).map_gfp.symm.le

/-- Parameterized inner greatest fixed point in the first coordinate: `y ↦ ν x. F (x, y)`. -/
def bekicInnerFstGfp [CompleteLattice α] [Preorder β] (F : α × β →o α) : β →o α where
  toFun y := (bekicParamFst F y).gfp
  monotone' _ _ hy := OrderHom.gfp.mono (fun _ => F.mono ⟨le_rfl, hy⟩)

/-- Evaluation of `bekicInnerFstGfp F` at `y` as `(bekicParamFst F y).gfp`. -/
@[simp]
theorem bekicInnerFstGfp_apply [CompleteLattice α] [Preorder β] (F : α × β →o α) (y : β) :
    bekicInnerFstGfp F y = (bekicParamFst F y).gfp := by unfold bekicInnerFstGfp; rfl

/-- Reduced second-coordinate monotone operator for `gfp`: `y ↦ G (ν x. F (x, y), y)`. -/
def bekicReducedSndGfp [CompleteLattice α] [Preorder β]
    (F : α × β →o α) (G : α × β →o β) : β →o β where
  toFun y := G (bekicInnerFstGfp F y, y)
  monotone' _ _ hy := G.mono ⟨(bekicInnerFstGfp F).mono hy, hy⟩

/-- Evaluation of `bekicReducedSndGfp F G` at `y` as `G (bekicInnerFstGfp F y, y)`. -/
@[simp]
theorem bekicReducedSndGfp_apply [CompleteLattice α] [Preorder β]
    (F : α × β →o α) (G : α × β →o β) (y : β) :
    bekicReducedSndGfp F G y = G (bekicInnerFstGfp F y, y) := by unfold bekicReducedSndGfp; rfl

/-- Symmetric first-coordinate reduction of Bekić's greatest fixed-point theorem. -/
theorem bekicLemma_simultaneousGreatestFixedPoint_symm [CompleteLattice α] [CompleteLattice β]
    (F : α × β →o α) (G : α × β →o β) :
    (OrderHom.prod F G).gfp =
      (bekicInnerFstGfp F (bekicReducedSndGfp F G).gfp, (bekicReducedSndGfp F G).gfp) := by
  set y₀ := (bekicReducedSndGfp F G).gfp; set x₀ := bekicInnerFstGfp F y₀
  apply le_antisymm
  · rcases h : (OrderHom.prod F G).gfp with ⟨p, q⟩
    have hpq : (F (p, q), G (p, q)) = (p, q) := by simpa [h] using (OrderHom.prod F G).map_gfp
    have hx : p ≤ bekicInnerFstGfp F q := by
      rw [bekicInnerFstGfp_apply]; exact (bekicParamFst F q).le_gfp (congrArg Prod.fst hpq).symm.le
    have hy : q ≤ y₀ := (bekicReducedSndGfp F G).le_gfp (by
      rw [bekicReducedSndGfp_apply]
      exact (congrArg Prod.snd hpq).symm.le.trans (G.mono (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)))
    exact ⟨hx.trans ((bekicInnerFstGfp F).mono hy), hy⟩
  · refine OrderHom.le_gfp _ ⟨?_, (bekicReducedSndGfp F G).map_gfp.symm.le⟩
    change x₀ ≤ bekicParamFst F y₀ (bekicParamFst F y₀).gfp
    exact (bekicParamFst F y₀).map_gfp.symm.le

/- Example illustrating Bekić's theorem on `Set Bool × Set Bool`. -/
example :
    let F : Set Bool × Set Bool →o Set Bool :=
      ⟨fun p => insert false p.2, fun _ _ h => Set.insert_subset_insert h.2⟩
    let G : Set Bool × Set Bool →o Set Bool := ⟨fun p => p.1, fun _ _ h => h.1⟩
    (OrderHom.prod F G).lfp = ({false}, {false}) ∧
      (OrderHom.prod F G).gfp = (Set.univ, Set.univ) := by
  intro F G
  refine ⟨le_antisymm ?_ ?_, le_antisymm le_top ?_⟩
  · exact OrderHom.lfp_le _ ⟨Set.insert_subset_iff.mpr ⟨rfl, le_rfl⟩, le_rfl⟩
  · exact OrderHom.le_lfp _ fun ⟨_, _⟩ ⟨ha, hb⟩ =>
      ⟨Set.singleton_subset_iff.mpr (ha (Set.mem_insert false _)),
        (Set.singleton_subset_iff.mpr (ha (Set.mem_insert false _))).trans hb⟩
  · exact OrderHom.le_gfp _ ⟨Set.subset_insert _ _, le_rfl⟩

end Bekic

/-! ## Section 3: Park's Rolling Rule & Plotkin's Strictness Fusion Law -/

section RollingFusion

variable {α : Type u} {β : Type v}

/-- **Park's Rolling Rule** for least fixed points: `f (μ x. g (f x)) = μ y. f (g y)`. -/
theorem parkRollingRule_lfp [CompleteLattice α] [CompleteLattice β]
    (f : α →o β) (g : β →o α) : f (g.comp f).lfp = (f.comp g).lfp :=
  OrderHom.map_lfp_comp f g

/-- **Park's Rolling Rule** for greatest fixed points: `f (ν x. g (f x)) = ν y. f (g y)`. -/
theorem parkRollingRule_gfp [CompleteLattice α] [CompleteLattice β]
    (f : α →o β) (g : β →o α) : f (g.comp f).gfp = (f.comp g).gfp :=
  OrderHom.map_gfp_comp f g

/-- **Plotkin's Strictness Fusion Law** for `lfp`: if `h` preserves `sSup` and
`h.comp f = g.comp h`, then `h f.lfp = g.lfp`. -/
theorem plotkinStrictnessFusion_lfp [CompleteLattice α] [CompleteLattice β]
    (h : α →o β) (f : α →o α) (g : β →o β)
    (hsSup : ∀ s : Set α, h (sSup s) = sSup (h '' s))
    (hcomm : h.comp f = g.comp h) : h f.lfp = g.lfp := by
  apply le_antisymm
  · refine OrderHom.lfp_induction (f := f) (p := fun x => h x ≤ g.lfp) ?_ ?_
    · intro a ha _
      rw [show h (f a) = g (h a) from DFunLike.congr_fun hcomm a]
      exact (g.mono ha).trans_eq g.map_lfp
    · intro s hs; rw [hsSup s]; exact sSup_le fun _ ⟨a, ha, hfa⟩ => hfa ▸ hs a ha
  · exact g.lfp_le
      (by rw [show g (h f.lfp) = h (f f.lfp) from (DFunLike.congr_fun hcomm f.lfp).symm, f.map_lfp])

/-- **Plotkin's Strictness Fusion Law** for `gfp`: if `h` preserves `sInf` and
`h.comp f = g.comp h`, then `h f.gfp = g.gfp`. -/
theorem plotkinStrictnessFusion_gfp [CompleteLattice α] [CompleteLattice β]
    (h : α →o β) (f : α →o α) (g : β →o β)
    (hsInf : ∀ s : Set α, h (sInf s) = sInf (h '' s))
    (hcomm : h.comp f = g.comp h) : h f.gfp = g.gfp := by
  apply le_antisymm
  · exact g.le_gfp
      (by rw [show g (h f.gfp) = h (f f.gfp) from (DFunLike.congr_fun hcomm f.gfp).symm, f.map_gfp])
  · refine OrderHom.gfp_induction (f := f) (p := fun x => g.gfp ≤ h x) ?_ ?_
    · intro a ha _
      rw [show h (f a) = g (h a) from DFunLike.congr_fun hcomm a]
      exact g.map_gfp.symm.le.trans (g.mono ha)
    · intro s hs; rw [hsInf s]; exact le_sInf fun _ ⟨a, ha, hfa⟩ => hfa ▸ hs a ha

/-- Galois-connection corollary of Plotkin's fusion law for lower adjoints. -/
theorem galoisConnectionFusion_lfp [CompleteLattice α] [CompleteLattice β]
    (h : α →o β) (u : β → α) (gc : GaloisConnection h u)
    (f : α →o α) (g : β →o β) (hcomm : h.comp f = g.comp h) : h f.lfp = g.lfp :=
  plotkinStrictnessFusion_lfp h f g (fun _ => gc.l_sSup_eq_sSup_image) hcomm

/-- Galois-connection corollary of Plotkin's dual fusion law for upper adjoints. -/
theorem galoisConnectionFusion_gfp [CompleteLattice α] [CompleteLattice β]
    (l : α → β) (h : β →o α) (gc : GaloisConnection l h)
    (f : β →o β) (g : α →o α) (hcomm : h.comp f = g.comp h) : h f.gfp = g.gfp := by
  refine plotkinStrictnessFusion_gfp h f g (fun s => le_antisymm ?_ ?_) hcomm
  · exact le_sInf fun _ ⟨b, hb, hfb⟩ => hfb ▸ h.mono (sInf_le hb)
  · exact (gc _ _).mp (le_sInf fun b hb => (gc _ _).mpr (sInf_le ⟨b, hb, rfl⟩))

/-- **Park's Rolling Rule and Plotkin's Strictness Fusion Law** packaged cleanly for both
least and greatest fixed points. -/
theorem rollingRule_dinaturalFixedPoint_fusion [CompleteLattice α] [CompleteLattice β]
    (f : α →o β) (g : β →o α) (p : α →o α) (q : β →o β) :
    f (g.comp f).lfp = (f.comp g).lfp ∧
      f (g.comp f).gfp = (f.comp g).gfp ∧
      ((∀ s : Set α, f (sSup s) = sSup (f '' s)) → f.comp p = q.comp f → f p.lfp = q.lfp) ∧
      ((∀ s : Set α, f (sInf s) = sInf (f '' s)) → f.comp p = q.comp f → f p.gfp = q.gfp) :=
  ⟨parkRollingRule_lfp f g, parkRollingRule_gfp f g,
    plotkinStrictnessFusion_lfp f p q, plotkinStrictnessFusion_gfp f p q⟩

/- Example illustrating Plotkin's fusion law by lifting `Bool → Fin 2` to sets. -/
example :
    let e : Bool → Fin 2 := fun b => if b then 1 else 0
    let h : Set Bool →o Set (Fin 2) := ⟨Set.image e, fun _ _ h => Set.image_mono h⟩
    let p : Set Bool →o Set Bool :=
      ⟨fun S => insert false S, fun _ _ h => Set.insert_subset_insert h⟩
    let q : Set (Fin 2) →o Set (Fin 2) :=
      ⟨fun T => insert 0 T, fun _ _ h => Set.insert_subset_insert h⟩
    h p.lfp = q.lfp ∧ h p.gfp = q.gfp := by
  intro e h p q
  have hcomm : h.comp p = q.comp h := DFunLike.ext _ _ fun S => by
    change e '' insert false S = insert 0 (e '' S); rw [Set.image_insert_eq]; rfl
  have hsSup : ∀ s : Set (Set Bool), h (sSup s) = sSup (h '' s) := fun s => by
    change e '' ⋃₀ s = ⋃₀ ((fun S => e '' S) '' s)
    ext x; constructor
    · rintro ⟨b, ⟨S, hS, hb⟩, rfl⟩; exact ⟨e '' S, ⟨S, hS, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, ⟨b, hb, rfl⟩⟩; exact ⟨b, ⟨S, hS, hb⟩, rfl⟩
  have he_inj : Function.Injective e := fun a b hab => by
    cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  have he_surj : Function.Surjective e := by
    rintro ⟨_ | _ | k, hk⟩; exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd hk (by omega)]
  have hsInf : ∀ s : Set (Set Bool), h (sInf s) = sInf (h '' s) := fun s => by
    change e '' ⋂₀ s = ⋂₀ ((fun S => e '' S) '' s)
    ext x; obtain ⟨b, rfl⟩ := he_surj x; constructor
    · rintro ⟨b', hb', hbb'⟩ _ ⟨S, hS, rfl⟩; exact ⟨b', hb' S hS, hbb'⟩
    · intro hmem; refine ⟨b, fun S hS => ?_, rfl⟩
      obtain ⟨b', hb', hbb'⟩ := hmem (e '' S) ⟨S, hS, rfl⟩
      exact he_inj hbb' ▸ hb'
  exact ⟨plotkinStrictnessFusion_lfp h p q hsSup hcomm,
    plotkinStrictnessFusion_gfp h p q hsInf hcomm⟩

end RollingFusion

/-! ## Section 4: Emerson–Jutla / Kozen Alternating `μ/ν` Fixed Points & Stabilization -/

section AlternatingFix

variable {α : Type u}

/-- Inner `ν`-operator `x ↦ ν y. F (x, y)` for `μ x. ν y. F (x, y)`. -/
def alternatingMuNuInner [CompleteLattice α] (F : α × α →o α) : α →o α := bekicInnerSndGfp F

/-- Evaluation of the inner `ν`-operator `alternatingMuNuInner F` at `x`. -/
@[simp]
theorem alternatingMuNuInner_apply [CompleteLattice α] (F : α × α →o α) (x : α) :
    alternatingMuNuInner F x = (bekicParamSnd F x).gfp := by
  unfold alternatingMuNuInner; exact bekicInnerSndGfp_apply F x

/-- Binary alternating fixed point `μ x. ν y. F (x, y)`. -/
def alternatingMuNu [CompleteLattice α] (F : α × α →o α) : α := (alternatingMuNuInner F).lfp

/-- Inner `μ`-operator `y ↦ μ x. F (x, y)` for `ν y. μ x. F (x, y)`. -/
def alternatingNuMuInner [CompleteLattice α] (F : α × α →o α) : α →o α := bekicInnerFstLfp F

/-- Evaluation of the inner `μ`-operator `alternatingNuMuInner F` at `y`. -/
@[simp]
theorem alternatingNuMuInner_apply [CompleteLattice α] (F : α × α →o α) (y : α) :
    alternatingNuMuInner F y = (bekicParamFst F y).lfp := by
  unfold alternatingNuMuInner; exact bekicInnerFstLfp_apply F y

/-- Binary alternating fixed point `ν y. μ x. F (x, y)`. -/
def alternatingNuMu [CompleteLattice α] (F : α × α →o α) : α := (alternatingNuMuInner F).gfp

/-- `alternatingMuNu F` is a diagonal fixed point of `F`. -/
theorem isFixedPt_diag_alternatingMuNu [CompleteLattice α] (F : α × α →o α) :
    F (alternatingMuNu F, alternatingMuNu F) = alternatingMuNu F := by
  set x₀ : α := alternatingMuNu F
  have hx₀ : alternatingMuNuInner F x₀ = x₀ := by
    dsimp only [x₀, alternatingMuNu]
    exact (alternatingMuNuInner F).map_lfp
  calc
    F (x₀, x₀) = bekicParamSnd F x₀ (alternatingMuNuInner F x₀) := by rw [hx₀, bekicParamSnd_apply]
    _ = bekicParamSnd F x₀ (bekicParamSnd F x₀).gfp := by rw [alternatingMuNuInner_apply]
    _ = x₀ := by rw [(bekicParamSnd F x₀).map_gfp, ← alternatingMuNuInner_apply, hx₀]

/-- `alternatingNuMu F` is a diagonal fixed point of `F`. -/
theorem isFixedPt_diag_alternatingNuMu [CompleteLattice α] (F : α × α →o α) :
    F (alternatingNuMu F, alternatingNuMu F) = alternatingNuMu F := by
  set y₀ : α := alternatingNuMu F
  have hy₀ : alternatingNuMuInner F y₀ = y₀ := by
    dsimp only [y₀, alternatingNuMu]
    exact (alternatingNuMuInner F).map_gfp
  calc
    F (y₀, y₀) = bekicParamFst F y₀ (alternatingNuMuInner F y₀) := by rw [hy₀, bekicParamFst_apply]
    _ = bekicParamFst F y₀ (bekicParamFst F y₀).lfp := by rw [alternatingNuMuInner_apply]
    _ = y₀ := by rw [(bekicParamFst F y₀).map_lfp, ← alternatingNuMuInner_apply, hy₀]

/-- Fundamental alternation inequality: `μ x. ν y. F (x, y) ≤ ν y. μ x. F (x, y)`. -/
theorem alternatingMuNu_le_alternatingNuMu [CompleteLattice α] (F : α × α →o α) :
    alternatingMuNu F ≤ alternatingNuMu F := by
  set y₀ := alternatingNuMu F; set z := alternatingMuNuInner F y₀
  have hz_fix : F (y₀, z) = z := by
    rw [show z = (bekicParamSnd F y₀).gfp from alternatingMuNuInner_apply F y₀]
    exact (bekicParamSnd F y₀).map_gfp
  have hy₀_le_z : y₀ ≤ z := by
    have hsup : y₀ ⊔ z ≤ bekicParamSnd F y₀ (y₀ ⊔ z) := sup_le
      ((isFixedPt_diag_alternatingNuMu F).symm.le.trans (F.mono ⟨le_rfl, le_sup_left⟩))
      (hz_fix.symm.le.trans (F.mono ⟨le_rfl, le_sup_right⟩))
    have hle := (bekicParamSnd F y₀).le_gfp hsup
    rw [← alternatingMuNuInner_apply F y₀] at hle; exact le_sup_left.trans hle
  have hy₀_le_inner : y₀ ≤ alternatingNuMuInner F z := by
    have hyfix : y₀ = alternatingNuMuInner F y₀ := by
      dsimp only [y₀, alternatingNuMu]
      exact (alternatingNuMuInner F).map_gfp.symm
    exact hyfix.le.trans ((alternatingNuMuInner F).mono hy₀_le_z)
  have hz_le_inner : z ≤ alternatingNuMuInner F z := calc
    z = F (y₀, z) := hz_fix.symm
    _ ≤ F (alternatingNuMuInner F z, z) := F.mono ⟨hy₀_le_inner, le_rfl⟩
    _ = alternatingNuMuInner F z := by
      rw [alternatingNuMuInner_apply, ← bekicParamFst_apply F z, (bekicParamFst F z).map_lfp]
  have hz_le_y₀ : z ≤ y₀ := by
    dsimp only [y₀, alternatingNuMu]
    exact (alternatingNuMuInner F).le_gfp hz_le_inner
  dsimp only [alternatingMuNu]; exact (alternatingMuNuInner F).lfp_le hz_le_y₀

/- Two-state parity game operator on `Set Bool` with `μ x. ν y. F (x, y) < ν y. μ x. F (x, y)`. -/
private def alternatingParityWitnessOp : Set Bool × Set Bool →o Set Bool where
  toFun p := { b : Bool |
    (b = true ∧ (true ∈ p.1 ∨ false ∈ p.2)) ∨ (b = false ∧ (true ∈ p.1 ∧ false ∈ p.2)) }
  monotone' _ _ hp _ hb := by
    rcases hb with ⟨rfl, ht | hf⟩ | ⟨rfl, ht, hf⟩
    · exact Or.inl ⟨rfl, Or.inl (hp.1 ht)⟩
    · exact Or.inl ⟨rfl, Or.inr (hp.2 hf)⟩
    · exact Or.inr ⟨rfl, hp.1 ht, hp.2 hf⟩

private theorem mem_alternatingParityWitnessOp_iff (X Y : Set Bool) (b : Bool) :
    b ∈ alternatingParityWitnessOp (X, Y) ↔
      (b = true ∧ (true ∈ X ∨ false ∈ Y)) ∨ (b = false ∧ (true ∈ X ∧ false ∈ Y)) := by
  unfold alternatingParityWitnessOp; rfl

/- Strictness of the alternation inequality on `Set Bool`. -/
example :
    alternatingMuNu alternatingParityWitnessOp < alternatingNuMu alternatingParityWitnessOp := by
  have hmu : alternatingMuNu alternatingParityWitnessOp = ∅ := by
    apply le_antisymm _ bot_le; dsimp only [alternatingMuNu]
    refine (alternatingMuNuInner alternatingParityWitnessOp).lfp_le ?_
    change alternatingMuNuInner alternatingParityWitnessOp ∅ ≤ ∅; rw [alternatingMuNuInner_apply]
    refine (bekicParamSnd alternatingParityWitnessOp ∅).gfp_le fun Y hY b hb => ?_
    have hfn : false ∉ Y := fun hf => by
      have hm := hY hf; rw [bekicParamSnd_apply, mem_alternatingParityWitnessOp_iff] at hm
      simp at hm
    have hb' := hY hb; rw [bekicParamSnd_apply, mem_alternatingParityWitnessOp_iff] at hb'
    simp [hfn] at hb'
  have hnu : alternatingNuMu alternatingParityWitnessOp = Set.univ := by
    apply le_antisymm le_top; dsimp only [alternatingNuMu]
    refine (alternatingNuMuInner alternatingParityWitnessOp).le_gfp ?_
    change Set.univ ≤ alternatingNuMuInner alternatingParityWitnessOp Set.univ
    rw [alternatingNuMuInner_apply]
    refine (bekicParamFst alternatingParityWitnessOp Set.univ).le_lfp fun X hX b _ => ?_
    have hX' : ∀ a, a ∈ alternatingParityWitnessOp (X, Set.univ) → a ∈ X :=
      fun a ha => hX (by rw [bekicParamFst_apply]; exact ha)
    have ht : true ∈ X := hX' true (by rw [mem_alternatingParityWitnessOp_iff]; simp)
    have hf : false ∈ X := hX' false (by rw [mem_alternatingParityWitnessOp_iff]; simp [ht])
    cases b <;> assumption
  rw [hmu, hnu]; exact Set.empty_ssubset.mpr Set.univ_nonempty

/-- Restrict a `(d + 1)`-ary monotone operator `Φ` by fixing its head coordinate `x₀ : α`. -/
def alternatingTailPhi [Preorder α] {d : ℕ}
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) (x₀ : α) : (Fin d → α) →o (Fin d → α) where
  toFun xs := Fin.tail (Φ (Fin.cons x₀ xs))
  monotone' _ _ hxs i := Φ.mono (Fin.cases le_rfl (fun j => hxs j)) i.succ

/-- Evaluation of the tail restriction `alternatingTailPhi Φ x₀` at `xs`. -/
@[simp]
theorem alternatingTailPhi_apply [Preorder α] {d : ℕ}
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) (x₀ : α) (xs : Fin d → α) :
    alternatingTailPhi Φ x₀ xs = Fin.tail (Φ (Fin.cons x₀ xs)) := by unfold alternatingTailPhi; rfl

/-- `alternatingTailPhi` as a monotone map `α →o ((Fin d → α) →o (Fin d → α))`. -/
def alternatingTailPhiHom [Preorder α] {d : ℕ}
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) : α →o ((Fin d → α) →o (Fin d → α)) where
  toFun x₀ := alternatingTailPhi Φ x₀
  monotone' _ _ hx₀ _ i := Φ.mono (Fin.cases hx₀ (fun _ => le_rfl)) i.succ

/-- Evaluation of `alternatingTailPhiHom Φ` at `x₀` as `alternatingTailPhi Φ x₀`. -/
@[simp]
theorem alternatingTailPhiHom_apply [Preorder α] {d : ℕ}
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) (x₀ : α) :
    alternatingTailPhiHom Φ x₀ = alternatingTailPhi Φ x₀ := by unfold alternatingTailPhiHom; rfl

/-- Outer one-variable step `x₀ ↦ Φ (Fin.cons x₀ (inner x₀)) 0`. -/
def alternatingOuterStep [CompleteLattice α] {d : ℕ}
    (inner : α →o (Fin d → α)) (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) : α →o α where
  toFun x₀ := Φ (Fin.cons x₀ (inner x₀)) 0
  monotone' _ _ hx₀ := Φ.mono (Fin.cases hx₀ (fun j => inner.mono hx₀ j)) 0

/-- Evaluation of the outer one-variable step `alternatingOuterStep inner Φ` at `x₀`. -/
@[simp]
theorem alternatingOuterStep_apply [CompleteLattice α] {d : ℕ}
    (inner : α →o (Fin d → α)) (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) (x₀ : α) :
    alternatingOuterStep inner Φ x₀ = Φ (Fin.cons x₀ (inner x₀)) 0 := by
  unfold alternatingOuterStep; rfl

/-- `d`-level nested alternating fixed point as a monotone operator in `Φ`. -/
noncomputable def alternatingFixHom [CompleteLattice α] :
    (d : ℕ) → (Fin d → Bool) → ((Fin d → α) →o (Fin d → α)) →o (Fin d → α)
  | 0, _ => ⟨fun _ => Fin.elim0, fun _ _ _ => le_rfl⟩
  | d + 1, pol =>
    let ih := alternatingFixHom d (Fin.tail pol)
    { toFun := fun Φ =>
        let inner := ih.comp (alternatingTailPhiHom Φ); let outer := alternatingOuterStep inner Φ
        let x₀ := cond (pol 0) outer.gfp outer.lfp; Fin.cons x₀ (inner x₀)
      monotone' := fun Φ₁ Φ₂ hΦ => by
        let inner₁ := ih.comp (alternatingTailPhiHom Φ₁)
        let inner₂ := ih.comp (alternatingTailPhiHom Φ₂)
        have hinner : ∀ x, inner₁ x ≤ inner₂ x :=
          fun x => ih.mono (fun xs i => hΦ (Fin.cons x xs) i.succ)
        have houter : alternatingOuterStep inner₁ Φ₁ ≤ alternatingOuterStep inner₂ Φ₂ :=
          fun x => (hΦ (Fin.cons x (inner₁ x)) 0).trans
            (Φ₂.mono (Fin.cases le_rfl (fun j => hinner x j)) 0)
        have hx₀ : cond (pol 0) (alternatingOuterStep inner₁ Φ₁).gfp
              (alternatingOuterStep inner₁ Φ₁).lfp ≤
            cond (pol 0) (alternatingOuterStep inner₂ Φ₂).gfp
              (alternatingOuterStep inner₂ Φ₂).lfp := by
          cases pol 0 <;> [exact OrderHom.lfp.mono houter; exact OrderHom.gfp.mono houter]
        exact Fin.cases hx₀ (fun j => (inner₁.mono hx₀ j).trans (hinner _ j)) }

/-- `d`-level nested alternating fixed point `alternatingFix d pol Φ` on `Fin d → α`. -/
noncomputable def alternatingFix [CompleteLattice α] (d : ℕ) (pol : Fin d → Bool)
    (Φ : (Fin d → α) →o (Fin d → α)) : Fin d → α :=
  alternatingFixHom d pol Φ

/-- Base case of `alternatingFix` at depth `0`: returns the empty tuple `Fin.elim0`. -/
@[simp]
theorem alternatingFix_zero [CompleteLattice α] (pol : Fin 0 → Bool)
    (Φ : (Fin 0 → α) →o (Fin 0 → α)) : alternatingFix 0 pol Φ = Fin.elim0 := by
  unfold alternatingFix alternatingFixHom; rfl

/-- Induced outer 1-D monotone operator at depth `d + 1` for `alternatingFix`. -/
noncomputable def alternatingOuterMap [CompleteLattice α] (d : ℕ) (pol : Fin (d + 1) → Bool)
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) : α →o α :=
  alternatingOuterStep ((alternatingFixHom d (Fin.tail pol)).comp (alternatingTailPhiHom Φ)) Φ

/-- Evaluation of the induced outer operator `alternatingOuterMap d pol Φ` at `x₀`. -/
@[simp]
theorem alternatingOuterMap_apply [CompleteLattice α] (d : ℕ) (pol : Fin (d + 1) → Bool)
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) (x₀ : α) :
    alternatingOuterMap d pol Φ x₀ =
      Φ (Fin.cons x₀ (alternatingFix d (Fin.tail pol) (alternatingTailPhi Φ x₀))) 0 := by
  unfold alternatingOuterMap alternatingOuterStep alternatingFix; rfl

/-- Recursive unfolding of `alternatingFix` at depth `d + 1` via `alternatingOuterMap`. -/
theorem alternatingFix_succ [CompleteLattice α] (d : ℕ) (pol : Fin (d + 1) → Bool)
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) :
    alternatingFix (d + 1) pol Φ =
      Fin.cons (cond (pol 0) (alternatingOuterMap d pol Φ).gfp (alternatingOuterMap d pol Φ).lfp)
        (alternatingFix d (Fin.tail pol) (alternatingTailPhi Φ
          (cond (pol 0) (alternatingOuterMap d pol Φ).gfp (alternatingOuterMap d pol Φ).lfp))) := by
  conv_lhs => unfold alternatingFix alternatingFixHom
  unfold alternatingOuterMap alternatingFix; rfl

/-- `alternatingFix` is monotone in the operator `Φ`. -/
theorem alternatingFix_mono_op [CompleteLattice α] (d : ℕ) (pol : Fin d → Bool)
    {Φ₁ Φ₂ : (Fin d → α) →o (Fin d → α)} (hΦ : Φ₁ ≤ Φ₂) :
    alternatingFix d pol Φ₁ ≤ alternatingFix d pol Φ₂ :=
  (alternatingFixHom d pol).mono hΦ

/-- `alternatingFix` is monotone in the polarity assignment (`false ≤ true`, i.e., `μ ≤ ν`). -/
theorem alternatingFix_mono_pol [CompleteLattice α] (d : ℕ) :
    ∀ {pol₁ pol₂ : Fin d → Bool}, pol₁ ≤ pol₂ →
      ∀ (Φ : (Fin d → α) →o (Fin d → α)), alternatingFix d pol₁ Φ ≤ alternatingFix d pol₂ Φ := by
  induction d with
  | zero => intro _ _ _ _; simp
  | succ d ih =>
    intro pol₁ pol₂ hpol Φ
    have hinner : ∀ x, alternatingFix d (Fin.tail pol₁) (alternatingTailPhi Φ x) ≤
        alternatingFix d (Fin.tail pol₂) (alternatingTailPhi Φ x) :=
      fun x => ih (fun j => hpol j.succ) (alternatingTailPhi Φ x)
    have houter : alternatingOuterMap d pol₁ Φ ≤ alternatingOuterMap d pol₂ Φ := fun x => by
      rw [alternatingOuterMap_apply, alternatingOuterMap_apply]
      exact Φ.mono (Fin.cases le_rfl (fun j => hinner x j)) 0
    have hx₀ :
        cond (pol₁ 0) (alternatingOuterMap d pol₁ Φ).gfp (alternatingOuterMap d pol₁ Φ).lfp ≤
        cond (pol₂ 0) (alternatingOuterMap d pol₂ Φ).gfp (alternatingOuterMap d pol₂ Φ).lfp := by
      cases h1 : pol₁ 0 <;> cases h2 : pol₂ 0
      · exact OrderHom.lfp.mono houter
      · exact (OrderHom.lfp.mono houter).trans (alternatingOuterMap d pol₂ Φ).lfp_le_gfp
      · exact absurd (h1 ▸ h2 ▸ hpol 0) (by decide : ¬ (true : Bool) ≤ false)
      · exact OrderHom.gfp.mono houter
    rw [alternatingFix_succ, alternatingFix_succ]
    refine Fin.cases hx₀ fun j =>
      ((alternatingFixHom d (Fin.tail pol₁)).mono (alternatingTailPhiHom Φ |>.mono hx₀) j).trans
        (hinner _ j)

/-- Every nested alternating fixed point `alternatingFix d pol Φ` is a fixed point of `Φ`. -/
theorem isFixedPt_alternatingFix [CompleteLattice α] :
    ∀ (d : ℕ) (pol : Fin d → Bool) (Φ : (Fin d → α) →o (Fin d → α)),
      Function.IsFixedPt Φ (alternatingFix d pol Φ) := by
  intro d; induction d with
  | zero => intro _ Φ; ext i; exact i.elim0
  | succ d ih =>
    intro pol Φ; rw [alternatingFix_succ]
    set x₀ := cond (pol 0) (alternatingOuterMap d pol Φ).gfp (alternatingOuterMap d pol Φ).lfp
    have hx₀ :
        Φ (Fin.cons x₀ (alternatingFix d (Fin.tail pol) (alternatingTailPhi Φ x₀))) 0 = x₀ := by
      rw [← alternatingOuterMap_apply d pol Φ x₀]; dsimp only [x₀]
      cases pol 0 <;> simp [OrderHom.map_lfp, OrderHom.map_gfp]
    have htail := ih (Fin.tail pol) (alternatingTailPhi Φ x₀)
    ext i; exact Fin.cases hx₀ (fun j => congrFun htail j) i

/-- Lift a single-variable endomap `f : α →o α` to `Fin 1 → α`. -/
def singleToFinOneHom [Preorder α] (f : α →o α) : (Fin 1 → α) →o (Fin 1 → α) where
  toFun v _ := f (v 0)
  monotone' _ _ hv _ := f.mono (hv 0)

/-- Evaluation of `singleToFinOneHom f` at `v` and index `i` as `f (v 0)`. -/
@[simp]
theorem singleToFinOneHom_apply [Preorder α] (f : α →o α) (v : Fin 1 → α) (i : Fin 1) :
    singleToFinOneHom f v i = f (v 0) := by unfold singleToFinOneHom; rfl

/-- Specialization of `alternatingFix` at `d = 1` with `false` recovers `f.lfp`. -/
theorem alternatingFix_one_false [CompleteLattice α] (f : α →o α) :
    alternatingFix 1 (fun _ => false) (singleToFinOneHom f) 0 = f.lfp := by
  rw [alternatingFix_succ]
  rw [show alternatingOuterMap 0 (fun _ => false) (singleToFinOneHom f) = f by
    ext x; rw [alternatingOuterMap_apply]; rfl]; rfl

/-- Specialization of `alternatingFix` at `d = 1` with `true` recovers `f.gfp`. -/
theorem alternatingFix_one_true [CompleteLattice α] (f : α →o α) :
    alternatingFix 1 (fun _ => true) (singleToFinOneHom f) 0 = f.gfp := by
  rw [alternatingFix_succ]
  rw [show alternatingOuterMap 0 (fun _ => true) (singleToFinOneHom f) = f by
    ext x; rw [alternatingOuterMap_apply]; rfl]; rfl

/-- Lift a pair of binary maps `F G : α × α →o α` to `(Fin 2 → α) →o (Fin 2 → α)`. -/
def pairToFinTwoHom [Preorder α] (F G : α × α →o α) : (Fin 2 → α) →o (Fin 2 → α) where
  toFun v i := if i = 0 then F (v 0, v 1) else G (v 0, v 1)
  monotone' _ _ hv i := by
    dsimp only; split_ifs <;> [exact F.mono ⟨hv 0, hv 1⟩; exact G.mono ⟨hv 0, hv 1⟩]

/-- Zero-coordinate evaluation of the binary pair embedding `pairToFinTwoHom F G`. -/
@[simp]
theorem pairToFinTwoHom_apply_zero [Preorder α] (F G : α × α →o α) (v : Fin 2 → α) :
    pairToFinTwoHom F G v 0 = F (v 0, v 1) := by unfold pairToFinTwoHom; rfl

/-- First-coordinate evaluation of the binary pair embedding `pairToFinTwoHom F G`. -/
@[simp]
theorem pairToFinTwoHom_apply_one [Preorder α] (F G : α × α →o α) (v : Fin 2 → α) :
    pairToFinTwoHom F G v 1 = G (v 0, v 1) := by unfold pairToFinTwoHom; rfl

/-- Specialization of `alternatingFix` at `d = 2` with `false` recovers Bekić's theorem. -/
theorem alternatingFix_two_bekic [CompleteLattice α] (F G : α × α →o α) :
    (alternatingFix 2 (fun _ => false) (pairToFinTwoHom F G) 0,
      alternatingFix 2 (fun _ => false) (pairToFinTwoHom F G) 1) = (OrderHom.prod F G).lfp := by
  rw [bekicLemma_simultaneousLeastFixedPoint F G, alternatingFix_succ]
  have hinner : ∀ x, alternatingFix 1 (Fin.tail fun _ : Fin 2 => false)
      (alternatingTailPhi (pairToFinTwoHom F G) x) 0 = bekicInnerSndLfp G x := fun x => by
    have htail : alternatingTailPhi (pairToFinTwoHom F G) x =
        singleToFinOneHom (bekicParamSnd G x) := by ext v j; rw [Fin.eq_zero j]; rfl
    rw [show (Fin.tail fun _ : Fin 2 => false) = fun _ => false from rfl,
      htail, alternatingFix_one_false, bekicInnerSndLfp_apply]
  rw [show alternatingOuterMap 1 (fun _ : Fin 2 => false) (pairToFinTwoHom F G) =
      bekicReducedFst F G by
    ext x; rw [alternatingOuterMap_apply, pairToFinTwoHom_apply_zero]
    exact congrArg (fun t => F (x, t)) (hinner x)]
  exact Prod.ext rfl (hinner (bekicReducedFst F G).lfp)

/-- Lift `F : α × α →o α` diagonally to `Fin 2 → α`: `v ↦ fun _ => F (v 0, v 1)`. -/
def pairDiagFinTwoHom [Preorder α] (F : α × α →o α) : (Fin 2 → α) →o (Fin 2 → α) :=
  pairToFinTwoHom F F

/-- Lift `F : α × α →o α` with swapped coordinates: `v ↦ fun _ => F (v 1, v 0)`. -/
def pairDiagSwapFinTwoHom [Preorder α] (F : α × α →o α) : (Fin 2 → α) →o (Fin 2 → α) where
  toFun v _ := F (v 1, v 0)
  monotone' _ _ hv _ := F.mono ⟨hv 1, hv 0⟩

/-- Evaluation of `pairDiagSwapFinTwoHom F` at `v` and `i` as `F (v 1, v 0)`. -/
@[simp]
theorem pairDiagSwapFinTwoHom_apply [Preorder α] (F : α × α →o α) (v : Fin 2 → α) (i : Fin 2) :
    pairDiagSwapFinTwoHom F v i = F (v 1, v 0) := by unfold pairDiagSwapFinTwoHom; rfl

/-- Specialization of `alternatingFix` at `d = 2` with `(false, true)` recovers
`alternatingMuNu F`. -/
theorem alternatingFix_two_muNu [CompleteLattice α] (F : α × α →o α) :
    alternatingFix 2 (fun i => if i = 0 then false else true) (pairDiagFinTwoHom F) 0 =
      alternatingMuNu F := by
  rw [alternatingFix_succ]
  have hinner : ∀ x, alternatingFix 1 (Fin.tail fun i : Fin 2 => if i = 0 then false else true)
      (alternatingTailPhi (pairDiagFinTwoHom F) x) 0 = alternatingMuNuInner F x := fun x => by
    rw [show (Fin.tail fun i : Fin 2 => if i = 0 then false else true) = fun _ => true by
      ext j; rw [Fin.eq_zero j]; rfl]
    rw [show alternatingTailPhi (pairDiagFinTwoHom F) x = singleToFinOneHom (bekicParamSnd F x) by
      ext v j; rw [Fin.eq_zero j]; rfl, alternatingFix_one_true, alternatingMuNuInner_apply]
  have houter : alternatingOuterMap 1 (fun i => if i = 0 then false else true)
      (pairDiagFinTwoHom F) = alternatingMuNuInner F := by
    ext x; rw [alternatingOuterMap_apply]
    change F (x, alternatingFix 1 _ (alternatingTailPhi (pairDiagFinTwoHom F) x) 0) = _
    rw [hinner x, alternatingMuNuInner_apply]; exact (bekicParamSnd F x).map_gfp
  rw [Fin.cons_zero, show (if (0 : Fin 2) = 0 then false else true) = false from rfl,
    Bool.cond_false, houter]; rfl

/-- Specialization of `alternatingFix` at `d = 2` with `(true, false)` on
`pairDiagSwapFinTwoHom F` recovers `alternatingNuMu F`. -/
theorem alternatingFix_two_nuMu [CompleteLattice α] (F : α × α →o α) :
    alternatingFix 2 (fun i => if i = 0 then true else false) (pairDiagSwapFinTwoHom F) 0 =
      alternatingNuMu F := by
  rw [alternatingFix_succ]
  have hinner : ∀ y, alternatingFix 1 (Fin.tail fun i : Fin 2 => if i = 0 then true else false)
      (alternatingTailPhi (pairDiagSwapFinTwoHom F) y) 0 = alternatingNuMuInner F y := fun y => by
    rw [show (Fin.tail fun i : Fin 2 => if i = 0 then true else false) = fun _ => false by
      ext j; rw [Fin.eq_zero j]; rfl]
    rw [show alternatingTailPhi (pairDiagSwapFinTwoHom F) y =
      singleToFinOneHom (bekicParamFst F y) by ext v j; rw [Fin.eq_zero j]; rfl,
      alternatingFix_one_false, alternatingNuMuInner_apply]
  have houter : alternatingOuterMap 1 (fun i => if i = 0 then true else false)
      (pairDiagSwapFinTwoHom F) = alternatingNuMuInner F := by
    ext y; rw [alternatingOuterMap_apply]
    change F (alternatingFix 1 _ (alternatingTailPhi (pairDiagSwapFinTwoHom F) y) 0, y) = _
    rw [hinner y, alternatingNuMuInner_apply]; exact (bekicParamFst F y).map_lfp
  rw [Fin.cons_zero, show (if (0 : Fin 2) = 0 then true else false) = true from rfl,
    Bool.cond_true, houter]; rfl

/-- On any finite complete lattice `α`, iterating `f : α →o α` from `⊥` stabilizes at `f.lfp`
for any `n ≥ Fintype.card α`. -/
theorem iterate_eq_lfp_of_card_le [CompleteLattice α] [Fintype α] (f : α →o α)
    {n : ℕ} (hn : Fintype.card α ≤ n) : f^[n] ⊥ = f.lfp := by
  have hstep : ∀ m : ℕ, f^[m] ⊥ ≤ f^[m + 1] ⊥ := Nat.rec bot_le fun m ih => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact f.mono ih
  have hmono : Monotone (fun k : ℕ => f^[k] ⊥) := fun _ _ hab => by
    induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (hstep _)
  have hle : ∀ k : ℕ, f^[k] ⊥ ≤ f.lfp := Nat.rec bot_le fun k ih => by
    rw [Function.iterate_succ_apply']; exact (f.mono ih).trans_eq f.map_lfp
  let N := Fintype.card α
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => f^[k.1] ⊥) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
  have hstab : ∃ k ≤ N, f (f^[k] ⊥) = f^[k] ⊥ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · refine ⟨i.1, Nat.le_of_lt_succ i.2, ?_⟩; rw [← Function.iterate_succ_apply' f i.1 ⊥]
      exact le_antisymm ((hmono hij).trans_eq heq.symm) (hmono (Nat.le_succ i.1))
    · refine ⟨j.1, Nat.le_of_lt_succ j.2, ?_⟩; rw [← Function.iterate_succ_apply' f j.1 ⊥]
      exact le_antisymm ((hmono hji).trans_eq heq) (hmono (Nat.le_succ j.1))
  obtain ⟨k, hkN, hkfix⟩ := hstab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hkN.trans hn)
  have hn_eq : f^[k + m] ⊥ = f^[k] ⊥ := by
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hkfix m]
  exact le_antisymm (hle (k + m)) (f.lfp_le (by rw [hn_eq]; exact hkfix.le))

/-- Exact finite-lattice least fixed-point stabilization: `f^[Fintype.card α] ⊥ = f.lfp`. -/
theorem iterate_card_bot_eq_lfp [CompleteLattice α] [Fintype α] (f : α →o α) :
    f^[Fintype.card α] ⊥ = f.lfp := iterate_eq_lfp_of_card_le f le_rfl

/-- On any finite complete lattice `α`, iterating `f : α →o α` from `⊤` stabilizes at `f.gfp`
for any `n ≥ Fintype.card α`. -/
theorem iterate_eq_gfp_of_card_le [CompleteLattice α] [Fintype α] (f : α →o α)
    {n : ℕ} (hn : Fintype.card α ≤ n) : f^[n] ⊤ = f.gfp := by
  have hdual := iterate_eq_lfp_of_card_le f.dual (by simpa using hn)
  have hiter : ∀ k : ℕ, (f.dual)^[k] (⊥ : αᵒᵈ) = OrderDual.toDual (f^[k] ⊤) :=
    Nat.rec rfl fun k ih => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  rw [hiter n] at hdual; exact congrArg OrderDual.ofDual hdual

/-- Exact finite-lattice greatest fixed-point stabilization: `f^[Fintype.card α] ⊤ = f.gfp`. -/
theorem iterate_card_top_eq_gfp [CompleteLattice α] [Fintype α] (f : α →o α) :
    f^[Fintype.card α] ⊤ = f.gfp := iterate_eq_gfp_of_card_le f le_rfl

/-- `N`-step iteration of a monotone endomap starting at `a : α`, as an `OrderHom`. -/
def iterateHom (N : ℕ) [Preorder α] (a : α) : (α →o α) →o α where
  toFun f := f^[N] a
  monotone' f g hfg := by
    change f^[N] a ≤ g^[N] a; induction N with
    | zero => exact le_rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (f.mono ih).trans (hfg (g^[N] a))

/-- Evaluation of the `N`-step iteration functional `iterateHom N a` at `f`. -/
@[simp]
theorem iterateHom_apply (N : ℕ) [Preorder α] (a : α) (f : α →o α) :
    iterateHom N a f = f^[N] a := by unfold iterateHom; rfl

/-- Bounded finite-iteration unroller of nested alternating fixed points as an `OrderHom`. -/
noncomputable def alternatingIterHom [CompleteLattice α] (N : ℕ) :
    (d : ℕ) → (Fin d → Bool) → ((Fin d → α) →o (Fin d → α)) →o (Fin d → α)
  | 0, _ => ⟨fun _ => Fin.elim0, fun _ _ _ => le_rfl⟩
  | d + 1, pol =>
    let ih := alternatingIterHom N d (Fin.tail pol)
    { toFun := fun Φ =>
        let inner := ih.comp (alternatingTailPhiHom Φ); let outer := alternatingOuterStep inner Φ
        let x₀ := cond (pol 0) (outer^[N] ⊤) (outer^[N] ⊥); Fin.cons x₀ (inner x₀)
      monotone' := fun Φ₁ Φ₂ hΦ => by
        let inner₁ := ih.comp (alternatingTailPhiHom Φ₁)
        let inner₂ := ih.comp (alternatingTailPhiHom Φ₂)
        have hinner : ∀ x, inner₁ x ≤ inner₂ x :=
          fun x => ih.mono (fun xs i => hΦ (Fin.cons x xs) i.succ)
        have houter : alternatingOuterStep inner₁ Φ₁ ≤ alternatingOuterStep inner₂ Φ₂ :=
          fun x => (hΦ (Fin.cons x (inner₁ x)) 0).trans
            (Φ₂.mono (Fin.cases le_rfl (fun j => hinner x j)) 0)
        have hx₀ : cond (pol 0) ((alternatingOuterStep inner₁ Φ₁)^[N] ⊤)
              ((alternatingOuterStep inner₁ Φ₁)^[N] ⊥) ≤
            cond (pol 0) ((alternatingOuterStep inner₂ Φ₂)^[N] ⊤)
              ((alternatingOuterStep inner₂ Φ₂)^[N] ⊥) := by
          cases pol 0 <;>
            [exact (iterateHom N (⊥ : α)).mono houter; exact (iterateHom N (⊤ : α)).mono houter]
        exact Fin.cases hx₀ (fun j => (inner₁.mono hx₀ j).trans (hinner _ j)) }

/-- Bounded finite-iteration unroller of `d`-level alternating fixed points. -/
noncomputable def alternatingIter [CompleteLattice α] (N d : ℕ) (pol : Fin d → Bool)
    (Φ : (Fin d → α) →o (Fin d → α)) : Fin d → α :=
  alternatingIterHom N d pol Φ

/-- Induced outer 1-D monotone operator at depth `d + 1` for `alternatingIter`. -/
noncomputable def alternatingIterOuterMap [CompleteLattice α] (N d : ℕ) (pol : Fin (d + 1) → Bool)
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) : α →o α :=
  alternatingOuterStep ((alternatingIterHom N d (Fin.tail pol)).comp (alternatingTailPhiHom Φ)) Φ

private theorem alternatingIter_succ [CompleteLattice α] (N d : ℕ) (pol : Fin (d + 1) → Bool)
    (Φ : (Fin (d + 1) → α) →o (Fin (d + 1) → α)) :
    alternatingIter N (d + 1) pol Φ =
      Fin.cons (cond (pol 0) ((alternatingIterOuterMap N d pol Φ)^[N] ⊤)
          ((alternatingIterOuterMap N d pol Φ)^[N] ⊥))
        (alternatingIter N d (Fin.tail pol) (alternatingTailPhi Φ
          (cond (pol 0) ((alternatingIterOuterMap N d pol Φ)^[N] ⊤)
            ((alternatingIterOuterMap N d pol Φ)^[N] ⊥)))) := by
  conv_lhs => unfold alternatingIter alternatingIterHom
  unfold alternatingIterOuterMap alternatingIter; rfl

/-- Exact finite unfolding of `alternatingFix` in `N ≥ Fintype.card α` iterations per level. -/
theorem alternatingIter_eq_alternatingFix_of_card_le [CompleteLattice α] [Fintype α]
    {N : ℕ} (hN : Fintype.card α ≤ N) :
    ∀ (d : ℕ) (pol : Fin d → Bool) (Φ : (Fin d → α) →o (Fin d → α)),
      alternatingIter N d pol Φ = alternatingFix d pol Φ := by
  intro d; induction d with
  | zero => intro _ _; ext i; exact i.elim0
  | succ d ih =>
    intro pol Φ; rw [alternatingIter_succ, alternatingFix_succ]
    rw [show alternatingIterOuterMap N d pol Φ = alternatingOuterMap d pol Φ by
      ext x; unfold alternatingIterOuterMap alternatingOuterStep alternatingOuterMap
      change Φ (Fin.cons x (alternatingIter N d (Fin.tail pol) (alternatingTailPhi Φ x))) 0 =
        Φ (Fin.cons x (alternatingFix d (Fin.tail pol) (alternatingTailPhi Φ x))) 0
      rw [ih (Fin.tail pol) (alternatingTailPhi Φ x)]]
    have hx₀ : cond (pol 0) ((alternatingOuterMap d pol Φ)^[N] ⊤)
        ((alternatingOuterMap d pol Φ)^[N] ⊥) =
        cond (pol 0) (alternatingOuterMap d pol Φ).gfp (alternatingOuterMap d pol Φ).lfp := by
      cases pol 0 <;>
        [exact iterate_eq_lfp_of_card_le _ hN; exact iterate_eq_gfp_of_card_le _ hN]
    rw [hx₀, ih]

/-- Exact finite-lattice unfolding of `alternatingFix` in `Fintype.card α` steps per level. -/
theorem alternatingIter_card_eq_alternatingFix [CompleteLattice α] [Fintype α]
    (d : ℕ) (pol : Fin d → Bool) (Φ : (Fin d → α) →o (Fin d → α)) :
    alternatingIter (Fintype.card α) d pol Φ = alternatingFix d pol Φ :=
  alternatingIter_eq_alternatingFix_of_card_le le_rfl d pol Φ

/-- Finite-step iteration operator for binary `μ x. ν y. F (x, y)`. -/
noncomputable def alternatingMuNuIter [CompleteLattice α] (N M : ℕ) (F : α × α →o α) : α :=
  (OrderHom.comp (iterateHom M (⊤ : α))
    ⟨bekicParamSnd F, fun _ _ hx y => by
      rw [bekicParamSnd_apply, bekicParamSnd_apply]; exact F.mono ⟨hx, le_rfl⟩⟩)^[N] ⊥

/-- Exact finite-lattice unfolding of `alternatingMuNu F` in `Fintype.card α` steps. -/
theorem alternatingMuNuIter_card_eq_alternatingMuNu [CompleteLattice α] [Fintype α]
    (F : α × α →o α) :
    alternatingMuNuIter (Fintype.card α) (Fintype.card α) F = alternatingMuNu F := by
  unfold alternatingMuNuIter
  rw [show OrderHom.comp (iterateHom (Fintype.card α) (⊤ : α))
        ⟨bekicParamSnd F, fun _ _ hx y => by
          rw [bekicParamSnd_apply, bekicParamSnd_apply]; exact F.mono ⟨hx, le_rfl⟩⟩ =
      alternatingMuNuInner F by
    ext x; change (bekicParamSnd F x)^[Fintype.card α] ⊤ = alternatingMuNuInner F x
    rw [iterate_card_top_eq_gfp, alternatingMuNuInner_apply]]
  rw [iterate_card_bot_eq_lfp]; rfl

/-- Parity rank (number of alternating `μ/ν` blocks) of a polarity assignment `Fin d → Bool`. -/
def parityRank : (d : ℕ) → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | d + 2, pol => (if pol 0 = pol 1 then 0 else 1) + parityRank (d + 1) (Fin.tail pol)

/-- Base case of `parityRank` at depth `0`: `parityRank 0 pol = 0`. -/
@[simp]
theorem parityRank_zero (pol : Fin 0 → Bool) : parityRank 0 pol = 0 := by unfold parityRank; rfl

/-- Base case of `parityRank` at depth `1`: `parityRank 1 pol = 1`. -/
@[simp]
theorem parityRank_one (pol : Fin 1 → Bool) : parityRank 1 pol = 1 := by unfold parityRank; rfl

/-- Recursive recurrence for `parityRank` at depth `d + 2`. -/
theorem parityRank_succ_succ (d : ℕ) (pol : Fin (d + 2) → Bool) :
    parityRank (d + 2) pol =
      (if pol 0 = pol 1 then 0 else 1) + parityRank (d + 1) (Fin.tail pol) := by
  conv_lhs => unfold parityRank

/-- Positive polarity assignments have `parityRank ≥ 1`. -/
theorem one_le_parityRank_succ (d : ℕ) (pol : Fin (d + 1) → Bool) :
    1 ≤ parityRank (d + 1) pol := by
  induction d with
  | zero => simp
  | succ d ih => rw [parityRank_succ_succ]; exact Nat.le_add_left_of_le (ih (Fin.tail pol))

/-- Parity rank is bounded by nesting depth `d`. -/
theorem parityRank_le : ∀ (d : ℕ) (pol : Fin d → Bool), parityRank d pol ≤ d
  | 0, _ => by simp
  | 1, _ => by simp
  | d + 2, pol => by
    rw [parityRank_succ_succ]; have ih := parityRank_le (d + 1) (Fin.tail pol); split_ifs <;> omega

/-- A nonempty polarity assignment has `parityRank = 1` iff all coordinates are equal. -/
theorem parityRank_eq_one_iff :
    ∀ (d : ℕ) (pol : Fin d → Bool),
      parityRank d pol = 1 ↔ 0 < d ∧ ∀ i j : Fin d, pol i = pol j := by
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    cases d with
    | zero =>
      intro pol
      refine ⟨fun _ => ⟨Nat.zero_lt_succ 0, fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩,
        fun _ => parityRank_one pol⟩
    | succ d =>
      intro pol; rw [parityRank_succ_succ]; have hpos := one_le_parityRank_succ d (Fin.tail pol)
      constructor
      · intro hsum
        have h01 : pol 0 = pol 1 := by
          by_contra hne; rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne)] at hsum; omega
        have htail_one : parityRank (d + 1) (Fin.tail pol) = 1 := by
          rw [ite_eq_left_iff.mpr (fun hne => absurd h01 hne)] at hsum; omega
        have htail := ((ih (Fin.tail pol)).mp htail_one).2
        refine ⟨Nat.zero_lt_succ _, fun i j => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        exacts [rfl, h01.trans (htail 0 j'), (h01.trans (htail 0 i')).symm, htail i' j']
      · rintro ⟨_, hconst⟩; have h01 := hconst 0 1
        have htail := (ih (Fin.tail pol)).mpr ⟨Nat.zero_lt_succ d, fun i j => hconst i.succ j.succ⟩
        rw [ite_eq_left_iff.mpr (fun hne => absurd h01 hne), htail]

/-- Collapse of a pure `μ`-block (`parityRank ≤ 1`, all `false`) to `Φ.lfp`. -/
theorem alternatingFix_const_false [CompleteLattice α] :
    ∀ (d : ℕ) (Φ : (Fin d → α) →o (Fin d → α)),
      alternatingFix d (fun _ => false) Φ = Φ.lfp := by
  intro d; induction d with
  | zero => intro _; ext i; exact i.elim0
  | succ d ih =>
    intro Φ
    refine le_antisymm ?_ (Φ.lfp_le (isFixedPt_alternatingFix (d + 1) _ Φ).le)
    rw [alternatingFix_succ]; set v := Φ.lfp
    have hfix : Φ (Fin.cons (v 0) (Fin.tail v)) = v := by rw [Fin.cons_self_tail]; exact Φ.map_lfp
    have htail : alternatingFix d (fun _ => false) (alternatingTailPhi Φ (v 0)) ≤ Fin.tail v := by
      rw [ih]; exact (alternatingTailPhi Φ (v 0)).lfp_le (fun j => (congrFun hfix j.succ).le)
    have hx₀ : (alternatingOuterMap d (fun _ : Fin (d + 1) => false) Φ).lfp ≤ v 0 :=
      (alternatingOuterMap d (fun _ : Fin (d + 1) => false) Φ).lfp_le (by
        rw [alternatingOuterMap_apply]
        exact (Φ.mono (Fin.cases le_rfl (fun j => htail j)) 0).trans_eq (congrFun hfix 0))
    have hinner := (alternatingFix_mono_op d (fun _ => false)
      ((alternatingTailPhiHom Φ).mono hx₀)).trans htail
    exact Fin.cases hx₀ (fun j => hinner j)

/-- Collapse of a pure `ν`-block (`parityRank ≤ 1`, all `true`) to `Φ.gfp`. -/
theorem alternatingFix_const_true [CompleteLattice α] :
    ∀ (d : ℕ) (Φ : (Fin d → α) →o (Fin d → α)),
      alternatingFix d (fun _ => true) Φ = Φ.gfp := by
  intro d; induction d with
  | zero => intro _; ext i; exact i.elim0
  | succ d ih =>
    intro Φ
    refine le_antisymm (Φ.le_gfp (isFixedPt_alternatingFix (d + 1) _ Φ).symm.le) ?_
    rw [alternatingFix_succ]; set v := Φ.gfp
    have hfix : Φ (Fin.cons (v 0) (Fin.tail v)) = v := by rw [Fin.cons_self_tail]; exact Φ.map_gfp
    have htail : Fin.tail v ≤ alternatingFix d (fun _ => true) (alternatingTailPhi Φ (v 0)) := by
      rw [ih]; exact (alternatingTailPhi Φ (v 0)).le_gfp (fun j => (congrFun hfix j.succ).symm.le)
    have hx₀ : v 0 ≤ (alternatingOuterMap d (fun _ : Fin (d + 1) => true) Φ).gfp :=
      (alternatingOuterMap d (fun _ : Fin (d + 1) => true) Φ).le_gfp (by
        rw [alternatingOuterMap_apply]
        exact (congrFun hfix 0).symm.le.trans (Φ.mono (Fin.cases le_rfl (fun j => htail j)) 0))
    have hinner := htail.trans
      (alternatingFix_mono_op d (fun _ => true) ((alternatingTailPhiHom Φ).mono hx₀))
    exact Fin.cases hx₀ (fun j => hinner j)

/-- Parity-rank-1 stabilization on a finite complete lattice in `(Fintype.card α) ^ d` steps. -/
theorem alternatingFix_eq_iterate_card_of_parityRank_eq_one
    [CompleteLattice α] [Fintype α]
    {d : ℕ} {pol : Fin d → Bool} (hrank : parityRank d pol = 1)
    (i₀ : Fin d) (Φ : (Fin d → α) →o (Fin d → α)) :
    alternatingFix d pol Φ =
      if pol i₀ then Φ^[(Fintype.card α) ^ d] ⊤ else Φ^[(Fintype.card α) ^ d] ⊥ := by
  let _instFin : Fintype (Fin d → α) := Pi.instFintype
  have hle : Fintype.card (Fin d → α) ≤ (Fintype.card α) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hconst := ((parityRank_eq_one_iff d pol).mp hrank).2
  cases hb : pol i₀
  · rw [show pol = fun _ => false from funext fun j => (hconst j i₀).trans hb,
      alternatingFix_const_false, ← iterate_eq_lfp_of_card_le Φ hle]; rfl
  · rw [show pol = fun _ => true from funext fun j => (hconst j i₀).trans hb,
      alternatingFix_const_true, ← iterate_eq_gfp_of_card_le Φ hle]; rfl

/-- **Emerson–Jutla / Kozen Alternating `μ/ν` Finite-Lattice Unfolding, Parity-Rank
Stabilization, and Polarity Monotonicity Theorem**. -/
theorem banachMazur_alternatingMuNu_parityRank
    [CompleteLattice α] [Fintype α]
    (d : ℕ) (pol₁ pol₂ : Fin d → Bool) (hpol : pol₁ ≤ pol₂)
    (Φ : (Fin d → α) →o (Fin d → α)) (F : α × α →o α) :
    alternatingIter (Fintype.card α) d pol₁ Φ = alternatingFix d pol₁ Φ ∧
      Function.IsFixedPt Φ (alternatingFix d pol₁ Φ) ∧
      alternatingFix d pol₁ Φ ≤ alternatingFix d pol₂ Φ ∧
      alternatingMuNuIter (Fintype.card α) (Fintype.card α) F = alternatingMuNu F ∧
      (parityRank d pol₁ = 1 → ∀ i₀ : Fin d,
        alternatingFix d pol₁ Φ =
          if pol₁ i₀ then Φ^[(Fintype.card α) ^ d] ⊤ else Φ^[(Fintype.card α) ^ d] ⊥) :=
  ⟨alternatingIter_card_eq_alternatingFix d pol₁ Φ,
    isFixedPt_alternatingFix d pol₁ Φ,
    alternatingFix_mono_pol d hpol Φ,
    alternatingMuNuIter_card_eq_alternatingMuNu F,
    fun hrank i₀ => alternatingFix_eq_iterate_card_of_parityRank_eq_one hrank i₀ Φ⟩

end AlternatingFix

end PaperLib.Order.FixedPoint.Lattice
