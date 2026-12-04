module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelConstructibleCollapse

/-!
# Ordinal Clubs and $\mathcal{L}_{\in}$-Elementary Self-Embeddings of $L[a]$

Infrastructure for Kunen's iterated elementary embeddings of $L[a]$:
1. **Ordinal clubs (`Descriptive.IsOrdClub`)**: closure points, $< \nu$-sized intersections, and
   unbounded cofinality-$\tau$ points below any regular cardinal $\nu > \tau$.
2. **Formula reindexing and parameter substitution (`reindexBF`, `freeToBoundBF`, `substBoundBF`)**.
3. **$\mathcal{L}_{\in}$-elementary self-embeddings of $L[a]$ (`embOrd`, `embRange`,
   `invCollapseEmb`)**: automatic pointwise fixation of $V_\omega$ and every $S \in L[a]$ with
   $S \subseteq V_\omega$, and uniqueness of the inverse Mostowski collapse embedding.

## Main declarations
* `Descriptive.IsOrdClub`, `Descriptive.isOrdClub_closurePoints`, `Descriptive.isOrdClub_iInter`,
  `Descriptive.exists_cof_eq_of_isOrdClub`.
* `Descriptive.reindexTerm`, `Descriptive.reindexBF`, `Descriptive.freeToBoundTerm`,
  `Descriptive.freeToBoundBF`, `Descriptive.substBoundTerm`, `Descriptive.substBoundBF`.
* `Descriptive.LClass`, `Descriptive.embOrd`, `Descriptive.emb_eq_self_of_mem_vonNeumann_omega0`,
  `Descriptive.emb_eq_self_of_subset_vonNeumann_omega0`, `Descriptive.embRange`,
  `Descriptive.invCollapseEmb`, `Descriptive.invCollapseEmb_unique`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass

namespace Descriptive

section OrdinalClubs

/-- A subset `C ⊆ Iio μ` is a club below `μ` if it is unbounded in `Iio μ` and closed under
limits `< μ`. -/
def IsOrdClub (μ : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  C ⊆ Set.Iio μ ∧
  (∀ α < μ, ∃ β ∈ C, α ≤ β) ∧
  ∀ γ < μ, Order.IsSuccLimit γ → (∀ α < γ, ∃ β ∈ C, α ≤ β ∧ β < γ) → γ ∈ C

lemma IsOrdClub.subset {μ : Ordinal.{u}} {C : Set Ordinal.{u}} (hC : IsOrdClub μ C) :
    C ⊆ Set.Iio μ := hC.1

lemma IsOrdClub.lt_of_mem {μ : Ordinal.{u}} {C : Set Ordinal.{u}} (hC : IsOrdClub μ C)
    {α : Ordinal.{u}} (hα : α ∈ C) : α < μ := hC.1 hα

lemma IsOrdClub.unbounded {μ : Ordinal.{u}} {C : Set Ordinal.{u}} (hC : IsOrdClub μ C)
    {α : Ordinal.{u}} (hα : α < μ) : ∃ β ∈ C, α ≤ β := hC.2.1 α hα

lemma IsOrdClub.closed {μ : Ordinal.{u}} {C : Set Ordinal.{u}} (hC : IsOrdClub μ C)
    {γ : Ordinal.{u}} (hγ : γ < μ) (hlim : Order.IsSuccLimit γ)
    (hunb : ∀ α < γ, ∃ β ∈ C, α ≤ β ∧ β < γ) : γ ∈ C := hC.2.2 γ hγ hlim hunb

@[simp]
lemma isOrdClub_Iio (μ : Ordinal.{u}) : IsOrdClub μ (Set.Iio μ) :=
  ⟨Set.Subset.rfl, fun α hα ↦ ⟨α, hα, le_rfl⟩, fun _ hγ _ _ ↦ hγ⟩

/-- Closure points below `ν.ord` of any function `f : Iio ν.ord → Iio ν.ord` form a club. -/
theorem isOrdClub_closurePoints {ν : Cardinal.{u}} (hν : ν.IsRegular)
    (hν0 : (ℵ₀ : Cardinal.{u}) < ν)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : ∀ δ < ν.ord, f δ < ν.ord) :
    IsOrdClub ν.ord {γ : Ordinal.{u} | γ < ν.ord ∧ ∀ δ < γ, f δ < γ} := by
  have hlimν : Order.IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.aleph0_le
  refine ⟨fun _ h ↦ h.1, fun α hα ↦ ?_, fun γ hγ hlim hunb ↦ ?_⟩
  · let step : {x : Ordinal.{u} // x < ν.ord} → {x : Ordinal.{u} // x < ν.ord} := fun x ↦
      ⟨max (x.1 + 1) (⨆ y : x.1.ToType, f (Ordinal.ToType.toOrd y).1 + 1), by
        refine max_lt (hlimν.succ_lt x.2) ?_
        refine Ordinal.iSup_lt_of_lt_cof ?_ fun y ↦ ?_
        · rw [hν.cof_ord, Cardinal.mk_toType]
          exact Cardinal.lt_ord.mp x.2
        · exact hlimν.succ_lt (hf _ ((Ordinal.ToType.toOrd y).2.trans x.2))⟩
    let g : ℕ → {x : Ordinal.{u} // x < ν.ord} := fun n ↦ Nat.rec ⟨α, hα⟩ (fun _ y ↦ step y) n
    let β : Ordinal.{u} := ⨆ n : ULift.{u} ℕ, (g n.down).1
    have hβlt : β < ν.ord := by
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun n ↦ (g n.down).2
      rw [hν.cof_ord, Cardinal.mk_uLift, Cardinal.mk_denumerable]
      simpa using hν0
    have hbdd : BddAbove (Set.range fun n : ULift.{u} ℕ ↦ (g n.down).1) :=
      Ordinal.bddAbove_iff_small.mpr (small_range _)
    refine ⟨β, ⟨hβlt, fun δ hδ ↦ ?_⟩, ?_⟩
    · have hex : ∃ n : ℕ, δ < (g n).1 := by
        by_contra hnot
        push Not at hnot
        exact not_le_of_gt hδ (ciSup_le fun n ↦ hnot n.down)
      obtain ⟨n, hn⟩ := hex
      let y : (g n).1.ToType := Ordinal.ToType.mk ⟨δ, hn⟩
      have h1 : f δ < f (Ordinal.ToType.toOrd y).1 + 1 := by
        have hy : (Ordinal.ToType.toOrd y).1 = δ := by simp [y]
        rw [hy]; exact lt_add_one _
      have h2 : f (Ordinal.ToType.toOrd y).1 + 1 ≤ (g (n + 1)).1 := by
        change f (Ordinal.ToType.toOrd y).1 + 1 ≤
          max ((g n).1 + 1) (⨆ z : (g n).1.ToType, f (Ordinal.ToType.toOrd z).1 + 1)
        exact le_trans (le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range _)) y)
          (le_max_right _ _)
      have h3 : (g (n + 1)).1 ≤ β := le_ciSup hbdd (ULift.up (n + 1))
      exact h1.trans_le (h2.trans h3)
    · exact le_ciSup hbdd (ULift.up 0)
  · refine ⟨hγ, fun δ hδ ↦ ?_⟩
    obtain ⟨β, hβ, hle, hlt⟩ := hunb (δ + 1) (hlim.succ_lt hδ)
    exact (hβ.2 δ ((lt_add_one δ).trans_le hle)).trans hlt

/-- Intersection of fewer than `ν` clubs below `ν.ord` is a club. -/
theorem isOrdClub_iInter {ν : Cardinal.{u}} (hν : ν.IsRegular) (hν0 : (ℵ₀ : Cardinal.{u}) < ν)
    {ι : Type u} [Nonempty ι] (hι : #ι < ν) (C : ι → Set Ordinal.{u})
    (hC : ∀ i, IsOrdClub ν.ord (C i)) :
    IsOrdClub ν.ord (⋂ i, C i) := by
  have hlimν : Order.IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.aleph0_le
  refine ⟨fun x hx ↦ (hC (Classical.arbitrary ι)).subset (Set.mem_iInter.mp hx _),
    fun α hα ↦ ?_, fun γ hγ hlim hunb ↦ ?_⟩
  · let pick (x : {z : Ordinal.{u} // z < ν.ord}) (i : ι) : Ordinal.{u} :=
      Classical.choose ((hC i).unbounded (hlimν.succ_lt x.2))
    have hpick_mem (x : {z : Ordinal.{u} // z < ν.ord}) (i : ι) : pick x i ∈ C i :=
      (Classical.choose_spec ((hC i).unbounded (hlimν.succ_lt x.2))).1
    have hpick_le (x : {z : Ordinal.{u} // z < ν.ord}) (i : ι) : x.1 + 1 ≤ pick x i :=
      (Classical.choose_spec ((hC i).unbounded (hlimν.succ_lt x.2))).2
    let step : {z : Ordinal.{u} // z < ν.ord} → {z : Ordinal.{u} // z < ν.ord} := fun x ↦
      ⟨⨆ i : ι, pick x i + 1, by
        refine Ordinal.iSup_lt_of_lt_cof (hν.cof_ord.symm ▸ hι) fun i ↦ ?_
        exact hlimν.succ_lt ((hC i).lt_of_mem (hpick_mem x i))⟩
    let g : ℕ → {z : Ordinal.{u} // z < ν.ord} := fun n ↦ Nat.rec ⟨α, hα⟩ (fun _ y ↦ step y) n
    have hlt_step (n : ℕ) : (g n).1 < (g (n + 1)).1 := by
      let i0 : ι := Classical.arbitrary ι
      have h1 : (g n).1 < pick (g n) i0 + 1 :=
        (lt_add_one _).trans_le ((hpick_le (g n) i0).trans (lt_add_one _).le)
      exact h1.trans_le (le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range _)) i0)
    let β : Ordinal.{u} := ⨆ n : ULift.{u} ℕ, (g n.down).1
    have hbdd : BddAbove (Set.range fun n : ULift.{u} ℕ ↦ (g n.down).1) :=
      Ordinal.bddAbove_iff_small.mpr (small_range _)
    have hβlt : β < ν.ord := by
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun n ↦ (g n.down).2
      rw [hν.cof_ord, Cardinal.mk_uLift, Cardinal.mk_denumerable]
      simpa using hν0
    have hβlim : Order.IsSuccLimit β := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · intro hmin
        have hpos : (0 : Ordinal.{u}) < β :=
          zero_le.trans_lt ((hlt_step 0).trans_le (le_ciSup hbdd (ULift.up 1)))
        exact not_lt_of_ge (hmin zero_le) hpos
      · rw [Order.isSuccPrelimit_iff_succ_lt]
        intro δ hδ
        have hex : ∃ n : ℕ, δ < (g n).1 := by
          by_contra hnot; push Not at hnot
          exact not_le_of_gt hδ (ciSup_le fun n ↦ hnot n.down)
        obtain ⟨n, hn⟩ := hex
        have hle : Order.succ δ ≤ (g n).1 := Order.succ_le_of_lt hn
        exact hle.trans_lt ((hlt_step n).trans_le (le_ciSup hbdd (ULift.up (n + 1))))
    refine ⟨β, Set.mem_iInter.mpr fun i ↦ (hC i).closed hβlt hβlim fun δ hδ ↦ ?_,
      le_ciSup hbdd (ULift.up 0)⟩
    have hex : ∃ n : ℕ, δ < (g n).1 := by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hδ (ciSup_le fun n ↦ hnot n.down)
    obtain ⟨n, hn⟩ := hex
    refine ⟨pick (g n) i, hpick_mem (g n) i,
      hn.le.trans ((lt_add_one _).le.trans (hpick_le (g n) i)), ?_⟩
    exact (lt_add_one _).trans_le
      ((le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range _)) i).trans
        (le_ciSup hbdd (ULift.up (n + 1))))
  · refine Set.mem_iInter.mpr fun i ↦ (hC i).closed hγ hlim fun α hα ↦ ?_
    obtain ⟨β, hβ, hle, hlt⟩ := hunb α hα
    exact ⟨β, Set.mem_iInter.mp hβ i, hle, hlt⟩

lemma isOrdClub_inter {ν : Cardinal.{u}} (hν : ν.IsRegular) (hν0 : (ℵ₀ : Cardinal.{u}) < ν)
    {C₁ C₂ : Set Ordinal.{u}} (hC₁ : IsOrdClub ν.ord C₁) (hC₂ : IsOrdClub ν.ord C₂) :
    IsOrdClub ν.ord (C₁ ∩ C₂) := by
  have hlt : #(ULift.{u} Bool) < ν := (Cardinal.lt_aleph0_of_finite (ULift.{u} Bool)).trans hν0
  have hEq : C₁ ∩ C₂ = ⋂ b : ULift.{u} Bool, if b.down then C₁ else C₂ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ b ↦ by cases b.down <;> simp [h1, h2],
      fun h ↦ ⟨by simpa using h (ULift.up true), by simpa using h (ULift.up false)⟩⟩
  rw [hEq]
  exact isOrdClub_iInter hν hν0 hlt _ fun b ↦ by cases b.down <;> simpa

/-- Every club in `ν.ord` contains arbitrarily large points of any regular cofinality `τ < ν`. -/
theorem exists_cof_eq_of_isOrdClub {ν τ : Cardinal.{u}} (hν : ν.IsRegular) (hτ : τ.IsRegular)
    (hτν : τ < ν) {C : Set Ordinal.{u}} (hC : IsOrdClub ν.ord C)
    {α : Ordinal.{u}} (hα : α < ν.ord) :
    ∃ γ ∈ C, α ≤ γ ∧ γ.cof = τ := by
  have hlimν : Order.IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.aleph0_le
  have hlimτ : Order.IsSuccLimit τ.ord := Cardinal.isSuccLimit_ord hτ.aleph0_le
  let g : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    Ordinal.limitRecOn ξ
      (Classical.choose (hC.unbounded hα))
      (fun _ ih ↦ if h : ih + 1 < ν.ord then Classical.choose (hC.unbounded h) else 0)
      (fun o _ ih ↦ ⨆ x : o.ToType, ih (Ordinal.ToType.toOrd x).1 (Ordinal.ToType.toOrd x).2)
  have hg0 : g 0 = Classical.choose (hC.unbounded hα) := Ordinal.limitRecOn_zero _ _ _
  have hgsucc (ξ : Ordinal.{u}) :
      g (ξ + 1) =
        if h : g ξ + 1 < ν.ord then Classical.choose (hC.unbounded h) else 0 := by
    simp [g]
  have hglim (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) :
      g o = ⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1 := by
    simpa [g] using Ordinal.limitRecOn_limit o (Classical.choose (hC.unbounded hα))
      (fun _ ih ↦ if h : ih + 1 < ν.ord then Classical.choose (hC.unbounded h) else 0)
      (fun o _ ih ↦ ⨆ x : o.ToType, ih (Ordinal.ToType.toOrd x).1 (Ordinal.ToType.toOrd x).2) ho
  have hprop : ∀ ξ < τ.ord, g ξ ∈ C ∧ ∀ η < ξ, g η < g ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero =>
      intro _
      refine ⟨?_, fun η hη ↦ (not_lt_zero hη).elim⟩
      rw [hg0]
      exact (Classical.choose_spec (hC.unbounded hα)).1
    | add_one ξ ih =>
      intro hξ1
      have hξ : ξ < τ.ord := (lt_add_one ξ).trans hξ1
      obtain ⟨hξC, hξmono⟩ := ih hξ
      have hlt1 : g ξ + 1 < ν.ord := hlimν.succ_lt (hC.lt_of_mem hξC)
      have hEq : g (ξ + 1) = Classical.choose (hC.unbounded hlt1) := by
        simp only [hgsucc, hlt1, ↓reduceDIte]
      have hspec := Classical.choose_spec (hC.unbounded hlt1)
      refine ⟨hEq ▸ hspec.1, fun η hη ↦ ?_⟩
      have hle : η ≤ ξ := Order.lt_succ_iff.mp hη
      have hηle : g η ≤ g ξ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hξmono η hlt).le
      exact hηle.trans_lt ((lt_add_one (g ξ)).trans_le (hEq ▸ hspec.2))
    | limit o ho ih =>
      intro hoτ
      rw [hglim o ho]
      have ho_ne : Nonempty o.ToType := Ordinal.nonempty_toType_iff.mpr ho.pos.ne'
      have hbdd : BddAbove (Set.range fun x : o.ToType ↦ g (Ordinal.ToType.toOrd x).1) :=
        Ordinal.bddAbove_iff_small.mpr (small_range _)
      have hlt_go : ∀ η < o, g η < ⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1 := by
        intro η hη
        have hη1 : η + 1 < o := ho.succ_lt hη
        have h1 : g η < g (η + 1) := (ih (η + 1) hη1 (hη1.trans hoτ)).2 η (lt_add_one η)
        have h2 : g (η + 1) ≤ ⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1 := by
          have hmem : g (η + 1) =
              g (Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨η + 1, hη1⟩)).1 := by simp
          rw [hmem]
          exact le_ciSup hbdd _
        exact h1.trans_le h2
      have hltν : (⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1) < ν.ord := by
        refine Ordinal.iSup_lt_of_lt_cof ?_ fun x ↦
          hC.lt_of_mem (ih _ (Ordinal.ToType.toOrd x).2 ((Ordinal.ToType.toOrd x).2.trans hoτ)).1
        rw [hν.cof_ord, Cardinal.mk_toType]
        exact (Cardinal.lt_ord.mp hoτ).trans hτν
      have hlim_sup : Order.IsSuccLimit (⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1) := by
        rw [Order.isSuccLimit_iff]
        refine ⟨fun hmin ↦ ?_, ?_⟩
        · have hpos : (0 : Ordinal.{u}) < ⨆ x : o.ToType, g (Ordinal.ToType.toOrd x).1 :=
            zero_le.trans_lt (hlt_go 0 ho.pos)
          exact not_lt_of_ge (hmin zero_le) hpos
        · rw [Order.isSuccPrelimit_iff_succ_lt]
          intro δ hδ
          have hex : ∃ x : o.ToType, δ < g (Ordinal.ToType.toOrd x).1 := by
            by_contra hnot; push Not at hnot
            exact not_le_of_gt hδ
              (csSup_le (Set.range_nonempty_iff_nonempty.mpr ho_ne) (Set.forall_mem_range.mpr hnot))
          obtain ⟨x, hx⟩ := hex
          exact (Order.succ_le_of_lt hx).trans_lt (hlt_go _ (Ordinal.ToType.toOrd x).2)
      refine ⟨hC.closed hltν hlim_sup fun δ hδ ↦ ?_, hlt_go⟩
      have hex : ∃ x : o.ToType, δ < g (Ordinal.ToType.toOrd x).1 := by
        by_contra hnot; push Not at hnot
        exact not_le_of_gt hδ
          (csSup_le (Set.range_nonempty_iff_nonempty.mpr ho_ne) (Set.forall_mem_range.mpr hnot))
      obtain ⟨x, hx⟩ := hex
      exact ⟨g (Ordinal.ToType.toOrd x).1,
        (ih _ (Ordinal.ToType.toOrd x).2 ((Ordinal.ToType.toOrd x).2.trans hoτ)).1,
        hx.le, hlt_go _ (Ordinal.ToType.toOrd x).2⟩
  let γ : Ordinal.{u} := ⨆ x : Set.Iio τ.ord, g x.1
  have hτ_ne : Nonempty τ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hlimτ.pos.ne'
  have hγEq : γ = ⨆ x : τ.ord.ToType, g (Ordinal.ToType.toOrd x).1 :=
    (Equiv.iSup_comp (g := fun x : Set.Iio τ.ord ↦ g x.1) Ordinal.ToType.mk.toEquiv.symm).symm
  have hbdd : BddAbove (Set.range fun x : τ.ord.ToType ↦ g (Ordinal.ToType.toOrd x).1) :=
    Ordinal.bddAbove_iff_small.mpr (small_range _)
  have hltγ : ∀ η < τ.ord, g η < γ := by
    intro η hη
    rw [hγEq]
    have hη1 : η + 1 < τ.ord := hlimτ.succ_lt hη
    have h1 : g η < g (η + 1) := (hprop (η + 1) hη1).2 η (lt_add_one η)
    have h2 : g (η + 1) ≤ ⨆ x : τ.ord.ToType, g (Ordinal.ToType.toOrd x).1 := by
      have hmem : g (η + 1) =
          g (Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨η + 1, hη1⟩)).1 := by simp
      rw [hmem]
      exact le_ciSup hbdd _
    exact h1.trans_le h2
  have hγlt : γ < ν.ord := by
    rw [hγEq]
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun x ↦
      hC.lt_of_mem (hprop _ (Ordinal.ToType.toOrd x).2).1
    rw [hν.cof_ord, Cardinal.mk_toType, Cardinal.card_ord]
    exact hτν
  have hγlim : Order.IsSuccLimit γ := by
    rw [Order.isSuccLimit_iff]
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have hpos : (0 : Ordinal.{u}) < γ := zero_le.trans_lt (hltγ 0 hlimτ.pos)
      exact not_lt_of_ge (hmin zero_le) hpos
    · rw [Order.isSuccPrelimit_iff_succ_lt]
      intro δ hδ
      rw [hγEq] at hδ
      have hex : ∃ x : τ.ord.ToType, δ < g (Ordinal.ToType.toOrd x).1 := by
        by_contra hnot; push Not at hnot
        exact not_le_of_gt hδ
          (csSup_le (Set.range_nonempty_iff_nonempty.mpr hτ_ne) (Set.forall_mem_range.mpr hnot))
      obtain ⟨x, hx⟩ := hex
      exact (Order.succ_le_of_lt hx).trans_lt (hltγ _ (Ordinal.ToType.toOrd x).2)
  have hγC : γ ∈ C := by
    refine hC.closed hγlt hγlim fun δ hδ ↦ ?_
    rw [hγEq] at hδ
    have hex : ∃ x : τ.ord.ToType, δ < g (Ordinal.ToType.toOrd x).1 := by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hδ
        (csSup_le (Set.range_nonempty_iff_nonempty.mpr hτ_ne) (Set.forall_mem_range.mpr hnot))
    obtain ⟨x, hx⟩ := hex
    exact ⟨g (Ordinal.ToType.toOrd x).1, (hprop _ (Ordinal.ToType.toOrd x).2).1,
      hx.le, hltγ _ (Ordinal.ToType.toOrd x).2⟩
  have hαle : α ≤ γ := by
    have h0 : α ≤ g 0 := by rw [hg0]; exact (Classical.choose_spec (hC.unbounded hα)).2
    exact h0.trans (hltγ 0 hlimτ.pos).le
  have hcof : γ.cof = τ := by
    have hmono : StrictMono (fun x : Set.Iio τ.ord ↦ g x.1) := fun x y hxy ↦
      (hprop y.1 y.2).2 x.1 hxy
    rw [Ordinal.cof_iSup_Iio hmono hlimτ.isSuccPrelimit, hτ.cof_ord]
  exact ⟨γ, hγC, hαle, hcof⟩

end OrdinalClubs

/-! ### Section 2: Formula reindexing and self-embeddings of $L[a]$ -/

section FormulaHelpers

/-- Reindex free and bound variables of a `Language.set` term. -/
def reindexTerm {α β : Type*} {m k : ℕ} (σ : Fin m → Fin k) (g : α → β) :
    Language.set.Term (α ⊕ Fin m) → Language.set.Term (β ⊕ Fin k)
  | Term.var (Sum.inl a) => Term.var (Sum.inl (g a))
  | Term.var (Sum.inr i) => Term.var (Sum.inr (σ i))
  | Term.func f _ => Empty.elim f

@[simp]
lemma realize_reindexTerm {α β M : Type*} [Language.set.Structure M]
    {m k : ℕ} (σ : Fin m → Fin k) (g : α → β) (t : Language.set.Term (α ⊕ Fin m))
    (v : β → M) (xs : Fin k → M) :
    (reindexTerm σ g t).realize (Sum.elim v xs) = t.realize (Sum.elim (v ∘ g) (xs ∘ σ)) := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact Empty.elim f

/-- Reindex free and bound variables of a `Language.set.BoundedFormula`. -/
def reindexBF {α β : Type*} {m k : ℕ} (σ : Fin m → Fin k) (g : α → β) :
    Language.set.BoundedFormula α m → Language.set.BoundedFormula β k
  | .falsum => .falsum
  | .equal t1 t2 => .equal (reindexTerm σ g t1) (reindexTerm σ g t2)
  | .rel R ts => .rel R (fun i ↦ reindexTerm σ g (ts i))
  | .imp φ1 φ2 => .imp (reindexBF σ g φ1) (reindexBF σ g φ2)
  | .all ψ => .all (reindexBF (Fin.snoc (fun i ↦ (σ i).castSucc) (Fin.last k)) g ψ)

lemma realize_reindexBF {α β M : Type*} [Language.set.Structure M]
    {m k : ℕ} (σ : Fin m → Fin k) (g : α → β) (φ : Language.set.BoundedFormula α m)
    (v : β → M) (xs : Fin k → M) :
    (reindexBF σ g φ).Realize v xs ↔ φ.Realize (v ∘ g) (xs ∘ σ) := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t1 t2 => simp [reindexBF, BoundedFormula.Realize]
  | rel R ts =>
    cases R
    simp only [reindexBF, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap (L := Language.set) (M := M) setRel.mem)
      (funext fun i ↦ realize_reindexTerm σ g (ts i) v xs))
  | imp φ1 φ2 ih1 ih2 =>
    simp only [reindexBF, BoundedFormula.realize_imp, ih1 σ, ih2 σ]
  | all ψ ih =>
    simp only [reindexBF, BoundedFormula.realize_all]
    refine forall_congr' fun y ↦ ?_
    rw [ih (Fin.snoc (fun i ↦ (σ i).castSucc) (Fin.last k)) (Fin.snoc xs y)]
    refine iff_of_eq (congrArg (BoundedFormula.Realize ψ (v ∘ g)) ?_)
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]

private lemma fin_snoc_append {M : Type*} {n m : ℕ} (v : Fin n → M) (xs : Fin m → M) (y : M) :
    Fin.snoc (Fin.append v xs) y = Fin.append v (Fin.snoc xs y) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    change y = Fin.append v (Fin.snoc xs y) (Fin.natAdd n (Fin.last m))
    rw [Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have hcast : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
      rw [Fin.append_left, hcast, Fin.append_left]
    · have hcast : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := Fin.ext rfl
      rw [Fin.append_right, hcast, Fin.append_right, Fin.snoc_castSucc]

/-- Convert a `Language.set.BoundedFormula (Fin n) m` term into `Empty ⊕ Fin (n + m)`. -/
def freeToBoundTerm {n m : ℕ} :
    Language.set.Term (Fin n ⊕ Fin m) → Language.set.Term (Empty ⊕ Fin (n + m))
  | Term.var (Sum.inl i) => Term.var (Sum.inr (Fin.castAdd m i))
  | Term.var (Sum.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
  | Term.func f _ => Empty.elim f

lemma realize_freeToBoundTerm {M : Type*} [Language.set.Structure M] {n m : ℕ}
    (t : Language.set.Term (Fin n ⊕ Fin m)) (v : Fin n → M) (xs : Fin m → M) :
    (freeToBoundTerm t).realize (Sum.elim Empty.elim (Fin.append v xs)) =
      t.realize (Sum.elim v xs) := by
  cases t with
  | var i =>
    cases i with
    | inl j => simp [freeToBoundTerm, Fin.append_left]
    | inr j => simp [freeToBoundTerm, Fin.append_right]
  | func f _ => exact Empty.elim f

/-- Convert `BoundedFormula (Fin n) m` into `BoundedFormula Empty (n + m)`. -/
def freeToBoundBF (n : ℕ) : {m : ℕ} →
    Language.set.BoundedFormula (Fin n) m → Language.set.BoundedFormula Empty (n + m)
  | _, .falsum => .falsum
  | _, .equal t1 t2 => .equal (freeToBoundTerm t1) (freeToBoundTerm t2)
  | _, .rel R ts => .rel R (fun i ↦ freeToBoundTerm (ts i))
  | _, .imp φ1 φ2 => .imp (freeToBoundBF n φ1) (freeToBoundBF n φ2)
  | m, .all ψ => .all (freeToBoundBF n (m := m + 1) ψ)

lemma realize_freeToBoundBF {M : Type*} [Language.set.Structure M] {n m : ℕ}
    (φ : Language.set.BoundedFormula (Fin n) m) (v : Fin n → M) (xs : Fin m → M) :
    (freeToBoundBF n φ).Realize Empty.elim (Fin.append v xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t1 t2 => simp [freeToBoundBF, BoundedFormula.Realize, realize_freeToBoundTerm]
  | rel R ts =>
    cases R
    simp only [freeToBoundBF, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap (L := Language.set) (M := M) setRel.mem)
      (funext fun i ↦ realize_freeToBoundTerm (ts i) v xs))
  | imp φ1 φ2 ih1 ih2 =>
    simp only [freeToBoundBF, BoundedFormula.realize_imp, ih1, ih2]
  | all ψ ih =>
    simp only [freeToBoundBF, BoundedFormula.realize_all]
    refine forall_congr' fun y ↦ ?_
    rw [fin_snoc_append, ih]

/-- Substitute bound variables of a `Language.set.Term (Empty ⊕ Fin m)` by `β ⊕ Fin q`. -/
def substBoundTerm {β : Type*} {m q : ℕ} (f : Fin m → β ⊕ Fin q) :
    Language.set.Term (Empty ⊕ Fin m) → Language.set.Term (β ⊕ Fin q)
  | Term.var (Sum.inl e) => e.elim
  | Term.var (Sum.inr i) => Term.var (f i)
  | Term.func fn _ => Empty.elim fn

lemma realize_substBoundTerm {β M : Type*} [Language.set.Structure M]
    {m q : ℕ} (f : Fin m → β ⊕ Fin q) (t : Language.set.Term (Empty ⊕ Fin m))
    (v : β → M) (ys : Fin q → M) :
    (substBoundTerm f t).realize (Sum.elim v ys) =
      t.realize (Sum.elim Empty.elim (fun i ↦ Sum.elim v ys (f i))) := by
  cases t with
  | var w =>
    cases w with
    | inl e => exact e.elim
    | inr i => rfl
  | func fn _ => exact Empty.elim fn

/-- Substitute bound variables of `BoundedFormula Empty m` into `BoundedFormula β q`. -/
def substBoundBF {β : Type*} {m q : ℕ} (f : Fin m → β ⊕ Fin q) :
    Language.set.BoundedFormula Empty m → Language.set.BoundedFormula β q
  | .falsum => .falsum
  | .equal t1 t2 => .equal (substBoundTerm f t1) (substBoundTerm f t2)
  | .rel R ts => .rel R (fun i ↦ substBoundTerm f (ts i))
  | .imp φ1 φ2 => .imp (substBoundBF f φ1) (substBoundBF f φ2)
  | .all ψ =>
    .all (substBoundBF (Fin.snoc (fun i ↦ (f i).map id Fin.castSucc) (Sum.inr (Fin.last q))) ψ)

lemma realize_substBoundBF {β M : Type*} [Language.set.Structure M]
    {m q : ℕ} (f : Fin m → β ⊕ Fin q) (φ : Language.set.BoundedFormula Empty m)
    (v : β → M) (ys : Fin q → M) :
    (substBoundBF f φ).Realize v ys ↔
      φ.Realize Empty.elim (fun i ↦ Sum.elim v ys (f i)) := by
  induction φ generalizing q with
  | falsum => rfl
  | equal t1 t2 => simp [substBoundBF, BoundedFormula.Realize, realize_substBoundTerm]
  | rel R ts =>
    cases R
    simp only [substBoundBF, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap (L := Language.set) (M := M) setRel.mem)
      (funext fun i ↦ realize_substBoundTerm f (ts i) v ys))
  | imp φ1 φ2 ih1 ih2 =>
    simp only [substBoundBF, BoundedFormula.realize_imp, ih1 f, ih2 f]
  | all ψ ih =>
    simp only [substBoundBF, BoundedFormula.realize_all]
    refine forall_congr' fun y ↦ ?_
    rw [ih (Fin.snoc (fun i ↦ (f i).map id Fin.castSucc) (Sum.inr (Fin.last q))) (Fin.snoc ys y)]
    refine iff_of_eq (congrArg (BoundedFormula.Realize ψ Empty.elim) ?_)
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc]
    · simp only [Fin.snoc_castSucc]
      cases hf : f j with
      | inl b => simp
      | inr k => simp [Fin.snoc_castSucc]

end FormulaHelpers

section SelfEmbeddings

variable {a : ZFSet.{u}}

/-- Shorthand for Gödel's relative constructible class `L[a]`. -/
noncomputable abbrev LClass (a : ZFSet.{u}) : ZFClass.{u} := relConstructibleClass (a : ZFClass.{u})

lemma emb_mem_iff (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (x y : LClass a) : (e x).1 ∈ (e y).1 ↔ x.1 ∈ y.1 := by
  let φ : Language.set.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr ⟨0, by omega⟩)).bdMem (Term.var (Sum.inr ⟨1, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![x, y]
  have hcomp : e ∘ ![x, y] = ![e x, e y] := by ext i; fin_cases i <;> rfl
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  rw [hcomp0, hcomp] at h
  simpa [φ, Term.realize_bdMem, ZFClass.relMap_memSymb] using h

lemma emb_subset_iff (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (x y : LClass a) : (e x).1 ⊆ (e y).1 ↔ x.1 ⊆ y.1 := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let φ : Language.set.BoundedFormula Empty 2 :=
    isSubsetF (Term.var (Sum.inr ⟨0, by omega⟩)) (Term.var (Sum.inr ⟨1, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![x, y]
  have hcomp : e ∘ ![x, y] = ![e x, e y] := by ext i; fin_cases i <;> rfl
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  rw [hcomp0, hcomp] at h
  have hΔ0 : φ.IsDelta0 := isDelta0_isSubsetF _ _
  rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass,
    ← hΔ0.realize_subtype_iff hL.isTransitiveClass] at h
  simpa [φ, realize_isSubsetF_zfSet] using h

lemma emb_isOrdinal_iff (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (x : LClass a) : (e x).1.IsOrdinal ↔ x.1.IsOrdinal := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let φ : Language.set.BoundedFormula Empty 1 := isOrdF (Term.var (Sum.inr ⟨0, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![x]
  have hcomp : e ∘ ![x] = ![e x] := funext (Fin.forall_fin_one.mpr rfl)
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  rw [hcomp0, hcomp] at h
  have hΔ0 : φ.IsDelta0 := isDelta0_isOrdF _
  rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass,
    ← hΔ0.realize_subtype_iff hL.isTransitiveClass] at h
  simpa [φ, realize_isOrdF_zfSet] using h

/-- The ordinal map induced by an $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]`. -/
noncomputable def embOrd (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (α : Ordinal.{u}) : Ordinal.{u} :=
  (e ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩).1.rank

lemma toZFSet_embOrd (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (α : Ordinal.{u}) :
    (embOrd e α).toZFSet = (e ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩).1 := by
  have hord : (e ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩).1.IsOrdinal :=
    (emb_isOrdinal_iff e _).mpr (isOrdinal_toZFSet α)
  exact hord.toZFSet_rank_eq

@[simp]
lemma embOrd_refl (α : Ordinal.{u}) :
    embOrd (ElementaryEmbedding.refl Language.set (LClass a)) α = α :=
  Ordinal.rank_toZFSet α

@[simp]
lemma embOrd_comp (e₁ e₂ : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (α : Ordinal.{u}) :
    embOrd (e₁.comp e₂) α = embOrd e₁ (embOrd e₂ α) := by
  have hEq : e₂ ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩ =
      ⟨(embOrd e₂ α).toZFSet, toZFSet_mem_relConstructibleClass _ (embOrd e₂ α)⟩ :=
    Subtype.ext (toZFSet_embOrd e₂ α).symm
  change (e₁ (e₂ ⟨α.toZFSet, toZFSet_mem_relConstructibleClass _ α⟩)).1.rank = _
  rw [hEq]; rfl

lemma strictMono_embOrd (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) :
    StrictMono (embOrd e) := by
  intro α β hαβ
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_embOrd, toZFSet_embOrd, emb_mem_iff]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hαβ

lemma le_embOrd (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (α : Ordinal.{u}) :
    α ≤ embOrd e α :=
  (strictMono_embOrd e).id_le α

lemma emb_empty (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) :
    (e ⟨∅, (isInnerModel_relConstructibleClass _).isRudimentaryClosed.empty_mem⟩).1 = ∅ := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let φ : Language.set.BoundedFormula Empty 1 := isEmptyF (Term.var (Sum.inr ⟨0, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![⟨∅, hL.isRudimentaryClosed.empty_mem⟩]
  have hcomp : e ∘ ![⟨∅, hL.isRudimentaryClosed.empty_mem⟩] =
      ![e ⟨∅, hL.isRudimentaryClosed.empty_mem⟩] := funext (Fin.forall_fin_one.mpr rfl)
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  rw [hcomp0, hcomp] at h
  rw [← (isDelta0_isEmptyF _).realize_subtype_iff hL.isTransitiveClass,
    ← (isDelta0_isEmptyF _).realize_subtype_iff hL.isTransitiveClass] at h
  exact (by simpa [φ, realize_isEmptyF_zfSet] using h : _ ↔ (∅ : ZFSet.{u}) = ∅).mpr rfl

lemma emb_insert (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (x y : LClass a) :
    (e ⟨insert x.1 y.1, (isInnerModel_relConstructibleClass _).isRudimentaryClosed.insert_mem
      x.2 y.2⟩).1 = insert (e x).1 (e y).1 := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let z : LClass a := ⟨insert x.1 y.1, hL.isRudimentaryClosed.insert_mem x.2 y.2⟩
  let φ : Language.set.BoundedFormula Empty 3 :=
    isInsertF (Term.var (Sum.inr ⟨0, by omega⟩))
      (Term.var (Sum.inr ⟨1, by omega⟩)) (Term.var (Sum.inr ⟨2, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![x, y, z]
  have hcomp : e ∘ ![x, y, z] = ![e x, e y, e z] := by ext i; fin_cases i <;> rfl
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
  rw [hcomp0, hcomp] at h
  rw [← (isDelta0_isInsertF _ _ _).realize_subtype_iff hL.isTransitiveClass,
    ← (isDelta0_isInsertF _ _ _).realize_subtype_iff hL.isTransitiveClass] at h
  exact (by simpa [φ, realize_isInsertF_zfSet, z] using h :
    _ ↔ insert x.1 y.1 = insert x.1 y.1).mpr rfl

lemma emb_omega (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) :
    (e ⟨ZFSet.omega, (isInnerModel_relConstructibleClass _).isRudimentaryClosed.omega_mem⟩).1 =
      ZFSet.omega := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let φ : Language.set.BoundedFormula Empty 1 := isOmegaF (Term.var (Sum.inr ⟨0, by omega⟩))
  have h := e.map_boundedFormula φ Empty.elim ![⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩]
  have hcomp : e ∘ ![⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩] =
      ![e ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩] := funext (Fin.forall_fin_one.mpr rfl)
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
  rw [hcomp0, hcomp] at h
  rw [← (isDelta0_isOmegaF _).realize_subtype_iff hL.isTransitiveClass,
    ← (isDelta0_isOmegaF _).realize_subtype_iff hL.isTransitiveClass] at h
  exact (by simpa [φ, realize_isOmegaF_zfSet] using h :
    _ ↔ (ZFSet.omega : ZFSet.{u}) = ZFSet.omega).mpr rfl

lemma vonNeumann_omega0_mem_LClass :
    vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∈ LClass a := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have h0c : ((∅ : ZFSet.{u}) : ZFClass.{u}) = ∅ := by ext x; simp
  rw [← relConstructibleStage_omega0 (∅ : ZFClass.{u}), ← h0c]
  exact (stage_and_LSeq_mem_of_isInnerModel hL hL.isRudimentaryClosed.empty_mem Ordinal.omega0).1

lemma emb_vonNeumann_omega0 (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) :
    (e ⟨vonNeumann (Ordinal.omega0 : Ordinal.{u}), vonNeumann_omega0_mem_LClass⟩).1 =
      vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let e0 : LClass a := ⟨∅, hL.isRudimentaryClosed.empty_mem⟩
  let w0 : LClass a := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  let w1 : LClass a := ⟨insert ZFSet.omega ZFSet.omega,
    hL.isRudimentaryClosed.insert_mem w0.2 w0.2⟩
  let V0 : LClass a := ⟨vonNeumann (Ordinal.omega0 : Ordinal.{u}), vonNeumann_omega0_mem_LClass⟩
  have hw1_eq : w1.1 = (Ordinal.omega0 + 1 : Ordinal.{u}).toZFSet := by
    rw [Ordinal.toZFSet_add_one, ← omega_eq_toZFSet_omega0]
  have he0 : (e e0).1 = ∅ := emb_empty e
  have hw0 : (e w0).1 = ZFSet.omega := emb_omega e
  have hw1 : (e w1).1 = (Ordinal.omega0 + 1 : Ordinal.{u}).toZFSet := by
    rw [emb_insert e w0 w0, hw0, ← hw1_eq]
  let v7 (k : ℕ) (hk : k < 7) : Language.set.Term (Empty ⊕ Fin 7) := Term.var (Sum.inr ⟨k, hk⟩)
  let body : Language.set.BoundedFormula Empty 7 :=
    isLSeqF (v7 4 (by omega)) (v7 2 (by omega)) (v7 0 (by omega)) (v7 1 (by omega)) ⊓
    isPairF (v7 3 (by omega)) (v7 5 (by omega)) (v7 6 (by omega)) ⊓
    isPairMemF (v7 1 (by omega)) (v7 6 (by omega)) (v7 4 (by omega))
  have hΔ0 : body.IsDelta0 :=
    ((isDelta0_isLSeqF _ _ _ _).inf (isDelta0_isPairF _ _ _)).inf (isDelta0_isPairMemF _ _ _)
  let φ : Language.set.BoundedFormula Empty 4 := body.ex.ex.ex
  let base : Fin 4 → LClass a := ![e0, w0, w1, V0]
  have hsat : φ.Realize Empty.elim base := by
    obtain ⟨aux0, hst0⟩ := stageEntry_eq_pair (∅ : ZFSet.{u}) Ordinal.omega0
    let aux : ZFSet.{u} := pair (relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0) aux0
    have hst : stageEntry (∅ : ZFSet.{u}) Ordinal.omega0 =
        pair (relConstructibleStage ((∅ : ZFSet.{u}) : ZFClass.{u}) Ordinal.omega0) aux := hst0
    have hFmem := LSeq_mem_of_isInnerModel hL e0.2 (Ordinal.omega0 + 1)
    have hpair : pair ZFSet.omega (stageEntry (∅ : ZFSet.{u}) Ordinal.omega0) ∈
        LSeq (∅ : ZFSet.{u}) (Ordinal.omega0 + 1) := by
      rw [omega_eq_toZFSet_omega0, pair_toZFSet_mem_LSeq_iff]
      exact ⟨lt_add_one _, rfl⟩
    have hstMem : stageEntry (∅ : ZFSet.{u}) Ordinal.omega0 ∈ LClass a :=
      hL.isTransitiveClass.mem_of_mem
        (hL.isTransitiveClass.mem_of_mem (hL.isTransitiveClass.mem_of_mem hFmem hpair)
          (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl))))
        (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
    have hauxMem : aux ∈ LClass a :=
      hL.isTransitiveClass.mem_of_mem
        (hL.isTransitiveClass.mem_of_mem (hst ▸ hstMem)
          (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl))))
        (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
    have h0c : ((∅ : ZFSet.{u}) : ZFClass.{u}) = ∅ := by ext x; simp
    have hVeq : relConstructibleStage ((∅ : ZFSet.{u}) : ZFClass.{u}) Ordinal.omega0 = V0.1 := by
      rw [h0c, relConstructibleStage_omega0]
    let FL : LClass a := ⟨LSeq ∅ (Ordinal.omega0 + 1), hFmem⟩
    let auxL : LClass a := ⟨aux, hauxMem⟩
    let epL : LClass a := ⟨stageEntry ∅ Ordinal.omega0, hstMem⟩
    simp only [φ, realize_ex]
    refine ⟨FL, auxL, epL, ?_⟩
    rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass]
    have hvec : Subtype.val ∘
        Fin.snoc (α := fun _ ↦ LClass a)
          (Fin.snoc (α := fun _ ↦ LClass a)
            (Fin.snoc (α := fun _ ↦ LClass a) base FL) auxL) epL =
        ![e0.1, w0.1, w1.1, V0.1, LSeq ∅ (Ordinal.omega0 + 1), aux,
          stageEntry ∅ Ordinal.omega0] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [body, realize_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [realize_isLSeqF_zfSet _ _ _ _ _ _ (by rfl)]
      exact ⟨Ordinal.omega0 + 1, hw1_eq, rfl⟩
    · rw [realize_isPairF_zfSet]
      exact hst.trans (by rw [hVeq]; rfl)
    · rw [realize_isPairMemF_zfSet]
      exact hpair
  have hesat := (e.map_boundedFormula φ Empty.elim base).mpr hsat
  let ebase : Fin 4 → LClass a := ![e e0, e w0, e w1, e V0]
  have hcomp : e ∘ base = ebase := by
    ext i; fin_cases i <;> rfl
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  rw [hcomp0, hcomp] at hesat
  simp only [φ, realize_ex] at hesat
  obtain ⟨F, aux, ep, hbody⟩ := hesat
  rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass] at hbody
  have hvec : Subtype.val ∘
      Fin.snoc (α := fun _ ↦ LClass a)
        (Fin.snoc (α := fun _ ↦ LClass a)
          (Fin.snoc (α := fun _ ↦ LClass a) ebase F) aux) ep =
      ![(e e0).1, (e w0).1, (e w1).1, (e V0).1, F.1, aux.1, ep.1] := by
    funext i; fin_cases i <;> rfl
  rw [hvec] at hbody
  simp only [body, realize_inf] at hbody
  obtain ⟨⟨hseq, hep⟩, hmem⟩ := hbody
  rw [realize_isLSeqF_zfSet _ _ _ _ _ _ (by simpa [v7] using hw0)] at hseq
  obtain ⟨o, ho1, hFL⟩ := hseq
  have hoEq : o = Ordinal.omega0 + 1 :=
    (Ordinal.toZFSet_injective (hw1.symm.trans ho1)).symm
  have hFEq : F.1 = LSeq ∅ (Ordinal.omega0 + 1) := by
    change F.1 = LSeq (e e0).1 o at hFL
    rw [he0, hoEq] at hFL; exact hFL
  rw [realize_isPairF_zfSet] at hep
  rw [realize_isPairMemF_zfSet] at hmem
  have hmem' : pair (Ordinal.omega0 : Ordinal.{u}).toZFSet ep.1 ∈
      LSeq (∅ : ZFSet.{u}) (Ordinal.omega0 + 1) := by
    rw [← omega_eq_toZFSet_omega0, ← hw0, ← hFEq]
    exact hmem
  rw [pair_toZFSet_mem_LSeq_iff] at hmem'
  obtain ⟨_, hep_eq⟩ := hmem'
  obtain ⟨aux', hst'⟩ := stageEntry_eq_pair (∅ : ZFSet.{u}) Ordinal.omega0
  have hep_pair : ep.1 = pair (e V0).1 aux.1 := hep
  have hpair_eq : pair (e V0).1 aux.1 =
      pair (relConstructibleStage ((∅ : ZFSet.{u}) : ZFClass.{u}) Ordinal.omega0)
        (pair (relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0) aux') :=
    hep_pair.symm.trans (hep_eq.trans hst')
  have h0c : ((∅ : ZFSet.{u}) : ZFClass.{u}) = ∅ := by ext x; simp
  exact (pair_inj.mp hpair_eq).1.trans (by rw [h0c, relConstructibleStage_omega0])

/-- Every $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]` fixes every element of $V_\omega$
pointwise. -/
theorem emb_eq_self_of_mem_vonNeumann_omega0
    (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    {z : ZFSet.{u}} (hz : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})) (hzL : z ∈ LClass a) :
    (e ⟨z, hzL⟩).1 = z := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hfin : ∀ n : ℕ, (vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u}).Finite := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, vonNeumann_add_one]
      refine Set.Finite.of_finite_image (f := fun y : ZFSet.{u} ↦ (y : Set ZFSet.{u}))
        (ih.powerset.subset ?_) (fun u _ v _ huv ↦ ZFSet.ext fun w ↦ Set.ext_iff.mp huv w)
      rintro _ ⟨y, hy, rfl⟩ w hw
      exact ZFSet.mem_powerset.mp hy hw
  have hnat : ∀ n : ℕ, ∀ w ∈ vonNeumann (n : Ordinal.{u}), ∀ hwL : w ∈ LClass a,
      (e ⟨w, hwL⟩).1 = w := by
    intro n
    induction n with
    | zero => intro w hw _; exact (notMem_empty w (by simp at hw)).elim
    | succ n ih =>
      intro w hw hwL
      rw [Nat.cast_succ, vonNeumann_add_one, ZFSet.mem_powerset] at hw
      have hwfin : (w : Set ZFSet.{u}).Finite := (hfin n).subset fun y hy ↦ hw hy
      have hgen : ∀ S : Set ZFSet.{u}, S.Finite →
          (∀ y ∈ S, ∀ hyL : y ∈ LClass a, (e ⟨y, hyL⟩).1 = y) →
          ∀ u : ZFSet.{u}, (∀ y, y ∈ u ↔ y ∈ S) → ∀ huL : u ∈ LClass a, (e ⟨u, huL⟩).1 = u := by
        intro S hSf
        refine Set.Finite.induction_on S hSf ?_ ?_
        · intro _ u hu huL
          have hu0 : u = ∅ := ZFSet.ext fun y ↦ by simpa using hu y
          subst hu0; exact emb_empty e
        · intro x T hxT _ ihT hsub u hu huL
          have hx_mem : x ∈ u := (hu x).mpr (Set.mem_insert x T)
          have hxL : x ∈ LClass a := hL.isTransitiveClass.mem_of_mem huL hx_mem
          have hsdiffL : u \ {x} ∈ LClass a :=
            hL.isRudimentaryClosed.sdiff_mem huL (hL.isRudimentaryClosed.singleton_mem hxL)
          have hu' : u = insert x (u \ {x}) := by
            ext y
            simp only [mem_insert_iff, mem_sdiff, mem_singleton, hu, Set.mem_insert_iff]
            by_cases hyx : y = x <;> simp [hyx]
          have hsdiff : ∀ y, y ∈ u \ {x} ↔ y ∈ T := by
            intro y
            simp only [mem_sdiff, mem_singleton, hu, Set.mem_insert_iff]
            exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
              fun hyT ↦ ⟨Or.inr hyT, fun hEq ↦ hxT (hEq ▸ hyT)⟩⟩
          have hTsub : ∀ y ∈ T, ∀ hyL : y ∈ LClass a, (e ⟨y, hyL⟩).1 = y :=
            fun y hy ↦ hsub y (Set.mem_insert_of_mem x hy)
          have hsubEq : (⟨u, huL⟩ : LClass a) =
              ⟨insert x (u \ {x}), hL.isRudimentaryClosed.insert_mem hxL hsdiffL⟩ :=
            Subtype.ext hu'
          rw [hsubEq, emb_insert e ⟨x, hxL⟩ ⟨u \ {x}, hsdiffL⟩,
            hsub x (Set.mem_insert x T) hxL, ihT hTsub (u \ {x}) hsdiff hsdiffL, ← hu']
      exact hgen (w : Set ZFSet.{u}) hwfin (fun y hy ↦ ih y (hw hy)) w (fun _ ↦ Iff.rfl) hwL
  rw [vonNeumann_of_isSuccPrelimit Ordinal.isSuccLimit_omega0.isSuccPrelimit,
    ZFSet.mem_iUnion] at hz
  obtain ⟨⟨α, hα⟩, hzα⟩ := hz
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact hnat n z hzα hzL

/-- Every $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]` fixes every `S ∈ L[a]` with
`S ⊆ V_ω`. -/
theorem emb_eq_self_of_subset_vonNeumann_omega0
    (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    {S : ZFSet.{u}} (hSV : S ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u})) (hSL : S ∈ LClass a) :
    (e ⟨S, hSL⟩).1 = S := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have heSV : (e ⟨S, hSL⟩).1 ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
    rw [← emb_vonNeumann_omega0 e]
    exact (emb_subset_iff e ⟨S, hSL⟩ ⟨vonNeumann Ordinal.omega0, vonNeumann_omega0_mem_LClass⟩).mpr
      hSV
  ext z
  constructor
  · intro hz
    have hzV : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := heSV hz
    have hzL : z ∈ LClass a := hL.isTransitiveClass.mem_of_mem (e ⟨S, hSL⟩).2 hz
    have hfix : (e ⟨z, hzL⟩).1 = z := emb_eq_self_of_mem_vonNeumann_omega0 e hzV hzL
    exact (emb_mem_iff e ⟨z, hzL⟩ ⟨S, hSL⟩).mp (hfix.symm ▸ hz)
  · intro hz
    have hzV : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := hSV hz
    have hzL : z ∈ LClass a := hL.isTransitiveClass.mem_of_mem hSL hz
    have hfix : (e ⟨z, hzL⟩).1 = z := emb_eq_self_of_mem_vonNeumann_omega0 e hzV hzL
    rw [← hfix]
    exact (emb_mem_iff e ⟨z, hzL⟩ ⟨S, hSL⟩).mpr hz

/-- Range class of an $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]`. -/
def embRange (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) : ZFClass.{u} :=
  {y : ZFSet.{u} | ∃ x : LClass a, (e x).1 = y}

@[simp]
lemma mem_embRange_iff (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (y : ZFSet.{u}) :
    y ∈ embRange e ↔ ∃ x : LClass a, (e x).1 = y := Iff.rfl

@[simp]
lemma embRange_refl :
    embRange (ElementaryEmbedding.refl Language.set (LClass a)) = LClass a := by
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

lemma isElemSubmodel_embRange (e : Language.set.ElementaryEmbedding (LClass a) (LClass a)) :
    IsElemSubmodel (embRange e) (LClass a) := by
  have hsub : embRange e ⊆ LClass a := fun _ ⟨x, hx⟩ ↦ hx ▸ (e x).2
  refine isElemSubmodel_of_tarskiVaught hsub fun {n} φ xs hex ↦ ?_
  choose us hus using fun i : Fin n ↦ (xs i).2
  have hEq : (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : LClass a)) = e ∘ us := by
    funext i; exact Subtype.ext (hus i).symm
  have h1 : (φ.ex).Realize Empty.elim (e ∘ us) := by
    simp only [realize_ex]; rwa [← hEq]
  have hcomp0 : e ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  have h2 : (φ.ex).Realize Empty.elim us :=
    (e.map_boundedFormula φ.ex Empty.elim us).mp (hcomp0.symm ▸ h1)
  simp only [realize_ex] at h2
  obtain ⟨w, hw⟩ := h2
  have h3 := (e.map_boundedFormula φ Empty.elim (Fin.snoc us w)).mpr hw
  have hsnoc : e ∘ Fin.snoc us w =
      Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : LClass a)) (e w) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc]
    · simp only [Function.comp_apply, Fin.snoc_castSucc]; exact Subtype.ext (hus j)
  rw [hcomp0, hsnoc] at h3
  exact ⟨⟨(e w).1, ⟨w, rfl⟩⟩, h3⟩

private lemma realize_boundedFormula_eq_class {M₁ M₂ : ZFClass.{u}} (hEq : M₁ = M₂)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → M₁) :
    φ.Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hEq ▸ (xs i).2⟩ : M₂)) := by
  subst hEq; rfl

/-- The unique $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]` with range `X`, obtained as
the inverse of the proper-class Mostowski collapse `X ≃ L[a]`. -/
noncomputable def invCollapseEmb (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {X : ZFClass.{u}} (hX : IsElemSubmodel X (LClass a)) (haX : a ∈ X)
    (hunb : ∀ α : Ordinal.{u}, ∃ β ≥ α, β.toZFSet ∈ X) :
    Language.set.ElementaryEmbedding (LClass a) (LClass a) :=
  let hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)
  let hwf : WellFounded r := wellFounded_subrel_elem X
  let hsm : ∀ x : X, Small.{u} {y : X // r y x} := small_predecessors_subrel_elem X
  let hext : Relation.IsExtensional r :=
    isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass hX
  let hImg : mostowskiImage.{u} r = LClass a :=
    @mostowskiImage_eq_relConstructibleClass a haL haV X hX haX hunb hwf hsm
  let iso := @mostowskiRelIso.{u} X r hwf hsm hext
  let f : LClass a → LClass a := fun z ↦
    let x := iso.symm ⟨z.1, hImg.symm ▸ z.2⟩
    ⟨x.1, hX.subset x.2⟩
  { toFun := f
    map_formula' := fun {n} φ vs ↦ by
      let xs : Fin n → X := fun i ↦ iso.symm ⟨(vs i).1, hImg.symm ▸ (vs i).2⟩
      have hfEq : f ∘ vs = fun i ↦ (⟨(xs i).1, hX.subset (xs i).2⟩ : LClass a) := rfl
      have hvsEq : vs = fun i ↦ (⟨(iso (xs i)).1, hImg ▸ (iso (xs i)).2⟩ : LClass a) := by
        funext i; apply Subtype.ext
        exact (congrArg Subtype.val (iso.apply_symm_apply ⟨(vs i).1, hImg.symm ▸ (vs i).2⟩)).symm
      let ψ : Language.set.BoundedFormula Empty (n + 0) := freeToBoundBF n φ
      have hdef : (default : Fin 0 → LClass a) = Fin.elim0 := Subsingleton.elim _ _
      have h1 : φ.Realize (f ∘ vs) ↔ ψ.Realize Empty.elim (f ∘ vs) := by
        rw [Formula.Realize, hdef]
        simpa [ψ] using (realize_freeToBoundBF φ (f ∘ vs) Fin.elim0).symm
      have h2 : φ.Realize vs ↔ ψ.Realize Empty.elim vs := by
        rw [Formula.Realize, hdef]
        simpa [ψ] using (realize_freeToBoundBF φ vs Fin.elim0).symm
      have hstep1 : ψ.Realize Empty.elim (f ∘ vs) ↔ ψ.Realize Empty.elim xs :=
        (iff_of_eq (congrArg (ψ.Realize Empty.elim) hfEq)).trans (hX.realize_iff ψ xs).symm
      have h3 := @realize_boundedFormula_mostowskiCollapse_iff.{u} X r hwf hsm hext
        Empty (n + 0) ψ Empty.elim xs
      have hcomp0 : iso ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
      rw [hcomp0] at h3
      have hstep2 : ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (iso ∘ xs) := h3.symm
      have hstep3 : ψ.Realize Empty.elim (iso ∘ xs) ↔ ψ.Realize Empty.elim vs :=
        (realize_boundedFormula_eq_class hImg ψ (iso ∘ xs)).trans
          (iff_of_eq (congrArg (ψ.Realize Empty.elim) hvsEq.symm))
      exact h1.trans (hstep1.trans (hstep2.trans (hstep3.trans h2.symm))) }

lemma embRange_invCollapseEmb (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {X : ZFClass.{u}} (hX : IsElemSubmodel X (LClass a)) (haX : a ∈ X)
    (hunb : ∀ α : Ordinal.{u}, ∃ β ≥ α, β.toZFSet ∈ X) :
    embRange (invCollapseEmb haL haV hX haX hunb) = X := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)
  let hwf : WellFounded r := wellFounded_subrel_elem X
  let hsm : ∀ x : X, Small.{u} {y : X // r y x} := small_predecessors_subrel_elem X
  let hext : Relation.IsExtensional r :=
    isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass hX
  let hImg : mostowskiImage.{u} r = LClass a :=
    @mostowskiImage_eq_relConstructibleClass a haL haV X hX haX hunb hwf hsm
  ext y
  rw [mem_embRange_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ((@mostowskiRelIso.{u} X r hwf hsm hext).symm ⟨z.1, hImg.symm ▸ z.2⟩).2
  · intro hy
    let x : X := ⟨y, hy⟩
    have hzL : @mostowskiCollapse.{u} X r hwf hsm x ∈ LClass a := by
      rw [← hImg]; exact @mostowskiCollapse_mem_mostowskiImage.{u} X r hwf hsm x
    let z : LClass a := ⟨@mostowskiCollapse.{u} X r hwf hsm x, hzL⟩
    refine ⟨z, ?_⟩
    change ((@mostowskiRelIso.{u} X r hwf hsm hext).symm ⟨z.1, hImg.symm ▸ z.2⟩).1 = y
    exact congrArg Subtype.val (@mostowskiRelIso_symm_apply.{u} X r hwf hsm hext x _)

/-- Uniqueness of `invCollapseEmb`: any $\mathcal{L}_{\in}$-elementary self-embedding of `L[a]`
with range `X` equals `invCollapseEmb`. -/
theorem invCollapseEmb_unique (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {X : ZFClass.{u}} (hX : IsElemSubmodel X (LClass a)) (haX : a ∈ X)
    (hunb : ∀ α : Ordinal.{u}, ∃ β ≥ α, β.toZFSet ∈ X)
    {e : Language.set.ElementaryEmbedding (LClass a) (LClass a)} (hEq : embRange e = X) :
    invCollapseEmb haL haV hX haX hunb = e := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)
  let hwf : WellFounded r := wellFounded_subrel_elem X
  let hsm : ∀ x : X, Small.{u} {y : X // r y x} := small_predecessors_subrel_elem X
  let hext : Relation.IsExtensional r :=
    isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass hX
  let hImg : mostowskiImage.{u} r = LClass a :=
    @mostowskiImage_eq_relConstructibleClass a haL haV X hX haX hunb hwf hsm
  have hmem_e : ∀ x : X, ∃ z : LClass a, (e z).1 = x.1 := fun x ↦
    (mem_embRange_iff e x.1).mp (hEq.symm ▸ x.2)
  let f : X → ZFSet.{u} := fun x ↦ (Classical.choose (hmem_e x)).1
  have hf_e : ∀ x : X, (e (Classical.choose (hmem_e x))).1 = x.1 := fun x ↦
    Classical.choose_spec (hmem_e x)
  have hf_range : Set.range f = (LClass a : Set ZFSet.{u}) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact (Classical.choose (hmem_e x)).2
    · intro hz
      let x : X := ⟨(e ⟨z, hz⟩).1, hEq ▸ ⟨⟨z, hz⟩, rfl⟩⟩
      refine ⟨x, ?_⟩
      have heq : e (Classical.choose (hmem_e x)) = e ⟨z, hz⟩ := Subtype.ext (hf_e x)
      exact congrArg Subtype.val (e.injective heq)
  have hf_trans : ∀ u ∈ Set.range f, ∀ v ∈ u, v ∈ Set.range f := by
    rw [hf_range]
    intro u hu v hv; exact hL.isTransitiveClass.mem_of_mem hu hv
  have hf_mem : ∀ x y : X, r x y ↔ f x ∈ f y := by
    intro x y
    change x.1 ∈ y.1 ↔ (Classical.choose (hmem_e x)).1 ∈ (Classical.choose (hmem_e y)).1
    rw [← emb_mem_iff e, hf_e x, hf_e y]
  have hf_eq_coll : f = @mostowskiCollapse.{u} X r hwf hsm :=
    @eq_mostowskiCollapse_of_range_transitive.{u} X r hwf hsm f hf_trans hf_mem
  apply ElementaryEmbedding.ext
  intro z
  let x : X := ⟨(e z).1, hEq ▸ ⟨z, rfl⟩⟩
  have hfx : f x = z.1 := by
    have heq : e (Classical.choose (hmem_e x)) = e z := Subtype.ext (hf_e x)
    exact congrArg Subtype.val (e.injective heq)
  have hcoll : @mostowskiCollapse.{u} X r hwf hsm x = z.1 := by
    rw [← hf_eq_coll, hfx]
  apply Subtype.ext
  change ((@mostowskiRelIso.{u} X r hwf hsm hext).symm ⟨z.1, hImg.symm ▸ z.2⟩).1 = (e z).1
  have hsymm : (@mostowskiRelIso.{u} X r hwf hsm hext).symm ⟨z.1, hImg.symm ▸ z.2⟩ = x := by
    apply (@mostowskiRelIso.{u} X r hwf hsm hext).injective
    apply Subtype.ext
    simp only [RelIso.apply_symm_apply, mostowskiRelIso_apply, hcoll]
  rw [hsymm]

lemma exists_embOrd_eq_of_mem_embRange
    (e : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    {γ : Ordinal.{u}} (hγ : γ.toZFSet ∈ embRange e) :
    ∃ δ : Ordinal.{u}, embOrd e δ = γ := by
  obtain ⟨x, hx⟩ := hγ
  have hxord : x.1.IsOrdinal := (emb_isOrdinal_iff e x).mp (hx.symm ▸ isOrdinal_toZFSet γ)
  refine ⟨x.1.rank, ?_⟩
  apply Ordinal.toZFSet_injective
  rw [toZFSet_embOrd]
  have hxeq : (⟨x.1.rank.toZFSet, toZFSet_mem_relConstructibleClass _ x.1.rank⟩ : LClass a) = x :=
    Subtype.ext hxord.toZFSet_rank_eq
  rw [hxeq, hx]

end SelfEmbeddings

end Descriptive
