module

public import PaperLib.Order.MobiusInversion.DifferentialPoset.GrowthDiagram

/-!
# Inversion Duality, Extended Transpose Duality, and RSK Growth Witness

This module establishes the two fundamental symmetries of computable growth diagrams on
`PaperLib.FinLowerSet B` (Fomin 1994, 1995; Worley 2023) together with a constructive RSK witness
on Young's lattice `PaperLib.FinLowerSet (ℕ × ℕ)`:

1. **Inversion duality**: `PaperLib.Order.BiweightedRCorrespondence.inversionDual`, cell-level
   symmetry `PaperLib.Order.biweightedCellStep_inversionDual`, and full diagram transposition
   `PaperLib.Order.growthDiagram_inversionDual`.
2. **Extended transpose duality**: `PaperLib.Order.downEdgeEquiv`, `PaperLib.Order.upEdgeEquiv`,
   `PaperLib.Order.symmColorEquiv`, `PaperLib.Order.BiweightedRCorrespondence.transposeDual`,
   cell-level equivariance `PaperLib.Order.biweightedCellStep_transposeDual`, and diagram-level
   transport `PaperLib.Order.growthDiagram_transposeDual`.
3. **RSK witness on `PaperLib.FinLowerSet (ℕ × ℕ)`**: `PaperLib.Order.isDifferentialWeight_natProd`,
   `PaperLib.Order.rskRCorrespondence`, and concrete non-vacuity checks
   `PaperLib.Order.rsk_growthDiagram_id_neNode` and `PaperLib.Order.rsk_growthDiagram_swap_neNode`.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Order.BiweightedRCorrespondence.inversionDual`,
  `PaperLib.Order.BiweightedRCorrespondence.inversionDual_inversionDual`,
  `PaperLib.Order.biweightedCellStep_inversionDual`, `PaperLib.Order.growthDiagram_inversionDual`
- `PaperLib.Order.downEdgeEquiv`, `PaperLib.Order.upEdgeEquiv`, `PaperLib.Order.symmColorEquiv`,
  `PaperLib.Order.BiweightedRCorrespondence.transposeDual`,
  `PaperLib.Order.biweightedCellStep_transposeDual`, `PaperLib.Order.growthDiagram_transposeDual`
- `PaperLib.Order.isDifferentialWeight_natProd`, `PaperLib.Order.rskRCorrespondence`,
  `PaperLib.Order.rsk_growthDiagram_id_neNode`, `PaperLib.Order.rsk_growthDiagram_swap_neNode`
-/

public section

namespace PaperLib

namespace Order

/-! ### 1. Inversion Duality and Extended Transpose Duality -/

section Dualities
variable {B : Type*} [PartialOrder B] {w w₁ w₂ : B → ℕ} {m n r : ℕ}

private lemma biweightedCellStep_congr [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t t' x x' y y' : FinLowerSet B} (ht : t = t') (hx : x = x') (hy : y = y')
    {a₁ : FinLowerSet.CoverEdge w₁ t x} {a₁' : FinLowerSet.CoverEdge w₁ t' x'}
    {a₂ : FinLowerSet.CoverEdge w₂ t y} {a₂' : FinLowerSet.CoverEdge w₂ t' y'}
    (ha₁ : a₁' = a₁.cast ht hx) (ha₂ : a₂' = a₂.cast ht hy)
    (α : Option (Fin r)) (hα : α.isSome → a₁.isRefl ∧ a₂.isRefl)
    (hα' : α.isSome → a₁'.isRefl ∧ a₂'.isRefl) :
    let out := biweightedCellStep ψ a₁ a₂ α hα
    let out' := biweightedCellStep ψ a₁' a₂' α hα'
    ∃ hne : out'.neNode = out.neNode,
      out'.north = out.north.cast hy hne.symm ∧ out'.east = out.east.cast hx hne.symm := by
  subst ht; subst hx; subst hy
  simp only [FinLowerSet.CoverEdge.cast_rfl] at ha₁ ha₂
  subst ha₁; subst ha₂
  exact ⟨rfl, (FinLowerSet.CoverEdge.cast_rfl _).symm, (FinLowerSet.CoverEdge.cast_rfl _).symm⟩

/-- **Inversion dual** of a biweighted `R`-correspondence `ψ`: swaps `w₁ ↔ w₂` and `(c₁, c₂) ↔
(c₂, c₁)` on both `DownEdge` and `UpEdge`. -/
def BiweightedRCorrespondence.inversionDual (ψ : BiweightedRCorrespondence B w₁ w₂ r) :
    BiweightedRCorrespondence B w₂ w₁ r := fun I ↦
  ((Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _).sumCongr (Equiv.refl _)).trans
    ((ψ I).trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _))

@[simp] theorem BiweightedRCorrespondence.inversionDual_apply_inl
    (ψ : BiweightedRCorrespondence B w₁ w₂ r) (I : FinLowerSet B)
    (p : {p : B // Maximal (· ∈ I) p}) (c₂ : Fin (w₂ p.1)) (c₁ : Fin (w₁ p.1)) :
    ψ.inversionDual I (Sum.inl ⟨p, (c₂, c₁)⟩) =
      ⟨(ψ I (Sum.inl ⟨p, (c₁, c₂)⟩)).1, (ψ I (Sum.inl ⟨p, (c₁, c₂)⟩)).2.swap⟩ := by rfl

@[simp] theorem BiweightedRCorrespondence.inversionDual_apply_inr
    (ψ : BiweightedRCorrespondence B w₁ w₂ r) (I : FinLowerSet B) (k : Fin r) :
    ψ.inversionDual I (Sum.inr k) =
      ⟨(ψ I (Sum.inr k)).1, (ψ I (Sum.inr k)).2.swap⟩ := by rfl

@[simp] theorem BiweightedRCorrespondence.inversionDual_inversionDual
    (ψ : BiweightedRCorrespondence B w₁ w₂ r) : ψ.inversionDual.inversionDual = ψ :=
  funext fun _ ↦ Equiv.ext fun x ↦ by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | _ <;> rfl

/-- Cell-level inversion symmetry of `PaperLib.Order.biweightedCellStep`. -/
theorem biweightedCellStep_inversionDual [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t x y : FinLowerSet B} (a₁ : FinLowerSet.CoverEdge w₁ t x) (a₂ : FinLowerSet.CoverEdge w₂ t y)
    (α : Option (Fin r)) (hα : α.isSome → a₁.isRefl ∧ a₂.isRefl) :
    let out := biweightedCellStep ψ a₁ a₂ α hα
    let out' := biweightedCellStep ψ.inversionDual a₂ a₁ α (fun hs ↦ (hα hs).symm)
    ∃ hne : out'.neNode = out.neNode,
      out'.north = out.east.cast rfl hne.symm ∧ out'.east = out.north.cast rfl hne.symm := by
  dsimp only
  rcases a₁ with rfl | @⟨qx, hqx, rfl, c₁⟩ <;> rcases a₂ with rfl | @⟨qy, hqy, rfl, c₂⟩
  · cases α with
    | none =>
      have hne : (biweightedCellStep ψ.inversionDual (.refl (u := t) rfl) (.refl (u := t) rfl) none
            (fun h ↦ absurd h (by simp))).neNode =
          (biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) none
            (fun h ↦ absurd h (by simp))).neNode := by
        rw [biweightedCellStep_refl_refl_none, biweightedCellStep_refl_refl_none]
      refine ⟨hne, ?_⟩
      have hsub : ∀ (o₁ : CellOutput w₂ w₁ t t) (o₂ : CellOutput w₁ w₂ t t)
          (h₁ : o₁ = ⟨t, .refl rfl, .refl rfl⟩) (h₂ : o₂ = ⟨t, .refl rfl, .refl rfl⟩)
          (hb : o₁.neNode = o₂.neNode),
          o₁.north = o₂.east.cast rfl hb.symm ∧ o₁.east = o₂.north.cast rfl hb.symm := by
        rintro _ _ rfl rfl _; exact ⟨(FinLowerSet.CoverEdge.cast_rfl _).symm,
          (FinLowerSet.CoverEdge.cast_rfl _).symm⟩
      exact hsub _ _ (biweightedCellStep_refl_refl_none ψ.inversionDual t)
        (biweightedCellStep_refl_refl_none ψ t) hne
    | some k =>
      have hne : (biweightedCellStep ψ.inversionDual (.refl (u := t) rfl) (.refl (u := t) rfl)
            (some k) (fun _ ↦ ⟨trivial, trivial⟩)).neNode =
          (biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) (some k)
            (fun _ ↦ ⟨trivial, trivial⟩)).neNode := by
        simp [biweightedCellStep_refl_refl_some, BiweightedRCorrespondence.inversionDual]
      refine ⟨hne, ?_⟩
      have hsub : ∀ (o₁ : CellOutput w₂ w₁ t t) (o₂ : CellOutput w₁ w₂ t t)
          (h₁ : o₁ = ⟨_, .cov (ψ.inversionDual t (Sum.inr k)).1.2 rfl
            (ψ.inversionDual t (Sum.inr k)).2.1,
            .cov (ψ.inversionDual t (Sum.inr k)).1.2 rfl (ψ.inversionDual t (Sum.inr k)).2.2⟩)
          (h₂ : o₂ = ⟨_, .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.1,
            .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.2⟩)
          (hb : o₁.neNode = o₂.neNode),
          o₁.north = o₂.east.cast rfl hb.symm ∧ o₁.east = o₂.north.cast rfl hb.symm := by
        rintro _ _ rfl rfl _
        dsimp only
        constructor <;>
          · rw [FinLowerSet.CoverEdge.cast_cov]
            exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
      exact hsub _ _ (biweightedCellStep_refl_refl_some ψ.inversionDual t k)
        (biweightedCellStep_refl_refl_some ψ t k) hne
  · cases α with
    | some _ => exact False.elim (hα rfl).2
    | none =>
      have hne : (biweightedCellStep ψ.inversionDual (.cov hqy rfl c₂) (.refl (u := t) rfl) none
            (fun h ↦ absurd h (by simp))).neNode =
          (biweightedCellStep ψ (.refl (u := t) rfl) (.cov hqy rfl c₂) none
            (fun h ↦ absurd h (by simp))).neNode := by
        rw [biweightedCellStep_cov_refl, biweightedCellStep_refl_cov]
      refine ⟨hne, ?_⟩
      have hsub : ∀ (o₁ : CellOutput w₂ w₁ (t.insertPoint hqy) t)
          (o₂ : CellOutput w₁ w₂ t (t.insertPoint hqy))
          (h₁ : o₁ = ⟨_, .cov hqy rfl c₂, .refl rfl⟩)
          (h₂ : o₂ = ⟨_, .refl rfl, .cov hqy rfl c₂⟩) (hb : o₁.neNode = o₂.neNode),
          o₁.north = o₂.east.cast rfl hb.symm ∧ o₁.east = o₂.north.cast rfl hb.symm := by
        rintro _ _ rfl rfl _; exact ⟨(FinLowerSet.CoverEdge.cast_rfl _).symm,
          (FinLowerSet.CoverEdge.cast_rfl _).symm⟩
      exact hsub _ _ (biweightedCellStep_cov_refl ψ.inversionDual hqy c₂)
        (biweightedCellStep_refl_cov ψ hqy c₂) hne
  · cases α with
    | some _ => exact False.elim (hα rfl).1
    | none =>
      have hne : (biweightedCellStep ψ.inversionDual (.refl (u := t) rfl) (.cov hqx rfl c₁) none
            (fun h ↦ absurd h (by simp))).neNode =
          (biweightedCellStep ψ (.cov hqx rfl c₁) (.refl (u := t) rfl) none
            (fun h ↦ absurd h (by simp))).neNode := by
        rw [biweightedCellStep_refl_cov, biweightedCellStep_cov_refl]
      refine ⟨hne, ?_⟩
      have hsub : ∀ (o₁ : CellOutput w₂ w₁ t (t.insertPoint hqx))
          (o₂ : CellOutput w₁ w₂ (t.insertPoint hqx) t)
          (h₁ : o₁ = ⟨_, .refl rfl, .cov hqx rfl c₁⟩)
          (h₂ : o₂ = ⟨_, .cov hqx rfl c₁, .refl rfl⟩) (hb : o₁.neNode = o₂.neNode),
          o₁.north = o₂.east.cast rfl hb.symm ∧ o₁.east = o₂.north.cast rfl hb.symm := by
        rintro _ _ rfl rfl _; exact ⟨(FinLowerSet.CoverEdge.cast_rfl _).symm,
          (FinLowerSet.CoverEdge.cast_rfl _).symm⟩
      exact hsub _ _ (biweightedCellStep_refl_cov ψ.inversionDual hqx c₁)
        (biweightedCellStep_cov_refl ψ hqx c₁) hne
  · cases α with
    | some _ => exact False.elim (hα rfl).1
    | none =>
      by_cases hq : qx = qy
      · subst hq
        have hne : (biweightedCellStep ψ.inversionDual (.cov hqx rfl c₂) (.cov hqx rfl c₁) none
              (fun h ↦ absurd h (by simp))).neNode =
            (biweightedCellStep ψ (.cov hqx rfl c₁) (.cov hqx rfl c₂) none
              (fun h ↦ absurd h (by simp))).neNode := by
          simp [biweightedCellStep_cov_cov_eq, BiweightedRCorrespondence.inversionDual]
        refine ⟨hne, ?_⟩
        set u := t.insertPoint hqx
        let hm := t.maximal_insertPoint hqx
        have hsub : ∀ (o₁ : CellOutput w₂ w₁ u u) (o₂ : CellOutput w₁ w₂ u u)
            (h₁ : o₁ = ⟨_, .cov (ψ.inversionDual u (Sum.inl ⟨⟨qx, hm⟩, (c₂, c₁)⟩)).1.2 rfl
              (ψ.inversionDual u (Sum.inl ⟨⟨qx, hm⟩, (c₂, c₁)⟩)).2.1,
              .cov (ψ.inversionDual u (Sum.inl ⟨⟨qx, hm⟩, (c₂, c₁)⟩)).1.2 rfl
              (ψ.inversionDual u (Sum.inl ⟨⟨qx, hm⟩, (c₂, c₁)⟩)).2.2⟩)
            (h₂ : o₂ = ⟨_, .cov (ψ u (Sum.inl ⟨⟨qx, hm⟩, (c₁, c₂)⟩)).1.2 rfl
              (ψ u (Sum.inl ⟨⟨qx, hm⟩, (c₁, c₂)⟩)).2.1,
              .cov (ψ u (Sum.inl ⟨⟨qx, hm⟩, (c₁, c₂)⟩)).1.2 rfl
              (ψ u (Sum.inl ⟨⟨qx, hm⟩, (c₁, c₂)⟩)).2.2⟩)
            (hb : o₁.neNode = o₂.neNode),
            o₁.north = o₂.east.cast rfl hb.symm ∧ o₁.east = o₂.north.cast rfl hb.symm := by
          rintro _ _ rfl rfl _
          dsimp only
          constructor <;>
            · rw [FinLowerSet.CoverEdge.cast_cov]
              exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
        exact hsub _ _ (biweightedCellStep_cov_cov_eq ψ.inversionDual hqx c₂ c₁)
          (biweightedCellStep_cov_cov_eq ψ hqx c₁ c₂) hne
      · have hq' : qy ≠ qx := Ne.symm hq
        have hne : (biweightedCellStep ψ.inversionDual (.cov hqy rfl c₂) (.cov hqx rfl c₁)
            none (fun h ↦ absurd h (by simp))).neNode =
          (biweightedCellStep ψ (.cov hqx rfl c₁) (.cov hqy rfl c₂)
            none (fun h ↦ absurd h (by simp))).neNode := by
          rw [biweightedCellStep_cov_cov_ne _ _ _ hq', biweightedCellStep_cov_cov_ne _ _ _ hq]
          exact FinLowerSet.insertPoint_insertPoint_comm hqy hqx hq'
        refine ⟨hne, ?_, ?_⟩
        · have hsub : ∀ (o₁ : CellOutput w₂ w₁ _ _) (o₂ : CellOutput w₁ w₂ _ _)
              (h₁ : o₁ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq)
                  (FinLowerSet.insertPoint_insertPoint_comm hqy hqx hq') c₂,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx hq') rfl c₁⟩)
              (h₂ : o₂ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx hq')
                  (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hq) c₁,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq) rfl c₂⟩)
              (hb : o₁.neNode = o₂.neNode), o₁.north = o₂.east.cast rfl hb.symm := by
            rintro _ _ rfl rfl _
            dsimp only
            simp only [FinLowerSet.CoverEdge.cast_cov]
          exact hsub _ _ (biweightedCellStep_cov_cov_ne ψ.inversionDual hqy hqx hq' c₂ c₁)
            (biweightedCellStep_cov_cov_ne ψ hqx hqy hq c₁ c₂) hne
        · have hsub : ∀ (o₁ : CellOutput w₂ w₁ _ _) (o₂ : CellOutput w₁ w₂ _ _)
              (h₁ : o₁ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq)
                  (FinLowerSet.insertPoint_insertPoint_comm hqy hqx hq') c₂,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx hq') rfl c₁⟩)
              (h₂ : o₂ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx hq')
                  (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hq) c₁,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq) rfl c₂⟩)
              (hb : o₁.neNode = o₂.neNode), o₁.east = o₂.north.cast rfl hb.symm := by
            rintro _ _ rfl rfl _
            dsimp only
            simp only [FinLowerSet.CoverEdge.cast_cov]
          exact hsub _ _ (biweightedCellStep_cov_cov_ne ψ.inversionDual hqy hqx hq' c₂ c₁)
            (biweightedCellStep_cov_cov_ne ψ hqx hqy hq c₁ c₂) hne

/-- **Inversion duality for biweighted growth diagrams**: running `PaperLib.Order.growthDiagram`
on the transposed matrix `fun j i ↦ α i j` with `ψ.inversionDual` transposes every vertex
(`node' j i = node i j`) and exchanges the north and east boundary chains. -/
theorem growthDiagram_inversionDual [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) :
    let D := growthDiagram ψ α hα
    let D' := growthDiagram ψ.inversionDual (fun j i ↦ α i j) hα.transpose
    (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), D'.node j i = D.node i j) ∧
      D'.northBoundary = D.eastBoundary ∧ D'.eastBoundary = D.northBoundary := by
  intro D D'
  have hgrid : ∀ (j : Fin (n + 1)),
      (∀ i : Fin (m + 1), D'.node j i = D.node i j) ∧
      (∀ i : Fin m, ∃ hi₁ : D.node i.castSucc j = D'.node j i.castSucc,
        ∃ hi₂ : D.node i.succ j = D'.node j i.succ,
          D'.vertEdge j i = (D.horizEdge i j).cast hi₁ hi₂) ∧
      (∀ j' : Fin n, j'.1 < j.1 → ∀ i : Fin (m + 1),
        ∃ hj₁ : D.node i j'.castSucc = D'.node j'.castSucc i,
        ∃ hj₂ : D.node i j'.succ = D'.node j'.succ i,
          D'.horizEdge j' i = (D.vertEdge i j').cast hj₁ hj₂) := by
    intro j; refine Fin.induction ?_ ?_ j
    · exact ⟨fun i ↦ by simp [D, D'], fun i ↦ ⟨by simp [D, D'], by simp [D, D'], by simp [D, D']⟩,
        fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩
    · intro j ⟨ih_node, ih_vert, ih_horiz_prev⟩
      have hcol : ∀ (i : Fin (m + 1)),
          (D'.node j.succ i = D.node i j.succ) ∧
          (∃ h₁ : D.node i j.castSucc = D'.node j.castSucc i,
           ∃ h₂ : D.node i j.succ = D'.node j.succ i,
             D'.horizEdge j i = (D.vertEdge i j).cast h₁ h₂) ∧
          (∀ i' : Fin m, i'.1 < i.1 →
            ∃ h₁ : D.node i'.castSucc j.succ = D'.node j.succ i'.castSucc,
            ∃ h₂ : D.node i'.succ j.succ = D'.node j.succ i'.succ,
              D'.vertEdge j.succ i' = (D.horizEdge i' j.succ).cast h₁ h₂) := by
        intro i; refine Fin.induction ?_ ?_ i
        · exact ⟨by simp [D, D'], ⟨by simp [D, D'], by simp [D, D'], by simp [D, D']⟩,
            fun i' hi' ↦ absurd hi' (Nat.not_lt_zero _)⟩
        · intro i ⟨_, ⟨h1v, h2v, ih_horiz⟩, ih_v_prev⟩
          obtain ⟨h1h, h2h, ih_v⟩ := ih_vert i
          obtain ⟨hne1, hnorth1, heast1⟩ := biweightedCellStep_congr ψ.inversionDual h1v h2v h2h
            ih_horiz ih_v (α i j) (fun hs ↦ (growthDiagram_cell_valid ψ α hα i j hs).symm)
            (growthDiagram_cell_valid ψ.inversionDual (fun j' i' ↦ α i' j') hα.transpose j i)
          obtain ⟨hne2, hnorth2, heast2⟩ := biweightedCellStep_inversionDual ψ
            (D.horizEdge i j.castSucc) (D.vertEdge i.castSucc j) (α i j)
            (growthDiagram_cell_valid ψ α hα i j)
          have hne : D'.node j.succ i.succ = D.node i.succ j.succ := by
            have h1 := growthDiagram_node_succ_succ ψ.inversionDual
              (fun j' i' ↦ α i' j') hα.transpose j i
            have h2 := growthDiagram_node_succ_succ ψ α hα i j
            change D'.node j.succ i.succ = _ at h1
            change D.node i.succ j.succ = _ at h2
            rw [h1, h2]; exact hne1.trans hne2
          refine ⟨hne, ⟨(ih_node i.succ).symm, hne.symm, ?_⟩, fun i' hi' ↦ ?_⟩
          · have h1 := growthDiagram_horizEdge_succ ψ.inversionDual
              (fun j' i' ↦ α i' j') hα.transpose j i
            have h2 := growthDiagram_vertEdge_succ ψ α hα i j
            change D'.horizEdge j i.succ = _ at h1
            change D.vertEdge i.succ j = _ at h2
            rw [h1, h2, hnorth1, hnorth2, FinLowerSet.CoverEdge.cast_cast,
              FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_cast]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
            · exact ih_v_prev i' hlt
            · obtain rfl : i' = i := Fin.ext heq
              refine ⟨h2v, hne.symm, ?_⟩
              have h1 := growthDiagram_vertEdge_succ ψ.inversionDual
                (fun j' i' ↦ α i' j') hα.transpose j i'
              have h2 := growthDiagram_horizEdge_succ ψ α hα i' j
              change D'.vertEdge j.succ i' = _ at h1
              change D.horizEdge i' j.succ = _ at h2
              rw [h1, h2, heast1, heast2, FinLowerSet.CoverEdge.cast_cast,
                FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_cast]
      refine ⟨fun i ↦ (hcol i).1, fun i ↦ (hcol (Fin.last m)).2.2 i i.2, fun j' hj' i ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · exact ih_horiz_prev j' hlt i
      · obtain rfl : j' = j := Fin.ext heq; exact (hcol i).2.1
  have hnode : ∀ i j, D'.node j i = D.node i j := fun i j ↦ (hgrid j).1 i
  refine ⟨hnode, CoverChain.ext (fun j ↦ hnode (Fin.last m) j) fun j ↦ ?_,
    CoverChain.ext (fun i ↦ hnode i (Fin.last n)) fun i ↦ ?_⟩
  · obtain ⟨_, _, hh⟩ := (hgrid (Fin.last n)).2.2 j j.2 (Fin.last m)
    change (D'.horizEdge j (Fin.last m)).cast _ _ = D.vertEdge (Fin.last m) j
    rw [hh, FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_rfl]
  · obtain ⟨_, _, hv⟩ := (hgrid (Fin.last n)).2.1 i
    change (D'.vertEdge (Fin.last n) i).cast _ _ = D.horizEdge i (Fin.last n)
    rw [hv, FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_rfl]

/-- Computable equivalence transporting `DownEdge` along `e : B ≃o B'` and `g₁`, `g₂`. -/
def downEdgeEquiv {B' : Type*} [PartialOrder B'] {w₁' w₂' : B' → ℕ}
    (e : B ≃o B') (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁' (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂' (e b))) (I : FinLowerSet B) :
    DownEdge B w₁ w₂ I ≃ DownEdge B' w₁' w₂' (FinLowerSet.mapOrderIso e I) :=
  Equiv.sigmaCongr
    (Equiv.subtypeEquiv e.toEquiv fun _ ↦ (FinLowerSet.maximal_mapOrderIso_iff e).symm)
    fun p ↦ (g₁ p.1).prodCongr (g₂ p.1)

@[simp] theorem downEdgeEquiv_apply {B' : Type*} [PartialOrder B'] {w₁' w₂' : B' → ℕ}
    (e : B ≃o B') (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁' (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂' (e b))) (I : FinLowerSet B)
    (p : B) (hp : Maximal (· ∈ I) p) (c₁ : Fin (w₁ p)) (c₂ : Fin (w₂ p)) :
    downEdgeEquiv e g₁ g₂ I ⟨⟨p, hp⟩, (c₁, c₂)⟩ =
      ⟨⟨e p, (FinLowerSet.maximal_mapOrderIso_iff e).mpr hp⟩, (g₁ p c₁, g₂ p c₂)⟩ := by rfl

/-- Computable equivalence transporting `UpEdge` along `e : B ≃o B'` and `g₁`, `g₂`. -/
def upEdgeEquiv {B' : Type*} [PartialOrder B'] {w₁' w₂' : B' → ℕ}
    (e : B ≃o B') (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁' (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂' (e b))) (I : FinLowerSet B) :
    UpEdge B w₁ w₂ I ≃ UpEdge B' w₁' w₂' (FinLowerSet.mapOrderIso e I) :=
  Equiv.sigmaCongr
    (Equiv.subtypeEquiv e.toEquiv fun _ ↦ (FinLowerSet.isInsertionPoint_mapOrderIso_iff e).symm)
    fun q ↦ (g₁ q.1).prodCongr (g₂ q.1)

@[simp] theorem upEdgeEquiv_apply {B' : Type*} [PartialOrder B'] {w₁' w₂' : B' → ℕ}
    (e : B ≃o B') (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁' (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂' (e b))) (I : FinLowerSet B)
    (q : B) (hq : I.IsInsertionPoint q) (c₁ : Fin (w₁ q)) (c₂ : Fin (w₂ q)) :
    upEdgeEquiv e g₁ g₂ I ⟨⟨q, hq⟩, (c₁, c₂)⟩ =
      ⟨⟨e q, (FinLowerSet.isInsertionPoint_mapOrderIso_iff e).mpr hq⟩, (g₁ q c₁, g₂ q c₂)⟩ := by
  rfl

/-- Inverse color family `Fin (w b) ≃ Fin (w (e.symm b))` induced by `e : B ≃o B` and `g`. -/
def symmColorEquiv (e : B ≃o B) (g : ∀ b, Fin (w b) ≃ Fin (w (e b))) (b : B) :
    Fin (w b) ≃ Fin (w (e.symm b)) :=
  (finCongr (congrArg w (e.apply_symm_apply b).symm)).trans (g (e.symm b)).symm

@[simp] theorem symmColorEquiv_apply (e : B ≃o B) (g : ∀ b, Fin (w b) ≃ Fin (w (e b))) (b : B)
    (c : Fin (w b)) :
    symmColorEquiv e g b c =
      (g (e.symm b)).symm (finCongr (congrArg w (e.apply_symm_apply b).symm) c) := by rfl

/-- **Extended transpose dual** of `ψ`, conjugating `ψ` by an order automorphism `e : B ≃o B`, an
entry bijection `f : Fin r ≃ Fin r`, and color bijections `g₁`, `g₂`. -/
def BiweightedRCorrespondence.transposeDual (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (e : B ≃o B) (f : Fin r ≃ Fin r) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) : BiweightedRCorrespondence B w₁ w₂ r := fun I ↦
  ((downEdgeEquiv e g₁ g₂ I).sumCongr f).trans
    ((ψ (FinLowerSet.mapOrderIso e I)).trans (upEdgeEquiv e g₁ g₂ I).symm)

@[simp] theorem upEdgeEquiv_transposeDual_apply_inl (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (e : B ≃o B) (f : Fin r ≃ Fin r) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) (I : FinLowerSet B) (d : DownEdge B w₁ w₂ I) :
    upEdgeEquiv e g₁ g₂ I (ψ.transposeDual e f g₁ g₂ I (Sum.inl d)) =
      ψ (FinLowerSet.mapOrderIso e I) (Sum.inl (downEdgeEquiv e g₁ g₂ I d)) := by
  simp [BiweightedRCorrespondence.transposeDual]

@[simp] theorem upEdgeEquiv_transposeDual_apply_inr (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (e : B ≃o B) (f : Fin r ≃ Fin r) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) (I : FinLowerSet B) (k : Fin r) :
    upEdgeEquiv e g₁ g₂ I (ψ.transposeDual e f g₁ g₂ I (Sum.inr k)) =
      ψ (FinLowerSet.mapOrderIso e I) (Sum.inr (f k)) := by
  simp [BiweightedRCorrespondence.transposeDual]

private lemma symmColorEquiv_val_of_apply (e : B ≃o B) (g : ∀ b, Fin (w b) ≃ Fin (w (e b)))
    {a b : B} (hab : e a = b) (x : Fin (w a)) (y : Fin (w b)) (hxy : (g a x).1 = y.1) :
    x.1 = (symmColorEquiv e g b y).1 := by
  have ha : e.symm b = a := by rw [← hab, e.symm_apply_apply]
  subst hab
  have h1 : finCongr (congrArg w (e.apply_symm_apply (e a)).symm) y =
      finCongr (congrArg w (congrArg e ha.symm)) (g a x) := Fin.ext hxy.symm
  have h2 : ∀ (c : B) (hc : c = a) (z : Fin (w (e c))),
      ((g c).symm z).1 = ((g a).symm (finCongr (congrArg (fun t ↦ w (e t)) hc) z)).1 := by
    rintro c rfl z; rfl
  dsimp only [symmColorEquiv, Equiv.trans_apply]
  rw [h2 (e.symm (e a)) ha, h1]
  have hfin : finCongr (congrArg (fun t ↦ w (e t)) ha)
      (finCongr (congrArg w (congrArg e ha.symm)) (g a x)) = g a x := Fin.ext rfl
  rw [hfin, Equiv.symm_apply_apply]

private lemma upEdgeEquiv_symm_spec (e : B ≃o B) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) {I J : FinLowerSet B}
    (hJ : FinLowerSet.mapOrderIso e I = J) (u : UpEdge B w₁ w₂ (FinLowerSet.mapOrderIso e I))
    (v : UpEdge B w₁ w₂ J) (hq : u.1.1 = v.1.1) (hc₁ : u.2.1.1 = v.2.1.1)
    (hc₂ : u.2.2.1 = v.2.2.1) :
    let u' := (upEdgeEquiv e g₁ g₂ I).symm u
    u'.1.1 = e.symm v.1.1 ∧ u'.2.1.1 = (symmColorEquiv e g₁ v.1.1 v.2.1).1 ∧
      u'.2.2.1 = (symmColorEquiv e g₂ v.1.1 v.2.2).1 := by
  subst hJ
  have huv : u = v := by
    rcases u with ⟨⟨q₁, _⟩, ⟨a₁, b₁⟩⟩; rcases v with ⟨⟨q₂, _⟩, ⟨a₂, b₂⟩⟩
    dsimp only at hq hc₁ hc₂; subst hq
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hc₁) (Fin.ext hc₂)))
  subst huv
  set u' := (upEdgeEquiv e g₁ g₂ I).symm u
  have happly : upEdgeEquiv e g₁ g₂ I u' = u := (upEdgeEquiv e g₁ g₂ I).apply_symm_apply u
  have hq' : e u'.1.1 = u.1.1 := congrArg (fun z ↦ z.1.1) happly
  have hvals : ∀ {p q : B} (hpq : p = q) (x : Fin (w₁ p) × Fin (w₂ p))
      (y : Fin (w₁ q) × Fin (w₂ q)), HEq x y → x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 := by
    rintro p _ rfl x y h; cases eq_of_heq h; exact ⟨rfl, rfl⟩
  obtain ⟨hc1', hc2'⟩ := hvals hq' (upEdgeEquiv e g₁ g₂ I u').2 u.2 (congr_arg_heq Sigma.snd happly)
  exact ⟨by rw [← hq', e.symm_apply_apply],
    symmColorEquiv_val_of_apply e g₁ hq' u'.2.1 u.2.1 hc1',
    symmColorEquiv_val_of_apply e g₂ hq' u'.2.2 u.2.2 hc2'⟩

private lemma psi_congr_val (ψ : BiweightedRCorrespondence B w₁ w₂ r) {I J : FinLowerSet B}
    (hIJ : I = J) (x : DownEdge B w₁ w₂ I ⊕ Fin r) (y : DownEdge B w₁ w₂ J ⊕ Fin r)
    (hxy : HEq x y) :
    (ψ I x).1.1 = (ψ J y).1.1 ∧ (ψ I x).2.1.1 = (ψ J y).2.1.1 ∧
      (ψ I x).2.2.1 = (ψ J y).2.2.1 := by
  subst hIJ; cases eq_of_heq hxy; exact ⟨rfl, rfl, rfl⟩

private lemma cov_eq_cast_cov {u v : FinLowerSet B} {q : B} (hq : u.IsInsertionPoint q)
    (heq : v = u.insertPoint hq) (c : Fin (w q)) :
    FinLowerSet.CoverEdge.cov hq heq c =
      (FinLowerSet.CoverEdge.cov hq rfl c).cast rfl heq.symm := by
  subst heq; exact (FinLowerSet.CoverEdge.cast_rfl _).symm

/-- Cell-level extended transpose equivariance of `PaperLib.Order.biweightedCellStep`. -/
theorem biweightedCellStep_transposeDual [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (e : B ≃o B) (f : Fin r ≃ Fin r) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) {t x y : FinLowerSet B}
    (a₁ : FinLowerSet.CoverEdge w₁ t x) (a₂ : FinLowerSet.CoverEdge w₂ t y) (α : Option (Fin r))
    (hα : α.isSome → a₁.isRefl ∧ a₂.isRefl) :
    let out := biweightedCellStep ψ a₁ a₂ α hα
    let a₁' := a₁.mapOrderIso e.symm (symmColorEquiv e g₁)
    let a₂' := a₂.mapOrderIso e.symm (symmColorEquiv e g₂)
    let out' := biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' (α.map f.symm)
      (by simpa [a₁', a₂'] using hα)
    ∃ hne : out'.neNode = FinLowerSet.mapOrderIso e.symm out.neNode,
      out'.north = (out.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hne.symm ∧
      out'.east = (out.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hne.symm := by
  dsimp only
  rcases a₁ with rfl | @⟨qx, hqx, rfl, c₁⟩ <;> rcases a₂ with rfl | @⟨qy, hqy, rfl, c₂⟩
  · cases α with
    | none =>
      simp only [Option.map_none]
      have hsub : ∀ (a₁' : FinLowerSet.CoverEdge w₁ (FinLowerSet.mapOrderIso e.symm t)
              (FinLowerSet.mapOrderIso e.symm t))
          (a₂' : FinLowerSet.CoverEdge w₂ (FinLowerSet.mapOrderIso e.symm t)
              (FinLowerSet.mapOrderIso e.symm t))
          (ha₁ : a₁' = .refl rfl) (ha₂ : a₂' = .refl rfl),
          ∃ hne : (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' none
              (fun h ↦ absurd h (by simp))).neNode =
            FinLowerSet.mapOrderIso e.symm
              (biweightedCellStep ψ (.refl rfl) (.refl rfl) none
                (fun h ↦ absurd h (by simp))).neNode,
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' none
              (fun h ↦ absurd h (by simp))).north =
              ((biweightedCellStep ψ (.refl rfl) (.refl rfl) none
                (fun h ↦ absurd h (by simp))).north.mapOrderIso e.symm
                (symmColorEquiv e g₁)).cast rfl hne.symm ∧
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' none
              (fun h ↦ absurd h (by simp))).east =
              ((biweightedCellStep ψ (.refl rfl) (.refl rfl) none
                (fun h ↦ absurd h (by simp))).east.mapOrderIso e.symm
                (symmColorEquiv e g₂)).cast rfl hne.symm := by
        rintro _ _ rfl rfl
        have hcast : ∀ (o₁ : CellOutput w₁ w₂ (FinLowerSet.mapOrderIso e.symm t)
                (FinLowerSet.mapOrderIso e.symm t))
            (o₂ : CellOutput w₁ w₂ t t)
            (h₁ : o₁ = ⟨_, .refl rfl, .refl rfl⟩) (h₂ : o₂ = ⟨_, .refl rfl, .refl rfl⟩),
            ∃ hne : o₁.neNode = FinLowerSet.mapOrderIso e.symm o₂.neNode,
              o₁.north = (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hne.symm ∧
              o₁.east = (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hne.symm := by
          rintro _ _ rfl rfl
          refine ⟨rfl, ?_, ?_⟩ <;>
            simp only [FinLowerSet.CoverEdge.mapOrderIso_refl, FinLowerSet.CoverEdge.cast_refl]
        exact hcast _ _ (biweightedCellStep_refl_refl_none _ _)
          (biweightedCellStep_refl_refl_none _ _)
      exact hsub _ _ (FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _)
        (FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _)
    | some k =>
      simp only [Option.map_some]
      have hsub : ∀ (a₁' : FinLowerSet.CoverEdge w₁ (FinLowerSet.mapOrderIso e.symm t)
              (FinLowerSet.mapOrderIso e.symm t))
          (a₂' : FinLowerSet.CoverEdge w₂ (FinLowerSet.mapOrderIso e.symm t)
              (FinLowerSet.mapOrderIso e.symm t))
          (ha₁ : a₁' = .refl rfl) (ha₂ : a₂' = .refl rfl)
          (hα' : (some (f.symm k)).isSome → a₁'.isRefl ∧ a₂'.isRefl),
          ∃ hne : (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' (some (f.symm k))
              hα').neNode =
            FinLowerSet.mapOrderIso e.symm
              (biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) (some k)
                (fun _ ↦ ⟨trivial, trivial⟩)).neNode,
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' (some (f.symm k))
              hα').north =
              ((biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) (some k)
                (fun _ ↦ ⟨trivial, trivial⟩)).north.mapOrderIso e.symm
                (symmColorEquiv e g₁)).cast rfl hne.symm ∧
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂) a₁' a₂' (some (f.symm k))
              hα').east =
              ((biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) (some k)
                (fun _ ↦ ⟨trivial, trivial⟩)).east.mapOrderIso e.symm
                (symmColorEquiv e g₂)).cast rfl hne.symm := by
        rintro _ _ rfl rfl _
        have he : FinLowerSet.mapOrderIso e (FinLowerSet.mapOrderIso e.symm t) = t := by
          rw [← FinLowerSet.mapOrderIso_symm, OrderIso.apply_symm_apply]
        have hψ := psi_congr_val ψ he (Sum.inr (f (f.symm k))) (Sum.inr k)
          (by rw [he, f.apply_symm_apply])
        obtain ⟨hq, hc₁, hc₂⟩ := upEdgeEquiv_symm_spec e g₁ g₂ he _ (ψ t (Sum.inr k))
          hψ.1 hψ.2.1 hψ.2.2
        have hne : (biweightedCellStep (ψ.transposeDual e f g₁ g₂)
            (.refl (u := FinLowerSet.mapOrderIso e.symm t) rfl)
            (.refl (u := FinLowerSet.mapOrderIso e.symm t) rfl) (some (f.symm k))
            (fun _ ↦ ⟨trivial, trivial⟩)).neNode =
            FinLowerSet.mapOrderIso e.symm
              (biweightedCellStep ψ (.refl (u := t) rfl) (.refl (u := t) rfl) (some k)
                (fun _ ↦ ⟨trivial, trivial⟩)).neNode := by
          rw [biweightedCellStep_refl_refl_some, biweightedCellStep_refl_refl_some]; dsimp only
          ext z; simp only [FinLowerSet.mem_insertPoint_iff, FinLowerSet.mem_mapOrderIso_iff,
            OrderIso.symm_symm, BiweightedRCorrespondence.transposeDual, Equiv.trans_apply,
            Equiv.sumCongr_apply, Sum.map_inr]
          exact or_congr_left
            ⟨fun h ↦ by rw [h, hq, e.apply_symm_apply],
             fun h ↦ by rw [hq, ← h, e.symm_apply_apply]⟩
        refine ⟨hne, ?_, ?_⟩
        · have hcast : ∀ (o₁ : CellOutput w₁ w₂ (FinLowerSet.mapOrderIso e.symm t)
                (FinLowerSet.mapOrderIso e.symm t)) (o₂ : CellOutput w₁ w₂ t t)
              (h₁ : o₁ = ⟨_, .cov ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).2.1,
                .cov ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).2.2⟩)
              (h₂ : o₂ = ⟨_, .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.1,
                .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.2⟩)
              (hb : o₁.neNode = FinLowerSet.mapOrderIso e.symm o₂.neNode),
              o₁.north = (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hb.symm := by
            rintro _ _ rfl rfl _
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
            exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ hc₁
          exact hcast _ _ (biweightedCellStep_refl_refl_some _ _ _)
            (biweightedCellStep_refl_refl_some _ _ _) hne
        · have hcast : ∀ (o₁ : CellOutput w₁ w₂ (FinLowerSet.mapOrderIso e.symm t)
                (FinLowerSet.mapOrderIso e.symm t)) (o₂ : CellOutput w₁ w₂ t t)
              (h₁ : o₁ = ⟨_, .cov ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).2.1,
                .cov ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) _ (Sum.inr (f.symm k))).2.2⟩)
              (h₂ : o₂ = ⟨_, .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.1,
                .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.2⟩)
              (hb : o₁.neNode = FinLowerSet.mapOrderIso e.symm o₂.neNode),
              o₁.east = (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hb.symm := by
            rintro _ _ rfl rfl _
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
            exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ hc₂
          exact hcast _ _ (biweightedCellStep_refl_refl_some _ _ _)
            (biweightedCellStep_refl_refl_some _ _ _) hne
      exact hsub _ _ (FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _)
        (FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _) _
  · cases α with
    | some _ => exact False.elim (hα rfl).2
    | none =>
      simp only [Option.map_none]
      have hy' := (FinLowerSet.mapOrderIso_insertPoint e.symm t hqy).symm
      set hqy' := (FinLowerSet.isInsertionPoint_mapOrderIso_iff e.symm).mpr hqy
      obtain ⟨hne0, hnorth0, heast0⟩ := biweightedCellStep_congr (ψ.transposeDual e f g₁ g₂)
        rfl rfl hy'
        ((FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _).trans
          (FinLowerSet.CoverEdge.cast_rfl _).symm)
        ((FinLowerSet.CoverEdge.mapOrderIso_cov _ _ _ _ _).trans (cov_eq_cast_cov hqy' hy'.symm _))
        none (fun h ↦ absurd h (by simp)) (fun h ↦ absurd h (by simp))
      have hne : (biweightedCellStep (ψ.transposeDual e f g₁ g₂)
            ((FinLowerSet.CoverEdge.refl rfl).mapOrderIso e.symm (symmColorEquiv e g₁))
            ((FinLowerSet.CoverEdge.cov hqy rfl c₂).mapOrderIso e.symm (symmColorEquiv e g₂))
            none (fun h ↦ absurd h (by simp))).neNode =
          FinLowerSet.mapOrderIso e.symm
            (biweightedCellStep ψ (.refl rfl) (.cov hqy rfl c₂) none
              (fun h ↦ absurd h (by simp))).neNode := by
        rw [hne0, biweightedCellStep_refl_cov, biweightedCellStep_refl_cov]; exact hy'
      refine ⟨hne, ?_, ?_⟩
      · rw [hnorth0]
        have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
            (h₁ : o₁ = ⟨_, .refl rfl, .cov hqy' rfl (symmColorEquiv e g₂ qy c₂)⟩)
            (h₂ : o₂ = ⟨_, .refl rfl, .cov hqy rfl c₂⟩) (hb₁ : o₁.neNode = z)
            (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
            o₁.north.cast hy' hb₁ =
              (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hb₂ := by
          rintro _ _ _ rfl rfl _ _
          simp only [FinLowerSet.CoverEdge.mapOrderIso_refl, FinLowerSet.CoverEdge.cast_refl]
        exact hsub _ _ _ (biweightedCellStep_refl_cov _ _ _)
          (biweightedCellStep_refl_cov _ _ _) _ _
      · rw [heast0]
        have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
            (h₁ : o₁ = ⟨_, .refl rfl, .cov hqy' rfl (symmColorEquiv e g₂ qy c₂)⟩)
            (h₂ : o₂ = ⟨_, .refl rfl, .cov hqy rfl c₂⟩) (hb₁ : o₁.neNode = z)
            (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
            o₁.east.cast rfl hb₁ =
              (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hb₂ := by
          rintro _ _ _ rfl rfl _ _
          simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
        exact hsub _ _ _ (biweightedCellStep_refl_cov _ _ _)
          (biweightedCellStep_refl_cov _ _ _) _ _
  · cases α with
    | some _ => exact False.elim (hα rfl).1
    | none =>
      simp only [Option.map_none]
      have hx' := (FinLowerSet.mapOrderIso_insertPoint e.symm t hqx).symm
      set hqx' := (FinLowerSet.isInsertionPoint_mapOrderIso_iff e.symm).mpr hqx
      obtain ⟨hne0, hnorth0, heast0⟩ := biweightedCellStep_congr (ψ.transposeDual e f g₁ g₂)
        rfl hx' rfl
        ((FinLowerSet.CoverEdge.mapOrderIso_cov _ _ _ _ _).trans (cov_eq_cast_cov hqx' hx'.symm _))
        ((FinLowerSet.CoverEdge.mapOrderIso_refl _ _ _).trans
          (FinLowerSet.CoverEdge.cast_rfl _).symm)
        none (fun h ↦ absurd h (by simp)) (fun h ↦ absurd h (by simp))
      have hne : (biweightedCellStep (ψ.transposeDual e f g₁ g₂)
            ((FinLowerSet.CoverEdge.cov hqx rfl c₁).mapOrderIso e.symm (symmColorEquiv e g₁))
            ((FinLowerSet.CoverEdge.refl rfl).mapOrderIso e.symm (symmColorEquiv e g₂))
            none (fun h ↦ absurd h (by simp))).neNode =
          FinLowerSet.mapOrderIso e.symm
            (biweightedCellStep ψ (.cov hqx rfl c₁) (.refl rfl) none
              (fun h ↦ absurd h (by simp))).neNode := by
        rw [hne0, biweightedCellStep_cov_refl, biweightedCellStep_cov_refl]; exact hx'
      refine ⟨hne, ?_, ?_⟩
      · rw [hnorth0]
        have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
            (h₁ : o₁ = ⟨_, .cov hqx' rfl (symmColorEquiv e g₁ qx c₁), .refl rfl⟩)
            (h₂ : o₂ = ⟨_, .cov hqx rfl c₁, .refl rfl⟩) (hb₁ : o₁.neNode = z)
            (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
            o₁.north.cast rfl hb₁ =
              (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hb₂ := by
          rintro _ _ _ rfl rfl _ _
          simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
        exact hsub _ _ _ (biweightedCellStep_cov_refl _ _ _)
          (biweightedCellStep_cov_refl _ _ _) _ _
      · rw [heast0]
        have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
            (h₁ : o₁ = ⟨_, .cov hqx' rfl (symmColorEquiv e g₁ qx c₁), .refl rfl⟩)
            (h₂ : o₂ = ⟨_, .cov hqx rfl c₁, .refl rfl⟩) (hb₁ : o₁.neNode = z)
            (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
            o₁.east.cast hx' hb₁ =
              (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hb₂ := by
          rintro _ _ _ rfl rfl _ _
          simp only [FinLowerSet.CoverEdge.mapOrderIso_refl, FinLowerSet.CoverEdge.cast_refl]
        exact hsub _ _ _ (biweightedCellStep_cov_refl _ _ _)
          (biweightedCellStep_cov_refl _ _ _) _ _
  · cases α with
    | some _ => exact False.elim (hα rfl).1
    | none =>
      simp only [Option.map_none]
      have hx' := (FinLowerSet.mapOrderIso_insertPoint e.symm t hqx).symm
      have hy' := (FinLowerSet.mapOrderIso_insertPoint e.symm t hqy).symm
      set hqx' := (FinLowerSet.isInsertionPoint_mapOrderIso_iff e.symm).mpr hqx
      set hqy' := (FinLowerSet.isInsertionPoint_mapOrderIso_iff e.symm).mpr hqy
      obtain ⟨hne0, hnorth0, heast0⟩ := biweightedCellStep_congr (ψ.transposeDual e f g₁ g₂)
        rfl hx' hy'
        ((FinLowerSet.CoverEdge.mapOrderIso_cov e.symm (symmColorEquiv e g₁) hqx rfl c₁).trans
          (cov_eq_cast_cov hqx' hx'.symm (symmColorEquiv e g₁ qx c₁)))
        ((FinLowerSet.CoverEdge.mapOrderIso_cov e.symm (symmColorEquiv e g₂) hqy rfl c₂).trans
          (cov_eq_cast_cov hqy' hy'.symm (symmColorEquiv e g₂ qy c₂)))
        none (fun h ↦ absurd h (by simp)) (fun h ↦ absurd h (by simp))
      by_cases hq : qx = qy
      · subst hq
        have he : FinLowerSet.mapOrderIso e ((FinLowerSet.mapOrderIso e.symm t).insertPoint hqx') =
            t.insertPoint hqx := by
          rw [hx', ← FinLowerSet.mapOrderIso_symm, OrderIso.apply_symm_apply]
        have harg : HEq
            (Sum.inl (downEdgeEquiv e g₁ g₂ ((FinLowerSet.mapOrderIso e.symm t).insertPoint hqx')
              ⟨⟨e.symm qx, (FinLowerSet.mapOrderIso e.symm t).maximal_insertPoint hqx'⟩,
                (symmColorEquiv e g₁ qx c₁, symmColorEquiv e g₂ qx c₂)⟩) :
              DownEdge B w₁ w₂ (FinLowerSet.mapOrderIso e
                ((FinLowerSet.mapOrderIso e.symm t).insertPoint hqx')) ⊕ Fin r)
            (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩ :
              DownEdge B w₁ w₂ (t.insertPoint hqx) ⊕ Fin r) := by
          have hsub : ∀ {I J : FinLowerSet B} (hIJ : I = J) (d₁ : DownEdge B w₁ w₂ I)
              (d₂ : DownEdge B w₁ w₂ J), d₁.1.1 = d₂.1.1 → d₁.2.1.1 = d₂.2.1.1 →
              d₁.2.2.1 = d₂.2.2.1 → HEq (Sum.inl d₁ : DownEdge B w₁ w₂ I ⊕ Fin r)
                (Sum.inl d₂ : DownEdge B w₁ w₂ J ⊕ Fin r) := by
            rintro I _ rfl ⟨⟨p₁, _⟩, ⟨a₁, b₁⟩⟩ ⟨⟨p₂, _⟩, ⟨a₂, b₂⟩⟩ hp ha hb
            dsimp only at hp ha hb; subst hp
            exact heq_of_eq (congrArg Sum.inl
              (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ha) (Fin.ext hb)))))
          refine hsub he _ _ (e.apply_symm_apply qx) ?_ ?_
          · change (g₁ (e.symm qx) (symmColorEquiv e g₁ qx c₁)).1 = c₁.1; simp [symmColorEquiv]
          · change (g₂ (e.symm qx) (symmColorEquiv e g₂ qx c₂)).1 = c₂.1; simp [symmColorEquiv]
        have hψ := psi_congr_val ψ he _ _ harg
        obtain ⟨hqz, hc₁, hc₂⟩ := upEdgeEquiv_symm_spec e g₁ g₂ he _ _ hψ.1 hψ.2.1 hψ.2.2
        have hne1 :
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂)
              (.cov hqx' rfl (symmColorEquiv e g₁ qx c₁))
              (.cov hqx' rfl (symmColorEquiv e g₂ qx c₂))
              none (fun h ↦ absurd h (by simp))).neNode =
            FinLowerSet.mapOrderIso e.symm
              (biweightedCellStep ψ (.cov hqx rfl c₁) (.cov hqx rfl c₂)
                none (fun h ↦ absurd h (by simp))).neNode := by
          rw [biweightedCellStep_cov_cov_eq, biweightedCellStep_cov_cov_eq]; dsimp only
          ext z; simp only [FinLowerSet.mem_insertPoint_iff, FinLowerSet.mem_mapOrderIso_iff,
            OrderIso.symm_symm, BiweightedRCorrespondence.transposeDual, Equiv.trans_apply,
            Equiv.sumCongr_apply, Sum.map_inl]
          exact or_congr
            ⟨fun h ↦ by rw [h, hqz, e.apply_symm_apply],
             fun h ↦ by rw [hqz, ← h, e.symm_apply_apply]⟩
            (or_congr_left
              ⟨fun h ↦ by rw [h, e.apply_symm_apply],
               fun h ↦ by rw [← h, e.symm_apply_apply]⟩)
        refine ⟨hne0.trans hne1, ?_, ?_⟩
        · rw [hnorth0]
          set u₁ := (FinLowerSet.mapOrderIso e.symm t).insertPoint hqx'
          set u₂ := t.insertPoint hqx
          let hmx := (FinLowerSet.mapOrderIso e.symm t).maximal_insertPoint hqx'
          have hsub : ∀ (o₁ : CellOutput w₁ w₂ u₁ u₁) (o₂ : CellOutput w₁ w₂ u₂ u₂)
              (z : FinLowerSet B)
              (h₁ : o₁ = ⟨_, .cov ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).2.1,
                .cov ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).2.2⟩)
              (h₂ : o₂ = ⟨_, .cov (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩,
                    (c₁, c₂)⟩)).1.2 rfl
                  (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).2.1,
                .cov (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).1.2 rfl
                  (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).2.2⟩)
              (hb₁ : o₁.neNode = z) (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
              o₁.north.cast hy' hb₁ =
                (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hb₂ := by
            rintro _ _ _ rfl rfl _ _
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
            exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ hc₁
          exact hsub _ _ _ (biweightedCellStep_cov_cov_eq _ _ _ _)
            (biweightedCellStep_cov_cov_eq _ _ _ _) _ _
        · rw [heast0]
          set u₁ := (FinLowerSet.mapOrderIso e.symm t).insertPoint hqx'
          set u₂ := t.insertPoint hqx
          let hmx := (FinLowerSet.mapOrderIso e.symm t).maximal_insertPoint hqx'
          have hsub : ∀ (o₁ : CellOutput w₁ w₂ u₁ u₁) (o₂ : CellOutput w₁ w₂ u₂ u₂)
              (z : FinLowerSet B)
              (h₁ : o₁ = ⟨_, .cov ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).2.1,
                .cov ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).1.2 rfl
                  ((ψ.transposeDual e f g₁ g₂) u₁
                  (Sum.inl ⟨⟨e.symm qx, hmx⟩, (symmColorEquiv e g₁ qx c₁,
                    symmColorEquiv e g₂ qx c₂)⟩)).2.2⟩)
              (h₂ : o₂ = ⟨_, .cov (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩,
                    (c₁, c₂)⟩)).1.2 rfl
                  (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).2.1,
                .cov (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).1.2 rfl
                  (ψ u₂ (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, c₂)⟩)).2.2⟩)
              (hb₁ : o₁.neNode = z) (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
              o₁.east.cast hx' hb₁ =
                (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hb₂ := by
            rintro _ _ _ rfl rfl _ _
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
            exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ hc₂
          exact hsub _ _ _ (biweightedCellStep_cov_cov_eq _ _ _ _)
            (biweightedCellStep_cov_cov_eq _ _ _ _) _ _
      · have hq' : e.symm qx ≠ e.symm qy := fun h ↦ hq (e.symm.injective h)
        have hne1 :
            (biweightedCellStep (ψ.transposeDual e f g₁ g₂)
              (.cov hqx' rfl (symmColorEquiv e g₁ qx c₁))
              (.cov hqy' rfl (symmColorEquiv e g₂ qy c₂))
              none (fun h ↦ absurd h (by simp))).neNode =
            FinLowerSet.mapOrderIso e.symm
              (biweightedCellStep ψ (.cov hqx rfl c₁) (.cov hqy rfl c₂)
                none (fun h ↦ absurd h (by simp))).neNode := by
          rw [biweightedCellStep_cov_cov_ne _ _ _ hq', biweightedCellStep_cov_cov_ne _ _ _ hq]
          dsimp only; ext z
          simp only [FinLowerSet.mem_insertPoint_iff, FinLowerSet.mem_mapOrderIso_iff,
            OrderIso.eq_symm_apply, OrderIso.symm_symm]
        refine ⟨hne0.trans hne1, ?_, ?_⟩
        · rw [hnorth0]
          have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
              (h₁ : o₁ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy' hqx' hq'.symm)
                  (FinLowerSet.insertPoint_insertPoint_comm hqx' hqy' hq')
                  (symmColorEquiv e g₁ qx c₁),
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx' hqy' hq')
                  rfl (symmColorEquiv e g₂ qy c₂)⟩)
              (h₂ : o₂ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx (Ne.symm hq))
                  (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hq) c₁,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq) rfl c₂⟩)
              (hb₁ : o₁.neNode = z) (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
              o₁.north.cast hy' hb₁ =
                (o₂.north.mapOrderIso e.symm (symmColorEquiv e g₁)).cast rfl hb₂ := by
            rintro _ _ _ rfl rfl _ _
            dsimp only
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
          exact hsub _ _ _ (biweightedCellStep_cov_cov_ne _ _ _ hq' _ _)
            (biweightedCellStep_cov_cov_ne _ _ _ hq _ _) _ _
        · rw [heast0]
          have hsub : ∀ (o₁ : CellOutput w₁ w₂ _ _) (o₂ : CellOutput w₁ w₂ _ _) (z : FinLowerSet B)
              (h₁ : o₁ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy' hqx' hq'.symm)
                  (FinLowerSet.insertPoint_insertPoint_comm hqx' hqy' hq')
                  (symmColorEquiv e g₁ qx c₁),
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx' hqy' hq')
                  rfl (symmColorEquiv e g₂ qy c₂)⟩)
              (h₂ : o₂ = ⟨_,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx (Ne.symm hq))
                  (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hq) c₁,
                .cov (FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq) rfl c₂⟩)
              (hb₁ : o₁.neNode = z) (hb₂ : FinLowerSet.mapOrderIso e.symm o₂.neNode = z),
              o₁.east.cast hx' hb₁ =
                (o₂.east.mapOrderIso e.symm (symmColorEquiv e g₂)).cast rfl hb₂ := by
            rintro _ _ _ rfl rfl _ _
            dsimp only
            simp only [FinLowerSet.CoverEdge.mapOrderIso_cov, FinLowerSet.CoverEdge.cast_cov]
          exact hsub _ _ _ (biweightedCellStep_cov_cov_ne _ _ _ hq' _ _)
            (biweightedCellStep_cov_cov_ne _ _ _ hq _ _) _ _

/-- **Extended transpose duality for biweighted growth diagrams**: conjugating `ψ` by `(e, f, g₁,
g₂)` and transforming `α` via `f.symm` transports every vertex by `FinLowerSet.mapOrderIso e.symm`
and transports both the north and east boundary chains by `(e.symm, g₁⁻¹, g₂⁻¹)`. -/
theorem growthDiagram_transposeDual [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (e : B ≃o B) (f : Fin r ≃ Fin r) (g₁ : ∀ b, Fin (w₁ b) ≃ Fin (w₁ (e b)))
    (g₂ : ∀ b, Fin (w₂ b) ≃ Fin (w₂ (e b))) (α : Fin m → Fin n → Option (Fin r))
    (hα : IsGenPermMatrix α) :
    let D := growthDiagram ψ α hα
    let D' := growthDiagram (ψ.transposeDual e f g₁ g₂) (fun i j ↦ (α i j).map f.symm)
      (hα.mapOption f.symm)
    (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
      D'.node i j = FinLowerSet.mapOrderIso e.symm (D.node i j)) ∧
      D'.northBoundary = D.northBoundary.mapOrderIso e.symm (symmColorEquiv e g₁) ∧
      D'.eastBoundary = D.eastBoundary.mapOrderIso e.symm (symmColorEquiv e g₂) := by
  intro D D'
  have hgrid : ∀ (j : Fin (n + 1)),
      (∀ i : Fin (m + 1), D'.node i j = FinLowerSet.mapOrderIso e.symm (D.node i j)) ∧
      (∀ i : Fin m, ∃ hi₁ : FinLowerSet.mapOrderIso e.symm (D.node i.castSucc j) =
          D'.node i.castSucc j,
        ∃ hi₂ : FinLowerSet.mapOrderIso e.symm (D.node i.succ j) = D'.node i.succ j,
          D'.horizEdge i j =
            ((D.horizEdge i j).mapOrderIso e.symm (symmColorEquiv e g₁)).cast hi₁ hi₂) ∧
      (∀ j' : Fin n, j'.1 < j.1 → ∀ i : Fin (m + 1),
        ∃ hj₁ : FinLowerSet.mapOrderIso e.symm (D.node i j'.castSucc) = D'.node i j'.castSucc,
        ∃ hj₂ : FinLowerSet.mapOrderIso e.symm (D.node i j'.succ) = D'.node i j'.succ,
          D'.vertEdge i j' =
            ((D.vertEdge i j').mapOrderIso e.symm (symmColorEquiv e g₂)).cast hj₁ hj₂) := by
    intro j; refine Fin.induction ?_ ?_ j
    · exact ⟨fun i ↦ by simp [D, D'], fun i ↦ ⟨by simp [D, D'], by simp [D, D'], by simp [D, D']⟩,
        fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩
    · intro j ⟨ih_node, ih_horiz, ih_vert_prev⟩
      have hcol : ∀ (i : Fin (m + 1)),
          (D'.node i j.succ = FinLowerSet.mapOrderIso e.symm (D.node i j.succ)) ∧
          (∃ h₁ : FinLowerSet.mapOrderIso e.symm (D.node i j.castSucc) = D'.node i j.castSucc,
           ∃ h₂ : FinLowerSet.mapOrderIso e.symm (D.node i j.succ) = D'.node i j.succ,
             D'.vertEdge i j =
               ((D.vertEdge i j).mapOrderIso e.symm (symmColorEquiv e g₂)).cast h₁ h₂) ∧
          (∀ i' : Fin m, i'.1 < i.1 →
            ∃ h₁ : FinLowerSet.mapOrderIso e.symm (D.node i'.castSucc j.succ) =
              D'.node i'.castSucc j.succ,
            ∃ h₂ : FinLowerSet.mapOrderIso e.symm (D.node i'.succ j.succ) = D'.node i'.succ j.succ,
              D'.horizEdge i' j.succ =
                ((D.horizEdge i' j.succ).mapOrderIso e.symm (symmColorEquiv e g₁)).cast h₁ h₂) := by
        intro i; refine Fin.induction ?_ ?_ i
        · exact ⟨by simp [D, D'], ⟨by simp [D, D'], by simp [D, D'], by simp [D, D']⟩,
            fun i' hi' ↦ absurd hi' (Nat.not_lt_zero _)⟩
        · intro i ⟨_, ⟨h1v, h2v, ih_vert⟩, ih_h_prev⟩
          obtain ⟨h1h, h2h, ih_h⟩ := ih_horiz i
          obtain ⟨hne1, hnorth1, heast1⟩ := biweightedCellStep_congr (ψ.transposeDual e f g₁ g₂)
            h1v h2h h2v ih_h ih_vert ((α i j).map f.symm)
            (by simpa using growthDiagram_cell_valid ψ α hα i j)
            (growthDiagram_cell_valid (ψ.transposeDual e f g₁ g₂)
              (fun i' j' ↦ (α i' j').map f.symm) (hα.mapOption f.symm) i j)
          obtain ⟨hne2, hnorth2, heast2⟩ := biweightedCellStep_transposeDual ψ e f g₁ g₂
            (D.horizEdge i j.castSucc) (D.vertEdge i.castSucc j) (α i j)
            (growthDiagram_cell_valid ψ α hα i j)
          have hne : D'.node i.succ j.succ =
              FinLowerSet.mapOrderIso e.symm (D.node i.succ j.succ) := by
            have h1 := growthDiagram_node_succ_succ (ψ.transposeDual e f g₁ g₂)
              (fun i' j' ↦ (α i' j').map f.symm) (hα.mapOption f.symm) i j
            have h2 := growthDiagram_node_succ_succ ψ α hα i j
            change D'.node i.succ j.succ = _ at h1
            change D.node i.succ j.succ = _ at h2
            rw [h1, h2]
            exact hne1.trans hne2
          refine ⟨hne, ⟨(ih_node i.succ).symm, hne.symm, ?_⟩, fun i' hi' ↦ ?_⟩
          · have h1 := growthDiagram_vertEdge_succ (ψ.transposeDual e f g₁ g₂)
              (fun i' j' ↦ (α i' j').map f.symm) (hα.mapOption f.symm) i j
            have h2 := growthDiagram_vertEdge_succ ψ α hα i j
            change D'.vertEdge i.succ j = _ at h1
            change D.vertEdge i.succ j = _ at h2
            rw [h1, h2, heast1, heast2, FinLowerSet.CoverEdge.mapOrderIso_cast,
              FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_cast,
              FinLowerSet.CoverEdge.cast_cast]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
            · exact ih_h_prev i' hlt
            · obtain rfl : i' = i := Fin.ext heq
              refine ⟨h2v, hne.symm, ?_⟩
              have h1 := growthDiagram_horizEdge_succ (ψ.transposeDual e f g₁ g₂)
                (fun i' j' ↦ (α i' j').map f.symm) (hα.mapOption f.symm) i' j
              have h2 := growthDiagram_horizEdge_succ ψ α hα i' j
              change D'.horizEdge i' j.succ = _ at h1
              change D.horizEdge i' j.succ = _ at h2
              rw [h1, h2, hnorth1, hnorth2, FinLowerSet.CoverEdge.mapOrderIso_cast,
                FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_cast,
                FinLowerSet.CoverEdge.cast_cast]
      refine ⟨fun i ↦ (hcol i).1, fun i ↦ (hcol (Fin.last m)).2.2 i i.2, fun j' hj' i ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · exact ih_vert_prev j' hlt i
      · obtain rfl : j' = j := Fin.ext heq; exact (hcol i).2.1
  have hnode : ∀ i j, D'.node i j = FinLowerSet.mapOrderIso e.symm (D.node i j) :=
    fun i j ↦ (hgrid j).1 i
  refine ⟨hnode, CoverChain.ext (fun i ↦ hnode i (Fin.last n)) fun i ↦ ?_,
    CoverChain.ext (fun j ↦ hnode (Fin.last m) j) fun j ↦ ?_⟩
  · obtain ⟨_, _, hh⟩ := (hgrid (Fin.last n)).2.1 i
    change (D'.horizEdge i (Fin.last n)).cast _ _ =
      (D.horizEdge i (Fin.last n)).mapOrderIso e.symm (symmColorEquiv e g₁)
    rw [hh, FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_rfl]
  · obtain ⟨_, _, hv⟩ := (hgrid (Fin.last n)).2.2 j j.2 (Fin.last m)
    change (D'.vertEdge (Fin.last m) j).cast _ _ =
      (D.vertEdge (Fin.last m) j).mapOrderIso e.symm (symmColorEquiv e g₂)
    rw [hv, FinLowerSet.CoverEdge.cast_cast, FinLowerSet.CoverEdge.cast_rfl]

end Dualities

/-! ### 2. Computable RSK Witness on `FinLowerSet (ℕ × ℕ)` -/

section RSKWitness

/-- Constant weight `1` with parameter `r = 1` is a differential weight on Young's lattice
`FinLowerSet (ℕ × ℕ)`. -/
theorem isDifferentialWeight_natProd : IsDifferentialWeight (fun _ : ℕ × ℕ ↦ 1) 1 :=
  isDifferentialWeight_const_one_iff_isDifferentialPoset.mpr
    ⟨Nat.one_pos, FinLowerSet.isDifferentialPoset_natProd⟩

private lemma isCorner_symm_iff {I : FinLowerSet (ℕ × ℕ)} {p : ℕ × ℕ} :
    (YoungDiagram.orderIsoFinLowerSet.symm I).IsCorner p ↔ Maximal (· ∈ I) p := by
  rw [← YoungDiagram.maximal_mem_iff_isCorner]
  simp only [Maximal, YoungDiagram.mem_orderIsoFinLowerSet_symm]

private lemma isAddable_symm_iff {I : FinLowerSet (ℕ × ℕ)} {q : ℕ × ℕ} :
    (YoungDiagram.orderIsoFinLowerSet.symm I).IsAddable q ↔ I.IsInsertionPoint q := by
  rw [← YoungDiagram.isInsertionPoint_orderIsoFinLowerSet, OrderIso.apply_symm_apply]

private def youngRowShiftForward (I : FinLowerSet (ℕ × ℕ)) :
    DownEdge (ℕ × ℕ) (fun _ ↦ 1) (fun _ ↦ 1) I ⊕ Fin 1 →
    UpEdge (ℕ × ℕ) (fun _ ↦ 1) (fun _ ↦ 1) I
  | Sum.inl ⟨⟨p, hp⟩, _⟩ =>
    let μ := YoungDiagram.orderIsoFinLowerSet.symm I
    let a := YoungDiagram.rowShiftCornersEquiv μ
      ⟨p, YoungDiagram.mem_corners.mpr (isCorner_symm_iff.mpr hp)⟩
    ⟨⟨a.1, isAddable_symm_iff.mp (YoungDiagram.mem_addables.mp a.2.1)⟩, (0, 0)⟩
  | Sum.inr _ =>
    let μ := YoungDiagram.orderIsoFinLowerSet.symm I
    ⟨⟨(0, μ.rowLen 0), isAddable_symm_iff.mp (YoungDiagram.isAddable_zero_iff.mpr rfl)⟩, (0, 0)⟩

private def youngRowShiftBackward (I : FinLowerSet (ℕ × ℕ)) :
    UpEdge (ℕ × ℕ) (fun _ ↦ 1) (fun _ ↦ 1) I →
    DownEdge (ℕ × ℕ) (fun _ ↦ 1) (fun _ ↦ 1) I ⊕ Fin 1
  | ⟨⟨q, hq⟩, _⟩ =>
    let μ := YoungDiagram.orderIsoFinLowerSet.symm I
    if hr : q.1 = 0 then Sum.inr 0
    else
      let c := (YoungDiagram.rowShiftCornersEquiv μ).symm
        ⟨q, YoungDiagram.mem_addables.mpr (isAddable_symm_iff.mpr hq), hr⟩
      Sum.inl ⟨⟨c.1, isCorner_symm_iff.mp (YoungDiagram.mem_corners.mp c.2)⟩, (0, 0)⟩

/-- **Computable RSK row-shifting `R`-correspondence** on Young's lattice `FinLowerSet (ℕ × ℕ)`:
inserts into row `0` on `Sum.inr 0` and bumps each corner `(i, μ_i - 1)` into row `i + 1`. -/
def rskRCorrespondence : RCorrespondence (ℕ × ℕ) (fun _ ↦ 1) 1 := fun I ↦
  { toFun := youngRowShiftForward I
    invFun := youngRowShiftBackward I
    left_inv := fun x ↦ by
      cases x with
      | inl d =>
        rcases d with ⟨⟨p, hp⟩, ⟨c₁, c₂⟩⟩
        obtain rfl : c₁ = 0 := Fin.eq_zero c₁; obtain rfl : c₂ = 0 := Fin.eq_zero c₂
        dsimp only [youngRowShiftForward, youngRowShiftBackward]
        split_ifs with hr
        · rw [YoungDiagram.coe_rowShiftCornersEquiv_apply] at hr
          exact absurd hr (Nat.succ_ne_zero _)
        · congr 1; refine Sigma.ext (Subtype.ext ?_) (heq_of_eq rfl)
          let μ := YoungDiagram.orderIsoFinLowerSet.symm I
          exact congrArg (fun z : {c : ℕ × ℕ // c ∈ μ.corners} ↦ z.1)
            ((YoungDiagram.rowShiftCornersEquiv μ).symm_apply_apply
              ⟨p, YoungDiagram.mem_corners.mpr (isCorner_symm_iff.mpr hp)⟩)
      | inr k =>
        obtain rfl : k = 0 := Fin.eq_zero k; simp [youngRowShiftForward, youngRowShiftBackward]
    right_inv := fun u ↦ by
      rcases u with ⟨⟨q, hq⟩, ⟨c₁, c₂⟩⟩
      obtain rfl : c₁ = 0 := Fin.eq_zero c₁; obtain rfl : c₂ = 0 := Fin.eq_zero c₂
      dsimp only [youngRowShiftForward, youngRowShiftBackward]
      split_ifs with hr
      · dsimp only [youngRowShiftForward]; refine Sigma.ext (Subtype.ext ?_) (heq_of_eq rfl)
        rcases q with ⟨r, c⟩; dsimp only at hr; subst hr
        exact Prod.ext rfl (YoungDiagram.isAddable_zero_iff.mp (isAddable_symm_iff.mpr hq)).symm
      · dsimp only [youngRowShiftForward]; refine Sigma.ext (Subtype.ext ?_) (heq_of_eq rfl)
        let μ := YoungDiagram.orderIsoFinLowerSet.symm I
        exact congrArg (fun z : {a : ℕ × ℕ // a ∈ μ.addables ∧ a.1 ≠ 0} ↦ z.1)
          ((YoungDiagram.rowShiftCornersEquiv μ).apply_symm_apply
            ⟨q, YoungDiagram.mem_addables.mpr (isAddable_symm_iff.mpr hq), hr⟩) }

@[simp] theorem rskRCorrespondence_apply_inl (I : FinLowerSet (ℕ × ℕ))
    (p : {p : ℕ × ℕ // Maximal (· ∈ I) p}) (c : Fin 1 × Fin 1) :
    (rskRCorrespondence I (Sum.inl ⟨p, c⟩)).1.1 =
      (p.1.1 + 1, (YoungDiagram.orderIsoFinLowerSet.symm I).rowLen (p.1.1 + 1)) := by
  simp [rskRCorrespondence, youngRowShiftForward, YoungDiagram.coe_rowShiftCornersEquiv_apply]

@[simp] theorem rskRCorrespondence_apply_inr (I : FinLowerSet (ℕ × ℕ)) (k : Fin 1) :
    (rskRCorrespondence I (Sum.inr k)).1.1 =
      (0, (YoungDiagram.orderIsoFinLowerSet.symm I).rowLen 0) := by
  simp [rskRCorrespondence, youngRowShiftForward]

private lemma rowLen_symm_bot :
    (YoungDiagram.orderIsoFinLowerSet.symm (⊥ : FinLowerSet (ℕ × ℕ))).rowLen 0 = 0 := by
  by_contra h
  have hmem : (0, 0) ∈ YoungDiagram.orderIsoFinLowerSet.symm (⊥ : FinLowerSet (ℕ × ℕ)) :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact FinLowerSet.notMem_bot (0, 0) (YoungDiagram.mem_orderIsoFinLowerSet_symm.mp hmem)

private lemma rowLen_symm_insert_zero {h0 : (⊥ : FinLowerSet (ℕ × ℕ)).IsInsertionPoint (0, 0)} :
    (YoungDiagram.orderIsoFinLowerSet.symm ((⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0)).rowLen 0 =
      1 ∧
    (YoungDiagram.orderIsoFinLowerSet.symm ((⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0)).rowLen 1 =
      0 := by
  set μ := YoungDiagram.orderIsoFinLowerSet.symm ((⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0)
  have hmem : ∀ c : ℕ × ℕ, c ∈ μ ↔ c = (0, 0) := fun c ↦ by
    rw [YoungDiagram.mem_orderIsoFinLowerSet_symm, FinLowerSet.mem_insertPoint_iff]
    simp
  have h00 : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp ((hmem (0, 0)).mpr rfl)
  have h01 : ¬ (1 < μ.rowLen 0) := fun h ↦ by
    have := (hmem (0, 1)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); simp at this
  have h10 : ¬ (0 < μ.rowLen 1) := fun h ↦ by
    have := (hmem (1, 0)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); simp at this
  omega

private lemma rsk_bot_insert :
    (rskRCorrespondence (⊥ : FinLowerSet (ℕ × ℕ)) (Sum.inr 0)).1.1 = (0, 0) := by
  simp [rskRCorrespondence, youngRowShiftForward]

private lemma rsk_singleton_insert {h0 : (⊥ : FinLowerSet (ℕ × ℕ)).IsInsertionPoint (0, 0)} :
    (rskRCorrespondence ((⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0) (Sum.inr 0)).1.1 = (0, 1) := by
  simp [rskRCorrespondence, youngRowShiftForward, rowLen_symm_insert_zero.1]

private lemma rsk_singleton_bump {h0 : (⊥ : FinLowerSet (ℕ × ℕ)).IsInsertionPoint (0, 0)}
    (hm : Maximal (· ∈ (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0) (0, 0)) :
    (rskRCorrespondence ((⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0)
      (Sum.inl ⟨⟨(0, 0), hm⟩, (0, 0)⟩)).1.1 = (1, 0) := by
  simp [rskRCorrespondence, youngRowShiftForward, YoungDiagram.coe_rowShiftCornersEquiv_apply,
    rowLen_symm_insert_zero.2]

private lemma coverEdge_eq_refl_cast {B : Type*} [PartialOrder B] {w : B → ℕ}
    {u v t : FinLowerSet B} (e : FinLowerSet.CoverEdge w u v) (hr : e.isRefl)
    (hu : t = u) (hv : t = v) :
    e = (FinLowerSet.CoverEdge.refl (w := w) (u := t) rfl).cast hu hv := by
  cases e with
  | refl _ => simp
  | cov _ _ _ => exact False.elim hr

private lemma insertPoint_eq_of_eq {B : Type*} [PartialOrder B] {I : FinLowerSet B}
    {q₁ q₂ : B} (hq₁ : I.IsInsertionPoint q₁) (hq₂ : I.IsInsertionPoint q₂) (h : q₁ = q₂) :
    I.insertPoint hq₁ = I.insertPoint hq₂ := by
  subst h; rfl

/-- Non-vacuity check: the RSK growth diagram of the `2 × 2` identity permutation terminates at
the horizontal partition `(2) = {(0, 0), (0, 1)}`. -/
theorem rsk_growthDiagram_id_neNode :
    ((growthDiagram rskRCorrespondence
      (fun i j : Fin 2 ↦ if i = j then some (0 : Fin 1) else none)
      ((isGenPermMatrix_def _).mpr
        ⟨fun i j₁ j₂ h₁ h₂ ↦ by split_ifs at h₁ h₂ <;> simp_all,
         fun i₁ i₂ j h₁ h₂ ↦ by split_ifs at h₁ h₂ <;> simp_all⟩)).node 2 2).carrier =
      {(0, 0), (0, 1)} := by
  set α : Fin 2 → Fin 2 → Option (Fin 1) := fun i j ↦ if i = j then some 0 else none
  have hα : IsGenPermMatrix α := (isGenPermMatrix_def _).mpr
    ⟨fun i j₁ j₂ h₁ h₂ ↦ by simp only [α] at h₁ h₂; split_ifs at h₁ h₂ <;> simp_all,
     fun i₁ i₂ j h₁ h₂ ↦ by simp only [α] at h₁ h₂; split_ifs at h₁ h₂ <;> simp_all⟩
  set D := growthDiagram rskRCorrespondence α hα
  change (D.node 2 2).carrier = _
  have h0 : (⊥ : FinLowerSet (ℕ × ℕ)).IsInsertionPoint (0, 0) :=
    isAddable_symm_iff.mp (by rw [YoungDiagram.isAddable_zero_iff, rowLen_symm_bot])
  have h00_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 0).symm
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm
    (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm
    (coverEdge_eq_refl_cast (D.horizEdge 0 0) (by simp [D]) _ _)
    (coverEdge_eq_refl_cast (D.vertEdge 0 0) (by simp [D]) _ _)
    (α 0 0) (fun _ ↦ ⟨trivial, trivial⟩) (growthDiagram_cell_valid rskRCorrespondence α hα 0 0)
  have hn11 : D.node 1 1 = (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0 := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 0 0
    change D.node 1 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).neNode at h
    rw [h, h00_step.1]
    simp only [α, ↓reduceIte, biweightedCellStep_refl_refl_some]
    exact insertPoint_eq_of_eq _ h0 rsk_bot_insert
  have hv10 : D.vertEdge 1 0 =
      (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
        (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
    have h := growthDiagram_vertEdge_succ rskRCorrespondence α hα 0 0
    change D.vertEdge 1 0 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).east.cast _ _ at h
    rw [h, h00_step.2.2, FinLowerSet.CoverEdge.cast_cast]
    have hsub : ∀ (a : Option (Fin 1)) (ha : _) (h' : a = some 0) (hb : _),
        (biweightedCellStep rskRCorrespondence (FinLowerSet.CoverEdge.refl rfl)
          (FinLowerSet.CoverEdge.refl rfl) a ha).east.cast
          (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hb =
        (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
          (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
      rintro _ _ rfl _
      have hcast : ∀ (o : CellOutput (fun _ : ℕ × ℕ ↦ 1) (fun _ : ℕ × ℕ ↦ 1) ⊥ ⊥)
          (ho : o = ⟨_, .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.1,
            .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.2⟩) (hb : o.neNode = D.node 1 1),
          o.east.cast (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hb =
          (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
            (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
        rintro _ rfl _
        simp only [FinLowerSet.CoverEdge.cast_cov]
        exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
      exact hcast _ (biweightedCellStep_refl_refl_some rskRCorrespondence ⊥ 0) _
    exact hsub (α 0 0) _ (by simp [α]) _
  have hh01 : D.horizEdge 0 1 =
      (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
        (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
    have h := growthDiagram_horizEdge_succ rskRCorrespondence α hα 0 0
    change D.horizEdge 0 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).north.cast _ _ at h
    rw [h, h00_step.2.1, FinLowerSet.CoverEdge.cast_cast]
    have hsub : ∀ (a : Option (Fin 1)) (ha : _) (h' : a = some 0) (hb : _),
        (biweightedCellStep rskRCorrespondence (FinLowerSet.CoverEdge.refl rfl)
          (FinLowerSet.CoverEdge.refl rfl) a ha).north.cast
          (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hb =
        (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
          (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
      rintro _ _ rfl _
      have hcast : ∀ (o : CellOutput (fun _ : ℕ × ℕ ↦ 1) (fun _ : ℕ × ℕ ↦ 1) ⊥ ⊥)
          (ho : o = ⟨_, .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.1,
            .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.2⟩) (hb : o.neNode = D.node 1 1),
          o.north.cast (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hb =
          (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast
            (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
        rintro _ rfl _
        simp only [FinLowerSet.CoverEdge.cast_cov]
        exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
      exact hcast _ (biweightedCellStep_refl_refl_some rskRCorrespondence ⊥ 0) _
    exact hsub (α 0 0) _ (by simp [α]) _
  have h10_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 2).symm hn11.symm
    (coverEdge_eq_refl_cast (D.horizEdge 1 0) (by simp [D]) _ _) hv10 (α 1 0)
    (fun h ↦ absurd h (by simp [α])) (growthDiagram_cell_valid rskRCorrespondence α hα 1 0)
  have h01_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm
    (growthDiagram_node_zero_left rskRCorrespondence α hα 2).symm
    hh01 (coverEdge_eq_refl_cast (D.vertEdge 0 1) (by simp [D]) _ _) (α 0 1)
    (fun h ↦ absurd h (by simp [α])) (growthDiagram_cell_valid rskRCorrespondence α hα 0 1)
  have hn21 : D.node 2 1 = (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0 := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 1 0
    change D.node 2 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 1 0) (D.vertEdge 1 0) (α 1 0) _).neNode at h
    rw [h, h10_step.1]; simp [α]
  have hn12 : D.node 1 2 = (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0 := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 0 1
    change D.node 1 2 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 1) (D.vertEdge 0 1) (α 0 1) _).neNode at h
    rw [h, h01_step.1]; simp [α]
  have hvalid := growthDiagram_cell_valid rskRCorrespondence α hα 1 1 (by simp [α])
  have h11_step := biweightedCellStep_congr rskRCorrespondence hn11.symm hn21.symm hn12.symm
    (coverEdge_eq_refl_cast (D.horizEdge 1 1) hvalid.1 hn11.symm hn21.symm)
    (coverEdge_eq_refl_cast (D.vertEdge 1 1) hvalid.2 hn11.symm hn12.symm)
    (α 1 1) (fun _ ↦ ⟨trivial, trivial⟩) (growthDiagram_cell_valid rskRCorrespondence α hα 1 1)
  have h22 := growthDiagram_node_succ_succ rskRCorrespondence α hα 1 1
  change D.node 2 2 = (biweightedCellStep rskRCorrespondence
    (D.horizEdge 1 1) (D.vertEdge 1 1) (α 1 1) _).neNode at h22
  rw [h22, h11_step.1]
  simp only [α, ↓reduceIte, biweightedCellStep_refl_refl_some, FinLowerSet.carrier_insertPoint,
    FinLowerSet.carrier_bot, rsk_singleton_insert]
  ext p; simp; tauto

/-- Non-vacuity check: the RSK growth diagram of the `2 × 2` transposition exercises row-bumping
(Case 5) and terminates at the vertical partition `(1, 1) = {(0, 0), (1, 0)}`. -/
theorem rsk_growthDiagram_swap_neNode :
    ((growthDiagram rskRCorrespondence
      (fun i j : Fin 2 ↦ if i ≠ j then some (0 : Fin 1) else none)
      ((isGenPermMatrix_def _).mpr
        ⟨fun i j₁ j₂ h₁ h₂ ↦ by
           split_ifs at h₁ h₂
           · exact Fin.ext (by omega)
           all_goals simp_all,
         fun i₁ i₂ j h₁ h₂ ↦ by
           split_ifs at h₁ h₂
           · exact Fin.ext (by omega)
           all_goals simp_all⟩)).node 2 2).carrier =
      {(0, 0), (1, 0)} := by
  set α : Fin 2 → Fin 2 → Option (Fin 1) := fun i j ↦ if i ≠ j then some 0 else none
  have hα : IsGenPermMatrix α := (isGenPermMatrix_def _).mpr
    ⟨fun i j₁ j₂ h₁ h₂ ↦ by
       simp only [α] at h₁ h₂; split_ifs at h₁ h₂; · exact Fin.ext (by omega)
       all_goals simp_all,
     fun i₁ i₂ j h₁ h₂ ↦ by
       simp only [α] at h₁ h₂; split_ifs at h₁ h₂; · exact Fin.ext (by omega)
       all_goals simp_all⟩
  set D := growthDiagram rskRCorrespondence α hα
  change (D.node 2 2).carrier = _
  have h0 : (⊥ : FinLowerSet (ℕ × ℕ)).IsInsertionPoint (0, 0) :=
    isAddable_symm_iff.mp (by rw [YoungDiagram.isAddable_zero_iff, rowLen_symm_bot])
  have h00_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 0).symm
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm
    (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm
    (coverEdge_eq_refl_cast (D.horizEdge 0 0) (by simp [D]) _ _)
    (coverEdge_eq_refl_cast (D.vertEdge 0 0) (by simp [D]) _ _)
    (α 0 0) (fun h ↦ absurd h (by simp [α])) (growthDiagram_cell_valid rskRCorrespondence α hα 0 0)
  have hn11 : D.node 1 1 = ⊥ := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 0 0
    change D.node 1 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).neNode at h
    rw [h, h00_step.1]; simp [α]
  have hv10 : D.vertEdge 1 0 =
      (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
        (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
    have h := growthDiagram_vertEdge_succ rskRCorrespondence α hα 0 0
    change D.vertEdge 1 0 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).east.cast _ _ at h
    rw [h, h00_step.2.2, FinLowerSet.CoverEdge.cast_cast]
    have hsub : ∀ (a : Option (Fin 1)) (ha : _) (h' : a = none) (hb : _),
        (biweightedCellStep rskRCorrespondence (FinLowerSet.CoverEdge.refl rfl)
          (FinLowerSet.CoverEdge.refl rfl) a ha).east.cast
          (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hb =
        (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
          (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
      rintro _ _ rfl _
      have hcast : ∀ (o : CellOutput (fun _ : ℕ × ℕ ↦ 1) (fun _ : ℕ × ℕ ↦ 1) ⊥ ⊥)
          (ho : o = ⟨⊥, .refl rfl, .refl rfl⟩) (hb : o.neNode = D.node 1 1),
          o.east.cast (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hb =
          (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
            (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm hn11.symm := by
        rintro _ rfl _; rfl
      exact hcast _ (biweightedCellStep_refl_refl_none rskRCorrespondence ⊥) _
    exact hsub (α 0 0) _ (by simp [α]) _
  have hh01 : D.horizEdge 0 1 =
      (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
        (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
    have h := growthDiagram_horizEdge_succ rskRCorrespondence α hα 0 0
    change D.horizEdge 0 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 0) (D.vertEdge 0 0) (α 0 0) _).north.cast _ _ at h
    rw [h, h00_step.2.1, FinLowerSet.CoverEdge.cast_cast]
    have hsub : ∀ (a : Option (Fin 1)) (ha : _) (h' : a = none) (hb : _),
        (biweightedCellStep rskRCorrespondence (FinLowerSet.CoverEdge.refl rfl)
          (FinLowerSet.CoverEdge.refl rfl) a ha).north.cast
          (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hb =
        (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
          (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
      rintro _ _ rfl _
      have hcast : ∀ (o : CellOutput (fun _ : ℕ × ℕ ↦ 1) (fun _ : ℕ × ℕ ↦ 1) ⊥ ⊥)
          (ho : o = ⟨⊥, .refl rfl, .refl rfl⟩) (hb : o.neNode = D.node 1 1),
          o.north.cast (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hb =
          (FinLowerSet.CoverEdge.refl (u := (⊥ : FinLowerSet (ℕ × ℕ))) rfl).cast
            (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm := by
        rintro _ rfl _; rfl
      exact hcast _ (biweightedCellStep_refl_refl_none rskRCorrespondence ⊥) _
    exact hsub (α 0 0) _ (by simp [α]) _
  have h10_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 1).symm
    (growthDiagram_node_zero_bottom rskRCorrespondence α hα 2).symm hn11.symm
    (coverEdge_eq_refl_cast (D.horizEdge 1 0) (by simp [D]) _ _) hv10 (α 1 0)
    (fun _ ↦ ⟨trivial, trivial⟩) (growthDiagram_cell_valid rskRCorrespondence α hα 1 0)
  have h01_step := biweightedCellStep_congr rskRCorrespondence
    (growthDiagram_node_zero_left rskRCorrespondence α hα 1).symm hn11.symm
    (growthDiagram_node_zero_left rskRCorrespondence α hα 2).symm
    hh01 (coverEdge_eq_refl_cast (D.vertEdge 0 1) (by simp [D]) _ _) (α 0 1)
    (fun _ ↦ ⟨trivial, trivial⟩) (growthDiagram_cell_valid rskRCorrespondence α hα 0 1)
  have hn21 : D.node 2 1 = (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0 := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 1 0
    change D.node 2 1 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 1 0) (D.vertEdge 1 0) (α 1 0) _).neNode at h
    rw [h, h10_step.1]
    simp only [α, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
      biweightedCellStep_refl_refl_some]
    exact insertPoint_eq_of_eq _ h0 rsk_bot_insert
  have hn12 : D.node 1 2 = (⊥ : FinLowerSet (ℕ × ℕ)).insertPoint h0 := by
    have h := growthDiagram_node_succ_succ rskRCorrespondence α hα 0 1
    change D.node 1 2 = (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 1) (D.vertEdge 0 1) (α 0 1) _).neNode at h
    rw [h, h01_step.1]
    simp only [α, ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte,
      biweightedCellStep_refl_refl_some]
    exact insertPoint_eq_of_eq _ h0 rsk_bot_insert
  have hh11 : D.horizEdge 1 1 =
      (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn21.symm := by
    have h := growthDiagram_horizEdge_succ rskRCorrespondence α hα 1 0
    change D.horizEdge 1 1 = _ at h
    rw [h]
    change (biweightedCellStep rskRCorrespondence
      (D.horizEdge 1 0) (D.vertEdge 1 0) (α 1 0) _).north.cast _ _ = _
    rw [h10_step.2.1, FinLowerSet.CoverEdge.cast_cast]
    have h10 : α 1 0 = some 0 := by decide
    have haux : ∀ (a : Option (Fin 1)) (ha : a.isSome → True ∧ True) (heq : a = some 0)
        (h1 : (⊥ : FinLowerSet (ℕ × ℕ)) = D.node 1 1)
        (h2 : (biweightedCellStep rskRCorrespondence (.refl rfl) (.refl rfl) a ha).neNode =
          D.node 2 1),
        (biweightedCellStep rskRCorrespondence (.refl rfl) (.refl rfl) a ha).north.cast h1 h2 =
          (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn21.symm := by
      rintro _ _ rfl h1 h2
      have hsub : ∀ (o : CellOutput (fun _ ↦ 1) (fun _ ↦ 1) (⊥ : FinLowerSet (ℕ × ℕ)) ⊥)
          (ho : o = ⟨_, .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.1,
            .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.2⟩)
          (h2' : o.neNode = D.node 2 1),
          o.north.cast h1 h2' =
            (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn21.symm := by
        rintro _ rfl h2'
        simp only [FinLowerSet.CoverEdge.cast_cov]
        exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
      exact hsub _ (biweightedCellStep_refl_refl_some rskRCorrespondence ⊥ 0) h2
    exact haux (α 1 0) _ h10 _ _
  have hv11 : D.vertEdge 1 1 =
      (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn12.symm := by
    have h := growthDiagram_vertEdge_succ rskRCorrespondence α hα 0 1
    change D.vertEdge 1 1 = _ at h
    rw [h]
    change (biweightedCellStep rskRCorrespondence
      (D.horizEdge 0 1) (D.vertEdge 0 1) (α 0 1) _).east.cast _ _ = _
    rw [h01_step.2.2, FinLowerSet.CoverEdge.cast_cast]
    have h01 : α 0 1 = some 0 := by decide
    have haux : ∀ (a : Option (Fin 1)) (ha : a.isSome → True ∧ True) (heq : a = some 0)
        (h1 : (⊥ : FinLowerSet (ℕ × ℕ)) = D.node 1 1)
        (h2 : (biweightedCellStep rskRCorrespondence (.refl rfl) (.refl rfl) a ha).neNode =
          D.node 1 2),
        (biweightedCellStep rskRCorrespondence (.refl rfl) (.refl rfl) a ha).east.cast h1 h2 =
          (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn12.symm := by
      rintro _ _ rfl h1 h2
      have hsub : ∀ (o : CellOutput (fun _ ↦ 1) (fun _ ↦ 1) (⊥ : FinLowerSet (ℕ × ℕ)) ⊥)
          (ho : o = ⟨_, .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.1,
            .cov (rskRCorrespondence ⊥ (Sum.inr 0)).1.2 rfl
            (rskRCorrespondence ⊥ (Sum.inr 0)).2.2⟩)
          (h2' : o.neNode = D.node 1 2),
          o.east.cast h1 h2' =
            (FinLowerSet.CoverEdge.cov h0 rfl (0 : Fin 1)).cast hn11.symm hn12.symm := by
        rintro _ rfl h2'
        simp only [FinLowerSet.CoverEdge.cast_cov]
        exact FinLowerSet.CoverEdge.cov_eq_cov_of_val_eq _ _ _ _ _ _ rfl
      exact hsub _ (biweightedCellStep_refl_refl_some rskRCorrespondence ⊥ 0) h2
    exact haux (α 0 1) _ h01 _ _
  have h11_step := biweightedCellStep_congr rskRCorrespondence hn11.symm hn21.symm hn12.symm
    hh11 hv11 (α 1 1) (fun h ↦ absurd h (by simp [α]))
    (growthDiagram_cell_valid rskRCorrespondence α hα 1 1)
  have hn22 := growthDiagram_node_succ_succ rskRCorrespondence α hα 1 1
  change D.node 2 2 = (biweightedCellStep rskRCorrespondence
    (D.horizEdge 1 1) (D.vertEdge 1 1) (α 1 1) _).neNode at hn22
  rw [hn22, h11_step.1]
  simp only [α, ne_eq, not_true_eq_false, ↓reduceIte, biweightedCellStep_cov_cov_eq,
    FinLowerSet.carrier_insertPoint, FinLowerSet.carrier_bot, rsk_singleton_bump]
  ext p; simp; tauto

end RSKWitness
end Order

end PaperLib
