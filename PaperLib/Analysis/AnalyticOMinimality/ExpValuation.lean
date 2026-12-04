module

public import PaperLib.Analysis.AnalyticOMinimality.RexpLogDeriv

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Valuation Property for `Th(ℝ_rexp)`

Completes the van den Dries–Speissegger / Wilkie **Valuation Property**
(`Real.valuation_property_rexp`)
for arbitrary `L_rexp`-embeddings `e : M ↪[L_rexp] K` between models of `Th(ℝ_rexp)`:

* If `t ∈ RexpCarrier K` satisfies `valAbs (t - e a₀) ∈ (valMap e).range` for every
  `a₀ ∈ RexpCarrier M` and `f t ≠ 0`, then `valAbs (f t) ∈ (valMap e).range`.
* Combining with `Real.valuation_property_of_not_mem_valMap_range` via affine change of variables
  (`shiftScaleForm`) yields `Real.valuation_property_rexp`.
-/

open scoped Topology
open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (x0 : α) :
    Fin.snoc (α := fun _ ↦ α) xs x0 (0 : Fin 1) = x0 := by
  change Fin.snoc (α := fun _ ↦ α) xs x0 (Fin.last 0) = x0
  exact Fin.snoc_last (α := fun _ ↦ α) x0 xs

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (0 : Fin 2) = x0 := by
  change Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (0 : Fin 1).castSucc = x0
  rw [Fin.snoc_castSucc, snoc1_0]

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (1 : Fin 2) = x1 := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (Fin.last 1) = x1
  exact Fin.snoc_last (α := fun _ ↦ α) x1 (Fin.snoc (α := fun _ ↦ α) xs x0)

private lemma snoc3_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (0 : Fin 3) = x0 := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (0 : Fin 2).castSucc = x0
  rw [Fin.snoc_castSucc, snoc2_0]

private lemma snoc3_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (1 : Fin 3) = x1 := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (1 : Fin 2).castSucc = x1
  rw [Fin.snoc_castSucc, snoc2_1]

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (2 : Fin 3) = x2 := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) xs x0) x1) x2 (Fin.last 2) = x2
  exact Fin.snoc_last (α := fun _ ↦ α) x2 _

private lemma snoc1_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x : α) :
    (fun i : Fin (k + 1) ↦ f (Fin.snoc (α := fun _ ↦ α) a x i)) =
      Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x) :=
  Fin.comp_snoc f a x

private lemma snoc2_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x y : α) :
    (fun i : Fin (k + 2) ↦
      f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) a x) y i)) =
      Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x)) (f y) := by
  rw [snoc1_map, snoc1_map]

private lemma snoc3_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x y z : α) :
    (fun i : Fin (k + 3) ↦ f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) a x) y) z i)) =
      Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x)) (f y)) (f z) := by
  rw [snoc1_map, snoc2_map]

private lemma snoc4_map {α β : Type*} (f : α → β) {k : ℕ}
    (a : Fin k → α) (x y z w : α) :
    (fun i : Fin (k + 4) ↦ f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) a x) y) z) w i)) =
      Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x))
          (f y)) (f z)) (f w) := by
  rw [snoc1_map, snoc3_map]

/-! ### Section 4: Step 3 (No New Value Without Translation) and Valuation Property -/

private lemma transfer_inf_Ioo_to_M {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) {u w : RexpCarrier M}
    (huw : u < w)
    (hbddK : ∃ B : RexpCarrier K, ∀ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
      B ≤ evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s) :
    ∃ a₀ : RexpCarrier M,
      (∀ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
        rexpCarrierHom e a₀ ≤ evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s) ∧
      (∀ y : RexpCarrier K, rexpCarrierHom e a₀ < y →
        ∃ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
          evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s < y) := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vu {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vw {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last (k + 1)))
  let bddForm : Lr.Formula (Fin (k + 2)) :=
    ((((reLtForm rexpFunctionFamily vu (Term.var (Sum.inr 1)) ⊓
      reLtForm rexpFunctionFamily (Term.var (Sum.inr 1)) vw ⊓
      substLast2Formula (totGraphForm ψ) g (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))) ⟹
        reLeForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))).all).all).ex
  have hbdd_K : bddForm.Realize
      (fun j : Fin (k + 2) ↦ rexpCarrierHom e
        (Fin.snoc (α := fun _ ↦ RexpCarrier M)
          (Fin.snoc (α := fun _ ↦ RexpCarrier M) a u) w j)) := by
    rw [snoc2_map, Formula.Realize]
    simp only [bddForm, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu, vw,
      snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff]
    obtain ⟨B, hB⟩ := hbddK
    exact ⟨B, fun s _ ⟨hs, hy⟩ ↦ hy ▸ hB s hs⟩
  have hbdd_M := (rexpCarrierHom_realize_iff e bddForm _).mp hbdd_K
  rw [Formula.Realize] at hbdd_M
  simp only [bddForm, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu, vw,
    snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff] at hbdd_M
  obtain ⟨BM, hBM⟩ := hbdd_M
  obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := exists_inf_on_Ioo_rc ψ a huw
    ⟨BM, fun s hs ↦ hBM s (evalTot ψ a s) ⟨hs, rfl⟩⟩
  let g3 {n : ℕ} : Fin k → Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc)
  let vu3 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last k).castSucc.castSucc)
  let vw3 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 1)).castSucc)
  let va0 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 2)))
  let infForm : Lr.Formula (Fin (k + 3)) :=
    (((reLtForm rexpFunctionFamily vu3 (Term.var (Sum.inr 0)) ⊓
      reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) vw3 ⊓
      substLast2Formula (totGraphForm ψ) g3 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⟹
        reLeForm rexpFunctionFamily va0 (Term.var (Sum.inr 1))).all).all ⊓
    ((reLtForm rexpFunctionFamily va0 (Term.var (Sum.inr 0)) ⟹
      ((reLtForm rexpFunctionFamily vu3 (Term.var (Sum.inr 1)) ⊓
        reLtForm rexpFunctionFamily (Term.var (Sum.inr 1)) vw3 ⊓
        substLast2Formula (totGraphForm ψ) g3 (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)) ⊓
        reLtForm rexpFunctionFamily (Term.var (Sum.inr 2)) (Term.var (Sum.inr 0))).ex).ex).all)
  have hinf_M : infForm.Realize (Fin.snoc (Fin.snoc (Fin.snoc a u) w) a₀) := by
    rw [Formula.Realize]
    simp only [infForm, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g3, vu3, vw3, va0,
      snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff]
    refine ⟨fun s _ ⟨hs, hy⟩ ↦ hy ▸ ha₀_le s hs, fun y hy ↦ ?_⟩
    obtain ⟨s, hs, hlt⟩ := ha₀_lt y hy
    exact ⟨s, evalTot ψ a s, ⟨⟨hs, rfl⟩, hlt⟩⟩
  have hinf_K := (rexpCarrierHom_realize_iff e infForm _).mpr hinf_M
  rw [snoc3_map, Formula.Realize] at hinf_K
  simp only [infForm, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g3, vu3, vw3, va0,
    snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff] at hinf_K
  refine ⟨a₀, fun s hs ↦ hinf_K.1 s _ ⟨hs, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨s, _, ⟨hs, rfl⟩, hlt⟩ := hinf_K.2 y hy
  exact ⟨s, hs, hlt⟩

private lemma transfer_sup_Ioo_to_M {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) {u w : RexpCarrier M}
    (huw : u < w)
    (hbddK : ∃ B : RexpCarrier K, ∀ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
      evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s ≤ B) :
    ∃ a₀ : RexpCarrier M,
      (∀ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
        evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s ≤ rexpCarrierHom e a₀) ∧
      (∀ y : RexpCarrier K, y < rexpCarrierHom e a₀ →
        ∃ s ∈ Set.Ioo (rexpCarrierHom e u) (rexpCarrierHom e w),
          y < evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s) := by
  obtain ⟨B, hB⟩ := hbddK
  obtain ⟨b₀, hb₀_le, hb₀_lt⟩ := transfer_inf_Ioo_to_M e (negFuncForm ψ) a huw
    ⟨-B, fun s hs ↦ by rw [evalTot_negFuncForm_rc]; exact neg_le_neg (hB s hs)⟩
  refine ⟨-b₀, fun s hs ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hb₀_le s hs; rw [evalTot_negFuncForm_rc] at h; rw [map_neg]; linarith
  · rw [map_neg] at hy
    obtain ⟨s, hs, hlt⟩ := hb₀_lt (-y) (by linarith)
    rw [evalTot_negFuncForm_rc] at hlt
    exact ⟨s, hs, by linarith⟩

private lemma transfer_sup_Ioi_to_M {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) (u : RexpCarrier M)
    (hbddK : ∃ B : RexpCarrier K, ∀ s > rexpCarrierHom e u,
      evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s ≤ B) :
    ∃ a₀ : RexpCarrier M,
      (∀ s > rexpCarrierHom e u,
        evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s ≤ rexpCarrierHom e a₀) ∧
      (∀ y : RexpCarrier K, y < rexpCarrierHom e a₀ →
        ∃ s > rexpCarrierHom e u, y < evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s) := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc)
  let vu {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k))
  let bddForm : Lr.Formula (Fin (k + 1)) :=
    ((((reLtForm rexpFunctionFamily vu (Term.var (Sum.inr 1)) ⊓
      substLast2Formula (totGraphForm ψ) g (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))) ⟹
        reLeForm rexpFunctionFamily (Term.var (Sum.inr 2)) (Term.var (Sum.inr 0))).all).all).ex
  have hbdd_K : bddForm.Realize
      (fun j : Fin (k + 1) ↦
        rexpCarrierHom e (Fin.snoc (α := fun _ ↦ RexpCarrier M) a u j)) := by
    rw [snoc1_map, Formula.Realize]
    simp only [bddForm, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu,
      snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff]
    obtain ⟨B, hB⟩ := hbddK
    exact ⟨B, fun s _ ⟨hs, hy⟩ ↦ hy ▸ hB s hs⟩
  have hbdd_M := (rexpCarrierHom_realize_iff e bddForm _).mp hbdd_K
  rw [Formula.Realize] at hbdd_M
  simp only [bddForm, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu,
    snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff] at hbdd_M
  obtain ⟨BM, hBM⟩ := hbdd_M
  obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := exists_sup_on_Ioi_rc ψ a u
    ⟨BM, fun s hs ↦ hBM s (evalTot ψ a s) ⟨hs, rfl⟩⟩
  let g2 {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vu2 {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k).castSucc)
  let va0 {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last (k + 1)))
  let supForm : Lr.Formula (Fin (k + 2)) :=
    (((reLtForm rexpFunctionFamily vu2 (Term.var (Sum.inr 0)) ⊓
      substLast2Formula (totGraphForm ψ) g2 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⟹
        reLeForm rexpFunctionFamily (Term.var (Sum.inr 1)) va0).all).all ⊓
    ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) va0 ⟹
      ((reLtForm rexpFunctionFamily vu2 (Term.var (Sum.inr 1)) ⊓
        substLast2Formula (totGraphForm ψ) g2 (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)) ⊓
        reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))).ex).ex).all)
  have hsup_M : supForm.Realize (Fin.snoc (Fin.snoc a u) a₀) := by
    rw [Formula.Realize]
    simp only [supForm, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g2, vu2, va0,
      snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff]
    refine ⟨fun s _ ⟨hs, hy⟩ ↦ hy ▸ ha₀_le s hs, fun y hy ↦ ?_⟩
    obtain ⟨s, hs, hlt⟩ := ha₀_lt y hy
    exact ⟨s, evalTot ψ a s, ⟨⟨hs, rfl⟩, hlt⟩⟩
  have hsup_K := (rexpCarrierHom_realize_iff e supForm _).mpr hsup_M
  rw [snoc2_map, Formula.Realize] at hsup_K
  simp only [supForm, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g2, vu2, va0,
    snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, ← evalTot_eq_iff] at hsup_K
  refine ⟨a₀, fun s hs ↦ hsup_K.1 s _ ⟨hs, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨s, _, ⟨hs, rfl⟩, hlt⟩ := hsup_K.2 y hy
  exact ⟨s, hs, hlt⟩

private lemma valAbs_eq_of_real_sandwich {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hy : 0 < y)
    (hlo : rexpRealHom K c₁ * y ≤ x) (hhi : x ≤ rexpRealHom K c₂ * y) :
    valAbs x = valAbs y := by
  have hc₁K : (0 : RexpCarrier K) < rexpRealHom K c₁ := by
    simpa only [map_zero] using rexpRealHom_strictMono K hc₁
  have hx : 0 < x := (mul_pos hc₁K hy).trans_le hlo
  have h1 : valAbs y ≤ valAbs x := by
    have h := valAbs_le_of_abs_le (mul_pos hc₁K hy).ne' hx.ne'
      (by rw [abs_of_pos (mul_pos hc₁K hy), abs_of_pos hx]; exact hlo)
    rwa [valAbs_mul hc₁K.ne' hy.ne', valAbs_rexpRealHom hc₁.ne', zero_add] at h
  have hc₂K : (0 : RexpCarrier K) < rexpRealHom K c₂ := by
    simpa only [map_zero] using rexpRealHom_strictMono K hc₂
  have h2 : valAbs x ≤ valAbs y := by
    have h := valAbs_le_of_abs_le hx.ne' (mul_pos hc₂K hy).ne'
      (by rw [abs_of_pos hx, abs_of_pos (mul_pos hc₂K hy)]; exact hhi)
    rwa [valAbs_mul hc₂K.ne' hy.ne', valAbs_rexpRealHom hc₂.ne', zero_add] at h
  exact le_antisymm h2 h1

private lemma exists_lower_M_of_pos_MOpenInterval {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {J : Set (RexpCarrier K)}
    (hJ : IsMOpenInterval e J) (hpos : ∀ s ∈ J, 0 < s) :
    (∃ uM : RexpCarrier M, 0 ≤ uM ∧ J = Set.Ioi (rexpCarrierHom e uM)) ∨
    (∃ uM wM : RexpCarrier M, 0 ≤ uM ∧ uM < wM ∧
      J = Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM)) := by
  cases hJ with
  | univ => exact (lt_irrefl (0 : RexpCarrier K) (hpos 0 trivial)).elim
  | Iio b =>
    let m : RexpCarrier M := min 0 (b - 1)
    have hmb : rexpCarrierHom e m < rexpCarrierHom e b :=
      rexpCarrierHom_strictMono e ((min_le_right 0 (b - 1)).trans_lt (sub_lt_self b zero_lt_one))
    have hm0 : rexpCarrierHom e m ≤ 0 := by
      simpa only [map_zero] using (rexpCarrierHom_le_iff e m 0).mpr (min_le_left 0 (b - 1))
    exact (not_lt_of_ge hm0 (hpos _ hmb)).elim
  | Ioi uM =>
    refine Or.inl ⟨uM, ?_, rfl⟩
    by_contra hlt
    have hu0 : rexpCarrierHom e uM < 0 := by
      simpa only [map_zero] using rexpCarrierHom_strictMono e (not_le.mp hlt)
    exact lt_irrefl (0 : RexpCarrier K) (hpos 0 hu0)
  | Ioo uM wM huw =>
    refine Or.inr ⟨uM, wM, ?_, huw, rfl⟩
    by_contra hlt
    have hu_neg : uM < 0 := not_le.mp hlt
    by_cases hw : 0 < wM
    · have h0 : (0 : RexpCarrier K) ∈ Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM) :=
        ⟨by simpa only [map_zero] using rexpCarrierHom_strictMono e hu_neg,
         by simpa only [map_zero] using rexpCarrierHom_strictMono e hw⟩
      exact lt_irrefl (0 : RexpCarrier K) (hpos 0 h0)
    · have hm : (uM + wM) / 2 ∈ Set.Ioo uM wM := ⟨by linarith, by linarith⟩
      have hm_le : (uM + wM) / 2 ≤ 0 := by linarith [not_lt.mp hw]
      have hmK : rexpCarrierHom e ((uM + wM) / 2) ∈
          Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM) :=
        ⟨rexpCarrierHom_strictMono e hm.1, rexpCarrierHom_strictMono e hm.2⟩
      have hmK_le : rexpCarrierHom e ((uM + wM) / 2) ≤ 0 := by
        simpa only [map_zero] using (rexpCarrierHom_le_iff e _ 0).mpr hm_le
      exact not_lt_of_ge hmK_le (hpos _ hmK)

private lemma exists_MOpenInterval_secondDeriv_bounds {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψg : Lr.Formula (Fin (k + 2))) (ap : Fin k → RexpCarrier M) {v : RexpCarrier K}
    (hv_not_range : v ∉ Set.range (rexpCarrierHom e)) (c B : ℝ) (isUpper : Bool)
    (hineq_v : if isUpper then
        v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v <
          rexpRealHom K c * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v
      else
        rexpRealHom K c * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v <
          v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v)
    (habs_v : |v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v| ≤
      rexpRealHom K B * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ v ∈ I ∧
      ∀ s ∈ I,
        (if isUpper then
          s * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) s <
            rexpRealHom K c * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s
        else
          rexpRealHom K c * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s <
            s * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) s) ∧
        |s * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) s| ≤
          rexpRealHom K B * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s := by
  let g_t : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin 2) := fun i ↦ Term.var (Sum.inl i.castSucc)
  let vs_t : Lr.Term (Fin (k + 1) ⊕ Fin 2) := Term.var (Sum.inl (Fin.last k))
  let vd1 : Lr.Term (Fin (k + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let vd2 : Lr.Term (Fin (k + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let cc : Lr.Term (Fin (k + 1) ⊕ Fin 2) := reConstTerm rexpFunctionFamily c
  let cB : Lr.Term (Fin (k + 1) ⊕ Fin 2) := reConstTerm rexpFunctionFamily B
  let cmpForm : Lr.BoundedFormula (Fin (k + 1)) 2 :=
    if isUpper then
      reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily vs_t vd2)
        (reMulTerm rexpFunctionFamily cc vd1)
    else
      reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily cc vd1)
        (reMulTerm rexpFunctionFamily vs_t vd2)
  let propForm : Lr.Formula (Fin (k + 1)) :=
    ((substLast2Formula (totGraphForm (hasDerivAtForm ψg)) g_t vs_t vd1 ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm (hasDerivAtForm ψg))) g_t vs_t vd2 ⊓
      cmpForm ⊓
      reAbsLeForm (reMulTerm rexpFunctionFamily vs_t vd2)
        (reMulTerm rexpFunctionFamily cB vd1)).ex).ex
  obtain ⟨I, hI, hvI, hconst⟩ :=
    exists_MOpenInterval_const_of_not_mem_range e propForm ap hv_not_range
  refine ⟨I, hI, hvI, fun s hs ↦ ?_⟩
  have h := (hconst s hs).mpr
  cases isUpper <;>
  · rw [Formula.Realize, Formula.Realize] at h
    simp only [propForm, cmpForm, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_substLast2Formula, realize_reLtForm,
      realize_reAbsLeForm_rc, realize_reConstTerm, realize_reMulTerm,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, rc_funMap_const, rc_funMap_mul,
      rc_relMap_le, not_le, Fin.snoc_last, Fin.snoc_castSucc,
      g_t, vs_t, vd1, vd2, cc, cB, snoc2_0, snoc2_1,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at h
    obtain ⟨_, _, ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩⟩ :=
      h ⟨derivTot ψg _ v, deriv2Tot ψg _ v, ⟨⟨⟨rfl, rfl⟩, hineq_v⟩, habs_v⟩⟩
    exact ⟨h1, h2⟩

private lemma valAbs_mem_of_forall_sub_mem_pos_deriv {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht_not : t ∉ Set.range (rexpCarrierHom e))
    (hsub : ∀ a₀ : RexpCarrier M, valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range)
    (hf_pos : 0 < evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t)
    (hfp_pos : 0 < derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) :
    valAbs (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) ∈ (valMap e).range := by
  by_contra hv_not
  let v := evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t
  have hv_pos : 0 < v := hf_pos
  have hv_not_range : v ∉ Set.range (rexpCarrierHom e) := by
    rintro ⟨m, hm⟩; exact hv_not ⟨valAbs m, by rw [valMap_valAbs, hm]⟩
  obtain ⟨I_d, hI_d, ht_d, hdiff_f⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψ) (realize_isDiffAtForm_dense_real ψ) a ht_not
  obtain ⟨I_s, hI_s, ht_s, hpos_I⟩ := exists_MOpenInterval_derivTot_pos e ψ a ht_not hfp_pos
  let I := I_d ∩ I_s
  have hI : IsMOpenInterval e I := hI_d.inter hI_s ht_d ht_s
  obtain ⟨cLo, u₀, cHi, v₀, hI_par⟩ := hI.exists_openBound_params
  let ψg : Lr.Formula (Fin (k + 6)) := invOnOpenForm ψ
  let ap : Fin (k + 4) → RexpCarrier M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u₀) cHi) v₀
  have hapK := snoc4_map (rexpCarrierHom e) a cLo u₀ cHi v₀
  have hinv := derivTot_invOnOpen_of_derivTot_pos ψ (fun i ↦ rexpCarrierHom e (a i))
    (cLo := rexpCarrierHom e cLo) (u := rexpCarrierHom e u₀)
    (cHi := rexpCarrierHom e cHi) (v := rexpCarrierHom e v₀) (x := t)
    ((hI_par t).mp ⟨ht_d, ht_s⟩)
    (fun s hs ↦ hdiff_f s ((hI_par s).mpr hs).1)
    (fun s hs ↦ hpos_I s ((hI_par s).mpr hs).2)
  have hgv : evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v = t := by rw [hapK]; exact hinv.1
  have hgpv_pos : 0 < derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v := by
    rw [hapK, hinv.2.2]; exact inv_pos.mpr hfp_pos
  obtain ⟨J2, hJ2, hv_J2, hdiff2_J2⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiff2AtForm ψg) (realize_isDiff2AtForm_dense_real ψg) ap hv_not_range
  obtain ⟨Jp, hJp, hv_Jp, hgp_Jp⟩ :=
    exists_MOpenInterval_derivTot_pos e ψg ap hv_not_range hgpv_pos
  let J := (J2 ∩ Jp) ∩ Set.Ioi (rexpCarrierHom e 0)
  have hv_Ioi : v ∈ Set.Ioi (rexpCarrierHom e 0) :=
    Set.mem_Ioi.mpr (by simpa only [map_zero] using hv_pos)
  have hJ : IsMOpenInterval e J :=
    (hJ2.inter hJp hv_J2 hv_Jp).inter (IsMOpenInterval.Ioi 0) ⟨hv_J2, hv_Jp⟩ hv_Ioi
  have hv_J : v ∈ J := ⟨⟨hv_J2, hv_Jp⟩, hv_Ioi⟩
  have hfin_g := isFinite_logDeriv_of_not_mem_valMap_range e (hasDerivAtForm ψg) ap hv_pos hv_not
    (by rw [evalTot_hasDerivAtForm_fun]; exact hgpv_pos)
  obtain ⟨r, hr, hr_mem⟩ :=
    valuation_property_pos_of_not_mem_valMap_range e (hasDerivAtForm ψg)
    ap hv_pos hv_not (by rw [evalTot_hasDerivAtForm_fun]; exact hgpv_pos)
  rw [evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at hfin_g hr
  rw [evalTot_hasDerivAtForm_fun] at hr_mem
  let p : ℚ := r + 1
  have hvg_pos : 0 < v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v :=
    mul_pos hv_pos hgpv_pos
  have hvg_sub : valAbs (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) -
      p • valAbs v ∈ (valMap e).range := by
    rw [valAbs_mul hv_pos.ne' hgpv_pos.ne']
    have hrew : valAbs v + valAbs (derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) -
        (r + 1) • valAbs v =
        valAbs (derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) - r • valAbs v := by
      rw [add_smul, one_smul]; abel
    rwa [show p = r + 1 from rfl, hrew]
  have hvg_not_of_p_ne : p ≠ 0 →
      valAbs (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ∉ (valMap e).range := by
    intro hp hmem
    have hpmem : p • valAbs v ∈ (valMap e).range := by
      have h := (valMap e).range.sub_mem hmem hvg_sub
      rwa [sub_sub_cancel] at h
    have hvmem := (valMap e).range.smul_mem p⁻¹ hpmem
    rw [inv_smul_smul₀ hp] at hvmem
    exact hv_not hvmem
  let B : ℝ := |(r : ℝ)| + 1
  have hB_pos : 0 < B := by positivity
  have hinf_g := isInfinitesimal_sub_st hfin_g
  rw [← hr] at hinf_g
  have habs_v : |v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v| ≤
      rexpRealHom K B * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v := by
    have h1 := (isInfinitesimal_iff_forall_pos_real.mp hinf_g) 1 zero_lt_one
    have h2 : |v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v /
        derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v| ≤ rexpRealHom K B := by
      have htri := abs_sub_abs_le_abs_sub
        (v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v /
          derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) (rexpRealHom K (r : ℝ))
      have hB_eq : rexpRealHom K B = |rexpRealHom K (r : ℝ)| + rexpRealHom K 1 := by
        dsimp only [B]; rw [map_add, rexpRealHom_abs]
      linarith
    rw [abs_div, abs_of_pos hgpv_pos] at h2
    exact (div_le_iff₀ hgpv_pos).mp h2
  rcases lt_trichotomy p 0 with hp_neg | hp_zero | hp_pos
  · -- Case p < 0
    let α : ℝ := -(p : ℝ) / 2
    have hα_pos : 0 < α := by
      dsimp only [α]; have : (p : ℝ) < 0 := by exact_mod_cast hp_neg
      linarith
    have hineq_v : v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v <
        rexpRealHom K (-α - 1) * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v := by
      have hgap : (0 : ℝ) < (-α - 1) - (r : ℝ) := by
        dsimp only [α, p]; push_cast
        have : (r : ℝ) + 1 < 0 := by exact_mod_cast hp_neg
        linarith
      have h1 := (abs_lt.mp ((isInfinitesimal_iff_forall_pos_real.mp hinf_g) _ hgap)).2
      have hlt : v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v /
          derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v < rexpRealHom K (-α - 1) := by
        rw [map_sub] at h1; linarith
      exact (div_lt_iff₀ hgpv_pos).mp hlt
    obtain ⟨Jb, hJb, hv_Jb, hb_Jb⟩ :=
      exists_MOpenInterval_secondDeriv_bounds e ψg ap hv_not_range (-α - 1) B true hineq_v habs_v
    let J' := J ∩ Jb
    have hJ' : IsMOpenInterval e J' := hJ.inter hJb hv_J hv_Jb
    have hv_J' : v ∈ J' := ⟨hv_J, hv_Jb⟩
    have hpos_J' : ∀ s ∈ J', 0 < s := fun s hs ↦ by
      simpa only [map_zero] using Set.mem_Ioi.mp hs.1.2
    have hdiff2_J' : ∀ s ∈ J', (isDiff2AtForm ψg).Realize
        (Fin.snoc (fun i ↦ rexpCarrierHom e (ap i)) s) := fun s hs ↦ hdiff2_J2 s hs.1.1.1
    have hgp_J' : ∀ s ∈ J', 0 < derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s :=
      fun s hs ↦ hgp_Jp s hs.1.1.2
    have hmono_J' : ∀ x y, x ∈ J' → y ∈ J' → x < y →
        evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) x <
          evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) y := fun x y hx hy hxy ↦
      evalTot_strictMonoOn_I hJ' ψg _ hx hy hxy
        (fun s hs ↦ ((realize_isDiff2AtForm_iff ψg _).mp (hdiff2_J' s hs)).1) hgp_J'
    have hhalf_J' : v / 2 ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 2⁻¹)
      have hrew : rexpRealHom K (2⁻¹ : ℝ) * v = v / 2 := by
        rw [map_inv₀, map_ofNat, inv_mul_eq_div]
      rwa [hrew] at h
    have h2v_J' : 2 * v ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 2)
      rwa [map_ofNat] at h
    have h4v_J' : 4 * v ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 4)
      rwa [map_ofNat] at h
    have hlow_2v : rexpRealHom K ((2 : ℝ) ^ (-B)) *
        (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ≤
        evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) (2 * v) - t := by
      have hsub_4v : Set.Ioo (v / 2) (4 * v) ⊆ J' :=
        fun s hs ↦ hJ'.ordConnected.out hhalf_J' h4v_J' ⟨hs.1.le, hs.2.le⟩
      have h := evalTot_sub_ge_right_rc ψg (fun i ↦ rexpCarrierHom e (ap i)) hB_pos
        (u := v / 2) (v := v) (w := 4 * v) (half_pos hv_pos) (half_lt_self hv_pos) (by linarith)
        (fun s hs ↦ hdiff2_J' s (hsub_4v hs)) (fun s hs ↦ hgp_J' s (hsub_4v hs))
        (fun s hs ↦ (hb_Jb s (hsub_4v hs).2).2)
      rw [hgv, mul_assoc] at h
      exact h
    have hα_posK : (0 : RexpCarrier K) < rexpRealHom K α⁻¹ := by
      simpa only [map_zero] using rexpRealHom_strictMono K (inv_pos.mpr hα_pos)
    have hstep_neg : ∃ a₀ : RexpCarrier M,
        rexpRealHom K ((2 : ℝ) ^ (-B)) *
          (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ≤
          rexpCarrierHom e a₀ - t ∧
        rexpCarrierHom e a₀ - t ≤
          rexpRealHom K α⁻¹ * (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) := by
      rcases exists_lower_M_of_pos_MOpenInterval hJ' hpos_J' with
          ⟨uM, _, hJ'_eq⟩ | ⟨uM, wM, _, huw, hJ'_eq⟩
      · have hup : ∀ s > rexpCarrierHom e uM,
            evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s ≤
              t + rexpRealHom K α⁻¹ *
                (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) := by
          intro s hs
          by_cases hvs : v < s
          · have hs1 : Set.Ioo (v / 2) (s + 1) ⊆ J' := fun z hz ↦ by
              rw [hJ'_eq] at hhalf_J' ⊢
              exact hhalf_J'.trans hz.1
            have h := evalTot_sub_le_of_secondDeriv_lt_neg ψg (fun i ↦ rexpCarrierHom e (ap i))
              hα_pos (u := v / 2) (v := v) (w := s + 1) (s := s)
              (half_pos hv_pos) (half_lt_self hv_pos) ⟨hvs, lt_add_one s⟩
              (fun z hz ↦ hdiff2_J' z (hs1 hz)) (fun z hz ↦ hgp_J' z (hs1 hz))
              (fun z hz ↦ (hb_Jb z (hs1 hz).2).1)
            rw [hgv, mul_assoc] at h; linarith [h.2]
          · rcases eq_or_lt_of_le (not_lt.mp hvs) with rfl | hsv
            · rw [hgv]; linarith [mul_pos hα_posK hvg_pos]
            · have hle := (hmono_J' s v (by rw [hJ'_eq]; exact hs) hv_J' hsv).le
              rw [hgv] at hle; linarith [mul_pos hα_posK hvg_pos]
        obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := transfer_sup_Ioi_to_M e ψg ap uM ⟨_, hup⟩
        refine ⟨a₀, ?_, ?_⟩
        · have h2v_gt : rexpCarrierHom e uM < 2 * v := by rw [hJ'_eq] at h2v_J'; exact h2v_J'
          linarith [ha₀_le (2 * v) h2v_gt, hlow_2v]
        · by_contra hgt
          obtain ⟨s, hs, hlt⟩ := ha₀_lt _ (by linarith : t + rexpRealHom K α⁻¹ *
            (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) < rexpCarrierHom e a₀)
          linarith [hup s hs]
      · have hup : ∀ s ∈ Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM),
            evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s ≤
              t + rexpRealHom K α⁻¹ *
                (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) := by
          intro s hs
          by_cases hvs : v < s
          · have hsub_w : Set.Ioo (v / 2) (rexpCarrierHom e wM) ⊆ J' := fun z hz ↦ by
              rw [hJ'_eq] at hhalf_J' ⊢
              exact ⟨hhalf_J'.1.trans hz.1, hz.2⟩
            have h := evalTot_sub_le_of_secondDeriv_lt_neg ψg (fun i ↦ rexpCarrierHom e (ap i))
              hα_pos (u := v / 2) (v := v) (w := rexpCarrierHom e wM) (s := s)
              (half_pos hv_pos) (half_lt_self hv_pos) ⟨hvs, hs.2⟩
              (fun z hz ↦ hdiff2_J' z (hsub_w hz)) (fun z hz ↦ hgp_J' z (hsub_w hz))
              (fun z hz ↦ (hb_Jb z (hsub_w hz).2).1)
            rw [hgv, mul_assoc] at h; linarith [h.2]
          · rcases eq_or_lt_of_le (not_lt.mp hvs) with rfl | hsv
            · rw [hgv]; linarith [mul_pos hα_posK hvg_pos]
            · have hle := (hmono_J' s v (by rw [hJ'_eq]; exact hs) hv_J' hsv).le
              rw [hgv] at hle; linarith [mul_pos hα_posK hvg_pos]
        obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := transfer_sup_Ioo_to_M e ψg ap huw ⟨_, hup⟩
        refine ⟨a₀, ?_, ?_⟩
        · have h2v_in : 2 * v ∈ Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM) := by
            rw [hJ'_eq] at h2v_J'; exact h2v_J'
          linarith [ha₀_le (2 * v) h2v_in, hlow_2v]
        · by_contra hgt
          obtain ⟨s, hs, hlt⟩ := ha₀_lt _ (by linarith : t + rexpRealHom K α⁻¹ *
            (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) < rexpCarrierHom e a₀)
          linarith [hup s hs]
    obtain ⟨a₀, hlo, hhi⟩ := hstep_neg
    have hval_eq := valAbs_eq_of_real_sandwich (Real.rpow_pos_of_pos two_pos (-B))
      (inv_pos.mpr hα_pos) hvg_pos hlo hhi
    have hneg_eq : valAbs (t - rexpCarrierHom e a₀) = valAbs (rexpCarrierHom e a₀ - t) := by
      rw [← valAbs_neg, neg_sub]
    exact hvg_not_of_p_ne hp_neg.ne (by rw [← hval_eq, ← hneg_eq]; exact hsub a₀)
  · -- Case p = 0
    have hvg_mem : valAbs (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ∈
        (valMap e).range := by
      simpa only [hp_zero, zero_smul, sub_zero] using hvg_sub
    exact no_log_deriv_unit_of_not_mem_valMap_range e ψg ap hv_pos hv_not
      ((realize_isDiff2AtForm_iff ψg _).mp (hdiff2_J2 v hv_J2)).1 hgpv_pos hvg_mem
  · -- Case p > 0
    let α : ℝ := (p : ℝ) / 2
    have hα_pos : 0 < α := by
      dsimp only [α]; have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
      linarith
    have hineq_v : rexpRealHom K (α - 1) * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v <
        v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v := by
      have hgap : (0 : ℝ) < (r : ℝ) - (α - 1) := by
        dsimp only [α, p]; push_cast
        have : (0 : ℝ) < (r : ℝ) + 1 := by exact_mod_cast hp_pos
        linarith
      have h1 := (abs_lt.mp ((isInfinitesimal_iff_forall_pos_real.mp hinf_g) _ hgap)).1
      have hlt : rexpRealHom K (α - 1) <
          v * deriv2Tot ψg (fun i ↦ rexpCarrierHom e (ap i)) v /
            derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v := by
        rw [map_sub] at h1; linarith
      exact (lt_div_iff₀ hgpv_pos).mp hlt
    obtain ⟨Jb, hJb, hv_Jb, hb_Jb⟩ :=
      exists_MOpenInterval_secondDeriv_bounds e ψg ap hv_not_range (α - 1) B false hineq_v habs_v
    let J' := J ∩ Jb
    have hJ' : IsMOpenInterval e J' := hJ.inter hJb hv_J hv_Jb
    have hv_J' : v ∈ J' := ⟨hv_J, hv_Jb⟩
    have hpos_J' : ∀ s ∈ J', 0 < s := fun s hs ↦ by
      simpa only [map_zero] using Set.mem_Ioi.mp hs.1.2
    have hdiff2_J' : ∀ s ∈ J', (isDiff2AtForm ψg).Realize
        (Fin.snoc (fun i ↦ rexpCarrierHom e (ap i)) s) := fun s hs ↦ hdiff2_J2 s hs.1.1.1
    have hgp_J' : ∀ s ∈ J', 0 < derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s :=
      fun s hs ↦ hgp_Jp s hs.1.1.2
    have hmono_J' : ∀ x y, x ∈ J' → y ∈ J' → x < y →
        evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) x <
          evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) y := fun x y hx hy hxy ↦
      evalTot_strictMonoOn_I hJ' ψg _ hx hy hxy
        (fun s hs ↦ ((realize_isDiff2AtForm_iff ψg _).mp (hdiff2_J' s hs)).1) hgp_J'
    have hqtr_J' : v / 4 ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 4⁻¹)
      have hrew : rexpRealHom K (4⁻¹ : ℝ) * v = v / 4 := by
        rw [map_inv₀, map_ofNat, inv_mul_eq_div]
      rwa [hrew] at h
    have hhalf_J' : v / 2 ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 2⁻¹)
      have hrew : rexpRealHom K (2⁻¹ : ℝ) * v = v / 2 := by
        rw [map_inv₀, map_ofNat, inv_mul_eq_div]
      rwa [hrew] at h
    have h2v_J' : 2 * v ∈ J' := by
      have h := hJ'.mul_real_mem_of_not_mem_valMap_range hv_pos hv_J' hv_not
        (by norm_num : (0 : ℝ) < 2)
      rwa [map_ofNat] at h
    have hlow_half : rexpRealHom K (2⁻¹ * (2 : ℝ) ^ (-B)) *
        (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ≤
        t - evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) (v / 2) := by
      have hsub_2v : Set.Ioo (v / 4) (2 * v) ⊆ J' :=
        fun s hs ↦ hJ'.ordConnected.out hqtr_J' h2v_J' ⟨hs.1.le, hs.2.le⟩
      have h := evalTot_sub_ge_left_rc ψg (fun i ↦ rexpCarrierHom e (ap i)) hB_pos
        (u := v / 4) (v := v) (w := 2 * v) (by positivity) (by linarith) (by linarith)
        (fun s hs ↦ hdiff2_J' s (hsub_2v hs)) (fun s hs ↦ hgp_J' s (hsub_2v hs))
        (fun s hs ↦ (hb_Jb s (hsub_2v hs).2).2)
      rw [hgv, mul_assoc] at h
      exact h
    have huw_ex : ∃ uM wM : RexpCarrier M,
        0 ≤ uM ∧ uM < wM ∧ rexpCarrierHom e uM < v / 2 ∧
        Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM) ⊆ J' ∧
        Set.Ioo (rexpCarrierHom e uM) (2 * v) ⊆ J' := by
      rcases exists_lower_M_of_pos_MOpenInterval hJ' hpos_J' with
          ⟨uM, huM0, hJ'_eq⟩ | ⟨uM, wM, huM0, huw, hJ'_eq⟩
      · refine ⟨uM, uM + 1, huM0, lt_add_one uM, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · rw [hJ'_eq] at hhalf_J'; exact hhalf_J'
        · rw [hJ'_eq]; exact hs.1
        · rw [hJ'_eq]; exact hs.1
      · refine ⟨uM, wM, huM0, huw, ?_, ?_, fun s hs ↦ ?_⟩
        · rw [hJ'_eq] at hhalf_J'; exact hhalf_J'.1
        · rw [hJ'_eq]
        · rw [hJ'_eq] at h2v_J' ⊢; exact ⟨hs.1, hs.2.trans h2v_J'.2⟩
    obtain ⟨uM, wM, huM0, huw, huM_lt_half, hIoo_sub, h2v_sub⟩ := huw_ex
    have huMK0 : (0 : RexpCarrier K) ≤ rexpCarrierHom e uM := by
      simpa only [map_zero] using (rexpCarrierHom_le_iff e 0 uM).mpr huM0
    have hα_posK : (0 : RexpCarrier K) < rexpRealHom K α⁻¹ := by
      simpa only [map_zero] using rexpRealHom_strictMono K (inv_pos.mpr hα_pos)
    have hlo_all : ∀ s ∈ Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM),
        t - rexpRealHom K α⁻¹ * (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ≤
          evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) s := by
      intro s hs
      by_cases hsv : s < v
      · have h := evalTot_sub_le_of_secondDeriv_gt_pos ψg (fun i ↦ rexpCarrierHom e (ap i))
          hα_pos (u := rexpCarrierHom e uM) (v := v) (w := 2 * v) (s := s)
          huMK0 (by linarith) ⟨hs.1, hsv⟩
          (fun z hz ↦ hdiff2_J' z (h2v_sub hz)) (fun z hz ↦ hgp_J' z (h2v_sub hz))
          (fun z hz ↦ (hb_Jb z (h2v_sub hz).2).1)
        rw [hgv, mul_assoc] at h; linarith [h.2]
      · rcases eq_or_lt_of_le (not_lt.mp hsv) with rfl | hvs
        · rw [hgv]; linarith [mul_pos hα_posK hvg_pos]
        · have hle := (hmono_J' v s hv_J' (hIoo_sub hs) hvs).le
          rw [hgv] at hle; linarith [mul_pos hα_posK hvg_pos]
    obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := transfer_inf_Ioo_to_M e ψg ap huw ⟨_, hlo_all⟩
    have hhi : t - rexpCarrierHom e a₀ ≤
        rexpRealHom K α⁻¹ * (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) := by
      by_contra hgt
      obtain ⟨s, hs, hlt⟩ := ha₀_lt _ (by linarith : rexpCarrierHom e a₀ <
        t - rexpRealHom K α⁻¹ * (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v))
      linarith [hlo_all s hs]
    have ha₀_le_half : rexpCarrierHom e a₀ ≤
        evalTot ψg (fun i ↦ rexpCarrierHom e (ap i)) (v / 2) := by
      by_cases hlt_w : v / 2 < rexpCarrierHom e wM
      · exact ha₀_le (v / 2) ⟨huM_lt_half, hlt_w⟩
      · let s₀ := (rexpCarrierHom e uM + rexpCarrierHom e wM) / 2
        have huwK : rexpCarrierHom e uM < rexpCarrierHom e wM := rexpCarrierHom_strictMono e huw
        have hs₀ : s₀ ∈ Set.Ioo (rexpCarrierHom e uM) (rexpCarrierHom e wM) :=
          ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
        have hs₀_lt : s₀ < v / 2 := hs₀.2.trans_le (not_lt.mp hlt_w)
        exact (ha₀_le s₀ hs₀).trans
          (hmono_J' s₀ (v / 2) (hIoo_sub hs₀) hhalf_J' hs₀_lt).le
    have hlo : rexpRealHom K (2⁻¹ * (2 : ℝ) ^ (-B)) *
        (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ≤ t - rexpCarrierHom e a₀ := by
      linarith [hlow_half, ha₀_le_half]
    have hval_eq := valAbs_eq_of_real_sandwich
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos (-B)))
      (inv_pos.mpr hα_pos) hvg_pos hlo hhi
    exact hvg_not_of_p_ne hp_pos.ne' (by rw [← hval_eq]; exact hsub a₀)

private lemma valAbs_mem_of_forall_sub_mem {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) (t : RexpCarrier K)
    (hf : evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t ≠ 0)
    (hsub : ∀ a₀ : RexpCarrier M, valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range) :
    valAbs (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) ∈ (valMap e).range := by
  by_cases ht_mem : t ∈ Set.range (rexpCarrierHom e)
  · rcases ht_mem with ⟨m, rfl⟩
    rw [evalTot_comm_hom e ψ a m]
    exact ⟨valAbs (evalTot ψ a m), valMap_valAbs e _⟩
  · have hpos_case : ∀ (φ : Lr.Formula (Fin (k + 2))),
        0 < evalTot φ (fun i ↦ rexpCarrierHom e (a i)) t →
        valAbs (evalTot φ (fun i ↦ rexpCarrierHom e (a i)) t) ∈ (valMap e).range := by
      intro φ hf_pos
      obtain ⟨I_d, hI_d, ht_d, hdiff⟩ := exists_MOpenInterval_forall_of_dense_real e
        (isDiffAtForm φ) (realize_isDiffAtForm_dense_real φ) a ht_mem
      rcases lt_trichotomy (derivTot φ (fun i ↦ rexpCarrierHom e (a i)) t) 0 with
          hfp_neg | hfp_z | hfp_pos
      · let ψ' := shiftScaleForm φ
        let a' : Fin (k + 2) → RexpCarrier M := Fin.snoc (Fin.snoc a 0) (-1)
        have ha'K := snoc2_map (rexpCarrierHom e) a 0 (-1)
        rw [map_zero, map_neg, map_one] at ha'K
        have harg : (0 : RexpCarrier K) + (-1) * (-t) = t := by ring
        have hval_eq : evalTot ψ' (fun i ↦ rexpCarrierHom e (a' i)) (-t) =
            evalTot φ (fun i ↦ rexpCarrierHom e (a i)) t := by
          rw [ha'K, evalTot_shiftScaleForm_rc, harg]
        have hsc := derivTot_shiftScaleForm_rc φ (fun i ↦ rexpCarrierHom e (a i)) 0 (-1)
          (x := -t) (by rw [harg]; exact hdiff t ht_d)
        have hfp' : 0 < derivTot ψ' (fun i ↦ rexpCarrierHom e (a' i)) (-t) := by
          rw [ha'K, hsc.2, harg]; linarith
        have hnt_not : -t ∉ Set.range (rexpCarrierHom e) := by
          rintro ⟨m, hm⟩; exact ht_mem ⟨-m, by rw [map_neg, hm, neg_neg]⟩
        have hsub' : ∀ a₀ : RexpCarrier M,
            valAbs (-t - rexpCarrierHom e a₀) ∈ (valMap e).range := fun a₀ ↦ by
          have hrew : -t - rexpCarrierHom e a₀ = -(t - rexpCarrierHom e (-a₀)) := by
            rw [map_neg]; ring
          rw [hrew, valAbs_neg]
          exact hsub (-a₀)
        have hres := valAbs_mem_of_forall_sub_mem_pos_deriv e ψ' a' hnt_not hsub'
          (hval_eq.symm ▸ hf_pos) hfp'
        rwa [hval_eq] at hres
      · obtain ⟨I_z, hI_z, ht_z, hzero⟩ :=
          exists_MOpenInterval_derivTot_zero e φ a ht_mem hfp_z
        let I := I_d ∩ I_z
        have hI : IsMOpenInterval e I := hI_d.inter hI_z ht_d ht_z
        obtain ⟨m, hmI⟩ := hI.exists_mem_range
        have heq := evalTot_eq_const_on_I hI φ
          (fun i ↦ rexpCarrierHom e (a i)) ⟨ht_d, ht_z⟩ hmI
          (fun s hs ↦ hdiff s hs.1) (fun s hs ↦ hzero s hs.2)
        rw [evalTot_comm_hom e φ a m] at heq
        exact ⟨valAbs (evalTot φ a m), by rw [valMap_valAbs, ← heq]⟩
      · exact valAbs_mem_of_forall_sub_mem_pos_deriv e φ a ht_mem hsub hf_pos hfp_pos
    rcases lt_or_gt_of_ne hf with hneg | hpos
    · have h := hpos_case (negFuncForm ψ) (by rw [evalTot_negFuncForm_rc]; exact neg_pos.mpr hneg)
      rwa [evalTot_negFuncForm_rc, valAbs_neg] at h
    · exact hpos_case ψ hpos

/-- **Valuation Property for `Th(ℝ_rexp)`** (van den Dries–Speissegger / Wilkie):
for any `L_rexp`-embedding `e : M ↪[L_rexp] K` between models of `Th(ℝ_rexp)`, any `M`-definable
total function `evalTot ψ (e ∘ a)`, and `t ∈ RexpCarrier K` with `evalTot ψ (e ∘ a) t ≠ 0`:
if `valAbs (evalTot ψ (e ∘ a) t) ∉ (valMap e).range`, then there exist `a₀ : RexpCarrier M`
and `q : ℚ` such that `valAbs (t - rexpCarrierHom e a₀) ∉ (valMap e).range` and
`valAbs (evalTot ψ (e ∘ a) t) - q • valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range`.
-/
public theorem valuation_property_rexp {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) (t : RexpCarrier K)
    (hf : evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t ≠ 0)
    (hval : valAbs (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) ∉ (valMap e).range) :
    ∃ (a₀ : RexpCarrier M) (q : ℚ),
      valAbs (t - rexpCarrierHom e a₀) ∉ (valMap e).range ∧
      valAbs (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) -
        q • valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range := by
  have hex_a₀ :
      ∃ a₀ : RexpCarrier M, valAbs (t - rexpCarrierHom e a₀) ∉ (valMap e).range := by
    by_contra hall
    push Not at hall
    exact hval (valAbs_mem_of_forall_sub_mem e ψ a t hf hall)
  obtain ⟨a₀, ha₀_not⟩ := hex_a₀
  have hsub_ne : t - rexpCarrierHom e a₀ ≠ 0 := by
    intro h0; apply ha₀_not; rw [h0]
    exact ⟨valAbs 0, by rw [valMap_valAbs, map_zero]⟩
  let ε : RexpCarrier M := if 0 < t - rexpCarrierHom e a₀ then 1 else -1
  let u : RexpCarrier K := rexpCarrierHom e ε * (t - rexpCarrierHom e a₀)
  have hu_pos : 0 < u := by
    dsimp only [u, ε]
    split_ifs with h
    · rw [map_one, one_mul]; exact h
    · rw [map_neg, map_one, neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hsub_ne)
  have hval_u : valAbs u = valAbs (t - rexpCarrierHom e a₀) := by
    dsimp only [u, ε]
    split_ifs
    · rw [map_one, one_mul]
    · rw [map_neg, map_one, neg_one_mul, valAbs_neg]
  have hlin : rexpCarrierHom e a₀ + rexpCarrierHom e ε * u = t := by
    dsimp only [u, ε]
    split_ifs
    · rw [map_one]; ring
    · rw [map_neg, map_one]; ring
  let a' : Fin (k + 2) → RexpCarrier M := Fin.snoc (Fin.snoc a a₀) ε
  have ha'K := snoc2_map (rexpCarrierHom e) a a₀ ε
  have hval_shift : evalTot (shiftScaleForm ψ) (fun i ↦ rexpCarrierHom e (a' i)) u =
      evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t := by
    rw [ha'K, evalTot_shiftScaleForm_rc, hlin]
  obtain ⟨q, hq⟩ := valuation_property_of_not_mem_valMap_range e (shiftScaleForm ψ) a' hu_pos
    (hval_u.symm ▸ ha₀_not) (hval_shift.symm ▸ hf)
  rw [hval_shift, hval_u] at hq
  exact ⟨a₀, q, ha₀_not, hq⟩


end Real
