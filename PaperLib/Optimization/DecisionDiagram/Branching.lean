module

public import PaperLib.Optimization.DecisionDiagram.Peeling
public import PaperLib.Optimization.DecisionDiagram.Separation
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Multiset.Lattice

/-!
# Decision Diagram Branch-and-Bound: Queue Invariants, Bounds, and Termination

Reusable theory for multivalued decision diagram (`MDD`) branch-and-bound, formalizing
queued subdiagrams (`QueuedSubdiagram`), queue coverage invariants (`QueueInv`), incumbent updates
and dual-bound pruning, primal–dual sandwich bounds, empty-queue optimality, exact-cutset child
expansion (`bnbChildren`), and well-founded termination via Dershowitz--Manna multiset induction.

## Main declarations

- `Optimization.DecisionDiagram.QueuedSubdiagram`,
  `Optimization.DecisionDiagram.QueuedSubdiagram.IsAligned`,
  `Optimization.DecisionDiagram.QueuedSubdiagram.lb`,
  `Optimization.DecisionDiagram.QueuedSubdiagram.Covers`,
  `Optimization.DecisionDiagram.QueuedSubdiagram.residualDepth`,
  `Optimization.DecisionDiagram.QueuedSubdiagram.init`.
- `Optimization.DecisionDiagram.ValidIncumbent`,
  `Optimization.DecisionDiagram.MDD.IsRestricted.validIncumbent_shortestValue`,
  `Optimization.DecisionDiagram.QueueInv`, `Optimization.DecisionDiagram.initQueue`,
  `Optimization.DecisionDiagram.MDD.IsRelaxed.initQueue_queueInv`.
- `Optimization.DecisionDiagram.QueuedSubdiagram.lb_le_of_covers`,
  `Optimization.DecisionDiagram.QueueInv.filter_lt_incumbent`,
  `Optimization.DecisionDiagram.QueueInv.update_incumbent`,
  `Optimization.DecisionDiagram.QueueInv.incumbent_update`,
  `Optimization.DecisionDiagram.QueueInv.incumbent_update_restricted`,
  `Optimization.DecisionDiagram.QueueInv.sandwich_bound`,
  `Optimization.DecisionDiagram.QueueInv.opt_eq_of_empty`.
- `Optimization.DecisionDiagram.IsBnBExpansion`, `Optimization.DecisionDiagram.cutsetChild`,
  `Optimization.DecisionDiagram.bnbChildren`,
  `Optimization.DecisionDiagram.bnbChildren_isBnBExpansion`,
  `Optimization.DecisionDiagram.BnBStep`, `Optimization.DecisionDiagram.BnBStep.preserves_queueInv`,
  `Optimization.DecisionDiagram.BnBStep.dershowitzManna_lt`,
  `Optimization.DecisionDiagram.BnBNext`, `Optimization.DecisionDiagram.bnbNext_wellFounded`,
  `Optimization.DecisionDiagram.QueueInv.exists_step_of_nonempty`,
  `Optimization.DecisionDiagram.bnb_terminates_optimal`.
- `Optimization.DecisionDiagram.sampleInitQueue`,
  `Optimization.DecisionDiagram.exists_nontrivial_bnb_witness`.
-/

@[expose] public section

namespace Optimization.DecisionDiagram

/-! ### Queued Subdiagrams, Incumbents, and Queue Coverage Invariant -/

/-- A queued subproblem in decision-diagram branch-and-bound: a subdiagram `diag`, accumulated
additive prefix cost `prefCost`, and prefix language `prefixes` reaching `diag.rootNode`. -/
@[ext]
structure QueuedSubdiagram (n : ℕ) (L K : Type*) where
  /-- Residual decision diagram rooted at `(diag.rootLayer, diag.root)`. -/
  diag : MDD n L K
  /-- Best known additive prefix cost reaching `(diag.rootLayer, diag.root)`. -/
  prefCost : K
  /-- Set of variable-assignment prefixes reaching the root of `diag`. -/
  prefixes : Set (List L)

section QueuedSubdiagramAPI
variable {n : ℕ} {L K : Type*}

lemma queuedSubdiagram_eq_iff (S T : QueuedSubdiagram n L K) :
    S = T ↔ S.diag = T.diag ∧ S.prefCost = T.prefCost ∧ S.prefixes = T.prefixes := by
  cases S; cases T; simp [QueuedSubdiagram.ext_iff]

@[simp] lemma queuedSubdiagram_diag_mk (D : MDD n L K) (c : K) (P : Set (List L)) :
    (QueuedSubdiagram.mk D c P).diag = D := rfl

@[simp] lemma queuedSubdiagram_prefCost_mk (D : MDD n L K) (c : K) (P : Set (List L)) :
    (QueuedSubdiagram.mk D c P).prefCost = c := rfl

@[simp] lemma queuedSubdiagram_prefixes_mk (D : MDD n L K) (c : K) (P : Set (List L)) :
    (QueuedSubdiagram.mk D c P).prefixes = P := rfl

namespace QueuedSubdiagram

/-- Layer alignment of a queued subdiagram `S`: `S.diag` is well-formed with terminal layer `n`,
and every prefix in `S.prefixes` has length equal to `S.diag.rootLayer.1`. -/
def IsAligned (S : QueuedSubdiagram n L K) : Prop :=
  S.diag.IsWellFormed ∧ S.diag.termLayer.1 = n ∧
    ∀ pfx ∈ S.prefixes, pfx.length = S.diag.rootLayer.1

lemma isAligned_def (S : QueuedSubdiagram n L K) :
    S.IsAligned = (S.diag.IsWellFormed ∧ S.diag.termLayer.1 = n ∧
      ∀ pfx ∈ S.prefixes, pfx.length = S.diag.rootLayer.1) := rfl

@[simp, grind =] lemma isAligned_iff (S : QueuedSubdiagram n L K) :
    S.IsAligned ↔ S.diag.IsWellFormed ∧ S.diag.termLayer.1 = n ∧
      ∀ pfx ∈ S.prefixes, pfx.length = S.diag.rootLayer.1 := Iff.rfl

lemma IsAligned.isWellFormed {S : QueuedSubdiagram n L K} (h : S.IsAligned) :
    S.diag.IsWellFormed := h.1

lemma IsAligned.termLayer_val_eq {S : QueuedSubdiagram n L K} (h : S.IsAligned) :
    S.diag.termLayer.1 = n := h.2.1

lemma IsAligned.prefix_length_eq {S : QueuedSubdiagram n L K} (h : S.IsAligned) {pfx : List L}
    (hp : pfx ∈ S.prefixes) : pfx.length = S.diag.rootLayer.1 := h.2.2 pfx hp

/-- Dual lower bound `S.prefCost + S.diag.shortestValue` in `WithTop K` for `S`. -/
noncomputable def lb [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K) : WithTop K :=
  (S.prefCost : WithTop K) + S.diag.shortestValue

lemma lb_def [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K) :
    S.lb = (S.prefCost : WithTop K) + S.diag.shortestValue := rfl

/-- `S` covers `(x, c)` if some prefix `pfx ∈ S.prefixes` and walk `q` in `S.diag` satisfy
`pfx ++ S.diag.pathLabels q = List.ofFn x` and `S.prefCost + q.addWeight S.diag.arcWeight ≤ c`. -/
def Covers [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K) (x : Fin n → L) (c : K) : Prop :=
  ∃ pfx ∈ S.prefixes, ∃ q : Quiver.Path S.diag.rootNode S.diag.termNode,
    pfx ++ S.diag.pathLabels q = List.ofFn x ∧ S.prefCost + q.addWeight S.diag.arcWeight ≤ c

lemma covers_def [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K) (x : Fin n → L) (c : K) :
    S.Covers x c = (∃ pfx ∈ S.prefixes, ∃ q : Quiver.Path S.diag.rootNode S.diag.termNode,
      pfx ++ S.diag.pathLabels q = List.ofFn x ∧
        S.prefCost + q.addWeight S.diag.arcWeight ≤ c) := rfl

@[simp, grind =] lemma covers_iff [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (x : Fin n → L) (c : K) :
    S.Covers x c ↔ ∃ pfx ∈ S.prefixes, ∃ q : Quiver.Path S.diag.rootNode S.diag.termNode,
      pfx ++ S.diag.pathLabels q = List.ofFn x ∧ S.prefCost + q.addWeight S.diag.arcWeight ≤ c :=
  Iff.rfl

/-- Residual stage depth `n - S.diag.rootLayer.1` remaining below `S.diag.rootLayer`. -/
def residualDepth (S : QueuedSubdiagram n L K) : ℕ := n - S.diag.rootLayer.1

lemma residualDepth_def (S : QueuedSubdiagram n L K) :
    S.residualDepth = n - S.diag.rootLayer.1 := rfl

/-- Advancing `rootLayer` strictly decreases `residualDepth`. -/
theorem residualDepth_lt_of_rootLayer_lt {S C : QueuedSubdiagram n L K}
    (hlt : S.diag.rootLayer < C.diag.rootLayer) : C.residualDepth < S.residualDepth := by
  have h1 : S.diag.rootLayer.1 < C.diag.rootLayer.1 := hlt
  have h2 : C.diag.rootLayer.1 ≤ n := Nat.le_of_lt_succ C.diag.rootLayer.2
  rw [residualDepth_def, residualDepth_def]; omega

/-- Initial queued subdiagram constructed from a full diagram `M` (`prefCost = 0`, `{[]}`). -/
def init [Zero K] (M : MDD n L K) : QueuedSubdiagram n L K := ⟨M, 0, {[]}⟩

lemma init_def [Zero K] (M : MDD n L K) : init M = ⟨M, 0, {[]}⟩ := rfl

@[simp, grind =] lemma init_diag [Zero K] (M : MDD n L K) : (init M).diag = M := rfl

@[simp, grind =] lemma init_prefCost [Zero K] (M : MDD n L K) : (init M).prefCost = 0 := rfl

@[simp, grind =] lemma init_prefixes [Zero K] (M : MDD n L K) : (init M).prefixes = {[]} := rfl

end QueuedSubdiagram
end QueuedSubdiagramAPI

section QueueInvariant
variable {n : ℕ} {L K : Type*}

/-- An incumbent value `zOpt : WithTop K` is valid for `(feasible, obj)` if either `zOpt = ⊤` or
some feasible assignment `x ∈ feasible` has `(obj x : WithTop K) ≤ zOpt`. -/
def ValidIncumbent [LE K] (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (zOpt : WithTop K) : Prop :=
  zOpt = ⊤ ∨ ∃ x ∈ feasible, (obj x : WithTop K) ≤ zOpt

lemma validIncumbent_def [LE K] (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (zOpt : WithTop K) :
    ValidIncumbent feasible obj zOpt =
      (zOpt = ⊤ ∨ ∃ x ∈ feasible, (obj x : WithTop K) ≤ zOpt) := rfl

@[simp, grind =] lemma validIncumbent_iff [LE K] (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) (zOpt : WithTop K) :
    ValidIncumbent feasible obj zOpt ↔
      zOpt = ⊤ ∨ ∃ x ∈ feasible, (obj x : WithTop K) ≤ zOpt := Iff.rfl

lemma validIncumbent_top [LE K] (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K) :
    ValidIncumbent feasible obj ⊤ := Or.inl rfl

lemma validIncumbent_of_mem [Preorder K] {feasible : Set (Fin n → L)} (obj : (Fin n → L) → K)
    {x : Fin n → L} (hx : x ∈ feasible) :
    ValidIncumbent feasible obj (obj x : WithTop K) := Or.inr ⟨x, hx, le_rfl⟩

lemma ValidIncumbent.min [LinearOrder K] {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {z₁ z₂ : WithTop K} (h₁ : ValidIncumbent feasible obj z₁)
    (h₂ : ValidIncumbent feasible obj z₂) : ValidIncumbent feasible obj (min z₁ z₂) := by
  rcases le_total z₁ z₂ with hle | hle
  · simpa [min_eq_left hle] using h₁
  · simpa [min_eq_right hle] using h₂

lemma ValidIncumbent.probOptVal_le [LinearOrder K] {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} {zOpt : WithTop K} (h : ValidIncumbent feasible obj zOpt)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    probOptVal feasible obj ≤ zOpt := by
  rcases h with rfl | ⟨x, hx, hle⟩
  · exact le_top
  · exact (probOptVal_le_of_mem hglb hx).trans hle

/-- Every restricted MDD provides a valid incumbent `M.shortestValue` unconditionally (including
when `M.shortestValue = ⊤`). -/
theorem MDD.IsRestricted.validIncumbent_shortestValue [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (hRes : M.IsRestricted feasible obj) :
    ValidIncumbent feasible obj M.shortestValue := by
  by_cases htop : M.shortestValue = ⊤
  · exact Or.inl htop
  · have hreach : Nonempty (Quiver.Path M.rootNode M.termNode) := by
      rwa [← not_isEmpty_iff, ← M.shortestValue_eq_top_iff]
    obtain ⟨p, hp⟩ := M.exists_path_addWeight_eq_shortestValue hreach
    obtain ⟨hmem, hle⟩ := hRes.2 hRes.isFull p
    exact Or.inr ⟨M.pathAssign hRes.isFull p, hmem, (WithTop.coe_le_coe.mpr hle).trans_eq hp⟩

/-- Branch-and-bound queue invariant for `(feasible, obj)`: `zOpt` is a valid incumbent, every
queued subdiagram is aligned, and every `x ∈ feasible` with `(obj x : WithTop K) < zOpt` is
covered by some queued subdiagram in `Q`. -/
def QueueInv [AddMonoid K] [Preorder K] (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (Q : Multiset (QueuedSubdiagram n L K)) (zOpt : WithTop K) : Prop :=
  ValidIncumbent feasible obj zOpt ∧ (∀ S ∈ Q, S.IsAligned) ∧
    ∀ x ∈ feasible, (obj x : WithTop K) < zOpt → ∃ S ∈ Q, S.Covers x (obj x)

lemma queueInv_def [AddMonoid K] [Preorder K] (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (Q : Multiset (QueuedSubdiagram n L K)) (zOpt : WithTop K) :
    QueueInv feasible obj Q zOpt = (ValidIncumbent feasible obj zOpt ∧ (∀ S ∈ Q, S.IsAligned) ∧
      ∀ x ∈ feasible, (obj x : WithTop K) < zOpt → ∃ S ∈ Q, S.Covers x (obj x)) := rfl

@[simp, grind =] lemma queueInv_iff [AddMonoid K] [Preorder K] (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) (Q : Multiset (QueuedSubdiagram n L K)) (zOpt : WithTop K) :
    QueueInv feasible obj Q zOpt ↔ ValidIncumbent feasible obj zOpt ∧ (∀ S ∈ Q, S.IsAligned) ∧
      ∀ x ∈ feasible, (obj x : WithTop K) < zOpt → ∃ S ∈ Q, S.Covers x (obj x) := Iff.rfl

/-- Initial singleton queue `{QueuedSubdiagram.init M}` for branch-and-bound. -/
def initQueue [Zero K] (M : MDD n L K) : Multiset (QueuedSubdiagram n L K) :=
  {QueuedSubdiagram.init M}

lemma initQueue_def [Zero K] (M : MDD n L K) :
    initQueue M = {QueuedSubdiagram.init M} := rfl

@[simp, grind =] lemma mem_initQueue_iff [Zero K] (M : MDD n L K)
    {S : QueuedSubdiagram n L K} : S ∈ initQueue M ↔ S = QueuedSubdiagram.init M := by
  simp [initQueue_def]

/-- Initializing the queue from any relaxed full MDD `M` with incumbent `⊤` satisfies `QueueInv`. -/
theorem MDD.IsRelaxed.initQueue_queueInv [AddMonoid K] [Preorder K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (hRel : M.IsRelaxed feasible obj) :
    QueueInv feasible obj (initQueue M) ⊤ := by
  refine ⟨validIncumbent_top feasible obj, fun S hS ↦ ?_, fun x hx _ ↦ ?_⟩
  · rw [mem_initQueue_iff] at hS; subst hS
    refine ⟨hRel.isFull.isWellFormed, by simp [hRel.isFull.termLayer_eq], fun pfx hpfx ↦ ?_⟩
    rw [QueuedSubdiagram.init_prefixes, Set.mem_singleton_iff] at hpfx; subst hpfx
    simp [hRel.isFull.rootLayer_eq]
  · obtain ⟨q, hassign, hwt⟩ := hRel.2 hRel.isFull x hx
    refine ⟨QueuedSubdiagram.init M, (mem_initQueue_iff M).mpr rfl, [],
      QueuedSubdiagram.init_prefixes M ▸ Set.mem_singleton [], q, ?_, ?_⟩
    · dsimp only [QueuedSubdiagram.init]
      rw [List.nil_append, ← M.ofFn_pathAssign hRel.isFull q, hassign]
    · dsimp only [QueuedSubdiagram.init]; rw [zero_add]; exact hwt

end QueueInvariant

/-! ### Soundness, Pruning, Sandwich Bound, and Empty-Queue Optimality -/

section SoundnessAndBounds
variable {n : ℕ} {L K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Every covered assignment `(x, c)` bounds the subdiagram dual lower bound from above:
`S.lb ≤ (c : WithTop K)`. -/
theorem QueuedSubdiagram.lb_le_of_covers {S : QueuedSubdiagram n L K} {x : Fin n → L} {c : K}
    (hCov : S.Covers x c) : S.lb ≤ (c : WithTop K) := by
  obtain ⟨_, _, q, -, hle⟩ := hCov
  rw [QueuedSubdiagram.lb_def]
  have hadd : (S.prefCost : WithTop K) + S.diag.shortestValue ≤
      (S.prefCost : WithTop K) + ((q.addWeight S.diag.arcWeight : K) : WithTop K) := by
    gcongr; exact S.diag.shortestValue_le_pathWeight q
  calc _ ≤ _ := hadd
    _ = ((S.prefCost + q.addWeight S.diag.arcWeight : K) : WithTop K) :=
      (WithTop.coe_add _ _).symm
    _ ≤ (c : WithTop K) := WithTop.coe_le_coe.mpr hle

/-- Bound pruning `S.lb < zOpt` preserves `QueueInv`. -/
theorem QueueInv.filter_lt_incumbent {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt) :
    QueueInv feasible obj (Q.filter fun S ↦ S.lb < zOpt) zOpt := by
  refine ⟨hInv.1, fun S hS ↦ hInv.2.1 S (Multiset.mem_filter.mp hS).1, fun x hx hlt ↦ ?_⟩
  obtain ⟨S, hSQ, hCov⟩ := hInv.2.2 x hx hlt
  exact ⟨S, Multiset.mem_filter.mpr ⟨hSQ, (S.lb_le_of_covers hCov).trans_lt hlt⟩, hCov⟩

omit [IsOrderedAddMonoid K] in
/-- Updating the incumbent `zOpt' = min zOpt zBar` preserves `QueueInv`. -/
theorem QueueInv.update_incumbent {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt zBar : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt) (hzBar : ValidIncumbent feasible obj zBar) :
    QueueInv feasible obj Q (min zOpt zBar) :=
  ⟨hInv.1.min hzBar, hInv.2.1, fun x hx hlt ↦ hInv.2.2 x hx (hlt.trans_le (min_le_left _ _))⟩

/-- Updating the incumbent `zOpt' = min zOpt zBar` and pruning `zOpt' ≤ S.lb` preserves
`QueueInv`. -/
theorem QueueInv.incumbent_update {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt zBar : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt) (hzBar : ValidIncumbent feasible obj zBar) :
    QueueInv feasible obj (Q.filter fun S ↦ S.lb < min zOpt zBar) (min zOpt zBar) :=
  (hInv.update_incumbent hzBar).filter_lt_incumbent

/-- Incumbent update and bound pruning using a restricted MDD's shortest-path value. -/
theorem QueueInv.incumbent_update_restricted {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt : WithTop K} {M_res : MDD n L K}
    (hInv : QueueInv feasible obj Q zOpt) (hRes : M_res.IsRestricted feasible obj) :
    QueueInv feasible obj (Q.filter fun S ↦ S.lb < min zOpt M_res.shortestValue)
      (min zOpt M_res.shortestValue) :=
  hInv.incumbent_update hRes.validIncumbent_shortestValue

/-- **Global Primal–Dual Sandwich Bound**: at any state satisfying `QueueInv`, `min zOpt
(Q.map QueuedSubdiagram.lb).inf ≤ probOptVal feasible obj ≤ zOpt`. -/
theorem QueueInv.sandwich_bound {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    min zOpt (Q.map QueuedSubdiagram.lb).inf ≤ probOptVal feasible obj ∧
      probOptVal feasible obj ≤ zOpt := by
  refine ⟨(le_probOptVal_iff hglb).mpr fun x hx ↦ ?_, hInv.1.probOptVal_le hglb⟩
  by_cases hlt : (obj x : WithTop K) < zOpt
  · obtain ⟨S, hSQ, hCov⟩ := hInv.2.2 x hx hlt
    exact (min_le_right _ _).trans
      ((Multiset.inf_le (Multiset.mem_map_of_mem _ hSQ)).trans (S.lb_le_of_covers hCov))
  · exact (min_le_left _ _).trans (not_lt.mp hlt)

/-- Global primal–dual sandwich bound for any finite feasible domain. -/
theorem QueueInv.sandwich_bound_of_finite {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt) (hfin : feasible.Finite) :
    min zOpt (Q.map QueuedSubdiagram.lb).inf ≤ probOptVal feasible obj ∧
      probOptVal feasible obj ≤ zOpt :=
  hInv.sandwich_bound (exists_isGLB_of_finite hfin obj)

/-- **Empty-Queue Optimality**: when `Q = 0` under `QueueInv`, `zOpt = probOptVal feasible obj`. -/
theorem QueueInv.opt_eq_of_empty {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {zOpt : WithTop K} (hInv : QueueInv feasible obj 0 zOpt)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    zOpt = probOptVal feasible obj := by
  have hsand := hInv.sandwich_bound hglb
  simp only [Multiset.map_zero, Multiset.inf_zero, min_eq_left (le_top : zOpt ≤ ⊤)] at hsand
  exact le_antisymm hsand.1 hsand.2

/-- Empty-queue optimality for any finite feasible domain. -/
theorem QueueInv.opt_eq_of_empty_of_finite {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {zOpt : WithTop K} (hInv : QueueInv feasible obj 0 zOpt) (hfin : feasible.Finite) :
    zOpt = probOptVal feasible obj :=
  hInv.opt_eq_of_empty (exists_isGLB_of_finite hfin obj)

end SoundnessAndBounds

/-! ### Exact-Cutset Expansion, Branch-and-Bound Steps, and Dershowitz–Manna Termination -/

section ExpansionAndTermination
variable {n : ℕ} {L K : Type*}

/-- Sound expansion predicate for popping `S` and inserting `children`: every child is aligned,
strictly reduces `residualDepth`, and every `(x, c)` covered by `S` is covered by some child. -/
def IsBnBExpansion [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (children : Multiset (QueuedSubdiagram n L K)) : Prop :=
  (∀ C ∈ children, C.IsAligned) ∧ (∀ C ∈ children, C.residualDepth < S.residualDepth) ∧
    ∀ (x : Fin n → L) (c : K), S.Covers x c → ∃ C ∈ children, C.Covers x c

lemma isBnBExpansion_def [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (children : Multiset (QueuedSubdiagram n L K)) :
    IsBnBExpansion S children =
      ((∀ C ∈ children, C.IsAligned) ∧ (∀ C ∈ children, C.residualDepth < S.residualDepth) ∧
        ∀ (x : Fin n → L) (c : K), S.Covers x c → ∃ C ∈ children, C.Covers x c) := rfl

@[simp, grind =] lemma isBnBExpansion_iff [AddMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (children : Multiset (QueuedSubdiagram n L K)) :
    IsBnBExpansion S children ↔
      (∀ C ∈ children, C.IsAligned) ∧ (∀ C ∈ children, C.residualDepth < S.residualDepth) ∧
        ∀ (x : Fin n → L) (c : K), S.Covers x c → ∃ C ∈ children, C.Covers x c := Iff.rfl

/-- Child queued subdiagram induced by peeling `u : M_rel.Vertex` of `M_rel` below `S`, shifting
`prefCost` by `M_rel.shortestDist u` and extending `S.prefixes` with root-to-`u` walks. -/
noncomputable def cutsetChild [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (u : M_rel.Vertex) : QueuedSubdiagram n L K where
  diag := M_rel.peeledSubdiagram u.1.1 u.1.2
  prefCost := by
    classical
    exact S.prefCost +
      if h : M_rel.shortestDist u = ⊤ then 0 else (M_rel.shortestDist u).untop h
  prefixes := { zs | ∃ pfx ∈ S.prefixes, ∃ p₁ : Quiver.Path M_rel.rootNode u,
    pfx ++ M_rel.pathLabels p₁ = zs }

@[simp] lemma cutsetChild_diag [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (u : M_rel.Vertex) :
    (cutsetChild S M_rel u).diag = M_rel.peeledSubdiagram u.1.1 u.1.2 := rfl

@[simp] lemma cutsetChild_rootLayer [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (u : M_rel.Vertex) :
    (cutsetChild S M_rel u).diag.rootLayer = u.1.1 := rfl

@[simp] lemma mem_cutsetChild_prefixes_iff [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (u : M_rel.Vertex) {zs : List L} :
    zs ∈ (cutsetChild S M_rel u).prefixes ↔
      ∃ pfx ∈ S.prefixes, ∃ p₁ : Quiver.Path M_rel.rootNode u,
        pfx ++ M_rel.pathLabels p₁ = zs := Iff.rfl

lemma cutsetChild_prefCost_coe [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (S : QueuedSubdiagram n L K) (M_rel : MDD n L K) {u : M_rel.Vertex}
    (hreach : Nonempty (Quiver.Path M_rel.rootNode u)) :
    ((cutsetChild S M_rel u).prefCost : WithTop K) =
      (S.prefCost : WithTop K) + M_rel.shortestDist u := by
  classical
  have hne : M_rel.shortestDist u ≠ ⊤ := by
    rw [ne_eq, M_rel.shortestDist_eq_top_iff, not_isEmpty_iff]; exact hreach
  change ((S.prefCost + if h : M_rel.shortestDist u = ⊤ then 0
    else (M_rel.shortestDist u).untop h : K) : WithTop K) = _
  rw [WithTop.coe_add]; congr 1
  split_ifs with h
  · exact absurd h hne
  · exact WithTop.coe_untop _ h

/-- Finite multiset of child queued subdiagrams induced by active nodes of a cutset `cutset`. -/
noncomputable def bnbChildren [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (cutset : Finset M_rel.Vertex) :
    Multiset (QueuedSubdiagram n L K) := by
  classical
  exact (cutset.filter fun u ↦ Nonempty (Quiver.Path M_rel.rootNode u) ∧
    Nonempty (Quiver.Path u M_rel.termNode)).val.map (cutsetChild S M_rel)

lemma mem_bnbChildren_iff [AddCommMonoid K] [LE K] (S : QueuedSubdiagram n L K)
    (M_rel : MDD n L K) (cutset : Finset M_rel.Vertex) {C : QueuedSubdiagram n L K} :
    C ∈ bnbChildren S M_rel cutset ↔ ∃ u ∈ cutset,
      Nonempty (Quiver.Path M_rel.rootNode u) ∧ Nonempty (Quiver.Path u M_rel.termNode) ∧
      cutsetChild S M_rel u = C := by
  classical simp [bnbChildren, and_assoc]

private lemma peeledSubdiagram_termNode_isWellFormed (M : MDD n L K) :
    (M.peeledSubdiagram M.termLayer M.terminal).IsWellFormed := by
  rw [MDD.isWellFormed_iff]
  refine ⟨le_rfl, by simp [MDD.peeledNodes_def], by simp [MDD.peeledNodes_def], fun i hi ↦ ?_,
    fun j a ha ↦ by rw [MDD.peeledSubdiagram_arcs] at ha; exact (Finset.mem_filter.mp ha).2⟩
  simp only [MDD.peeledSubdiagram_nodes, MDD.peeledSubdiagram_rootLayer,
    MDD.peeledSubdiagram_termLayer, MDD.peeledNodes_def] at hi ⊢
  rcases hi with hlt | hgt
  · simp [hlt.ne, hlt.le, M.peelNodes_of_lt M.terminal hlt]
  · simp [hgt.ne', not_le.mpr hgt]

private lemma peeledSubdiagram_isWellFormed_of_path_term (M : MDD n L K) {u : M.Vertex}
    (q : Quiver.Path u M.termNode) : (M.peeledSubdiagram u.1.1 u.1.2).IsWellFormed := by
  have hlen := M.path_length_add_layer q
  rw [M.termNode_val] at hlen; dsimp only at hlen
  have hle : u.1.1 ≤ M.termLayer := Fin.le_iff_val_le_val.mpr (by omega)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hq0 : q.length = 0 := by
      have hval : u.1.1.1 = M.termLayer.1 := congrArg Fin.val heq; omega
    obtain rfl := Quiver.Path.eq_of_length_zero q hq0
    exact peeledSubdiagram_termNode_isWellFormed M
  · exact M.peeledSubdiagram_isWellFormed u.1.2 hlt

/-- **Exact-Cutset Child Expansion**: any well-formed relaxation `M_rel` covering `S` with an
exact cutset `cutset` of strictly deeper vertices (`S.diag.rootLayer < u.1.1`) induces a sound
expansion `bnbChildren S M_rel cutset`. -/
theorem bnbChildren_isBnBExpansion [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {S : QueuedSubdiagram n L K} (hS : S.IsAligned) {M_rel : MDD n L K}
    (hM_wf : M_rel.IsWellFormed) (hM_root : M_rel.rootLayer = S.diag.rootLayer)
    (hM_term : M_rel.termLayer.1 = n)
    (hCov : ∀ (x : Fin n → L) (c : K),
      S.Covers x c → (⟨M_rel, S.prefCost, S.prefixes⟩ : QueuedSubdiagram n L K).Covers x c)
    {cutset : Finset M_rel.Vertex} (hCut : M_rel.IsExactCutset (cutset : Set M_rel.Vertex))
    (hDeep : ∀ u ∈ cutset, S.diag.rootLayer < u.1.1) :
    IsBnBExpansion S (bnbChildren S M_rel cutset) := by
  refine ⟨fun C hC ↦ ?_, fun C hC ↦ ?_, fun x c hSC ↦ ?_⟩
  · obtain ⟨u, _, ⟨_⟩, ⟨q⟩, rfl⟩ := (mem_bnbChildren_iff S M_rel cutset).mp hC
    refine ⟨peeledSubdiagram_isWellFormed_of_path_term M_rel q, hM_term, fun zs hzs ↦ ?_⟩
    obtain ⟨pfx, hpfx, p₁, rfl⟩ := (mem_cutsetChild_prefixes_iff S M_rel u).mp hzs
    have hlen1 := M_rel.path_length_add_layer p₁
    rw [M_rel.rootNode_val, hM_root] at hlen1; dsimp only at hlen1
    rw [List.length_append, hS.prefix_length_eq hpfx, M_rel.pathLabels_length,
      M_rel.rootNode_val, hM_root, cutsetChild_rootLayer]; dsimp only
    omega
  · obtain ⟨u, huCut, _, _, rfl⟩ := (mem_bnbChildren_iff S M_rel cutset).mp hC
    exact QueuedSubdiagram.residualDepth_lt_of_rootLayer_lt (hDeep u huCut)
  · obtain ⟨pfx, hpfx, p, hp_lbl, hp_wt⟩ := hCov x c hSC
    obtain ⟨u, huCut, p₁, p₂, rfl⟩ := hCut.1 p
    let C := cutsetChild S M_rel u
    obtain ⟨q₂, hq₂_lbl, -, hq₂_wt⟩ := MDD.exists_transferPath p₂ C.diag.rootNode C.diag.termNode
      rfl rfl (hM_wf.pathArcsMem_peeledSubdiagram rfl le_rfl p₂)
    refine ⟨C, (mem_bnbChildren_iff S M_rel cutset).mpr ⟨u, huCut, ⟨p₁⟩, ⟨p₂⟩, rfl⟩,
      pfx ++ M_rel.pathLabels p₁, ⟨pfx, hpfx, p₁, rfl⟩, q₂, ?_, ?_⟩
    · rw [List.append_assoc, hq₂_lbl, ← M_rel.pathLabels_comp, hp_lbl]
    · have hcost : ((C.prefCost : K) : WithTop K) ≤
          ((S.prefCost + p₁.addWeight M_rel.arcWeight : K) : WithTop K) := by
        rw [cutsetChild_prefCost_coe S M_rel ⟨p₁⟩, WithTop.coe_add, M_rel.shortestDist_def]
        gcongr; exact M_rel.isConservativeWeight.shortestPathDist_le_addWeight p₁
      rw [WithTop.coe_le_coe] at hcost
      have hsum : C.prefCost + q₂.addWeight C.diag.arcWeight ≤
          (S.prefCost + p₁.addWeight M_rel.arcWeight) + p₂.addWeight M_rel.arcWeight := by
        rw [hq₂_wt]; exact add_le_add_left hcost _
      rw [add_assoc, ← Quiver.Path.addWeight_comp] at hsum; exact hsum.trans hp_wt

/-- Under an exact cutset, every extended prefix in `C ∈ bnbChildren` traverses the unique exact
label set `M_rel.allDown u`. -/
theorem bnbChildren_exact_prefix_labels [AddCommMonoid K] [LE K] {S : QueuedSubdiagram n L K}
    {M_rel : MDD n L K} {cutset : Finset M_rel.Vertex}
    (hCut : M_rel.IsExactCutset (cutset : Set M_rel.Vertex)) {C : QueuedSubdiagram n L K}
    (hC : C ∈ bnbChildren S M_rel cutset) :
    ∃ u ∈ cutset, ∀ zs ∈ C.prefixes, ∃ pfx ∈ S.prefixes, ∃ p₁ : Quiver.Path M_rel.rootNode u,
      pfx ++ M_rel.pathLabels p₁ = zs ∧ { l | l ∈ M_rel.pathLabels p₁ } = M_rel.allDown u := by
  obtain ⟨u, huCut, _, _, rfl⟩ := (mem_bnbChildren_iff S M_rel cutset).mp hC
  refine ⟨u, huCut, fun zs hzs ↦ ?_⟩
  obtain ⟨pfx, hpfx, p₁, hp⟩ := (mem_cutsetChild_prefixes_iff S M_rel u).mp hzs
  exact ⟨pfx, hpfx, p₁, hp, (hCut.2 u huCut).pathLabels_set_eq_allDown p₁⟩

private lemma exists_isBnBExpansion_of_rootLayer_lt_termLayer [AddCommMonoid K] [LE K]
    {S : QueuedSubdiagram n L K} (hS : S.IsAligned) (hlt : S.diag.rootLayer < S.diag.termLayer) :
    ∃ children : Multiset (QueuedSubdiagram n L K), IsBnBExpansion S children := by
  classical
  let i : Fin n := ⟨S.diag.rootLayer.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ S.diag.termLayer.2)⟩
  let out : Finset (MDArc L K) := (S.diag.arcs i).filter fun a ↦ a.src = S.diag.root
  let mkChild : MDArc L K → QueuedSubdiagram n L K := fun a ↦
    { diag := S.diag.peeledSubdiagram i.succ a.dst
      prefCost := S.prefCost + a.val
      prefixes := { zs | ∃ pfx ∈ S.prefixes, pfx ++ [a.label] = zs } }
  refine ⟨out.val.map mkChild, fun C hC ↦ ?_, fun C hC ↦ ?_, fun x c hSC ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hC
    refine ⟨?_, hS.termLayer_val_eq, fun zs ⟨pfx, hpfx, hzs⟩ ↦ ?_⟩
    · have hsucc_le : i.succ ≤ S.diag.termLayer := Fin.le_iff_val_le_val.mpr hlt
      rcases eq_or_lt_of_le hsucc_le with heq | his
      · have hdst : a.dst = S.diag.terminal := by
          have hm := hS.isWellFormed.dst_mem (Finset.mem_filter.mp ha).1
          rwa [heq, (MDD.isWellFormed_iff _).mp hS.isWellFormed |>.2.2.1,
            Finset.mem_singleton] at hm
        dsimp only [mkChild]; rw [heq, hdst]; exact peeledSubdiagram_termNode_isWellFormed S.diag
      · exact S.diag.peeledSubdiagram_isWellFormed a.dst his
    · subst hzs; simp [mkChild, hS.prefix_length_eq hpfx, i]
  · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hC
    exact QueuedSubdiagram.residualDepth_lt_of_rootLayer_lt (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · obtain ⟨pfx, hpfx, q, hq_lbl, hq_wt⟩ := hSC
    have hq_pos : 0 < q.length := by
      have hlen := S.diag.path_length_add_layer q
      rw [S.diag.rootNode_val, S.diag.termNode_val] at hlen; dsimp only at hlen
      have hval : S.diag.rootLayer.1 < S.diag.termLayer.1 := hlt; omega
    obtain ⟨v, q₁, q₂, rfl, hq₁_len⟩ := q.exists_eq_comp_of_le_length (n := 1) hq_pos
    obtain ⟨u₀, q₀, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons q₁).mp (by omega)
    have hq₀_len : q₀.length = 0 := by rw [Quiver.Path.length_cons] at hq₁_len; omega
    obtain rfl := Quiver.Path.eq_of_length_zero q₀ hq₀_len
    obtain rfl := Quiver.Path.eq_nil_of_length_zero q₀ hq₀_len
    have hstep : S.diag.arrowStep e = i := Fin.ext (by
      have hs := congrArg (Fin.val ∘ Prod.fst) (S.diag.arrow_castSucc_src e)
      rw [S.diag.rootNode_val] at hs; simpa [i, Fin.val_castSucc] using hs)
    let a := S.diag.arrowArc e
    have ha_out : a ∈ out := Finset.mem_filter.mpr ⟨hstep ▸ S.diag.arrowArc_mem e, by
      have hs := congrArg Prod.snd (S.diag.arrow_castSucc_src e)
      rwa [S.diag.rootNode_val] at hs⟩
    have hv_eq : v.1 = (i.succ, a.dst) := by rw [← S.diag.arrow_succ_dst e, hstep]
    obtain ⟨q₂', hq₂'_lbl, -, hq₂'_wt⟩ := MDD.exists_transferPath q₂
      (mkChild a).diag.rootNode (mkChild a).diag.termNode hv_eq rfl
      (hS.isWellFormed.pathArcsMem_peeledSubdiagram hv_eq le_rfl q₂)
    refine ⟨mkChild a, Multiset.mem_map.mpr ⟨a, ha_out, rfl⟩,
      pfx ++ [a.label], ⟨pfx, hpfx, rfl⟩, q₂', ?_, ?_⟩
    · rw [List.append_assoc, hq₂'_lbl, ← hq_lbl, S.diag.pathLabels_comp,
        S.diag.pathLabels_cons, S.diag.pathLabels_nil, List.nil_append]; rfl
    · dsimp only [mkChild]
      rw [add_assoc, hq₂'_wt]
      have hw_eq : a.val + Quiver.Path.addWeight S.diag.arcWeight q₂ =
          Quiver.Path.addWeight S.diag.arcWeight ((Quiver.Path.nil.cons e).comp q₂) := by
        rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons,
          Quiver.Path.addWeight_nil, zero_add]; rfl
      rw [hw_eq]; exact hq_wt

/-- One step of MDD branch-and-bound (`algo:BnB`): pops `S` from `Q = S ::ₘ Q₀`, updates the
incumbent `zOpt' = min zOpt zBar`, either fathoms `S` or replaces it by a sound expansion
`children`, and filters the queue by `lb < zOpt'`. -/
def BnBStep [AddCommMonoid K] [LinearOrder K]
    (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (Q : Multiset (QueuedSubdiagram n L K)) (zOpt : WithTop K)
    (Q' : Multiset (QueuedSubdiagram n L K)) (zOpt' : WithTop K) : Prop :=
  ∃ (S : QueuedSubdiagram n L K) (Q₀ : Multiset (QueuedSubdiagram n L K))
    (zBar : WithTop K) (children : Multiset (QueuedSubdiagram n L K)),
    Q = S ::ₘ Q₀ ∧ ValidIncumbent feasible obj zBar ∧ zOpt' = min zOpt zBar ∧
    (((∀ x ∈ feasible, (obj x : WithTop K) < zOpt' → ¬ S.Covers x (obj x)) ∧ children = 0) ∨
      IsBnBExpansion S children) ∧
    Q' = (Q₀ + children).filter fun C ↦ C.lb < zOpt'

section BnBStepTheorems
variable [AddCommMonoid K] [LinearOrder K]

lemma BnBStep.of_expansion {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q Q₀ children : Multiset (QueuedSubdiagram n L K)} {S : QueuedSubdiagram n L K}
    {zOpt zBar zOpt' : WithTop K} {Q' : Multiset (QueuedSubdiagram n L K)}
    (hQ : Q = S ::ₘ Q₀) (hzBar : ValidIncumbent feasible obj zBar) (hzOpt : zOpt' = min zOpt zBar)
    (hExp : IsBnBExpansion S children)
    (hQ' : Q' = (Q₀ + children).filter fun C ↦ C.lb < zOpt') :
    BnBStep feasible obj Q zOpt Q' zOpt' :=
  ⟨S, Q₀, zBar, children, hQ, hzBar, hzOpt, Or.inr hExp, hQ'⟩

lemma BnBStep.of_prune_le [IsOrderedAddMonoid K] {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} {Q Q₀ : Multiset (QueuedSubdiagram n L K)}
    {S : QueuedSubdiagram n L K} {zOpt zBar zOpt' : WithTop K}
    {Q' : Multiset (QueuedSubdiagram n L K)}
    (hQ : Q = S ::ₘ Q₀) (hzBar : ValidIncumbent feasible obj zBar) (hzOpt : zOpt' = min zOpt zBar)
    (hPrune : zOpt' ≤ S.lb) (hQ' : Q' = Q₀.filter fun C ↦ C.lb < zOpt') :
    BnBStep feasible obj Q zOpt Q' zOpt' :=
  ⟨S, Q₀, zBar, 0, hQ, hzBar, hzOpt, Or.inl
    ⟨fun _ _ hlt hCov ↦ not_lt_of_ge (hPrune.trans (S.lb_le_of_covers hCov)) hlt, rfl⟩,
    by simpa using hQ'⟩

/-- Every valid branch-and-bound step preserves `QueueInv`. -/
theorem BnBStep.preserves_queueInv [IsOrderedAddMonoid K] {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} {Q Q' : Multiset (QueuedSubdiagram n L K)} {zOpt zOpt' : WithTop K}
    (hStep : BnBStep feasible obj Q zOpt Q' zOpt') (hInv : QueueInv feasible obj Q zOpt) :
    QueueInv feasible obj Q' zOpt' := by
  obtain ⟨S, Q₀, zBar, children, hQ, hzBar, rfl, hBranch, rfl⟩ := hStep
  refine ⟨hInv.1.min hzBar, fun C hC ↦ ?_, fun x hx hlt ↦ ?_⟩
  · rcases Multiset.mem_add.mp (Multiset.mem_filter.mp hC).1 with hC0 | hCch
    · exact hInv.2.1 C (hQ ▸ Multiset.mem_cons_of_mem hC0)
    · rcases hBranch with ⟨_, rfl⟩ | hExp
      · simp at hCch
      · exact hExp.1 C hCch
  · obtain ⟨T, hTQ, hTCov⟩ := hInv.2.2 x hx (hlt.trans_le (min_le_left _ _))
    rw [hQ, Multiset.mem_cons] at hTQ
    rcases hTQ with rfl | hTQ0
    · rcases hBranch with ⟨hNoCov, -⟩ | hExp
      · exact absurd hTCov (hNoCov x hx hlt)
      · obtain ⟨C, hCch, hCCov⟩ := hExp.2.2 x (obj x) hTCov
        exact ⟨C, Multiset.mem_filter.mpr
          ⟨Multiset.mem_add.mpr (Or.inr hCch), (C.lb_le_of_covers hCCov).trans_lt hlt⟩, hCCov⟩
    · exact ⟨T, Multiset.mem_filter.mpr
        ⟨Multiset.mem_add.mpr (Or.inl hTQ0), (T.lb_le_of_covers hTCov).trans_lt hlt⟩, hTCov⟩

/-- **Dershowitz–Manna Decrease**: every valid branch-and-bound step strictly decreases
`Q.map QueuedSubdiagram.residualDepth` in `Multiset.IsDershowitzMannaLT`. -/
theorem BnBStep.dershowitzManna_lt {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q Q' : Multiset (QueuedSubdiagram n L K)} {zOpt zOpt' : WithTop K}
    (hStep : BnBStep feasible obj Q zOpt Q' zOpt') :
    Multiset.IsDershowitzMannaLT (Q'.map QueuedSubdiagram.residualDepth)
      (Q.map QueuedSubdiagram.residualDepth) := by
  obtain ⟨S, Q₀, _, children, hQ, _, _, hBranch, rfl⟩ := hStep
  let p : QueuedSubdiagram n L K → Prop := fun C ↦ C.lb < zOpt'
  refine ⟨(Q₀.filter p).map QueuedSubdiagram.residualDepth,
    (children.filter p).map QueuedSubdiagram.residualDepth,
    ((Q₀.filter fun C ↦ ¬ p C) + {S}).map QueuedSubdiagram.residualDepth, ?_, ?_, ?_, ?_⟩
  · intro hemp
    have hmem : S.residualDepth ∈
        (((Q₀.filter fun C ↦ ¬ p C) + {S}).map QueuedSubdiagram.residualDepth) :=
      Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self S)))
    rw [hemp] at hmem; simp at hmem
  · rw [Multiset.filter_add, Multiset.map_add]
  · calc Q.map QueuedSubdiagram.residualDepth
        = (Q₀ + {S}).map QueuedSubdiagram.residualDepth := by
          rw [hQ, ← Multiset.singleton_add, add_comm]
      _ = ((Q₀.filter p + Q₀.filter fun C ↦ ¬ p C) + {S}).map
            QueuedSubdiagram.residualDepth := by rw [Multiset.filter_add_not]
      _ = (Q₀.filter p).map QueuedSubdiagram.residualDepth +
            ((Q₀.filter fun C ↦ ¬ p C) + {S}).map QueuedSubdiagram.residualDepth := by
          rw [add_assoc, Multiset.map_add]
  · intro y hy
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hy
    refine ⟨S.residualDepth,
      Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self S))), ?_⟩
    have hCch := (Multiset.mem_filter.mp hC).1
    rcases hBranch with ⟨_, rfl⟩ | hExp
    · simp at hCch
    · exact hExp.2.1 C hCch

/-- State transition relation for branch-and-bound on `(Q, zOpt)`. -/
def BnBNext (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K)
    (s s' : Multiset (QueuedSubdiagram n L K) × WithTop K) : Prop :=
  BnBStep feasible obj s.1 s.2 s'.1 s'.2

/-- Well-foundedness of `BnBNext` via `Multiset.wellFounded_isDershowitzMannaLT`. -/
theorem bnbNext_wellFounded (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K) :
    WellFounded (fun s' s ↦ BnBNext feasible obj s s') :=
  Subrelation.wf (fun h ↦ h.dershowitzManna_lt)
    (InvImage.wf (fun s : Multiset (QueuedSubdiagram n L K) × WithTop K ↦
      s.1.map QueuedSubdiagram.residualDepth) Multiset.wellFounded_isDershowitzMannaLT)

/-- No infinite branch-and-bound transition sequence can exist. -/
theorem no_infinite_bnbNext (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K) :
    ¬ ∃ seq : ℕ → Multiset (QueuedSubdiagram n L K) × WithTop K,
      ∀ k, BnBNext feasible obj (seq k) (seq (k + 1)) := by
  rintro ⟨seq, hseq⟩
  have haux : ∀ s : Multiset (QueuedSubdiagram n L K) × WithTop K,
      Acc (fun s' s ↦ BnBNext feasible obj s s') s →
      ∀ (t : ℕ → Multiset (QueuedSubdiagram n L K) × WithTop K) (k : ℕ),
        t k = s → (∀ m, BnBNext feasible obj (t m) (t (m + 1))) → False := by
    intro s hAcc; induction hAcc with
    | intro x _ ih => intro t k hk ht; exact ih (t (k + 1)) (hk ▸ ht k) t (k + 1) rfl ht
  exact haux (seq 0) ((bnbNext_wellFounded feasible obj).apply (seq 0)) seq 0 rfl hseq

/-- Finite multi-step branch-and-bound runs preserve `QueueInv`. -/
theorem reflTransGen_bnbNext_preserves_queueInv [IsOrderedAddMonoid K] {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} {s s' : Multiset (QueuedSubdiagram n L K) × WithTop K}
    (hRun : Relation.ReflTransGen (BnBNext feasible obj) s s')
    (hInv : QueueInv feasible obj s.1 s.2) : QueueInv feasible obj s'.1 s'.2 := by
  induction hRun with
  | refl => exact hInv
  | tail _ hStep ih => exact hStep.preserves_queueInv ih

/-- Whenever `feasible` is finite and `Q ≠ 0` under `QueueInv`, a valid `BnBStep` exists. -/
theorem QueueInv.exists_step_of_nonempty {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    {Q : Multiset (QueuedSubdiagram n L K)} {zOpt : WithTop K}
    (hInv : QueueInv feasible obj Q zOpt) (hfin : feasible.Finite) (hne : Q ≠ 0) :
    ∃ Q' zOpt', BnBStep feasible obj Q zOpt Q' zOpt' := by
  classical
  obtain ⟨S, hSQ⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨Q₀, hQ⟩ := Multiset.exists_cons_of_mem hSQ
  have hS := hInv.2.1 S hSQ
  rcases eq_or_lt_of_le hS.isWellFormed.rootLayer_le with _ | hlt
  · let F : Set (Fin n → L) := { x ∈ feasible | S.Covers x (obj x) }
    have hF_fin : F.Finite := hfin.subset fun _ hx ↦ hx.1
    rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
    · refine ⟨Q₀.filter fun C ↦ C.lb < zOpt, zOpt, S, Q₀, ⊤, 0, hQ,
        validIncumbent_top feasible obj, (min_eq_left le_top).symm,
        Or.inl ⟨fun x hx _ hCov ↦ ?_, rfl⟩, by simp⟩
      have hmem : x ∈ F := ⟨hx, hCov⟩; rw [hF_emp] at hmem; exact hmem
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hF_fin.toFinset.exists_min_image obj (hF_fin.toFinset_nonempty.mpr hF_ne)
      rw [Set.Finite.mem_toFinset] at hx₀
      refine ⟨Q₀.filter fun C ↦ C.lb < min zOpt (obj x₀ : WithTop K),
        min zOpt (obj x₀ : WithTop K), S, Q₀, (obj x₀ : WithTop K), 0, hQ,
        validIncumbent_of_mem obj hx₀.1, rfl, Or.inl ⟨fun x hx hlt hCov ↦ ?_, rfl⟩, by simp⟩
      exact not_lt_of_ge ((min_le_right _ _).trans
        (WithTop.coe_le_coe.mpr (hmin x (hF_fin.mem_toFinset.mpr ⟨hx, hCov⟩)))) hlt
  · obtain ⟨children, hExp⟩ := exists_isBnBExpansion_of_rootLayer_lt_termLayer hS hlt
    exact ⟨(Q₀ + children).filter fun C ↦ C.lb < zOpt, zOpt,
      BnBStep.of_expansion hQ (validIncumbent_top feasible obj) (min_eq_left le_top).symm hExp rfl⟩

private lemma exists_reflTransGen_empty_of_queueInv [IsOrderedAddMonoid K]
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (hfin : feasible.Finite) :
    ∀ (m : Multiset ℕ) (Q : Multiset (QueuedSubdiagram n L K)) (zOpt : WithTop K),
      Q.map QueuedSubdiagram.residualDepth = m → QueueInv feasible obj Q zOpt →
      ∃ zFinal : WithTop K, Relation.ReflTransGen (BnBNext feasible obj) (Q, zOpt) (0, zFinal) ∧
        zFinal = probOptVal feasible obj := by
  intro m
  induction m using (@Multiset.wellFounded_isDershowitzMannaLT ℕ _).induction with | h m ih =>
  intro Q zOpt hm hInv
  by_cases hemp : Q = 0
  · subst hemp; exact ⟨zOpt, Relation.ReflTransGen.refl, hInv.opt_eq_of_empty_of_finite hfin⟩
  · obtain ⟨Q', zOpt', hStep⟩ := hInv.exists_step_of_nonempty hfin hemp
    obtain ⟨zFinal, hRun, hOpt⟩ := ih (Q'.map QueuedSubdiagram.residualDepth)
      (hm ▸ hStep.dershowitzManna_lt) Q' zOpt' rfl (hStep.preserves_queueInv hInv)
    exact ⟨zFinal,
      Relation.ReflTransGen.head
        (show BnBNext feasible obj (Q, zOpt) (Q', zOpt') from hStep) hRun,
      hOpt⟩

/-- **Branch-and-Bound Finite Termination and Global Optimality**: starting from any relaxed
full MDD `M` over a finite feasible set, every `BnBNext` run is finite, every terminating or
empty-queue run attains `Q' = 0` and `zOpt' = probOptVal feasible obj`, and a finite optimal run
exists. -/
theorem bnb_terminates_optimal [IsOrderedAddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (hRel : M.IsRelaxed feasible obj) (hfin : feasible.Finite) :
    (¬ ∃ seq : ℕ → Multiset (QueuedSubdiagram n L K) × WithTop K,
        ∀ k, BnBNext feasible obj (seq k) (seq (k + 1))) ∧
      (∀ zFinal : WithTop K,
        Relation.ReflTransGen (BnBNext feasible obj) (initQueue M, ⊤) (0, zFinal) →
        zFinal = probOptVal feasible obj) ∧
      (∀ s' : Multiset (QueuedSubdiagram n L K) × WithTop K,
        Relation.ReflTransGen (BnBNext feasible obj) (initQueue M, ⊤) s' →
        (¬ ∃ s'', BnBNext feasible obj s' s'') →
        s'.1 = 0 ∧ s'.2 = probOptVal feasible obj) ∧
      (∃ zFinal : WithTop K,
        Relation.ReflTransGen (BnBNext feasible obj) (initQueue M, ⊤) (0, zFinal) ∧
        zFinal = probOptVal feasible obj) := by
  have hInv0 : QueueInv feasible obj (initQueue M) ⊤ := hRel.initQueue_queueInv
  refine ⟨no_infinite_bnbNext feasible obj, fun zFinal hRun ↦ ?_, fun s' hRun hStop ↦ ?_,
    exists_reflTransGen_empty_of_queueInv hfin _ (initQueue M) ⊤ rfl hInv0⟩
  · exact (reflTransGen_bnbNext_preserves_queueInv hRun hInv0).opt_eq_of_empty_of_finite hfin
  · have hInv' := reflTransGen_bnbNext_preserves_queueInv hRun hInv0
    have hemp : s'.1 = 0 := by
      by_contra hne
      exact hStop (let ⟨Q'', z'', hs⟩ := hInv'.exists_step_of_nonempty hfin hne; ⟨(Q'', z''), hs⟩)
    exact ⟨hemp, (hemp ▸ hInv').opt_eq_of_empty_of_finite hfin⟩

end BnBStepTheorems

end ExpansionAndTermination

/-! ### Concrete `[Nontrivial]` Branch-and-Bound Execution Witness (`n = 3`) -/

section BnBWitness

/-- Initial branch-and-bound queue constructed from `sampleRelaxedMDD`. -/
def sampleInitQueue : Multiset (QueuedSubdiagram 3 ℕ ℤ) := initQueue sampleRelaxedMDD

private lemma sampleSplitMDD_arcs_0_eq :
    sampleSplitMDD.arcs 0 = { ⟨0, 1, 0, 0⟩, ⟨0, 2, 1, 3⟩ } := by
  classical
  change (sampleRelaxedMDD.splitNode 1 0 1 2 (fun a ↦ decide (a.label = 0))).arcs 0 = _
  rw [MDD.splitNode_arcs_in _ _ _ _ _ _ (by decide)]
  have ha0 : sampleRelaxedMDD.arcs 0 = { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 3⟩ } := rfl
  rw [ha0]; ext a; simp

private lemma sampleSplitMDD_arcs_1_eq :
    sampleSplitMDD.arcs 1 = { ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩ } := by
  classical
  change (sampleRelaxedMDD.splitNode 1 0 1 2 (fun a ↦ decide (a.label = 0))).arcs 1 = _
  rw [MDD.splitNode_arcs_out _ _ _ _ _ _ (by decide)]
  have ha1 : sampleRelaxedMDD.arcs 1 = { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 1⟩ } := rfl
  rw [ha1]; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((⟨rfl | rfl, hne⟩ | ⟨b, ⟨rfl | rfl, -⟩, rfl⟩) | ⟨b, ⟨rfl | rfl, -⟩, rfl⟩)
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr ⟨⟨0, 0, 0, 0⟩, ⟨Or.inl rfl, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨0, 0, 1, 1⟩, ⟨Or.inr rfl, rfl⟩, rfl⟩)
    · exact Or.inr ⟨⟨0, 0, 0, 0⟩, ⟨Or.inl rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨0, 0, 1, 1⟩, ⟨Or.inr rfl, rfl⟩, rfl⟩

private lemma sampleSplitMDD_arcs_2_eq : sampleSplitMDD.arcs 2 = { ⟨0, 0, 2, 4⟩ } := by
  change (sampleRelaxedMDD.splitNode 1 0 1 2 (fun a ↦ decide (a.label = 0))).arcs 2 = _
  rw [MDD.splitNode_arcs_other _ _ _ _ _ _ (by decide) (by decide)]; rfl

private lemma sampleSplitMDD_isFull_eq : sampleSplitMDD.IsFull :=
  sampleRelaxedMDD.splitNode_isFull sampleRelaxedMDD_isFull 1 (by decide) (by decide) 0 1 2 _

private lemma sampleSplitMDD_layer1_mem (k : ℕ) (hk : k = 1 ∨ k = 2) :
    k ∈ sampleSplitMDD.nodes 1 := by
  classical
  change k ∈ (sampleRelaxedMDD.splitNode 1 0 1 2 (fun a ↦ decide (a.label = 0))).nodes 1
  rw [MDD.splitNode_nodes_target]
  rcases hk with rfl | rfl <;> simp

private lemma sampleSplitMDD_path1_arc {k : ℕ} {v : sampleSplitMDD.Vertex}
    (hv : v.1 = (1, k)) (p : Quiver.Path sampleSplitMDD.rootNode v) :
    ∃ e : sampleSplitMDD.rootNode ⟶ v, p = Quiver.Path.nil.cons e ∧
      sampleSplitMDD.arrowArc e = if k = 1 then ⟨0, 1, 0, 0⟩ else ⟨0, 2, 1, 3⟩ := by
  have hlen : p.length = 1 := by
    have h := sampleSplitMDD.path_length_add_layer p
    have hv1 : v.1.1 = (1 : Fin 4) := congrArg Prod.fst hv
    rw [sampleSplitMDD.rootNode_val, sampleSplitMDD_isFull_eq.rootLayer_eq, hv1] at h
    change (0 : ℕ) + p.length = 1 at h; omega
  obtain ⟨u, q, e, hp⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
  subst hp
  have hq0 : q.length = 0 := by rw [Quiver.Path.length_cons] at hlen; omega
  obtain rfl := Quiver.Path.eq_of_length_zero q hq0
  obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq0
  have hs0 : sampleSplitMDD.arrowStep e = 0 := Fin.ext (by
    have hs := congrArg (Fin.val ∘ Prod.fst) (sampleSplitMDD.arrow_castSucc_src e)
    rw [sampleSplitMDD.rootNode_val, sampleSplitMDD_isFull_eq.rootLayer_eq] at hs; simpa using hs)
  have ha := sampleSplitMDD.arrowArc_mem e
  rw [hs0, sampleSplitMDD_arcs_0_eq, Finset.mem_insert, Finset.mem_singleton] at ha
  have hdst : (sampleSplitMDD.arrowArc e).dst = k :=
    congrArg Prod.snd ((sampleSplitMDD.arrow_succ_dst e).trans hv)
  refine ⟨e, rfl, ?_⟩
  rcases ha with h1 | h1
  · have hk1 : k = 1 := by rw [← hdst, h1]
    simp [h1, hk1]
  · have hk2 : k = 2 := by rw [← hdst, h1]
    simp [h1, hk2]

private lemma sampleSplitMDD_layer1_exact_and_dist (k : ℕ) (hk : k = 1 ∨ k = 2) (c : ℤ)
    (hc : (k = 1 → c = 0) ∧ (k = 2 → c = 3)) :
    let u : sampleSplitMDD.Vertex :=
      ⟨(1, k), sampleSplitMDD.mem_vertexFinset_of_mem_nodes (sampleSplitMDD_layer1_mem k hk)⟩
    sampleSplitMDD.IsSeqExactNode u ∧ sampleSplitMDD.shortestDist u = (c : WithTop ℤ) := by
  intro u
  have hstep0 : (0 : Fin 3).castSucc = sampleSplitMDD.rootLayer := by
    rw [sampleSplitMDD_isFull_eq.rootLayer_eq]; rfl
  let a₀ : MDArc ℕ ℤ := if k = 1 then ⟨0, 1, 0, 0⟩ else ⟨0, 2, 1, 3⟩
  have ha0 : a₀ ∈ sampleSplitMDD.arcs 0 := by
    rw [sampleSplitMDD_arcs_0_eq]; rcases hk with rfl | rfl <;> simp [a₀]
  let e₀ : sampleSplitMDD.rootNode ⟶ u := MDD.Arrow.mk' 0 a₀ ha0
    (by rw [sampleSplitMDD.rootNode_val, hstep0]; rcases hk with rfl | rfl <;> rfl)
    (by rcases hk with rfl | rfl <;> rfl)
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [sampleSplitMDD.isSeqExactNode_iff]
    refine ⟨Set.Subset.antisymm (fun l ⟨p, hp⟩ q ↦ ?_)
        (sampleSplitMDD.allDown_subset_someDown ⟨Quiver.Path.nil.cons e₀⟩), fun v e _ ↦ ?_⟩
    · obtain ⟨ep, rfl, hep⟩ := sampleSplitMDD_path1_arc rfl p
      obtain ⟨eq, rfl, heq⟩ := sampleSplitMDD_path1_arc rfl q
      simpa [sampleSplitMDD.arrowLabel_eq_arrowArc_label, hep, heq] using hp
    · have hv : v = sampleSplitMDD.rootNode := by
        have hd := congrArg (Fin.val ∘ Prod.fst) (sampleSplitMDD.arrow_succ_dst e)
        have hs := congrArg (Fin.val ∘ Prod.fst) (sampleSplitMDD.arrow_castSucc_src e)
        change (sampleSplitMDD.arrowStep e).1 + 1 = 1 at hd
        change (sampleSplitMDD.arrowStep e).1 = v.1.1.1 at hs
        have hstep : sampleSplitMDD.arrowStep e = 0 := Fin.ext (by omega)
        have ha := sampleSplitMDD.arrowArc_mem e
        rw [hstep, sampleSplitMDD_arcs_0_eq, Finset.mem_insert, Finset.mem_singleton] at ha
        have hsrc : (sampleSplitMDD.arrowArc e).src = 0 := by rcases ha with h | h <;> rw [h]
        apply Subtype.ext
        rw [← sampleSplitMDD.arrow_castSucc_src e, hstep, hsrc, sampleSplitMDD.rootNode_val,
          sampleSplitMDD_isFull_eq.rootLayer_eq]; rfl
      rw [hv]; exact sampleSplitMDD.isSeqExactNode_rootNode
  · rw [sampleSplitMDD.shortestDist_def]
    calc Quiver.shortestPathDist sampleSplitMDD.arcWeight sampleSplitMDD.rootNode u
        ≤ (((Quiver.Path.nil.cons e₀).addWeight sampleSplitMDD.arcWeight : ℤ) : WithTop ℤ) :=
          sampleSplitMDD.isConservativeWeight.shortestPathDist_le_addWeight _
      _ = (c : WithTop ℤ) := by
          rcases hk with rfl | rfl <;> simp [e₀, a₀, hc.1, hc.2]
  · rw [sampleSplitMDD.shortestDist_def]
    refine sampleSplitMDD.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨ep, rfl, hep⟩ := sampleSplitMDD_path1_arc rfl p
    rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add, WithTop.coe_le_coe]
    change c ≤ (sampleSplitMDD.arrowArc ep).val
    rw [hep]; rcases hk with rfl | rfl <;> simp [hc.1, hc.2]

private lemma sampleSplitMDD_peeled_shortestValue (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (sampleSplitMDD.peeledSubdiagram 1 k).shortestValue = ((4 : ℤ) : WithTop ℤ) := by
  let D := sampleSplitMDD.peeledSubdiagram 1 k
  have hk_mem : k ∈ sampleSplitMDD.nodes 1 := sampleSplitMDD_layer1_mem k hk
  have hterm3 : sampleSplitMDD.termLayer = 3 := sampleSplitMDD_isFull_eq.termLayer_eq
  have harc1 : (⟨k, 0, 0, 0⟩ : MDArc ℕ ℤ) ∈ D.arcs 1 := by
    rw [MDD.peeledSubdiagram_arcs, Finset.mem_filter]
    refine ⟨sampleSplitMDD_arcs_1_eq ▸ (by rcases hk with rfl | rfl <;> decide), ?_, ?_⟩
    · have h1_eq : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
      simp only [h1_eq, MDD.peeledNodes_def, hterm3, show ((1 : Fin 4) = 3) ↔ False by decide,
        show ((1 : Fin 4) ≤ 3) ↔ True by decide, ite_true, ite_false, MDD.peelNodes_self,
        Finset.mem_singleton_self]
    · have h2_eq : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h1_cast : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
      have h2mem : (0 : ℕ) ∈ sampleSplitMDD.peeledNodes 1 k 2 := by
        simp only [MDD.peeledNodes_def, hterm3, show ((2 : Fin 4) = 3) ↔ False by decide,
          show ((2 : Fin 4) ≤ 3) ↔ True by decide, ite_true, ite_false]
        rw [← h2_eq, h1_cast, MDD.peelNodes_succ_of_le sampleSplitMDD (j := 1) (u := k) (le_refl _)]
        exact Finset.mem_image.mpr ⟨⟨k, 0, 0, 0⟩, Finset.mem_filter.mpr
          ⟨sampleSplitMDD_arcs_1_eq ▸ (by rcases hk with rfl | rfl <;> decide),
            by rw [MDD.peelNodes_self]; exact Finset.mem_singleton_self k⟩, rfl⟩
      rw [h2_eq]; exact h2mem
  have h2mem : (0 : ℕ) ∈ sampleSplitMDD.peeledNodes 1 k 2 := by
    rw [MDD.peeledSubdiagram_arcs, Finset.mem_filter] at harc1; exact harc1.2.2
  have harc2 : (⟨0, 0, 2, 4⟩ : MDArc ℕ ℤ) ∈ D.arcs 2 := by
    rw [MDD.peeledSubdiagram_arcs, Finset.mem_filter]
    refine ⟨sampleSplitMDD_arcs_2_eq ▸ by decide, h2mem, ?_⟩
    have h3_eq : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    simp only [h3_eq, MDD.peeledNodes_def, hterm3, ↓reduceIte]
    exact Finset.mem_singleton_self _
  let v₂ : D.Vertex := ⟨(2, 0), D.arc_dst_mem_vertexFinset harc1⟩
  let e₁ : D.rootNode ⟶ v₂ := MDD.Arrow.mk' 1 ⟨k, 0, 0, 0⟩ harc1 rfl rfl
  let e₂ : v₂ ⟶ D.termNode := MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ harc2 rfl
    (by rw [D.termNode_val, MDD.peeledSubdiagram_termLayer, sampleSplitMDD_isFull_eq.termLayer_eq,
      MDD.peeledSubdiagram_terminal]; rfl)
  refine le_antisymm ?_ ?_
  · have hw : ((Quiver.Path.nil.cons e₁).cons e₂).addWeight D.arcWeight = 4 := by
      rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil,
        zero_add]; rfl
    simpa [hw] using D.shortestValue_le_pathWeight ((Quiver.Path.nil.cons e₁).cons e₂)
  · rw [D.shortestValue_def, D.shortestDist_def]
    refine D.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    have hp_len : p.length = 2 := by
      have h := D.path_length_add_layer p
      rw [D.rootNode_val, D.termNode_val, MDD.peeledSubdiagram_rootLayer,
        MDD.peeledSubdiagram_termLayer, sampleSplitMDD_isFull_eq.termLayer_eq] at h
      change (1 : ℕ) + p.length = 3 at h; omega
    obtain ⟨w, q₁, f₂, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
    have hq₁_len : q₁.length = 1 := Nat.succ.inj (by simpa using hp_len)
    obtain ⟨w₀, q₀, f₁, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons q₁).mp (by omega)
    have hq₀_len : q₀.length = 0 := Nat.succ.inj (by simpa using hq₁_len)
    obtain rfl := Quiver.Path.eq_of_length_zero q₀ hq₀_len
    obtain rfl := Quiver.Path.eq_nil_of_length_zero q₀ hq₀_len
    have hs₁ : D.arrowStep f₁ = 1 := Fin.ext (by
      have hs := congrArg (Fin.val ∘ Prod.fst) (D.arrow_castSucc_src f₁)
      rw [D.rootNode_val, MDD.peeledSubdiagram_rootLayer] at hs; simpa [Fin.val_castSucc] using hs)
    have hs₂ : D.arrowStep f₂ = 2 := Fin.ext (by
      have hd := congrArg (Fin.val ∘ Prod.fst) (D.arrow_succ_dst f₂)
      rw [D.termNode_val, MDD.peeledSubdiagram_termLayer, sampleSplitMDD_isFull_eq.termLayer_eq]
        at hd; change (D.arrowStep f₂).1 + 1 = 3 at hd; omega)
    have ha₁ := sampleSplitMDD.peeledSubdiagram_arcs_subset 1 k 1 (hs₁ ▸ D.arrowArc_mem f₁)
    have ha₂ := sampleSplitMDD.peeledSubdiagram_arcs_subset 1 k 2 (hs₂ ▸ D.arrowArc_mem f₂)
    rw [sampleSplitMDD_arcs_1_eq] at ha₁; rw [sampleSplitMDD_arcs_2_eq, Finset.mem_singleton] at ha₂
    rw [WithTop.coe_le_coe, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_nil, zero_add]
    change 4 ≤ (D.arrowArc f₁).val + (D.arrowArc f₂).val
    rw [ha₂]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
    rcases ha₁ with h | h | h | h <;> rw [h] <;> decide

/-- **Concrete `[Nontrivial]` Branch-and-Bound Witness (`n = 3`)**: instantiates
`QueuedSubdiagram`, `QueueInv`, exact-cutset expansion on `sampleSplitMDD` at `{(1, 1), (1, 2)}`,
incumbent tightening from `sampleRestrictedMDD`, bound pruning of the suboptimal `(1, 2)` branch
(`lb = 7 ≥ 7`), and finite 2-step optimality at `Q = 0` with `zOpt = 5`. -/
theorem exists_nontrivial_bnb_witness :
    Nontrivial (Fin 3) ∧
      QueueInv sampleFeasible sampleObj sampleInitQueue ⊤ ∧
      ∃ (u₁ u₂ : sampleSplitMDD.Vertex),
        u₁.1 = (1, 1) ∧ u₂.1 = (1, 2) ∧
        sampleSplitMDD.IsExactCutset ({u₁, u₂} : Set sampleSplitMDD.Vertex) ∧
        IsBnBExpansion (QueuedSubdiagram.init sampleRelaxedMDD)
          (bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂}) ∧
        (let C₁ := cutsetChild (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD u₁
         let C₂ := cutsetChild (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD u₂
         C₁ ∈ bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂} ∧
         C₂ ∈ bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂} ∧
         C₁.lb < sampleRestrictedMDD.shortestValue ∧
         ¬ (C₂.lb < sampleRestrictedMDD.shortestValue) ∧
         BnBStep sampleFeasible sampleObj sampleInitQueue ⊤ {C₁}
           sampleRestrictedMDD.shortestValue ∧
         BnBStep sampleFeasible sampleObj {C₁} sampleRestrictedMDD.shortestValue
           0 ((5 : ℤ) : WithTop ℤ) ∧
         Relation.ReflTransGen (BnBNext sampleFeasible sampleObj)
           (sampleInitQueue, ⊤) (0, ((5 : ℤ) : WithTop ℤ)) ∧
         ((5 : ℤ) : WithTop ℤ) = probOptVal sampleFeasible sampleObj) := by
  let u₁ : sampleSplitMDD.Vertex := ⟨(1, 1), sampleSplitMDD.mem_vertexFinset_of_mem_nodes
    (sampleSplitMDD_layer1_mem 1 (Or.inl rfl))⟩
  let u₂ : sampleSplitMDD.Vertex := ⟨(1, 2), sampleSplitMDD.mem_vertexFinset_of_mem_nodes
    (sampleSplitMDD_layer1_mem 2 (Or.inr rfl))⟩
  have hExact : sampleSplitMDD.IsExactCutset ({u₁, u₂} : Set sampleSplitMDD.Vertex) := by
    refine ⟨fun p ↦ ?_, fun u hu ↦ ?_⟩
    · have hp_len : p.length = 3 := by
        have h := sampleSplitMDD.path_length_add_layer p
        rw [sampleSplitMDD.rootNode_val, sampleSplitMDD.termNode_val,
          sampleSplitMDD_isFull_eq.rootLayer_eq, sampleSplitMDD_isFull_eq.termLayer_eq] at h
        change (0 : ℕ) + p.length = 3 at h; omega
      obtain ⟨w, p₁, p₂, hp_eq, hp₁_len⟩ := p.exists_eq_comp_of_le_length (n := 1) (by omega)
      obtain ⟨u₀, p₀, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by omega)
      have hp₀ : p₀.length = 0 := by rw [Quiver.Path.length_cons] at hp₁_len; omega
      obtain rfl := Quiver.Path.eq_of_length_zero p₀ hp₀
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ hp₀
      have hs0 : sampleSplitMDD.arrowStep e = 0 := Fin.ext (by
        have hs := congrArg (Fin.val ∘ Prod.fst) (sampleSplitMDD.arrow_castSucc_src e)
        rw [sampleSplitMDD.rootNode_val, sampleSplitMDD_isFull_eq.rootLayer_eq] at hs
        simpa using hs)
      have ha := sampleSplitMDD.arrowArc_mem e
      rw [hs0, sampleSplitMDD_arcs_0_eq, Finset.mem_insert, Finset.mem_singleton] at ha
      have hd := sampleSplitMDD.arrow_succ_dst e; rw [hs0] at hd
      refine ⟨w, ?_, Quiver.Path.nil.cons e, p₂, hp_eq⟩
      rcases ha with h1 | h1
      · exact Or.inl (Subtype.ext (by rw [← hd, h1]; rfl))
      · exact Or.inr (Subtype.ext (by rw [← hd, h1]; rfl))
    · rcases hu with rfl | rfl
      · exact (sampleSplitMDD_layer1_exact_and_dist 1 (Or.inl rfl) 0 ⟨fun _ ↦ rfl, by omega⟩).1
      · exact (sampleSplitMDD_layer1_exact_and_dist 2 (Or.inr rfl) 3 ⟨by omega, fun _ ↦ rfl⟩).1
  have hS0 : (QueuedSubdiagram.init sampleRelaxedMDD).IsAligned :=
    (sampleRelaxedMDD_isRelaxed.initQueue_queueInv).2.1 _ ((mem_initQueue_iff _).mpr rfl)
  have hCov0 : ∀ (x : Fin 3 → ℕ) (c : ℤ),
      (QueuedSubdiagram.init sampleRelaxedMDD).Covers x c →
      (⟨sampleSplitMDD, 0, {[]}⟩ : QueuedSubdiagram 3 ℕ ℤ).Covers x c := by
    intro x c ⟨pfx, hpfx, q, hlbl, hwt⟩
    obtain ⟨q', hq'_lbl, hq'_wt⟩ := (MDD.splitNode_exists_path_iff
      sampleRelaxedMDD_isFull.isWellFormed 1 (by decide) (by decide)
      (u := 0) (u₁ := 1) (u₂ := 2) (by decide) (by decide) (by decide) _
      (sampleRelaxedMDD.pathLabels q) (q.addWeight sampleRelaxedMDD.arcWeight)).mpr ⟨q, rfl, rfl⟩
    refine ⟨pfx, hpfx, q', ?_, ?_⟩
    · change pfx ++
        (sampleRelaxedMDD.splitNode 1 0 1 2 fun a ↦ decide (a.label = 0)).pathLabels q' =
          List.ofFn x
      rw [hq'_lbl]; exact hlbl
    · change (0 : ℤ) + Quiver.Path.addWeight
        (sampleRelaxedMDD.splitNode 1 0 1 2 fun a ↦ decide (a.label = 0)).arcWeight q' ≤ c
      rw [hq'_wt]; exact hwt
  have hExp : IsBnBExpansion (QueuedSubdiagram.init sampleRelaxedMDD)
      (bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂}) := by
    have hCutFin : sampleSplitMDD.IsExactCutset
        ((({u₁, u₂} : Finset sampleSplitMDD.Vertex) : Set sampleSplitMDD.Vertex)) := by
      simpa using hExact
    have hterm_eq : sampleSplitMDD.termLayer = 3 := sampleSplitMDD_isFull_eq.termLayer_eq
    exact bnbChildren_isBnBExpansion hS0 sampleSplitMDD_isFull_eq.isWellFormed
      (sampleSplitMDD_isFull_eq.rootLayer_eq.trans sampleRelaxedMDD_isFull.rootLayer_eq.symm)
      (by rw [hterm_eq]; rfl) hCov0 hCutFin fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp [u₁, sampleRelaxedMDD_isFull.rootLayer_eq]
        · rw [Finset.mem_singleton.mp hu']; simp [u₂, sampleRelaxedMDD_isFull.rootLayer_eq]
  let C₁ := cutsetChild (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD u₁
  let C₂ := cutsetChild (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD u₂
  have hstep0 : (0 : Fin 3).castSucc = sampleSplitMDD.rootLayer := by
    rw [sampleSplitMDD_isFull_eq.rootLayer_eq]; rfl
  have hterm3 : (2 : Fin 3).succ = sampleSplitMDD.termLayer := by
    rw [sampleSplitMDD_isFull_eq.termLayer_eq]; rfl
  have hu₁_reach : Nonempty (Quiver.Path sampleSplitMDD.rootNode u₁) :=
    ⟨Quiver.Path.nil.cons (MDD.Arrow.mk' 0 ⟨0, 1, 0, 0⟩ (sampleSplitMDD_arcs_0_eq ▸ by decide)
      (by rw [sampleSplitMDD.rootNode_val, hstep0]; rfl) rfl)⟩
  have hu₂_reach : Nonempty (Quiver.Path sampleSplitMDD.rootNode u₂) :=
    ⟨Quiver.Path.nil.cons (MDD.Arrow.mk' 0 ⟨0, 2, 1, 3⟩ (sampleSplitMDD_arcs_0_eq ▸ by decide)
      (by rw [sampleSplitMDD.rootNode_val, hstep0]; rfl) rfl)⟩
  have harc11 : (⟨1, 0, 0, 0⟩ : MDArc ℕ ℤ) ∈ sampleSplitMDD.arcs 1 :=
    sampleSplitMDD_arcs_1_eq ▸ by decide
  have harc21 : (⟨2, 0, 0, 0⟩ : MDArc ℕ ℤ) ∈ sampleSplitMDD.arcs 1 :=
    sampleSplitMDD_arcs_1_eq ▸ by decide
  have harc2 : (⟨0, 0, 2, 4⟩ : MDArc ℕ ℤ) ∈ sampleSplitMDD.arcs 2 :=
    sampleSplitMDD_arcs_2_eq ▸ by decide
  let w₂ : sampleSplitMDD.Vertex := ⟨(2, 0), sampleSplitMDD.arc_dst_mem_vertexFinset harc11⟩
  have hu₁_term : Nonempty (Quiver.Path u₁ sampleSplitMDD.termNode) :=
    ⟨(Quiver.Path.nil.cons (MDD.Arrow.mk' 1 ⟨1, 0, 0, 0⟩ harc11 rfl rfl)).cons
      (MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ harc2 (show (Fin.castSucc (2 : Fin 3), (0 : ℕ)) = w₂.1 from rfl)
        (by rw [sampleSplitMDD.termNode_val, hterm3]; rfl))⟩
  have hu₂_term : Nonempty (Quiver.Path u₂ sampleSplitMDD.termNode) :=
    ⟨(Quiver.Path.nil.cons (MDD.Arrow.mk' 1 ⟨2, 0, 0, 0⟩ harc21 rfl rfl)).cons
      (MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ harc2 (show (Fin.castSucc (2 : Fin 3), (0 : ℕ)) = w₂.1 from rfl)
        (by rw [sampleSplitMDD.termNode_val, hterm3]; rfl))⟩
  have hC₁_lb : C₁.lb = ((4 : ℤ) : WithTop ℤ) := by
    rw [QueuedSubdiagram.lb_def, cutsetChild_prefCost_coe _ _ hu₁_reach,
      (sampleSplitMDD_layer1_exact_and_dist 1 (Or.inl rfl) 0 ⟨fun _ ↦ rfl, by omega⟩).2,
      cutsetChild_diag, sampleSplitMDD_peeled_shortestValue 1 (Or.inl rfl)]; simp
  have hC₂_lb : C₂.lb = ((7 : ℤ) : WithTop ℤ) := by
    rw [QueuedSubdiagram.lb_def, cutsetChild_prefCost_coe _ _ hu₂_reach,
      (sampleSplitMDD_layer1_exact_and_dist 2 (Or.inr rfl) 3 ⟨by omega, fun _ ↦ rfl⟩).2,
      cutsetChild_diag, sampleSplitMDD_peeled_shortestValue 2 (Or.inr rfl)]
    rw [QueuedSubdiagram.init_prefCost]; simp; norm_num
  have hchildren_eq : bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂} =
      {C₁, C₂} := by
    classical
    have hflt : ({u₁, u₂} : Finset sampleSplitMDD.Vertex).filter (fun u ↦
        Nonempty (Quiver.Path sampleSplitMDD.rootNode u) ∧
        Nonempty (Quiver.Path u sampleSplitMDD.termNode)) = {u₁, u₂} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> [exact ⟨hu₁_reach, hu₁_term⟩; exact ⟨hu₂_reach, hu₂_term⟩]
    have hne_u : u₁ ≠ u₂ := fun h ↦ by
      have h2 := congrArg (fun v : sampleSplitMDD.Vertex ↦ v.1.2) h; simp [u₁, u₂] at h2
    rw [bnbChildren, hflt, Finset.insert_val, Multiset.ndinsert_of_notMem (by simp [hne_u])]
    simp [C₁, C₂]
  have hStep1 : BnBStep sampleFeasible sampleObj sampleInitQueue ⊤ {C₁}
      sampleRestrictedMDD.shortestValue := by
    refine BnBStep.of_expansion (Q₀ := 0) (S := QueuedSubdiagram.init sampleRelaxedMDD)
      (children := bnbChildren (QueuedSubdiagram.init sampleRelaxedMDD) sampleSplitMDD {u₁, u₂})
      (zBar := sampleRestrictedMDD.shortestValue) rfl
      sampleRestrictedMDD_isRestricted.validIncumbent_shortestValue (min_top_left _).symm hExp ?_
    rw [zero_add, hchildren_eq, sampleRestrictedMDD_shortestValue, Multiset.insert_eq_cons,
      Multiset.filter_cons_of_pos _ (by rw [hC₁_lb]; exact WithTop.coe_lt_coe.mpr (by decide)),
      Multiset.filter_singleton]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by rw [hC₂_lb]; exact not_lt_of_ge le_rfl)]
    rfl
  have hStep2 : BnBStep sampleFeasible sampleObj {C₁} sampleRestrictedMDD.shortestValue
      0 ((5 : ℤ) : WithTop ℤ) := by
    refine ⟨C₁, 0, ((sampleObj ![0, 1, 2] : ℤ) : WithTop ℤ), 0, rfl,
      validIncumbent_of_mem sampleObj (Or.inl rfl), ?_, Or.inl ⟨fun x hx hlt ↦ ?_, rfl⟩, by simp⟩
    · have h5 : ((sampleObj ![0, 1, 2] : ℤ) : WithTop ℤ) = ((5 : ℤ) : WithTop ℤ) := by
        simp [sampleObj_apply]
      rw [sampleRestrictedMDD_shortestValue, h5]; rfl
    · rcases hx with rfl | rfl
      · simp [sampleObj_apply] at hlt
      · simp only [sampleObj_apply, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, mul_one,
          Matrix.cons_val_one, Nat.cast_zero, add_zero, Matrix.cons_val, Nat.cast_ofNat] at hlt
        exact absurd (WithTop.coe_lt_coe.mp hlt) (by decide)
  exact ⟨inferInstance, sampleRelaxedMDD_isRelaxed.initQueue_queueInv, u₁, u₂, rfl, rfl, hExact,
    hExp,
    (mem_bnbChildren_iff _ _ _).mpr ⟨u₁, Finset.mem_insert_self _ _, hu₁_reach, hu₁_term, rfl⟩,
    (mem_bnbChildren_iff _ _ _).mpr ⟨u₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hu₂_reach, hu₂_term, rfl⟩,
    by rw [hC₁_lb, sampleRestrictedMDD_shortestValue]; exact WithTop.coe_lt_coe.mpr (by decide),
    by rw [hC₂_lb, sampleRestrictedMDD_shortestValue]; simp,
    hStep1, hStep2,
    Relation.ReflTransGen.head
      (show BnBNext sampleFeasible sampleObj (sampleInitQueue, ⊤)
        ({C₁}, sampleRestrictedMDD.shortestValue) from hStep1)
      (Relation.ReflTransGen.head (show BnBNext sampleFeasible sampleObj
          ({C₁}, sampleRestrictedMDD.shortestValue) (0, ((5 : ℤ) : WithTop ℤ)) from hStep2)
        Relation.ReflTransGen.refl),
    sampleProbOptVal.symm⟩

end BnBWitness

end Optimization.DecisionDiagram
