module

public import PaperLib.Computability.Complexity.MultiStackSpace
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy
public import Mathlib.Computability.RE

import Mathlib.Computability.Halting
import Mathlib.Tactic.FinCases

/-!
# Parameterized Nondeterministic Logarithmic Space, $\mathrm{W}[1] \ne \mathrm{FPT}$,
# and Recursively Enumerable Sets

This module defines:

1. **Parameterized nondeterministic logarithmic work-space (`Computability.InParaNL`)**:
   membership of a parameterized language `L : ParamLanguage α` in $\mathrm{para\text{-}NL}$
   via read-only-input multi-stack space machines (`FinSpaceTM (αΓ ⊕ Bool)`) operating within
   space budget `f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1)` for a total computable
   parameter overhead function `f : ℕ → ℕ` and constant `C : ℕ`, together with monotone space-bound
   weakening, empty and universal closure, embedding of classical `InNL` on first projections, and
   fixed-parameter slice tractability.
2. **The $\mathrm{W}[1] \ne \mathrm{FPT}$ separation hypothesis (`Computability.W1NeFPT`)**:
   the canonical open-problem statement asserting that not every problem in $\mathrm{W}[1]$ is
   fixed-parameter tractable, together with its canonical characterisations including equivalence
   with non-FPT membership of the bounded-weft weighted circuit satisfiability family
   $\mathrm{WCS}[1, d]$ (`w1NeFPT_iff_not_inFPT_wcsLanguage`).
3. **Recursively enumerable sets (`Computability.IsRecursivelyEnumerable`)**:
   set-level interface to `REPred` (`REPred (fun x ↦ x ∈ S)`), closure under computable predicates,
   empty and universal sets, and concrete positive and negative witnesses.

## Main declarations

- `Computability.InParaNL`, `Computability.inParaNL_def`, `Computability.inParaNL_iff`,
  `Computability.InParaNL.mono`, `Computability.InParaNL.empty`, `Computability.InParaNL.univ`,
  `Computability.InParaNL.of_inNL_fst`, `Computability.InParaNL.of_fptSlice`:
  parameterized $\mathrm{NL}$ and its structural properties.
- `Computability.W1NeFPT`, `Computability.w1NeFPT_def`, `Computability.w1NeFPT_iff`,
  `Computability.w1NeFPT_iff_not_inFPT_wcsLanguage`:
  the $\mathrm{W}[1] \ne \mathrm{FPT}$ hypothesis and its $\mathrm{WCS}[1, d]$ characterisation.
- `Computability.IsRecursivelyEnumerable`, `Computability.isRecursivelyEnumerable_def`,
  `Computability.isRecursivelyEnumerable_iff`,
  `Computability.IsRecursivelyEnumerable.of_computablePred`,
  `Computability.isRecursivelyEnumerable_empty`, `Computability.isRecursivelyEnumerable_univ`:
  recursively enumerable sets over `[Primcodable α]`.
- `Computability.inParaNL_empty_witness`, `Computability.inParaNL_univ_witness`,
  `Computability.isRecursivelyEnumerable_evenNat_witness`,
  `Computability.exists_isRecursivelyEnumerable_and_not`:
  positive and negative witnesses.
-/

public section

namespace Computability

/-! ### 1. Parameterized Nondeterministic Logarithmic Space (`InParaNL`) -/

/-- Parameterized nondeterministic logarithmic work-space (`InParaNL ea L`): `L : ParamLanguage α`
is accepted within work space `f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1)` by a
space-respecting multi-stack machine `M : FinSpaceTM (αΓ ⊕ Bool)` on `encodeParam ea p`, for some
total computable function `f : ℕ → ℕ` and constant `C : ℕ`. -/
def InParaNL {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) : Prop :=
  ∃ (f : ℕ → ℕ) (C : ℕ) (M : FinSpaceTM (αΓ ⊕ Bool)), Computable f ∧
    (∀ p : α × ℕ, M.RespectsSpace (encodeParam ea p)
      (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1))) ∧
    ∀ p : α × ℕ, p ∈ L ↔
      M.AcceptsInSpace (encodeParam ea p) (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1))

/-- Definitional unfolding of `Computability.InParaNL`. -/
lemma inParaNL_def {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) :
    InParaNL ea L =
      (∃ (f : ℕ → ℕ) (C : ℕ) (M : FinSpaceTM (αΓ ⊕ Bool)), Computable f ∧
        (∀ p : α × ℕ, M.RespectsSpace (encodeParam ea p)
          (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1))) ∧
        ∀ p : α × ℕ, p ∈ L ↔
          M.AcceptsInSpace (encodeParam ea p)
            (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1))) := by
  rfl

/-- Equivalence characterization of `Computability.InParaNL`. -/
@[simp, grind =]
lemma inParaNL_iff {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α} :
    InParaNL ea L ↔
      ∃ (f : ℕ → ℕ) (C : ℕ) (M : FinSpaceTM (αΓ ⊕ Bool)), Computable f ∧
        (∀ p : α × ℕ, M.RespectsSpace (encodeParam ea p)
          (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1))) ∧
        ∀ p : α × ℕ, p ∈ L ↔
          M.AcceptsInSpace (encodeParam ea p)
            (f p.2 + C * (Nat.log 2 ((ea p.1).length + 2) + 1)) :=
  Iff.rfl

private lemma respectsSpace_reachesInSpace_iff {αΓ : Type*} {M : FinSpaceTM αΓ}
    {xs : List αΓ} {s₁ s₂ : ℕ} (hresp : M.RespectsSpace xs s₁) (hs : s₁ ≤ s₂) (c : M.Cfg) :
    M.ReachesInSpace xs s₂ M.initCfg c ↔ M.ReachesInSpace xs s₁ M.initCfg c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono hs⟩
  rw [FinSpaceTM.reachesInSpace_iff] at h
  induction h with
  | refl => exact FinSpaceTM.ReachesInSpace.refl _ _ _ _
  | @tail a b _ hstep ih =>
    rw [FinSpaceTM.stepWithin_iff] at hstep
    exact ih.trans (FinSpaceTM.reachesInSpace_iff.mpr (Relation.ReflTransGen.single
      (FinSpaceTM.stepWithin_iff.mpr
        ⟨hstep.1, ih.workSpace_le (by simp),
          (FinSpaceTM.respectsSpace_iff.mp hresp) a b ih hstep.2.2.2, hstep.2.2.2⟩)))

private lemma respectsSpace_mono {αΓ : Type*} {M : FinSpaceTM αΓ} {xs : List αΓ}
    {s₁ s₂ : ℕ} (hresp : M.RespectsSpace xs s₁) (hs : s₁ ≤ s₂) :
    M.RespectsSpace xs s₂ := by
  rw [FinSpaceTM.respectsSpace_iff]
  intro c₁ c₂ hr hstep
  exact ((FinSpaceTM.respectsSpace_iff.mp hresp) c₁ c₂
    ((respectsSpace_reachesInSpace_iff hresp hs c₁).mp hr) hstep).trans hs

private lemma acceptsInSpace_iff_of_respectsSpace {αΓ : Type*} {M : FinSpaceTM αΓ}
    {xs : List αΓ} {s₁ s₂ : ℕ} (hresp : M.RespectsSpace xs s₁) (hs : s₁ ≤ s₂) :
    M.AcceptsInSpace xs s₂ ↔ M.AcceptsInSpace xs s₁ := by
  rw [FinSpaceTM.acceptsInSpace_iff, FinSpaceTM.acceptsInSpace_iff]
  exact ⟨fun ⟨c, hr, ha⟩ ↦ ⟨c, (respectsSpace_reachesInSpace_iff hresp hs c).mp hr, ha⟩,
    fun ⟨c, hr, ha⟩ ↦ ⟨c, hr.mono hs, ha⟩⟩

/-- Monotone weakening of work-space budget for `InParaNL`: if `L` is accepted within a smaller
computable space bound `f₁ k + C₁ * (log₂(|ea x| + 2) + 1) ≤ f₂ k + C₂ * (log₂(|ea x| + 2) + 1)`
with computable `f₂`, then `L` lies in `InParaNL` with bound `(f₂, C₂)`. -/
theorem InParaNL.mono {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α}
    {f₁ f₂ : ℕ → ℕ} {C₁ C₂ : ℕ} (hf₂ : Computable f₂)
    (hle : ∀ k n : ℕ,
      f₁ k + C₁ * (Nat.log 2 (n + 2) + 1) ≤ f₂ k + C₂ * (Nat.log 2 (n + 2) + 1))
    (hM : ∃ M : FinSpaceTM (αΓ ⊕ Bool),
      (∀ p : α × ℕ, M.RespectsSpace (encodeParam ea p)
        (f₁ p.2 + C₁ * (Nat.log 2 ((ea p.1).length + 2) + 1))) ∧
      ∀ p : α × ℕ, p ∈ L ↔
        M.AcceptsInSpace (encodeParam ea p)
          (f₁ p.2 + C₁ * (Nat.log 2 ((ea p.1).length + 2) + 1))) :
    InParaNL ea L := by
  rcases hM with ⟨M, hresp, hacc⟩
  refine ⟨f₂, C₂, M, hf₂, fun p ↦ respectsSpace_mono (hresp p) (hle p.2 (ea p.1).length),
    fun p ↦ ?_⟩
  rw [hacc p, acceptsInSpace_iff_of_respectsSpace (hresp p) (hle p.2 (ea p.1).length)]

private def trivialParaTM (αΓ : Type) (acceptAll : Bool) : FinSpaceTM (αΓ ⊕ Bool) where
  numStates := 1
  numStacks := 0
  start := 0
  accept _ := acceptAll
  step _ _ _ := ∅

private lemma trivialParaTM_respectsSpace (αΓ : Type) (acceptAll : Bool)
    (xs : List (αΓ ⊕ Bool)) (s : ℕ) :
    (trivialParaTM αΓ acceptAll).RespectsSpace xs s := by
  rw [FinSpaceTM.respectsSpace_iff]
  intro c₁ c₂ _ hstep
  rw [FinSpaceTM.stepRel_iff] at hstep
  rcases hstep with ⟨_, _, _, hmem, _⟩
  exact absurd hmem (Finset.notMem_empty _)

private lemma trivialParaTM_acceptsInSpace_iff (αΓ : Type) (acceptAll : Bool)
    (xs : List (αΓ ⊕ Bool)) (s : ℕ) :
    (trivialParaTM αΓ acceptAll).AcceptsInSpace xs s ↔ acceptAll = true := by
  rw [FinSpaceTM.acceptsInSpace_iff]
  constructor
  · rintro ⟨_, _, hacc⟩
    exact hacc
  · intro hacc
    exact ⟨(trivialParaTM αΓ acceptAll).initCfg,
      FinSpaceTM.ReachesInSpace.refl _ _ _ _, hacc⟩

/-- The empty parameterized language `∅ : ParamLanguage α` belongs to `InParaNL ea`. -/
theorem InParaNL.empty {α αΓ : Type} (ea : α → List αΓ) :
    InParaNL ea (∅ : ParamLanguage α) := by
  refine ⟨fun _ ↦ 0, 0, trivialParaTM αΓ false, Computable.const 0,
    fun p ↦ trivialParaTM_respectsSpace αΓ false _ _, fun p ↦ ?_⟩
  rw [trivialParaTM_acceptsInSpace_iff]
  simp

/-- The universal parameterized language `Set.univ : ParamLanguage α` belongs to `InParaNL ea`.
-/
theorem InParaNL.univ {α αΓ : Type} (ea : α → List αΓ) :
    InParaNL ea (Set.univ : ParamLanguage α) := by
  refine ⟨fun _ ↦ 0, 0, trivialParaTM αΓ true, Computable.const 0,
    fun p ↦ trivialParaTM_respectsSpace αΓ true _ _, fun p ↦ ?_⟩
  rw [trivialParaTM_acceptsInSpace_iff]
  simp

private def liftInlTM {αΓ : Type} (M : FinSpaceTM αΓ) : FinSpaceTM (αΓ ⊕ Bool) where
  numStates := M.numStates
  numStacks := M.numStacks
  start := M.start
  accept := M.accept
  step q a h :=
    match a with
    | some (.inl ch) => M.step q (some ch) h
    | some (.inr _) | none =>
      (M.step q none h).image fun t ↦
        match t.2.1 with
        | .left => (t.1, .left, t.2.2)
        | .stay | .right => (t.1, .stay, t.2.2)

private def liftInlCfg {αΓ : Type} {M : FinSpaceTM αΓ} (c : M.Cfg) :
    (liftInlTM M).Cfg :=
  ⟨c.state, c.inPos, c.stks⟩

private lemma cfg_ext {αΓ : Type*} {M : FinSpaceTM αΓ} {c₁ c₂ : M.Cfg}
    (hs : c₁.state.1 = c₂.state.1) (hp : c₁.inPos = c₂.inPos)
    (hk : ∀ i, c₁.stks i = c₂.stks i) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [FinSpaceTM.Cfg.mk.injEq, Fin.ext_iff]
  exact ⟨hs, hp, funext hk⟩

private lemma liftInlCfg_workSpace {αΓ : Type} {M : FinSpaceTM αΓ} (c : M.Cfg) :
    (liftInlCfg c).workSpace = c.workSpace := by
  rw [FinSpaceTM.Cfg.workSpace_def, FinSpaceTM.Cfg.workSpace_def]
  rfl

private lemma liftInlTM_initCfg {αΓ : Type} (M : FinSpaceTM αΓ) :
    (liftInlTM M).initCfg = liftInlCfg M.initCfg := by
  apply cfg_ext
  · dsimp only [liftInlCfg]
    rw [FinSpaceTM.initCfg_state, FinSpaceTM.initCfg_state]
    rfl
  · dsimp only [liftInlCfg]
    rw [FinSpaceTM.initCfg_inPos, FinSpaceTM.initCfg_inPos]
  · intro i
    exact (FinSpaceTM.initCfg_stks (liftInlTM M) i).trans
      (FinSpaceTM.initCfg_stks M ⟨i.1, i.isLt⟩).symm

private lemma encodeParam_getElem?_lt {α αΓ : Type} (ea : α → List αΓ) (p : α × ℕ)
    {i : ℕ} (hi : i < (ea p.1).length) :
    (encodeParam ea p)[i]? = some (Sum.inl (ea p.1)[i]) := by
  rw [encodeParam_apply, List.getElem?_append_left (by simp [hi]), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private lemma liftInlTM_step_lt {α αΓ : Type} {M : FinSpaceTM αΓ}
    (ea : α → List αΓ) (p : α × ℕ) (c : M.Cfg) (hlt : c.inPos < (ea p.1).length) :
    (liftInlTM M).step (liftInlCfg c).state (encodeParam ea p)[(liftInlCfg c).inPos]?
        (fun i ↦ ((liftInlCfg c).stks i).head?) =
      M.step c.state (ea p.1)[c.inPos]? (fun i ↦ (c.stks i).head?) := by
  dsimp only [liftInlCfg]
  rw [encodeParam_getElem?_lt ea p hlt, List.getElem?_eq_getElem hlt]
  rfl

private lemma liftInlTM_step_atEnd {α αΓ : Type} {M : FinSpaceTM αΓ}
    (ea : α → List αΓ) (p : α × ℕ) (c : M.Cfg) (heq : c.inPos = (ea p.1).length) :
    (liftInlTM M).step (liftInlCfg c).state (encodeParam ea p)[(liftInlCfg c).inPos]?
        (fun i ↦ ((liftInlCfg c).stks i).head?) =
      (M.step c.state (ea p.1)[c.inPos]? (fun i ↦ (c.stks i).head?)).image fun t ↦
        match t.2.1 with
        | .left => (t.1, .left, t.2.2)
        | .stay | .right => (t.1, .stay, t.2.2) := by
  dsimp only [liftInlCfg]
  rw [heq, List.getElem?_eq_none (le_refl _), encodeParam_apply,
    List.getElem?_append_right (by simp), List.length_map, Nat.sub_self, List.getElem?_map]
  cases (encodeBinaryNat p.2)[0]? <;> rfl

private lemma liftInlTM_stepRel_iff {α αΓ : Type} {M : FinSpaceTM αΓ}
    (ea : α → List αΓ) (p : α × ℕ) (c₁ : M.Cfg) (hin : c₁.inPos ≤ (ea p.1).length)
    (c₂ : (liftInlTM M).Cfg) :
    (liftInlTM M).StepRel (encodeParam ea p) (liftInlCfg c₁) c₂ ↔
      ∃ c₁' : M.Cfg, M.StepRel (ea p.1) c₁ c₁' ∧ c₂ = liftInlCfg c₁' := by
  rw [FinSpaceTM.stepRel_iff]
  simp only [FinSpaceTM.stepRel_iff]
  by_cases hlt : c₁.inPos < (ea p.1).length
  · have hmove : ∀ d : SpaceDir,
        FinSpaceTM.movePos (encodeParam ea p).length c₁.inPos d =
          FinSpaceTM.movePos (ea p.1).length c₁.inPos d := by
      intro d
      have hlen := length_encodeParam ea p
      cases d
      · rw [FinSpaceTM.movePos_left, FinSpaceTM.movePos_left]
      · rw [FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
      · rw [FinSpaceTM.movePos_right, FinSpaceTM.movePos_right, hlen]
        omega
    rw [liftInlTM_step_lt ea p c₁ hlt]
    constructor
    · rintro ⟨q', d', ops', hm, rfl⟩
      refine ⟨⟨q', FinSpaceTM.movePos (ea p.1).length c₁.inPos d',
          fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops' i)⟩,
        ⟨q', d', ops', hm, rfl⟩, ?_⟩
      apply cfg_ext
      · rfl
      · exact hmove d'
      · intro i
        rfl
    · rintro ⟨c₁', ⟨q', d', ops', hm, rfl⟩, rfl⟩
      refine ⟨q', d', ops', hm, ?_⟩
      apply cfg_ext
      · rfl
      · exact (hmove d').symm
      · intro i
        rfl
  · have heq : c₁.inPos = (ea p.1).length := by omega
    rw [liftInlTM_step_atEnd ea p c₁ heq]
    constructor
    · rintro ⟨q', d', ops', hm, rfl⟩
      rw [Finset.mem_image] at hm
      rcases hm with ⟨⟨q₀, d₀, ops₀⟩, hm₀, heq_t⟩
      refine ⟨⟨q₀, FinSpaceTM.movePos (ea p.1).length c₁.inPos d₀,
          fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩,
        ⟨q₀, d₀, ops₀, hm₀, rfl⟩, ?_⟩
      cases d₀ <;> dsimp only at heq_t <;>
        rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩ <;>
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩ <;>
        apply cfg_ext <;> first | rfl | exact fun _ ↦ rfl | (
          dsimp only [liftInlCfg]
          rw [heq]
          first
          | rw [FinSpaceTM.movePos_left, FinSpaceTM.movePos_left]
          | rw [FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
          | (rw [FinSpaceTM.movePos_stay, FinSpaceTM.movePos_right]; omega))
    · rintro ⟨c₁', ⟨q₀, d₀, ops₀, hm₀, rfl⟩, rfl⟩
      cases d₀
      · refine ⟨q₀, .left, ops₀, Finset.mem_image.mpr ⟨(q₀, .left, ops₀), hm₀, rfl⟩, ?_⟩
        apply cfg_ext
        · rfl
        · dsimp only [liftInlCfg]
          rw [FinSpaceTM.movePos_left, FinSpaceTM.movePos_left]
        · intro i
          rfl
      · refine ⟨q₀, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .stay, ops₀), hm₀, rfl⟩, ?_⟩
        apply cfg_ext
        · rfl
        · dsimp only [liftInlCfg]
          rw [FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
        · intro i
          rfl
      · refine ⟨q₀, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .right, ops₀), hm₀, rfl⟩, ?_⟩
        apply cfg_ext
        · rfl
        · dsimp only [liftInlCfg]
          rw [heq, FinSpaceTM.movePos_stay, FinSpaceTM.movePos_right]
          omega
        · intro i
          rfl

private lemma liftInlTM_reachesInSpace_iff {α αΓ : Type} {M : FinSpaceTM αΓ}
    (ea : α → List αΓ) (p : α × ℕ) (s : ℕ) {c₁ : M.Cfg} (hin : c₁.inPos ≤ (ea p.1).length)
    {d : (liftInlTM M).Cfg} :
    (liftInlTM M).ReachesInSpace (encodeParam ea p) s (liftInlCfg c₁) d ↔
      ∃ c₂ : M.Cfg, M.ReachesInSpace (ea p.1) s c₁ c₂ ∧ d = liftInlCfg c₂ := by
  constructor
  · intro hr
    rw [FinSpaceTM.reachesInSpace_iff] at hr
    induction hr with
    | refl => exact ⟨c₁, FinSpaceTM.ReachesInSpace.refl _ _ _ _, rfl⟩
    | @tail a b _ hbc ih =>
      rcases ih with ⟨c₀, hrc₀, rfl⟩
      have hc₀_in : c₀.inPos ≤ (ea p.1).length := hrc₀.inPos_le hin
      rw [FinSpaceTM.stepWithin_iff] at hbc
      rcases (liftInlTM_stepRel_iff ea p c₀ hc₀_in b).1 hbc.2.2.2 with ⟨c₂, hst, rfl⟩
      refine ⟨c₂, hrc₀.trans (FinSpaceTM.reachesInSpace_iff.mpr (Relation.ReflTransGen.single
        (FinSpaceTM.stepWithin_iff.mpr ⟨hc₀_in,
          by simpa [liftInlCfg_workSpace] using hbc.2.1,
          by simpa [liftInlCfg_workSpace] using hbc.2.2.1, hst⟩))), rfl⟩
  · rintro ⟨c₂, hr, rfl⟩
    rw [FinSpaceTM.reachesInSpace_iff] at hr ⊢
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hab hbc ih =>
      have ha_in : a.inPos ≤ (ea p.1).length :=
        (FinSpaceTM.reachesInSpace_iff.mpr hab).inPos_le hin
      rw [FinSpaceTM.stepWithin_iff] at hbc
      have hin_lift : (liftInlCfg a).inPos ≤ (encodeParam ea p).length := by
        dsimp only [liftInlCfg]
        rw [length_encodeParam]
        omega
      exact ih.trans (Relation.ReflTransGen.single (FinSpaceTM.stepWithin_iff.mpr
        ⟨hin_lift,
          by simpa [liftInlCfg_workSpace] using hbc.2.1,
          by simpa [liftInlCfg_workSpace] using hbc.2.2.1,
          (liftInlTM_stepRel_iff ea p a ha_in (liftInlCfg b)).2
            ⟨b, hbc.2.2.2, rfl⟩⟩))

private lemma liftInlTM_accept {αΓ : Type} {M : FinSpaceTM αΓ} (c : M.Cfg) :
    (liftInlTM M).accept (liftInlCfg c).state = M.accept c.state :=
  rfl

/-- Every language in `InNL ea` induces a parameterized language `{p : α × ℕ | p.1 ∈ L₀}` in
`InParaNL ea`. -/
theorem InParaNL.of_inNL_fst {α αΓ : Type} {ea : α → List αΓ} {L₀ : Set α}
    (hL₀ : InNL ea L₀) :
    InParaNL ea {p : α × ℕ | p.1 ∈ L₀} := by
  rcases inNL_iff.mp hL₀ with ⟨C, hN⟩
  rcases inStackNSPACE_iff.mp hN with ⟨M, hresp, hacc⟩
  refine ⟨fun _ ↦ 0, C, liftInlTM M, Computable.const 0, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [zero_add, FinSpaceTM.respectsSpace_iff]
    intro c₁ c₂ hr hstep
    rw [liftInlTM_initCfg] at hr
    have hin0 : M.initCfg.inPos ≤ (ea p.1).length := by
      rw [FinSpaceTM.initCfg_inPos]
      exact Nat.zero_le _
    rcases (liftInlTM_reachesInSpace_iff ea p _ hin0).1 hr with ⟨c₁', hr₁', rfl⟩
    have hc₁'_in : c₁'.inPos ≤ (ea p.1).length := hr₁'.inPos_le hin0
    rcases (liftInlTM_stepRel_iff ea p c₁' hc₁'_in c₂).1 hstep with ⟨c₂', hst', rfl⟩
    have hws := (FinSpaceTM.respectsSpace_iff.mp (hresp p.1)) c₁' c₂' hr₁' hst'
    simpa [liftInlCfg_workSpace] using hws
  · rw [zero_add, Set.mem_ofPred_eq, hacc p.1,
      FinSpaceTM.acceptsInSpace_iff, FinSpaceTM.acceptsInSpace_iff]
    rw [liftInlTM_initCfg]
    have hin0 : M.initCfg.inPos ≤ (ea p.1).length := by
      rw [FinSpaceTM.initCfg_inPos]
      exact Nat.zero_le _
    constructor
    · rintro ⟨c, hr, ha⟩
      refine ⟨liftInlCfg c,
        (liftInlTM_reachesInSpace_iff ea p _ hin0).2 ⟨c, hr, rfl⟩, ?_⟩
      rwa [liftInlTM_accept]
    · rintro ⟨d, hr, ha⟩
      rcases (liftInlTM_reachesInSpace_iff ea p _ hin0).1 hr with ⟨c, hr', rfl⟩
      rw [liftInlTM_accept] at ha
      exact ⟨c, hr', ha⟩

private lemma mul_add_lt_mul_add_one {n q L r : ℕ} (hq : q < n) (hr : r ≤ L) :
    q * (L + 1) + r < n * (L + 1) := by
  have h1 : (q + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right (L + 1) hq
  rw [add_mul, one_mul] at h1
  omega

private lemma mul_lt_mul_add_one {n q L : ℕ} (hq : q < n) :
    q * (L + 1) < n * (L + 1) := by
  have h1 : (q + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right (L + 1) hq
  rw [add_mul, one_mul] at h1
  omega

private def sliceProjectTM {αΓ : Type} (M : FinSpaceTM (αΓ ⊕ Bool)) (k : ℕ) :
    FinSpaceTM αΓ where
  numStates := M.numStates * ((encodeBinaryNat k).length + 1)
  numStacks := M.numStacks
  start := ⟨M.start.1 * ((encodeBinaryNat k).length + 1), mul_lt_mul_add_one M.start.isLt⟩
  accept idx :=
    M.accept ⟨idx.1 / ((encodeBinaryNat k).length + 1),
      Nat.div_lt_of_lt_mul (Nat.mul_comm M.numStates _ ▸ idx.isLt)⟩
  step idx a h :=
    let m := (encodeBinaryNat k).length + 1
    let q : Fin M.numStates :=
      ⟨idx.1 / m, Nat.div_lt_of_lt_mul (Nat.mul_comm M.numStates m ▸ idx.isLt)⟩
    let offset : ℕ := idx.1 % m
    let bits := (encodeBinaryNat k).map Sum.inr
    if hoff0 : offset = 0 then
      match a with
      | some ch =>
        (M.step q (some (.inl ch)) h).image fun t ↦
          (⟨t.1.1 * m, mul_lt_mul_add_one t.1.isLt⟩, t.2.1, t.2.2)
      | none =>
        (M.step q bits[0]? h).image fun t ↦
          match t.2.1 with
          | .left =>
            (⟨t.1.1 * m, mul_lt_mul_add_one t.1.isLt⟩, .left, t.2.2)
          | .stay =>
            (⟨t.1.1 * m, mul_lt_mul_add_one t.1.isLt⟩, .stay, t.2.2)
          | .right =>
            let offset' := min 1 (encodeBinaryNat k).length
            (⟨t.1.1 * m + offset',
              mul_add_lt_mul_add_one t.1.isLt (Nat.min_le_right _ _)⟩, .stay, t.2.2)
    else
      (M.step q bits[offset]? h).image fun t ↦
        match t.2.1 with
        | .left =>
          (⟨t.1.1 * m + (offset - 1), mul_add_lt_mul_add_one t.1.isLt (by
            have hlt : offset < m := Nat.mod_lt _ (Nat.zero_lt_succ _)
            omega)⟩, .stay, t.2.2)
        | .stay =>
          (⟨t.1.1 * m + offset, mul_add_lt_mul_add_one t.1.isLt (by
            have hlt : offset < m := Nat.mod_lt _ (Nat.zero_lt_succ _)
            omega)⟩, .stay, t.2.2)
        | .right =>
          let offset' := min (offset + 1) (encodeBinaryNat k).length
          (⟨t.1.1 * m + offset',
            mul_add_lt_mul_add_one t.1.isLt (Nat.min_le_right _ _)⟩, .stay, t.2.2)

private def sliceLiftCfg {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (k : ℕ)
    (c : (sliceProjectTM M k).Cfg) : M.Cfg :=
  let m := (encodeBinaryNat k).length + 1
  ⟨⟨c.state.1 / m, Nat.div_lt_of_lt_mul (Nat.mul_comm M.numStates m ▸ c.state.isLt)⟩,
    c.inPos + c.state.1 % m, c.stks⟩

private def sliceProjCfg {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ)
    (c : M.Cfg) : (sliceProjectTM M k).Cfg :=
  let m := (encodeBinaryNat k).length + 1
  if c.inPos < n then
    ⟨⟨c.state.1 * m, mul_lt_mul_add_one c.state.isLt⟩, c.inPos, c.stks⟩
  else
    let offset := min (c.inPos - n) (encodeBinaryNat k).length
    ⟨⟨c.state.1 * m + offset, mul_add_lt_mul_add_one c.state.isLt (Nat.min_le_right _ _)⟩,
      n, c.stks⟩

private lemma sliceLiftCfg_workSpace {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (k : ℕ)
    (c : (sliceProjectTM M k).Cfg) :
    (sliceLiftCfg k c).workSpace = c.workSpace := by
  rw [FinSpaceTM.Cfg.workSpace_def, FinSpaceTM.Cfg.workSpace_def]
  rfl

private lemma sliceProjCfg_workSpace {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ)
    (c : M.Cfg) :
    (sliceProjCfg n k c).workSpace = c.workSpace := by
  rw [FinSpaceTM.Cfg.workSpace_def, FinSpaceTM.Cfg.workSpace_def]
  by_cases h : c.inPos < n
  · dsimp only [sliceProjCfg]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    rfl
  · dsimp only [sliceProjCfg]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    rfl

private lemma sliceLiftCfg_initCfg {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (k : ℕ) :
    sliceLiftCfg k (sliceProjectTM M k).initCfg = M.initCfg := by
  apply cfg_ext
  · dsimp only [sliceLiftCfg]
    rw [FinSpaceTM.initCfg_state, FinSpaceTM.initCfg_state]
    dsimp only [sliceProjectTM]
    exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)
  · dsimp only [sliceLiftCfg]
    rw [FinSpaceTM.initCfg_inPos, FinSpaceTM.initCfg_inPos, FinSpaceTM.initCfg_state]
    dsimp only [sliceProjectTM]
    exact (Nat.zero_add _).trans (Nat.mul_mod_left _ _)
  · intro i
    exact (FinSpaceTM.initCfg_stks (sliceProjectTM M k) ⟨i.1, i.isLt⟩).trans
      (FinSpaceTM.initCfg_stks M i).symm

private lemma sliceProjCfg_initCfg {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ) :
    sliceProjCfg n k M.initCfg = (sliceProjectTM M k).initCfg := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · dsimp only [sliceProjCfg]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      rw [FinSpaceTM.initCfg_inPos] at h
      exact absurd h (Nat.not_lt_zero _))]
    apply cfg_ext
    · dsimp only
      rw [FinSpaceTM.initCfg_state, FinSpaceTM.initCfg_state, FinSpaceTM.initCfg_inPos]
      dsimp only [sliceProjectTM]
      rw [Nat.zero_sub, Nat.zero_min, Nat.add_zero]
    · dsimp only
      rw [FinSpaceTM.initCfg_inPos]
    · intro i
      exact (FinSpaceTM.initCfg_stks M ⟨i.1, i.isLt⟩).trans
        (FinSpaceTM.initCfg_stks (sliceProjectTM M k) i).symm
  · dsimp only [sliceProjCfg]
    rw [ite_eq_left_iff.mpr (fun h ↦ by rw [FinSpaceTM.initCfg_inPos] at h; exact absurd hn h)]
    apply cfg_ext
    · dsimp only
      rw [FinSpaceTM.initCfg_state, FinSpaceTM.initCfg_state]
      rfl
    · rw [FinSpaceTM.initCfg_inPos, FinSpaceTM.initCfg_inPos]
    · intro i
      exact (FinSpaceTM.initCfg_stks M ⟨i.1, i.isLt⟩).trans
        (FinSpaceTM.initCfg_stks (sliceProjectTM M k) i).symm

private lemma sliceProjectTM_accept {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (k : ℕ)
    (c : (sliceProjectTM M k).Cfg) :
    (sliceProjectTM M k).accept c.state = M.accept (sliceLiftCfg k c).state :=
  rfl

private lemma sliceLiftCfg_sliceProjCfg {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ)
    (c : M.Cfg) (hc : c.inPos ≤ n + (encodeBinaryNat k).length) :
    sliceLiftCfg k (sliceProjCfg n k c) = c := by
  let m := (encodeBinaryNat k).length + 1
  by_cases h : c.inPos < n
  · dsimp only [sliceProjCfg, sliceLiftCfg]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    apply cfg_ext
    · exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)
    · dsimp only
      rw [Nat.mul_mod_left, Nat.add_zero]
    · intro i
      rfl
  · have hoff : min (c.inPos - n) (encodeBinaryNat k).length = c.inPos - n :=
      Nat.min_eq_left (by omega)
    have hoff_lt : c.inPos - n < m := by omega
    dsimp only [sliceProjCfg, sliceLiftCfg]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    apply cfg_ext
    · dsimp only
      rw [hoff, Nat.add_comm (c.state.1 * m),
        Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hoff_lt, Nat.zero_add]
    · dsimp only
      rw [hoff, Nat.add_comm (c.state.1 * m), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hoff_lt]
      omega
    · intro i
      rfl

private lemma sliceProjCfg_inPos_le {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ)
    (c : M.Cfg) :
    (sliceProjCfg n k c).inPos ≤ n := by
  by_cases h : c.inPos < n
  · dsimp only [sliceProjCfg]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    exact h.le
  · dsimp only [sliceProjCfg]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma encodeParam_getElem?_eq_add {α αΓ : Type} (ea : α → List αΓ) (p : α × ℕ)
    (offset : ℕ) :
    (encodeParam ea p)[(ea p.1).length + offset]? =
      ((encodeBinaryNat p.2).map Sum.inr)[offset]? := by
  rw [encodeParam_apply, List.getElem?_append_right (by simp)]
  simp

private lemma sliceProjectTM_stepRel_iff {α αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)}
    (ea : α → List αΓ) (a : α) (k : ℕ) (c₁ : (sliceProjectTM M k).Cfg)
    (hin : c₁.inPos ≤ (ea a).length)
    (hrel : c₁.state.1 % ((encodeBinaryNat k).length + 1) = 0 ∨ c₁.inPos = (ea a).length)
    (c₂ : (sliceProjectTM M k).Cfg) :
    (sliceProjectTM M k).StepRel (ea a) c₁ c₂ ↔
      ∃ c₂' : M.Cfg, M.StepRel (encodeParam ea (a, k)) (sliceLiftCfg k c₁) c₂' ∧
        c₂ = sliceProjCfg (ea a).length k c₂' := by
  rw [FinSpaceTM.stepRel_iff]
  simp only [FinSpaceTM.stepRel_iff]
  by_cases hlt : c₁.inPos < (ea a).length
  · have hoff0 : c₁.state.1 % ((encodeBinaryNat k).length + 1) = 0 :=
      hrel.resolve_right hlt.ne
    have hinp : (sliceLiftCfg k c₁).inPos = c₁.inPos := by
      dsimp only [sliceLiftCfg]
      rw [hoff0, Nat.add_zero]
    have hsym1 : (ea a)[c₁.inPos]? = some (ea a)[c₁.inPos] := List.getElem?_eq_getElem hlt
    have hsym2 : (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]? =
        some (Sum.inl (ea a)[c₁.inPos]) := by
      rw [hinp]
      exact encodeParam_getElem?_lt ea (a, k) hlt
    have hstep_lhs : (sliceProjectTM M k).step c₁.state (ea a)[c₁.inPos]?
        (fun i ↦ (c₁.stks i).head?) =
        (M.step (sliceLiftCfg k c₁).state
          (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]?
          (fun i ↦ ((sliceLiftCfg k c₁).stks i).head?)).image fun t ↦
            (⟨t.1.1 * ((encodeBinaryNat k).length + 1),
              mul_lt_mul_add_one t.1.isLt⟩, t.2.1, t.2.2) := by
      dsimp only [sliceProjectTM]
      rw [dite_eq_left hoff0, hsym1, hsym2]
      rfl
    have hmove : ∀ d₀ : SpaceDir,
        FinSpaceTM.movePos (encodeParam ea (a, k)).length (sliceLiftCfg k c₁).inPos d₀ =
          FinSpaceTM.movePos (ea a).length c₁.inPos d₀ := by
      intro d₀
      have hlen := length_encodeParam ea (a, k)
      rw [hinp]
      cases d₀
      · rw [FinSpaceTM.movePos_left, FinSpaceTM.movePos_left]
      · rw [FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
      · rw [FinSpaceTM.movePos_right, FinSpaceTM.movePos_right, hlen]
        dsimp only
        omega
    have hmk1 : ∀ (q₀ : Fin M.numStates) (d₀ : SpaceDir)
        (ops₀ : Fin M.numStacks → SpaceStackOp),
        (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1), mul_lt_mul_add_one q₀.isLt⟩,
            FinSpaceTM.movePos (ea a).length c₁.inPos d₀,
            fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
            (sliceProjectTM M k).Cfg) =
          sliceProjCfg (ea a).length k
            ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
              (sliceLiftCfg k c₁).inPos d₀,
              fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
      intro q₀ d₀ ops₀
      have hle : FinSpaceTM.movePos (encodeParam ea (a, k)).length
          (sliceLiftCfg k c₁).inPos d₀ ≤ (ea a).length := by
        rw [hmove d₀]
        exact FinSpaceTM.movePos_le hin d₀
      dsimp only [sliceProjCfg]
      by_cases hlt' : FinSpaceTM.movePos (encodeParam ea (a, k)).length
          (sliceLiftCfg k c₁).inPos d₀ < (ea a).length
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt' hn)]
        apply cfg_ext
        · rfl
        · exact (hmove d₀).symm
        · intro i
          rfl
      · have heq' : FinSpaceTM.movePos (encodeParam ea (a, k)).length
            (sliceLiftCfg k c₁).inPos d₀ = (ea a).length := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hlt')]
        apply cfg_ext
        · dsimp only
          omega
        · exact (hmove d₀).symm.trans heq'
        · intro i
          rfl
    rw [hstep_lhs]
    constructor
    · rintro ⟨q', d', ops', hm, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨⟨q₀, d₀, ops₀⟩, hm₀, heq_t⟩
      rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      refine ⟨⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
          (sliceLiftCfg k c₁).inPos d₀,
          fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩,
        ⟨q₀, d₀, ops₀, hm₀, rfl⟩, hmk1 q₀ d₀ ops₀⟩
    · rintro ⟨c₂', ⟨q₀, d₀, ops₀, hm₀, rfl⟩, rfl⟩
      exact ⟨_, d₀, ops₀, Finset.mem_image.mpr ⟨(q₀, d₀, ops₀), hm₀, rfl⟩,
        (hmk1 q₀ d₀ ops₀).symm⟩
  · have heq_in : c₁.inPos = (ea a).length := by omega
    have hsym1 : (ea a)[c₁.inPos]? = none := List.getElem?_eq_none heq_in.ge
    by_cases hoff0 : c₁.state.1 % ((encodeBinaryNat k).length + 1) = 0
    · have hinp : (sliceLiftCfg k c₁).inPos = (ea a).length := by
        dsimp only [sliceLiftCfg]
        rw [heq_in, hoff0, Nat.add_zero]
      have hsym2 : (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]? =
          ((encodeBinaryNat k).map Sum.inr)[0]? := by
        rw [hinp]
        simpa using encodeParam_getElem?_eq_add ea (a, k) 0
      have hstep_lhs : (sliceProjectTM M k).step c₁.state (ea a)[c₁.inPos]?
          (fun i ↦ (c₁.stks i).head?) =
          (M.step (sliceLiftCfg k c₁).state
            (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]?
            (fun i ↦ ((sliceLiftCfg k c₁).stks i).head?)).image fun t ↦
              match t.2.1 with
              | .left =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1),
                  mul_lt_mul_add_one t.1.isLt⟩, .left, t.2.2)
              | .stay =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1),
                  mul_lt_mul_add_one t.1.isLt⟩, .stay, t.2.2)
              | .right =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1) +
                    min 1 (encodeBinaryNat k).length,
                  mul_add_lt_mul_add_one t.1.isLt (Nat.min_le_right _ _)⟩, .stay, t.2.2) := by
        dsimp only [sliceProjectTM]
        rw [dite_eq_left hoff0, hsym1, hsym2]
        rfl
      have hmk_left : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1), mul_lt_mul_add_one q₀.isLt⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .left,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .left,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_left, FinSpaceTM.movePos_left]
        rcases Nat.eq_zero_or_pos (ea a).length with hlen0 | hlenpos
        · have hnotlt : ¬ (ea a).length - 1 < (ea a).length := by omega
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
          apply cfg_ext
          · dsimp only
            omega
          · dsimp only
            omega
          · intro i
            rfl
        · have hlt' : (ea a).length - 1 < (ea a).length := by omega
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt' hn)]
          apply cfg_ext <;> first | rfl | exact fun _ ↦ rfl
      have hmk_stay : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1), mul_lt_mul_add_one q₀.isLt⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .stay,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .stay,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
        have hnotlt : ¬ (ea a).length < (ea a).length := Nat.lt_irrefl _
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
        apply cfg_ext
        · dsimp only
          omega
        · rfl
        · intro i
          rfl
      have hmk_right : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1) +
                min 1 (encodeBinaryNat k).length,
              mul_add_lt_mul_add_one q₀.isLt (Nat.min_le_right _ _)⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .stay,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .right,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        have hlen := length_encodeParam ea (a, k)
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_right, FinSpaceTM.movePos_stay, hlen]
        have hnotlt : ¬ min ((ea a).length + 1)
            ((ea a).length + (encodeBinaryNat k).length) < (ea a).length := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
        apply cfg_ext
        · dsimp only
          omega
        · rfl
        · intro i
          rfl
      rw [hstep_lhs]
      constructor
      · rintro ⟨q', d', ops', hm, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨⟨q₀, d₀, ops₀⟩, hm₀, heq_t⟩
        refine ⟨⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
            (sliceLiftCfg k c₁).inPos d₀,
            fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩,
          ⟨q₀, d₀, ops₀, hm₀, rfl⟩, ?_⟩
        cases d₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_left q₀ ops₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_stay q₀ ops₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_right q₀ ops₀
      · rintro ⟨c₂', ⟨q₀, d₀, ops₀, hm₀, rfl⟩, rfl⟩
        cases d₀
        · exact ⟨_, .left, ops₀, Finset.mem_image.mpr ⟨(q₀, .left, ops₀), hm₀, rfl⟩,
            (hmk_left q₀ ops₀).symm⟩
        · exact ⟨_, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .stay, ops₀), hm₀, rfl⟩,
            (hmk_stay q₀ ops₀).symm⟩
        · exact ⟨_, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .right, ops₀), hm₀, rfl⟩,
            (hmk_right q₀ ops₀).symm⟩
    · have hoff_lt : c₁.state.1 % ((encodeBinaryNat k).length + 1) <
          (encodeBinaryNat k).length + 1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
      have hinp : (sliceLiftCfg k c₁).inPos =
          (ea a).length + c₁.state.1 % ((encodeBinaryNat k).length + 1) := by
        dsimp only [sliceLiftCfg]
        rw [heq_in]
      have hsym2 : (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]? =
          ((encodeBinaryNat k).map Sum.inr)[c₁.state.1 % ((encodeBinaryNat k).length + 1)]? := by
        rw [hinp]
        exact encodeParam_getElem?_eq_add ea (a, k)
          (c₁.state.1 % ((encodeBinaryNat k).length + 1))
      have hstep_lhs : (sliceProjectTM M k).step c₁.state (ea a)[c₁.inPos]?
          (fun i ↦ (c₁.stks i).head?) =
          (M.step (sliceLiftCfg k c₁).state
            (encodeParam ea (a, k))[(sliceLiftCfg k c₁).inPos]?
            (fun i ↦ ((sliceLiftCfg k c₁).stks i).head?)).image fun t ↦
              match t.2.1 with
              | .left =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1) +
                    (c₁.state.1 % ((encodeBinaryNat k).length + 1) - 1),
                  mul_add_lt_mul_add_one t.1.isLt (by omega)⟩, .stay, t.2.2)
              | .stay =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1) +
                    c₁.state.1 % ((encodeBinaryNat k).length + 1),
                  mul_add_lt_mul_add_one t.1.isLt (by omega)⟩, .stay, t.2.2)
              | .right =>
                (⟨t.1.1 * ((encodeBinaryNat k).length + 1) +
                    min (c₁.state.1 % ((encodeBinaryNat k).length + 1) + 1)
                      (encodeBinaryNat k).length,
                  mul_add_lt_mul_add_one t.1.isLt (Nat.min_le_right _ _)⟩, .stay, t.2.2) := by
        dsimp only [sliceProjectTM]
        rw [dite_eq_right hoff0, hsym2]
        rfl
      have hmk_left : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1) +
                (c₁.state.1 % ((encodeBinaryNat k).length + 1) - 1),
              mul_add_lt_mul_add_one q₀.isLt (by omega)⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .stay,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .left,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_left, FinSpaceTM.movePos_stay]
        have hnotlt : ¬ ((ea a).length + c₁.state.1 % ((encodeBinaryNat k).length + 1) - 1 <
            (ea a).length) := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
        apply cfg_ext
        · dsimp only
          omega
        · rfl
        · intro i
          rfl
      have hmk_stay : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1) +
                c₁.state.1 % ((encodeBinaryNat k).length + 1),
              mul_add_lt_mul_add_one q₀.isLt (by omega)⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .stay,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .stay,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_stay, FinSpaceTM.movePos_stay]
        have hnotlt : ¬ ((ea a).length + c₁.state.1 % ((encodeBinaryNat k).length + 1) <
            (ea a).length) := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
        apply cfg_ext
        · dsimp only
          omega
        · rfl
        · intro i
          rfl
      have hmk_right : ∀ (q₀ : Fin M.numStates) (ops₀ : Fin M.numStacks → SpaceStackOp),
          (⟨⟨q₀.1 * ((encodeBinaryNat k).length + 1) +
                min (c₁.state.1 % ((encodeBinaryNat k).length + 1) + 1)
                  (encodeBinaryNat k).length,
              mul_add_lt_mul_add_one q₀.isLt (Nat.min_le_right _ _)⟩,
              FinSpaceTM.movePos (ea a).length c₁.inPos .stay,
              fun i ↦ FinSpaceTM.applyStackOp (c₁.stks i) (ops₀ i)⟩ :
              (sliceProjectTM M k).Cfg) =
            sliceProjCfg (ea a).length k
              ⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
                (sliceLiftCfg k c₁).inPos .right,
                fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩ := by
        intro q₀ ops₀
        have hlen := length_encodeParam ea (a, k)
        dsimp only [sliceProjCfg]
        rw [hinp, heq_in, FinSpaceTM.movePos_right, FinSpaceTM.movePos_stay, hlen]
        have hnotlt : ¬ min ((ea a).length + c₁.state.1 % ((encodeBinaryNat k).length + 1) + 1)
            ((ea a).length + (encodeBinaryNat k).length) < (ea a).length := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotlt)]
        apply cfg_ext
        · dsimp only
          omega
        · rfl
        · intro i
          rfl
      rw [hstep_lhs]
      constructor
      · rintro ⟨q', d', ops', hm, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨⟨q₀, d₀, ops₀⟩, hm₀, heq_t⟩
        refine ⟨⟨q₀, FinSpaceTM.movePos (encodeParam ea (a, k)).length
            (sliceLiftCfg k c₁).inPos d₀,
            fun i ↦ FinSpaceTM.applyStackOp ((sliceLiftCfg k c₁).stks i) (ops₀ i)⟩,
          ⟨q₀, d₀, ops₀, hm₀, rfl⟩, ?_⟩
        cases d₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_left q₀ ops₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_stay q₀ ops₀
        · dsimp only at heq_t
          rcases Prod.mk.inj heq_t with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact hmk_right q₀ ops₀
      · rintro ⟨c₂', ⟨q₀, d₀, ops₀, hm₀, rfl⟩, rfl⟩
        cases d₀
        · exact ⟨_, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .left, ops₀), hm₀, rfl⟩,
            (hmk_left q₀ ops₀).symm⟩
        · exact ⟨_, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .stay, ops₀), hm₀, rfl⟩,
            (hmk_stay q₀ ops₀).symm⟩
        · exact ⟨_, .stay, ops₀, Finset.mem_image.mpr ⟨(q₀, .right, ops₀), hm₀, rfl⟩,
            (hmk_right q₀ ops₀).symm⟩

private lemma sliceProjCfg_inv {αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)} (n k : ℕ)
    (c : M.Cfg) :
    (sliceProjCfg n k c).state.1 % ((encodeBinaryNat k).length + 1) = 0 ∨
      (sliceProjCfg n k c).inPos = n := by
  by_cases h : c.inPos < n
  · left
    dsimp only [sliceProjCfg]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    exact Nat.mul_mod_left _ _
  · right
    dsimp only [sliceProjCfg]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma sliceLiftCfg_inPos_le {α αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)}
    (ea : α → List αΓ) (a : α) (k : ℕ) (c : (sliceProjectTM M k).Cfg)
    (hin : c.inPos ≤ (ea a).length) :
    (sliceLiftCfg k c).inPos ≤ (encodeParam ea (a, k)).length := by
  rw [length_encodeParam]
  dsimp only [sliceLiftCfg]
  have hoff_lt : c.state.1 % ((encodeBinaryNat k).length + 1) <
      (encodeBinaryNat k).length + 1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
  omega

private lemma sliceProjectTM_reachesInSpace_iff {α αΓ : Type} {M : FinSpaceTM (αΓ ⊕ Bool)}
    (ea : α → List αΓ) (a : α) (k s : ℕ) {c₁ : (sliceProjectTM M k).Cfg}
    (hin : c₁.inPos ≤ (ea a).length)
    (hrel : c₁.state.1 % ((encodeBinaryNat k).length + 1) = 0 ∨ c₁.inPos = (ea a).length)
    {c₂ : (sliceProjectTM M k).Cfg} :
    (sliceProjectTM M k).ReachesInSpace (ea a) s c₁ c₂ ↔
      ∃ c₂' : M.Cfg, M.ReachesInSpace (encodeParam ea (a, k)) s (sliceLiftCfg k c₁) c₂' ∧
        c₂ = sliceProjCfg (ea a).length k c₂' := by
  have hinj : ∀ x y : (sliceProjectTM M k).Cfg,
      x.inPos ≤ (ea a).length → y.inPos ≤ (ea a).length →
      (x.state.1 % ((encodeBinaryNat k).length + 1) = 0 ∨ x.inPos = (ea a).length) →
      (y.state.1 % ((encodeBinaryNat k).length + 1) = 0 ∨ y.inPos = (ea a).length) →
      sliceLiftCfg k x = sliceLiftCfg k y → x = y := by
    intro x y hxin hyin hx hy hxy
    let m := (encodeBinaryNat k).length + 1
    have hs : x.state.1 / m = y.state.1 / m := by
      have hst := congrArg FinSpaceTM.Cfg.state hxy
      exact congrArg Fin.val hst
    have hp : x.inPos + x.state.1 % m = y.inPos + y.state.1 % m :=
      congrArg FinSpaceTM.Cfg.inPos hxy
    have hst : ∀ i, x.stks i = y.stks i := by
      intro i
      exact congrFun (congrArg FinSpaceTM.Cfg.stks hxy) i
    have hx_lt : x.state.1 % m < m := Nat.mod_lt _ (Nat.zero_lt_succ _)
    have hy_lt : y.state.1 % m < m := Nat.mod_lt _ (Nat.zero_lt_succ _)
    have hin_eq : x.inPos = y.inPos := by
      rcases hx with hx0 | hxn <;> rcases hy with hy0 | hyn
      · change x.state.1 % m = 0 at hx0
        change y.state.1 % m = 0 at hy0
        omega
      · change x.state.1 % m = 0 at hx0
        rw [hx0, Nat.add_zero, hyn] at hp
        omega
      · change y.state.1 % m = 0 at hy0
        rw [hy0, Nat.add_zero, hxn] at hp
        omega
      · exact hxn.trans hyn.symm
    have hmod_eq : x.state.1 % m = y.state.1 % m := by omega
    apply cfg_ext
    · rw [← Nat.div_add_mod x.state.1 m, ← Nat.div_add_mod y.state.1 m, hs, hmod_eq]
    · exact hin_eq
    · exact hst
  have hproj_lift : sliceProjCfg (ea a).length k (sliceLiftCfg k c₁) = c₁ := by
    refine hinj _ _ (sliceProjCfg_inPos_le (ea a).length k (sliceLiftCfg k c₁)) hin
      (sliceProjCfg_inv (ea a).length k (sliceLiftCfg k c₁)) hrel ?_
    exact sliceLiftCfg_sliceProjCfg (ea a).length k (sliceLiftCfg k c₁) (by
      have hoff_lt : c₁.state.1 % ((encodeBinaryNat k).length + 1) <
          (encodeBinaryNat k).length + 1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
      dsimp only [sliceLiftCfg]
      omega)
  constructor
  · intro hr
    rw [FinSpaceTM.reachesInSpace_iff] at hr
    induction hr with
    | refl =>
      exact ⟨sliceLiftCfg k c₁, FinSpaceTM.ReachesInSpace.refl _ _ _ _, hproj_lift.symm⟩
    | @tail u v huv huv_step ih =>
      rcases ih with ⟨u', hru', rfl⟩
      have hu_in : (sliceProjCfg (ea a).length k u').inPos ≤ (ea a).length :=
        sliceProjCfg_inPos_le (ea a).length k u'
      have hu_rel := sliceProjCfg_inv (ea a).length k u'
      have hu'_in : u'.inPos ≤ (encodeParam ea (a, k)).length :=
        hru'.inPos_le (sliceLiftCfg_inPos_le ea a k c₁ hin)
      have hlu' : sliceLiftCfg k (sliceProjCfg (ea a).length k u') = u' :=
        sliceLiftCfg_sliceProjCfg (ea a).length k u' (by simpa [length_encodeParam] using hu'_in)
      rw [FinSpaceTM.stepWithin_iff] at huv_step
      rcases (sliceProjectTM_stepRel_iff ea a k _ hu_in hu_rel v).1 huv_step.2.2.2 with
        ⟨v', hst', rfl⟩
      rw [hlu'] at hst'
      refine ⟨v', hru'.trans (FinSpaceTM.reachesInSpace_iff.mpr (Relation.ReflTransGen.single
        (FinSpaceTM.stepWithin_iff.mpr ⟨hu'_in,
          by simpa [sliceProjCfg_workSpace] using huv_step.2.1,
          by simpa [sliceProjCfg_workSpace] using huv_step.2.2.1, hst'⟩))), rfl⟩
  · rintro ⟨c₂', hr, rfl⟩
    rw [FinSpaceTM.reachesInSpace_iff] at hr ⊢
    induction hr with
    | refl =>
      rw [hproj_lift]
    | @tail u' v' hu'v' hst' ih =>
      have hu'_in : u'.inPos ≤ (encodeParam ea (a, k)).length :=
        (FinSpaceTM.reachesInSpace_iff.mpr hu'v').inPos_le (sliceLiftCfg_inPos_le ea a k c₁ hin)
      rw [FinSpaceTM.stepWithin_iff] at hst'
      have hproj_in := sliceProjCfg_inPos_le (ea a).length k u'
      have hproj_rel := sliceProjCfg_inv (ea a).length k u'
      have hstep := (sliceProjectTM_stepRel_iff ea a k (sliceProjCfg (ea a).length k u')
        hproj_in hproj_rel (sliceProjCfg (ea a).length k v')).2
      rw [sliceLiftCfg_sliceProjCfg (ea a).length k u'
        (by simpa [length_encodeParam] using hu'_in)] at hstep
      exact ih.trans (Relation.ReflTransGen.single (FinSpaceTM.stepWithin_iff.mpr
        ⟨hproj_in,
          by simpa [sliceProjCfg_workSpace] using hst'.2.1,
          by simpa [sliceProjCfg_workSpace] using hst'.2.2.1,
          hstep ⟨v', hst'.2.2.2, rfl⟩⟩))

/-- Slice characterization of `InParaNL`: if `L : ParamLanguage α` belongs to `InParaNL ea`, then
every fixed-parameter slice `{a : α | (a, k) ∈ L}` lies in `InNL ea`. -/
theorem InParaNL.of_fptSlice {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α}
    (hL : InParaNL ea L) (k : ℕ) :
    InNL ea {a : α | (a, k) ∈ L} := by
  rcases inParaNL_iff.mp hL with ⟨f, C, M, _, hresp, hacc⟩
  refine inNL_iff.mpr ⟨f k + C, inStackNSPACE_iff.mpr ⟨sliceProjectTM M k, fun a ↦ ?_, fun a ↦ ?_⟩⟩
  · have hle : f k + C * (Nat.log 2 ((ea a).length + 2) + 1) ≤
        (f k + C) * (Nat.log 2 ((ea a).length + 2) + 1) := by
      have hlog : 1 ≤ Nat.log 2 ((ea a).length + 2) + 1 := Nat.succ_pos _
      nlinarith
    have hresp' : M.RespectsSpace (encodeParam ea (a, k))
        ((f k + C) * (Nat.log 2 ((ea a).length + 2) + 1)) :=
      respectsSpace_mono (hresp (a, k)) hle
    rw [FinSpaceTM.respectsSpace_iff] at hresp' ⊢
    intro c₁ c₂ hr hstep
    have hrel0 : (sliceProjectTM M k).initCfg.state.1 % ((encodeBinaryNat k).length + 1) = 0 := by
      rw [FinSpaceTM.initCfg_state]
      exact Nat.mul_mod_left M.start.1 ((encodeBinaryNat k).length + 1)
    have hin0 : (sliceProjectTM M k).initCfg.inPos ≤ (ea a).length := by
      rw [FinSpaceTM.initCfg_inPos]
      exact Nat.zero_le _
    rcases (sliceProjectTM_reachesInSpace_iff ea a k _ hin0 (Or.inl hrel0)).1 hr
      with ⟨c₁', hr₁', rfl⟩
    rw [sliceLiftCfg_initCfg] at hr₁'
    have hc₁'_in : c₁'.inPos ≤ (encodeParam ea (a, k)).length :=
      hr₁'.inPos_le (by rw [FinSpaceTM.initCfg_inPos]; exact Nat.zero_le _)
    have hproj_in := sliceProjCfg_inPos_le (ea a).length k c₁'
    have hproj_rel := sliceProjCfg_inv (ea a).length k c₁'
    rcases (sliceProjectTM_stepRel_iff ea a k (sliceProjCfg (ea a).length k c₁')
      hproj_in hproj_rel c₂).1 hstep with ⟨c₂', hst', rfl⟩
    rw [sliceLiftCfg_sliceProjCfg (ea a).length k c₁'
      (by simpa [length_encodeParam] using hc₁'_in)] at hst'
    have hws := hresp' c₁' c₂' hr₁' hst'
    simpa [sliceProjCfg_workSpace] using hws
  · have hle : f k + C * (Nat.log 2 ((ea a).length + 2) + 1) ≤
        (f k + C) * (Nat.log 2 ((ea a).length + 2) + 1) := by
      have hlog : 1 ≤ Nat.log 2 ((ea a).length + 2) + 1 := Nat.succ_pos _
      nlinarith
    have hacc_eq : (a, k) ∈ L ↔
        M.AcceptsInSpace (encodeParam ea (a, k))
          ((f k + C) * (Nat.log 2 ((ea a).length + 2) + 1)) := by
      rw [hacc (a, k)]
      exact (acceptsInSpace_iff_of_respectsSpace (hresp (a, k)) hle).symm
    rw [Set.mem_ofPred_eq, hacc_eq, FinSpaceTM.acceptsInSpace_iff, FinSpaceTM.acceptsInSpace_iff]
    have hrel0 : (sliceProjectTM M k).initCfg.state.1 % ((encodeBinaryNat k).length + 1) = 0 := by
      rw [FinSpaceTM.initCfg_state]
      exact Nat.mul_mod_left M.start.1 ((encodeBinaryNat k).length + 1)
    have hin0 : (sliceProjectTM M k).initCfg.inPos ≤ (ea a).length := by
      rw [FinSpaceTM.initCfg_inPos]
      exact Nat.zero_le _
    constructor
    · rintro ⟨c', hr', ha'⟩
      refine ⟨sliceProjCfg (ea a).length k c', ?_, ?_⟩
      · refine (sliceProjectTM_reachesInSpace_iff ea a k _ hin0 (Or.inl hrel0)).2
          ⟨c', ?_, rfl⟩
        rwa [sliceLiftCfg_initCfg]
      · have hc'_in : c'.inPos ≤ (encodeParam ea (a, k)).length :=
          hr'.inPos_le (by rw [FinSpaceTM.initCfg_inPos]; exact Nat.zero_le _)
        rw [sliceProjectTM_accept,
          sliceLiftCfg_sliceProjCfg (ea a).length k c'
            (by simpa [length_encodeParam] using hc'_in)]
        exact ha'
    · rintro ⟨c, hr, ha⟩
      rcases (sliceProjectTM_reachesInSpace_iff ea a k _ hin0 (Or.inl hrel0)).1 hr
        with ⟨c', hr', rfl⟩
      rw [sliceLiftCfg_initCfg] at hr'
      have hc'_in : c'.inPos ≤ (encodeParam ea (a, k)).length :=
        hr'.inPos_le (by rw [FinSpaceTM.initCfg_inPos]; exact Nat.zero_le _)
      rw [sliceProjectTM_accept,
        sliceLiftCfg_sliceProjCfg (ea a).length k c'
          (by simpa [length_encodeParam] using hc'_in)] at ha
      exact ⟨c', hr', ha⟩

/-! ### 2. The $\mathrm{W}[1] \ne \mathrm{FPT}$ Hypothesis (`W1NeFPT`) -/

/-- The parameterized complexity separation hypothesis $\mathrm{W}[1] \ne \mathrm{FPT}$:
there exists a parameterized decision problem in $\mathrm{W}[1]$ that does not belong to
$\mathrm{FPT}$. -/
def W1NeFPT : Prop :=
  ¬ (∀ {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α),
    InW 1 ea κ L → InFPT ea κ L)

/-- Definitional unfolding of `Computability.W1NeFPT`. -/
lemma w1NeFPT_def :
    W1NeFPT =
      (¬ (∀ {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α),
        InW 1 ea κ L → InFPT ea κ L)) := by
  rfl

/-- Equivalence characterization of `Computability.W1NeFPT`. -/
@[simp, grind =]
lemma w1NeFPT_iff :
    W1NeFPT ↔
      ¬ (∀ {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α),
        InW 1 ea κ L → InFPT ea κ L) :=
  Iff.rfl

/-- Characterization of $\mathrm{W}[1] \ne \mathrm{FPT}$ via the canonical Weighted Circuit
Satisfiability family $\mathrm{WCS}[1, d]$: $\mathrm{W}[1] \ne \mathrm{FPT}$ holds if and only if
some depth bound $d \in \mathbb{N}$ has $\mathrm{WCS}[1, d] \notin \mathrm{FPT}$. -/
theorem w1NeFPT_iff_not_inFPT_wcsLanguage :
    W1NeFPT ↔
      ¬ (∀ d : ℕ, InFPT encodeWCSBounded wcsBoundedParam (wcsLanguage 1 d)) := by
  rw [w1NeFPT_iff, not_iff_not]
  constructor
  · intro h d
    exact h encodeWCSBounded wcsBoundedParam (wcsLanguage 1 d) (wcsLanguage_inW 1 d)
  · intro h α αΓ ea κ L hW
    rcases inW_iff.mp hW with ⟨d, hd⟩
    exact (h d).of_fptReducible hd

/-! ### 3. Recursively Enumerable Sets (`IsRecursivelyEnumerable`) -/

/-- A subset `S : Set α` over a `Primcodable` type `α` is recursively enumerable
(`IsRecursivelyEnumerable S`) if its membership predicate `fun x ↦ x ∈ S` is a recursively
enumerable predicate (`REPred`). -/
def IsRecursivelyEnumerable {α : Type*} [Primcodable α] (S : Set α) : Prop :=
  REPred (fun x ↦ x ∈ S)

/-- Definitional unfolding of `Computability.IsRecursivelyEnumerable`. -/
lemma isRecursivelyEnumerable_def {α : Type*} [Primcodable α] (S : Set α) :
    IsRecursivelyEnumerable S = REPred (fun x ↦ x ∈ S) := by
  rfl

/-- Equivalence characterization of `Computability.IsRecursivelyEnumerable`. -/
@[simp, grind =]
lemma isRecursivelyEnumerable_iff {α : Type*} [Primcodable α] {S : Set α} :
    IsRecursivelyEnumerable S ↔ REPred (fun x ↦ x ∈ S) :=
  Iff.rfl

/-- Every set whose membership predicate is computable (`ComputablePred`) is recursively
enumerable. -/
theorem IsRecursivelyEnumerable.of_computablePred {α : Type*} [Primcodable α] {S : Set α}
    (hS : ComputablePred (fun x ↦ x ∈ S)) : IsRecursivelyEnumerable S :=
  hS.to_re

/-- The empty set `∅ : Set α` is recursively enumerable over any `Primcodable` type `α`. -/
theorem isRecursivelyEnumerable_empty {α : Type*} [Primcodable α] :
    IsRecursivelyEnumerable (∅ : Set α) := by
  refine IsRecursivelyEnumerable.of_computablePred ?_
  have hdec : ComputablePred (fun _ : α ↦ False) :=
    Computable.computablePred (Computable.const false)
  exact hdec.of_eq fun _ ↦ by simp

/-- The universal set `Set.univ : Set α` is recursively enumerable over any `Primcodable` type
`α`. -/
theorem isRecursivelyEnumerable_univ {α : Type*} [Primcodable α] :
    IsRecursivelyEnumerable (Set.univ : Set α) := by
  refine IsRecursivelyEnumerable.of_computablePred ?_
  have hdec : ComputablePred (fun _ : α ↦ True) :=
    Computable.computablePred (Computable.const true)
  exact hdec.of_eq fun _ ↦ by simp

/-! ### 4. Concrete Positive and Negative Witnesses -/

/-- Non-vacuity positive witness: the empty parameterized language over `Bool × ℕ` belongs to
`InParaNL encodeBool`. -/
theorem inParaNL_empty_witness :
    InParaNL encodeBool (∅ : ParamLanguage Bool) :=
  InParaNL.empty encodeBool

/-- Non-vacuity positive witness: the universal parameterized language over `Bool × ℕ` belongs to
`InParaNL encodeBool`. -/
theorem inParaNL_univ_witness :
    InParaNL encodeBool (Set.univ : ParamLanguage Bool) :=
  InParaNL.univ encodeBool

/-- Concrete positive witness: the set `{n : ℕ | Even n}` of even natural numbers is recursively
enumerable, with `2` in the set and `3` outside the set. -/
theorem isRecursivelyEnumerable_evenNat_witness :
    IsRecursivelyEnumerable {n : ℕ | Even n} ∧
      2 ∈ {n : ℕ | Even n} ∧ 3 ∉ {n : ℕ | Even n} := by
  refine ⟨?_, ⟨1, rfl⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  refine IsRecursivelyEnumerable.of_computablePred ?_
  have hprim : PrimrecPred (fun n : ℕ ↦ n % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact hprim.computablePred.of_eq fun n ↦ by simp [Nat.even_iff]

/-- Concrete separation witness: over `Nat.Partrec.Code`, there exist a recursively enumerable set
(the halting set `{c : Nat.Partrec.Code | (c.eval 0).Dom}`) and a non-recursively-enumerable set
(its complement `{c : Nat.Partrec.Code | ¬ (c.eval 0).Dom}`). -/
theorem exists_isRecursivelyEnumerable_and_not :
    ∃ S T : Set Nat.Partrec.Code,
      IsRecursivelyEnumerable S ∧ ¬ IsRecursivelyEnumerable T :=
  ⟨{c | (c.eval 0).Dom}, {c | ¬ (c.eval 0).Dom},
    ComputablePred.halting_problem_re 0,
    ComputablePred.halting_problem_not_re 0⟩

end Computability
