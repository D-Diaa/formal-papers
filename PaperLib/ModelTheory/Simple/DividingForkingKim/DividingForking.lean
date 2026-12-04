module

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.Classification.Forking

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.GroupAction.FiniteSupportPerm

/-!
# Dividing, Forking, and the Tree Property (`TP`, `TP₁`, `TP₂`)

Foundational theory of the finite and theory-level tree properties (`TP`, `TP₁`, `TP₂`),
model transfer via compactness, dividing chains, and simple formulas/theories built directly on
the dividing, forking, and strong homogeneity API from
`PaperLib.ModelTheory.Classification.{Basic,Forking}` under standard Lean axioms.

## Main declarations

- **Dividing, forking, and `k`-inconsistency**:
  `PaperLib.ModelTheory.TypesNIPSimple.FormulaDivides`,
  `PaperLib.ModelTheory.TypesNIPSimple.FormulaForks`,
  `PaperLib.ModelTheory.TypesNIPSimple.isKInconsistentIn_congr`,
  `PaperLib.ModelTheory.TypesNIPSimple.isKInconsistentIn_comp_inj`.
- **Tree property, `TP₁`, `TP₂`, dividing chains, simplicity**:
  `PaperLib.ModelTheory.TypesNIPSimple.HasTreePropertyWitness`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTreePropertyAt`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTreeProperty`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsSimpleFormula`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsSimpleTheory`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTP1Witness`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTP1`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTP2Witness`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasTP2`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasDividingChainOver`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasDividingChain`.
- **Non-vacuity and separation witnesses**:
  `PaperLib.ModelTheory.TypesNIPSimple.exists_hasTP2_not_isSimpleTheory`,
  `PaperLib.ModelTheory.TypesNIPSimple.isStronglyHomogeneous_empty_int`,
  `PaperLib.ModelTheory.TypesNIPSimple.hasDividingChainOver_empty_int_eq`,
  `PaperLib.ModelTheory.TypesNIPSimple.hasDividingChain_empty_int_eq`,
  `PaperLib.ModelTheory.TypesNIPSimple.not_hasDividingChain_empty_int_refl`,
  `PaperLib.ModelTheory.TypesNIPSimple.exists_isStronglyHomogeneous_hasDividingChain`.
-/

public section

universe u v u₁ u₂ w

namespace PaperLib.ModelTheory.TypesNIPSimple

open FirstOrder FirstOrder.Language

/-! ### 1. Dividing, Forking, and `k`-Inconsistency Invariance -/

section DividingAndForking

/-- `FormulaDivides φ M A b` holds when `φ(x; b)` divides over `A` in `M` (transparent alias for
`FirstOrder.Language.Formula.DividesOver`). -/
abbrev FormulaDivides := @FirstOrder.Language.Formula.DividesOver

/-- `FormulaForks ψ A` holds when the `L[[M]]`-formula `ψ` forks over `A` in `M` (transparent
alias for `FirstOrder.Language.Formula.ForksOver`). -/
abbrev FormulaForks := @FirstOrder.Language.Formula.ForksOver

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Semantic equivalence of formulas preserves `Formula.IsKInconsistentIn`. -/
theorem isKInconsistentIn_congr {M : Type w} [L.Structure M] {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) {k : ℕ} {b : ℕ → β → M} :
    φ.IsKInconsistentIn M k b ↔ ψ.IsKInconsistentIn M k b := by
  simp only [Formula.isKInconsistentIn_iff]
  exact forall₂_congr fun _ _ ↦ not_congr (exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ h _)

/-- `k`-inconsistency is preserved by passing to any injective reindexing of the sequence. -/
theorem isKInconsistentIn_comp_inj {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)} {k : ℕ}
    {b : ℕ → β → M} (hb : φ.IsKInconsistentIn M k b) {e : ℕ → ℕ} (he : Function.Injective e) :
    φ.IsKInconsistentIn M k (b ∘ e) := by
  classical
  intro J hJ ⟨a, ha⟩
  refine hb (J.image e) (by rw [Finset.card_image_of_injective J he, hJ]) ⟨a, fun j hj ↦ ?_⟩
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  exact ha i hi

end DividingAndForking


/-! ### 2. Tree Property, `TP₁`, `TP₂`, Dividing Chains, and Simple Theories -/

section TreePropertyAndSimplicity

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Finite `k`-inconsistent tree witness of height `h` and branching `m` for `φ(x; y)` in `M`:
each node `(r, s)` (`r : Fin h`, `s : Fin r.val → Fin m`) indexes `m` sibling parameter
tuples `b r s j` (`j : Fin m`) that are `k`-inconsistent across siblings while every branch
`η : Fin h → Fin m` is realized by some `a : α → M`. -/
def HasTreePropertyWitness (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    (k h m : ℕ) : Prop :=
  ∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
    (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
      φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
    ∀ (r : Fin h) (s : Fin r.val → Fin m) (J : Finset (Fin m)),
      J.card = k → ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r s j))

/-- Definitional equality for `HasTreePropertyWitness`. -/
theorem hasTreePropertyWitness_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    (k h m : ℕ) : HasTreePropertyWitness M φ k h m =
    (∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
        φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
      ∀ (r : Fin h) (s : Fin r.val → Fin m) (J : Finset (Fin m)),
        J.card = k → ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r s j))) := by rfl

/-- Unfolding equivalence for `HasTreePropertyWitness`. -/
@[grind =] theorem hasTreePropertyWitness_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h m : ℕ} : HasTreePropertyWitness M φ k h m ↔
    ∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
        φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
      ∀ (r : Fin h) (s : Fin r.val → Fin m) (J : Finset (Fin m)),
        J.card = k → ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r s j)) := by rfl

/-- Semantic equivalence preserves `HasTreePropertyWitness`. -/
theorem hasTreePropertyWitness_congr {M : Type w} [L.Structure M] {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) {k h₀ m : ℕ} :
    HasTreePropertyWitness M φ k h₀ m ↔ HasTreePropertyWitness M ψ k h₀ m := by
  simp only [hasTreePropertyWitness_iff]
  refine exists_congr fun b ↦ and_congr ?_ ?_
  · exact forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦ h _
  · exact forall₃_congr fun _ _ _ ↦ imp_congr_right fun _ ↦
      not_congr (exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ h _)

/-- Monotonicity of `HasTreePropertyWitness` in the inconsistency threshold `k`. -/
theorem HasTreePropertyWitness.mono_k {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k₁ k₂ h m : ℕ} (hk : k₁ ≤ k₂) (hw : HasTreePropertyWitness M φ k₁ h m) :
    HasTreePropertyWitness M φ k₂ h m := by
  classical
  rcases hw with ⟨b, hbr, hinc⟩
  refine ⟨b, hbr, fun r s J hJ ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq (hJ ▸ hk)
  exact hinc r s J' hJ'card ⟨a, fun j hj ↦ ha j (hJ'sub hj)⟩

/-- Monotonicity of `HasTreePropertyWitness` downward in height `h`. -/
theorem HasTreePropertyWitness.mono_height {M : Type w} [L.Structure M] [Nonempty M]
    {φ : L.Formula (α ⊕ β)} {k h₁ h₂ m : ℕ} (hh : h₁ ≤ h₂)
    (hw : HasTreePropertyWitness M φ k h₂ m) : HasTreePropertyWitness M φ k h₁ m := by
  rcases hw with ⟨b, hbr, hinc⟩
  let liftR : Fin h₁ → Fin h₂ := Fin.castLE hh
  refine ⟨fun r s ↦ b (liftR r) s, fun η ↦ ?_, fun r s ↦ hinc (liftR r) s⟩
  rcases Nat.eq_zero_or_pos h₁ with rfl | hh₁
  · exact ⟨fun _ ↦ Classical.arbitrary M, fun r ↦ r.elim0⟩
  · let z0 : Fin m := η ⟨0, hh₁⟩
    let η' : Fin h₂ → Fin m := fun r ↦ if hr : r.val < h₁ then η ⟨r.val, hr⟩ else z0
    obtain ⟨a, ha⟩ := hbr η'
    refine ⟨a, fun r ↦ ?_⟩
    have hηr : η' (liftR r) = η r := by simp [η', liftR, r.isLt]
    have hpref : (fun i : Fin (liftR r).val ↦ η' ⟨i.val, i.isLt.trans (liftR r).isLt⟩) =
        fun i : Fin r.val ↦ η ⟨i.val, i.isLt.trans r.isLt⟩ := by
      ext i
      have hi : i.val < h₁ := i.isLt.trans r.isLt
      simp [η', hi]
    simpa [hηr, hpref] using ha (liftR r)

/-- Monotonicity of `HasTreePropertyWitness` downward in branching factor `m`. -/
theorem HasTreePropertyWitness.mono_branch {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k h m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hw : HasTreePropertyWitness M φ k h m₂) :
    HasTreePropertyWitness M φ k h m₁ := by
  classical
  rcases hw with ⟨b, hbr, hinc⟩
  let e : Fin m₁ ↪ Fin m₂ := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  refine ⟨fun r s j ↦ b r (fun i ↦ e (s i)) (e j), fun η ↦ ?_, fun r s J hJ ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hbr (fun r ↦ e (η r))
    exact ⟨a, fun r ↦ ha r⟩
  · refine hinc r (fun i ↦ e (s i)) (J.map e) (by rw [Finset.card_map, hJ]) ⟨a, fun j hj ↦ ?_⟩
    rcases Finset.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
    exact ha j₀ hj₀

private lemma realize_subst_con {L : Language.{u, v}} {γ C : Type*} {K : Type*}
    {sK : L.Structure K} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (ψ : L.Formula γ) (f : γ → C) :
    K ⊨ ((L.lhomWithConstants C).onFormula ψ).subst (fun z ↦ (L.con (f z)).term) ↔
      @Formula.Realize L K sK γ ψ (fun z ↦ (L.con (f z) : K)) := by
  let _ : L.Structure K := sK
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
    LHom.realize_onBoundedFormula]
  exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψ v default) (funext fun _ ↦ by simp))

private lemma realize_tree_incSent {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    [DecidableEq α] [DecidableEq β] {ι : Type*}
    {K : Type*} {sK : L.Structure K} [Nonempty K] (φ : L.Formula (α ⊕ β))
    (sα : Finset α) (resMap : φ.freeVarFinset → ↥sα ⊕ β)
    (hresMap : ∀ z : φ.freeVarFinset,
      (∀ x, z.1 = Sum.inl x → ∃ hx : x ∈ sα, resMap z = Sum.inl ⟨x, hx⟩) ∧
      (∀ y, z.1 = Sum.inr y → resMap z = Sum.inr y))
    {C : Type*} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (bFun : ι → β → C) (J : Finset ι) :
    K ⊨ ∼((Formula.iInf fun j : J ↦ ((L.lhomWithConstants C).onFormula
        (φ.restrictFreeVar resMap)).subst
        (Sum.elim (Term.var ∘ Sum.inr) fun y ↦ (L.con (bFun j.1 y)).term)).iExs ↥sα) ↔
      ¬ ∃ a : α → K, ∀ j ∈ J,
        @Formula.Realize L K sK _ φ (Sum.elim a (fun y ↦ (L.con (bFun j y) : K))) := by
  let _ : L.Structure K := sK
  let φ_res : L.Formula (↥sα ⊕ β) := φ.restrictFreeVar resMap
  have hres₁ : ∀ (a₀ : ↥sα → K) (b₀ : β → K),
      φ_res.Realize (Sum.elim a₀ b₀) ↔
        φ.Realize (Sum.elim (fun x ↦ if hx : x ∈ sα then a₀ ⟨x, hx⟩ else Classical.arbitrary K)
          b₀) := fun a₀ b₀ ↦ by
    refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := resMap) _ fun z ↦ ?_
    cases hz : z.1 with
    | inl x =>
      obtain ⟨hx, hzx⟩ := (hresMap z).1 x hz
      rw [hzx]; simp [hx]
    | inr y =>
      rw [(hresMap z).2 y hz]; rfl
  have hres₂ : ∀ (a : α → K) (b₀ : β → K),
      φ_res.Realize (Sum.elim (fun x : ↥sα ↦ a x.1) b₀) ↔ φ.Realize (Sum.elim a b₀) :=
    fun a b₀ ↦ by
      refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := resMap) _ fun z ↦ ?_
      cases hz : z.1 with
      | inl x =>
        obtain ⟨_, hzx⟩ := (hresMap z).1 x hz
        rw [hzx]; rfl
      | inr y =>
        rw [(hresMap z).2 y hz]; rfl
  have hterm : ∀ (a₀ : ↥sα → K) (j : ι),
      (fun a ↦ Term.realize (Sum.elim (default : Empty → K) a₀)
        (Sum.elim (Term.var ∘ Sum.inr) (fun y ↦ (L.con (bFun j y)).term) a)) =
      Sum.elim a₀ (fun y ↦ (L.con (bFun j y) : K)) := fun a₀ j ↦ by
    ext (x | y) <;> simp
  rw [Sentence.Realize, Formula.realize_not, Formula.realize_iExs]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a₀, ha₀⟩
    refine ⟨fun x ↦ if hx : x ∈ sα then a₀ ⟨x, hx⟩ else Classical.arbitrary K, fun j hj ↦ ?_⟩
    rw [← hres₁ a₀]
    have hj' := (Formula.realize_iInf.mp ha₀) ⟨j, hj⟩
    simp only [Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
      LHom.realize_onBoundedFormula, hterm] at hj'
    exact hj'
  · rintro ⟨a, ha⟩
    refine ⟨fun x : ↥sα ↦ a x.1, Formula.realize_iInf.mpr fun ⟨j, hj⟩ ↦ ?_⟩
    simp only [Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
      LHom.realize_onBoundedFormula, hterm]
    exact (hres₂ a (fun y ↦ (L.con (bFun j y) : K))).mpr (ha j hj)

/-- Model transfer for `HasTreePropertyWitness`: any finite tree witness in a nonempty model
`M : Type w` of `T` transfers to a model `N` in the canonical Löwenheim–Skolem universe
`Type (max u v u₁ u₂)`. -/
theorem HasTreePropertyWitness.transfer {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k h m : ℕ}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hw : HasTreePropertyWitness M φ k h m) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
      HasTreePropertyWitness N φ k h m := by
  classical
  rcases hw with ⟨b, hbr, hinc⟩
  choose aBr haBr using hbr
  let sα : Finset α := φ.freeVarFinset.biUnion fun z ↦ match z with
    | Sum.inl x => {x}
    | Sum.inr _ => ∅
  have mem_sα {x : α} (hx : Sum.inl x ∈ φ.freeVarFinset) : x ∈ sα :=
    Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩
  let resMap : φ.freeVarFinset → ↥sα ⊕ β := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl x, hx => Sum.inl ⟨x, mem_sα hx⟩
    | Sum.inr y, _ => Sum.inr y
  have hresMap : ∀ z : φ.freeVarFinset,
      (∀ x, z.1 = Sum.inl x → ∃ hx : x ∈ sα, resMap z = Sum.inl ⟨x, hx⟩) ∧
      (∀ y, z.1 = Sum.inr y → resMap z = Sum.inr y) := fun ⟨z, hz⟩ ↦ by
    cases z with
    | inl x =>
      exact ⟨fun x' hx' ↦ by cases Sum.inl.inj hx'; exact ⟨mem_sα hz, rfl⟩,
        fun _ hy ↦ absurd hy (by simp)⟩
    | inr y =>
      exact ⟨fun _ hx ↦ absurd hx (by simp),
        fun y' hy' ↦ by cases Sum.inr.inj hy'; rfl⟩
  let φ_res : L.Formula (↥sα ⊕ β) := φ.restrictFreeVar resMap
  let Const : Type (max u₁ u₂) :=
    (Σ r : Fin h, (Fin r.val → Fin m) × Fin m × β) ⊕ ((Fin h → Fin m) × α)
  let bC : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → Const :=
    fun r s j y ↦ Sum.inl ⟨r, s, j, y⟩
  let aC : (Fin h → Fin m) → α → Const := fun η x ↦ Sum.inr (η, x)
  let brSent : (Fin h → Fin m) × Fin h → L[[Const]].Sentence := fun ⟨η, r⟩ ↦
    ((L.lhomWithConstants Const).onFormula φ).subst (fun z ↦
      (L.con (Sum.elim (aC η) (bC r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)) z)).term)
  let IncIdx := Σ r : Fin h, (Fin r.val → Fin m) × {J : Finset (Fin m) // J.card = k}
  let incSent : IncIdx → L[[Const]].Sentence := fun ⟨r, s, J⟩ ↦
    ∼((Formula.iInf fun j : J.1 ↦ ((L.lhomWithConstants Const).onFormula φ_res).subst
      (Sum.elim (Term.var ∘ Sum.inr) fun y ↦ (L.con (bC r s j.1 y)).term)).iExs ↥sα)
  let valConst : Const → M := fun c ↦ match c with
    | Sum.inl ⟨r, s, j, y⟩ => b r s j y
    | Sum.inr (η, x) => aBr η x
  let _ : (constantsOn Const).Structure M := constantsOn.structure valConst
  let T' : L[[Const]].Theory :=
    (L.lhomWithConstants Const).onTheory T ∪ Set.range brSent ∪ Set.range incSent
  have hM' : M ⊨ T' := (((LHom.onTheory_model _ T).mpr inferInstance).union (by
    rw [Theory.model_iff]; rintro _ ⟨⟨η, r⟩, rfl⟩
    rw [realize_subst_con φ]
    exact Eq.mpr (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)) (haBr η r))).union (by
    rw [Theory.model_iff]; rintro _ ⟨⟨r, s, ⟨J, hJ⟩⟩, rfl⟩
    exact (realize_tree_incSent φ sα resMap hresMap (bC r s) J).mpr (hinc r s J hJ))
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := T') M
  let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type (max u v u₁ u₂)) ⊨ T :=
    (LHom.onTheory_model _ T).mp
      (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range brSent :=
    N.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range incSent :=
    N.is_model.mono Set.subset_union_right
  refine ⟨N, inferInstance, inferInstance, hTN, fun r s j y ↦ (L.con (bC r s j y) : N),
    fun η ↦ ⟨fun x ↦ (L.con (aC η x) : N), fun r ↦ ?_⟩, fun r s J hJ ↦ ?_⟩
  · have hs := Theory.realize_sentence_of_mem (M := N) (Set.range brSent) ⟨(η, r), rfl⟩
    rw [realize_subst_con φ] at hs
    exact Eq.mpr (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)) hs
  · exact (realize_tree_incSent φ sα resMap hresMap (bC r s) J).mp
      (Theory.realize_sentence_of_mem (M := N) (Set.range incSent) ⟨⟨r, s, ⟨J, hJ⟩⟩, rfl⟩)

/-- Theory-level `k`-tree property: `2 ≤ k` and for all `h, m : ℕ` there exists a nonempty model
of `T` in the canonical Löwenheim–Skolem universe admitting a `HasTreePropertyWitness`. -/
def HasTreePropertyAt (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
    (_ : M ⊨ T), HasTreePropertyWitness M φ k h m

/-- Definitional equality for `HasTreePropertyAt`. -/
theorem hasTreePropertyAt_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) :
    HasTreePropertyAt T φ k = (2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂))
      (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), HasTreePropertyWitness M φ k h m) := by
  rfl

/-- Unfolding equivalence for `HasTreePropertyAt`. -/
@[grind =] theorem hasTreePropertyAt_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k : ℕ} :
    HasTreePropertyAt T φ k ↔ 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂))
      (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), HasTreePropertyWitness M φ k h m := by
  rfl

/-- Universe-polymorphic introduction of `HasTreePropertyAt` from witnesses in arbitrary nonempty
models of `T`. -/
theorem HasTreePropertyAt.of_model {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k : ℕ} (hk : 2 ≤ k)
    (hw : ∀ h m : ℕ, ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      HasTreePropertyWitness M φ k h m) : HasTreePropertyAt T φ k := by
  refine ⟨hk, fun h m ↦ ?_⟩
  obtain ⟨M, hStr, hNe, hMod, hM⟩ := hw h m
  let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
  exact hM.transfer

/-- A formula `φ(x; y)` has the tree property (`TP`) relative to `T` if it has `HasTreePropertyAt`
for some `k ≥ 2`. -/
def HasTreeProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ k : ℕ, HasTreePropertyAt T φ k

/-- Definitional equality for `HasTreeProperty`. -/
theorem hasTreeProperty_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    HasTreeProperty T φ = (∃ k : ℕ, HasTreePropertyAt T φ k) := by rfl

/-- Unfolding equivalence for `HasTreeProperty`. -/
@[grind =] theorem hasTreeProperty_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    HasTreeProperty T φ ↔ ∃ k : ℕ, HasTreePropertyAt T φ k := by rfl

/-- Universe-polymorphic introduction of `HasTreeProperty` from a fixed `k ≥ 2`. -/
theorem HasTreeProperty.of_model {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k : ℕ} (hk : 2 ≤ k)
    (hw : ∀ h m : ℕ, ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      HasTreePropertyWitness M φ k h m) : HasTreeProperty T φ :=
  ⟨k, HasTreePropertyAt.of_model hk hw⟩

/-- A formula `φ(x; y)` is simple relative to `T` if it does not have the tree property. -/
def IsSimpleFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ HasTreeProperty T φ

/-- Definitional equality for `IsSimpleFormula`. -/
theorem isSimpleFormula_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    IsSimpleFormula T φ = ¬ HasTreeProperty T φ := by rfl

/-- Unfolding equivalence for `IsSimpleFormula`. -/
@[simp, grind =] theorem isSimpleFormula_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    IsSimpleFormula T φ ↔ ¬ HasTreeProperty T φ := by rfl

/-- Semantic equivalence across nonempty models of `T` preserves `IsSimpleFormula`. -/
theorem isSimpleFormula_congr {T : L.Theory} {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T] (v : α ⊕ β → M),
      φ.Realize v ↔ ψ.Realize v) : IsSimpleFormula T φ ↔ IsSimpleFormula T ψ := by
  refine not_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ exists_congr fun M ↦ exists_congr fun hStr ↦ ?_)
  let _ : L.Structure M := hStr
  refine exists_congr fun hNe ↦ exists_congr fun hMod ↦ ?_
  have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
  exact hasTreePropertyWitness_congr (h M)

/-- A first-order theory `T` is simple if every partitioned formula in finite variable tuples is
simple relative to `T`. -/
def IsSimpleTheory (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), IsSimpleFormula T φ

/-- Definitional equality for `IsSimpleTheory`. -/
theorem isSimpleTheory_def (T : L.Theory) :
    IsSimpleTheory T = ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), IsSimpleFormula T φ := by rfl

/-- Unfolding equivalence for `IsSimpleTheory`. -/
@[grind =] theorem isSimpleTheory_iff {T : L.Theory} :
    IsSimpleTheory T ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), IsSimpleFormula T φ := by rfl

/-- Finite `TP₁` witness of height `h`, branching `m`, and inconsistency `k`: branches are
consistent and every `k` pairwise incomparable nodes are inconsistent. -/
def HasTP1Witness (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h m : ℕ) : Prop :=
  ∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
    (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
      φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
    ∀ J : Finset (Σ r : Fin h, Fin (r.val + 1) → Fin m), J.card = k →
      (∀ u₁ ∈ J, ∀ u₂ ∈ J, u₁ ≠ u₂ → ¬ ∃ hle : u₁.1.val ≤ u₂.1.val,
        ∀ i : Fin (u₁.1.val + 1),
          u₁.2 i = u₂.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩) →
      ¬ ∃ a : α → M, ∀ u ∈ J,
        φ.Realize (Sum.elim a (b u.1 (fun i ↦ u.2 i.castSucc) (u.2 (Fin.last u.1.val))))

/-- Definitional equality for `HasTP1Witness`. -/
theorem hasTP1Witness_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h m : ℕ) :
    HasTP1Witness M φ k h m = (∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
        φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
      ∀ J : Finset (Σ r : Fin h, Fin (r.val + 1) → Fin m), J.card = k →
        (∀ u₁ ∈ J, ∀ u₂ ∈ J, u₁ ≠ u₂ → ¬ ∃ hle : u₁.1.val ≤ u₂.1.val,
          ∀ i : Fin (u₁.1.val + 1),
            u₁.2 i = u₂.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩) →
        ¬ ∃ a : α → M, ∀ u ∈ J,
          φ.Realize (Sum.elim a (b u.1 (fun i ↦ u.2 i.castSucc) (u.2 (Fin.last u.1.val))))) := by
  rfl

/-- Unfolding equivalence for `HasTP1Witness`. -/
@[grind =] theorem hasTP1Witness_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h m : ℕ} : HasTP1Witness M φ k h m ↔
    ∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h,
        φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
      ∀ J : Finset (Σ r : Fin h, Fin (r.val + 1) → Fin m), J.card = k →
        (∀ u₁ ∈ J, ∀ u₂ ∈ J, u₁ ≠ u₂ → ¬ ∃ hle : u₁.1.val ≤ u₂.1.val,
          ∀ i : Fin (u₁.1.val + 1),
            u₁.2 i = u₂.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩) →
        ¬ ∃ a : α → M, ∀ u ∈ J,
          φ.Realize (Sum.elim a (b u.1 (fun i ↦ u.2 i.castSucc) (u.2 (Fin.last u.1.val)))) := by
  rfl

/-- Every `TP₁` witness yields a `HasTreePropertyWitness` of the same parameters. -/
theorem HasTP1Witness.hasTreePropertyWitness {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h m : ℕ} (hw : HasTP1Witness M φ k h m) :
    HasTreePropertyWitness M φ k h m := by
  classical
  rcases hw with ⟨b, hbr, hinc⟩
  refine ⟨b, hbr, fun r s J hJ ⟨a, ha⟩ ↦ ?_⟩
  let snocFin (j : Fin m) : Fin (r.val + 1) → Fin m := Fin.snoc (α := fun _ ↦ Fin m) s j
  let emb : Fin m ↪ Σ r' : Fin h, Fin (r'.val + 1) → Fin m :=
    ⟨fun j ↦ ⟨r, snocFin j⟩, fun j₁ j₂ heq ↦ by
      have hsnoc : snocFin j₁ = snocFin j₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
      simpa [snocFin] using congrFun hsnoc (Fin.last r.val)⟩
  refine hinc (J.map emb) (by rw [Finset.card_map, hJ]) (fun u₁ hu₁ u₂ hu₂ hne hcomp ↦ ?_)
    ⟨a, fun u hu ↦ ?_⟩
  · rcases Finset.mem_map.mp hu₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨j₂, _, rfl⟩
    rcases hcomp with ⟨_, heq⟩
    have hj := heq (Fin.last r.val)
    dsimp only [emb] at hj
    change snocFin j₁ (Fin.last r.val) = snocFin j₂ (Fin.last r.val) at hj
    simp only [snocFin, Fin.snoc_last] at hj
    exact hne (congrArg emb hj)
  · rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
    have hpre : (fun i : Fin r.val ↦ snocFin j i.castSucc) = s := by
      ext i; simp [snocFin]
    have hlast : snocFin j (Fin.last r.val) = j := by simp [snocFin]
    change φ.Realize (Sum.elim a
      (b r (fun i : Fin r.val ↦ snocFin j i.castSucc) (snocFin j (Fin.last r.val))))
    rw [hpre, hlast]
    exact ha j hj

/-- Tree property of the first kind (`TP₁`) relative to `T`. -/
def HasTP1 (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
    (_ : M ⊨ T), HasTP1Witness M φ k h m

/-- Definitional equality for `HasTP1`. -/
theorem hasTP1_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    HasTP1 T φ = (∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂))
      (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), HasTP1Witness M φ k h m) := by rfl

/-- Unfolding equivalence for `HasTP1`. -/
@[grind =] theorem hasTP1_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} : HasTP1 T φ ↔
    ∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M)
      (_ : Nonempty M) (_ : M ⊨ T), HasTP1Witness M φ k h m := by rfl

/-- `TP₁` implies the tree property (`TP`). -/
theorem HasTP1.hasTreeProperty {T : L.Theory} {φ : L.Formula (α ⊕ β)} (h : HasTP1 T φ) :
    HasTreeProperty T φ := by
  rcases h with ⟨k, hk, hw⟩
  exact ⟨k, hk, fun h₀ m ↦ let ⟨M, hS, hN, hM, h1⟩ := hw h₀ m
    ⟨M, hS, hN, hM, h1.hasTreePropertyWitness⟩⟩

/-- Finite `TP₂` array witness of `h` rows and `m` columns with `k`-inconsistent rows:
every selector path `η : Fin h → Fin m` is consistent, while every row is `k`-inconsistent. -/
def HasTP2Witness (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h m : ℕ) : Prop :=
  ∃ b : Fin h → Fin m → β → M,
    (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h, φ.Realize (Sum.elim a (b r (η r)))) ∧
    ∀ (r : Fin h) (J : Finset (Fin m)), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r j))

/-- Definitional equality for `HasTP2Witness`. -/
theorem hasTP2Witness_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h m : ℕ) :
    HasTP2Witness M φ k h m = (∃ b : Fin h → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h, φ.Realize (Sum.elim a (b r (η r)))) ∧
      ∀ (r : Fin h) (J : Finset (Fin m)), J.card = k →
        ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r j))) := by rfl

/-- Unfolding equivalence for `HasTP2Witness`. -/
@[grind =] theorem hasTP2Witness_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h m : ℕ} : HasTP2Witness M φ k h m ↔
    ∃ b : Fin h → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a : α → M, ∀ r : Fin h, φ.Realize (Sum.elim a (b r (η r)))) ∧
      ∀ (r : Fin h) (J : Finset (Fin m)), J.card = k →
        ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r j)) := by rfl

/-- Every `TP₂` array witness produces a `HasTreePropertyWitness` of the same parameters. -/
theorem HasTP2Witness.hasTreePropertyWitness {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h m : ℕ} (hw : HasTP2Witness M φ k h m) :
    HasTreePropertyWitness M φ k h m := by
  rcases hw with ⟨b, hpath, hrow⟩
  exact ⟨fun r _ j ↦ b r j, hpath, fun r _ ↦ hrow r⟩

/-- Tree property of the second kind (`TP₂`) relative to `T`. -/
def HasTP2 (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
    (_ : M ⊨ T), HasTP2Witness M φ k h m

/-- Definitional equality for `HasTP2`. -/
theorem hasTP2_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    HasTP2 T φ = (∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂))
      (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), HasTP2Witness M φ k h m) := by rfl

/-- Unfolding equivalence for `HasTP2`. -/
@[grind =] theorem hasTP2_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} : HasTP2 T φ ↔
    ∃ k : ℕ, 2 ≤ k ∧ ∀ h m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M)
      (_ : Nonempty M) (_ : M ⊨ T), HasTP2Witness M φ k h m := by rfl

/-- `TP₂` implies the tree property (`TP`). -/
theorem HasTP2.hasTreeProperty {T : L.Theory} {φ : L.Formula (α ⊕ β)} (h : HasTP2 T φ) :
    HasTreeProperty T φ := by
  rcases h with ⟨k, hk, hw⟩
  exact ⟨k, hk, fun h₀ m ↦ let ⟨M, hS, hN, hM, h2⟩ := hw h₀ m
    ⟨M, hS, hN, hM, h2.hasTreePropertyWitness⟩⟩

section TP2Witness

private def tp2Graph : SimpleGraph ((ℕ → ℕ) ⊕ (ℕ × ℕ)) where
  Adj u v := match u, v with
    | Sum.inl f, Sum.inr (i, j) => f i = j
    | Sum.inr (i, j), Sum.inl f => f i = j
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Non-vacuity witness for `HasTP2` (and hence `¬ IsSimpleTheory`): the bipartite graph
encoding function evaluation on `(ℕ → ℕ) ⊕ (ℕ × ℕ)` has `TP₂` via the adjacency formula. -/
theorem exists_hasTP2_not_isSimpleTheory :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (φ : L.Formula (Fin 1 ⊕ Fin 1)),
      T.IsSatisfiable ∧ HasTP2 T φ ∧ ¬ IsSimpleTheory T := by
  let _ : Language.graph.Structure ((ℕ → ℕ) ⊕ (ℕ × ℕ)) := tp2Graph.structure
  let φ : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
    Relations.boundedFormula₂ Language.adj
      (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0)))
  have hreal : ∀ (a b : Fin 1 → (ℕ → ℕ) ⊕ (ℕ × ℕ)),
      φ.Realize (Sum.elim a b) ↔ tp2Graph.Adj (a 0) (b 0) := fun _ _ ↦ Iff.rfl
  let T := Language.graph.completeTheory ((ℕ → ℕ) ⊕ (ℕ × ℕ))
  have htp2 : HasTP2 T φ := by
    refine ⟨2, le_rfl, fun h m ↦ ⟨(ℕ → ℕ) ⊕ (ℕ × ℕ), tp2Graph.structure, ⟨Sum.inr (0, 0)⟩,
      inferInstance, fun r j _ ↦ Sum.inr (r.val, j.val), fun η ↦ ?_, fun r J hJ ⟨a, ha⟩ ↦ ?_⟩⟩
    · refine ⟨fun _ ↦ Sum.inl fun i ↦ if hi : i < h then (η ⟨i, hi⟩).val else 0, fun r ↦ ?_⟩
      rw [hreal]; simp [tp2Graph, r.isLt]
    · rcases Finset.card_eq_two.mp hJ with ⟨j₁, j₂, hne, rfl⟩
      have h1 := (hreal a _).mp (ha j₁ (by simp))
      have h2 := (hreal a _).mp (ha j₂ (by simp))
      cases h0 : a 0 with
      | inr p => simp [tp2Graph, h0] at h1
      | inl f =>
        simp only [tp2Graph, h0] at h1 h2
        exact hne (Fin.ext (h1.symm.trans h2))
  exact ⟨Language.graph, T, φ,
    ⟨Theory.ModelType.of T ((ℕ → ℕ) ⊕ (ℕ × ℕ))⟩, htp2,
    fun hsimp ↦ hsimp 1 1 φ htp2.hasTreeProperty⟩

end TP2Witness

/-- A `k`-dividing chain for `φ` over `A : Set M` of length `h` in `M`: a tuple `a` realizing
`φ(a; b_r)` for all `r < h` such that each `(φ, b_r)` `k`-divides over `A ∪ ⋃_{i < r} b_i`. -/
def HasDividingChainOver (M : Type w) [L.Structure M] (A : Set M) (φ : L.Formula (α ⊕ β))
    (k h : ℕ) : Prop :=
  2 ≤ k ∧ ∃ (a : α → M) (b : Fin h → β → M),
    (∀ r : Fin h, φ.Realize (Sum.elim a (b r))) ∧
    ∀ r : Fin h, φ.KDividesOver M
      (A ∪ {m : M | ∃ i : Fin r.val, ∃ y : β, b ⟨i.val, i.isLt.trans r.isLt⟩ y = m}) k (b r)

/-- Definitional equality for `HasDividingChainOver`. -/
theorem hasDividingChainOver_def (M : Type w) [L.Structure M] (A : Set M)
    (φ : L.Formula (α ⊕ β)) (k h : ℕ) : HasDividingChainOver M A φ k h =
    (2 ≤ k ∧ ∃ (a : α → M) (b : Fin h → β → M),
      (∀ r : Fin h, φ.Realize (Sum.elim a (b r))) ∧
      ∀ r : Fin h, φ.KDividesOver M
        (A ∪ {m : M | ∃ i : Fin r.val, ∃ y : β,
          b ⟨i.val, i.isLt.trans r.isLt⟩ y = m}) k (b r)) := by rfl

/-- Unfolding equivalence for `HasDividingChainOver`. -/
@[grind =] theorem hasDividingChainOver_iff {M : Type w} [L.Structure M] {A : Set M}
    {φ : L.Formula (α ⊕ β)} {k h : ℕ} : HasDividingChainOver M A φ k h ↔
    2 ≤ k ∧ ∃ (a : α → M) (b : Fin h → β → M),
      (∀ r : Fin h, φ.Realize (Sum.elim a (b r))) ∧
      ∀ r : Fin h, φ.KDividesOver M
        (A ∪ {m : M | ∃ i : Fin r.val, ∃ y : β,
          b ⟨i.val, i.isLt.trans r.isLt⟩ y = m}) k (b r) := by rfl

/-- A `k`-dividing chain for `φ` of length `h` over `∅` in `M`. -/
def HasDividingChain (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h : ℕ) : Prop :=
  HasDividingChainOver M ∅ φ k h

/-- Definitional equality for `HasDividingChain`. -/
theorem hasDividingChain_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k h : ℕ) :
    HasDividingChain M φ k h = HasDividingChainOver M ∅ φ k h := by rfl

/-- Unfolding equivalence for `HasDividingChain`. -/
@[simp, grind =] theorem hasDividingChain_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h : ℕ} :
    HasDividingChain M φ k h ↔ HasDividingChainOver M ∅ φ k h := by rfl

section DividingChainWitnesses

attribute [local instance] Language.emptyStructure

/-- Every structure in `Language.empty` is strongly `ℵ₀`-homogeneous: any partial elementary map
on a finite subset is injective and therefore extends to a bijection of the domain. -/
theorem isStronglyHomogeneous_empty (M : Type w) [Language.empty.Structure M] :
    Language.empty.IsStronglyHomogeneous M Cardinal.aleph0 := by
  intro D hD f hf
  have : Finite D := Cardinal.lt_aleph0_iff_finite.mp hD
  let incEmb : D ↪ M := ⟨Subtype.val, Subtype.val_injective⟩
  let fEmb : D ↪ M := ⟨f, hf.injective⟩
  obtain ⟨τ, _, hτ⟩ := Equiv.Perm.exists_compl_fixedBy_subset_apply_eq incEmb fEmb
  exact ⟨{ toEquiv := τ, map_fun' := fun g ↦ Empty.elim g, map_rel' := fun r ↦ Empty.elim r }, hτ⟩

/-- The pure-set structure `(ℤ, Language.empty)` is strongly `ℵ₀`-homogeneous. -/
theorem isStronglyHomogeneous_empty_int :
    Language.empty.IsStronglyHomogeneous ℤ Cardinal.aleph0 :=
  isStronglyHomogeneous_empty ℤ

/-- Positive non-vacuity witness for `HasDividingChainOver` on `(ℤ, Language.empty)`:
`eqParamFormula` (`x = y`) has a `2`-dividing chain of length `1` over `∅`. -/
theorem hasDividingChainOver_empty_int_eq :
    HasDividingChainOver ℤ ∅ eqParamFormula 2 1 := by
  refine ⟨le_rfl, fun _ ↦ 0, fun _ ↦ ![0], fun _ ↦ by simp, fun r ↦ ?_⟩
  have hr : r = 0 := Subsingleton.elim r 0
  have hset : (∅ ∪ {m : ℤ | ∃ i : Fin r.val, ∃ y : Fin 1,
      (fun _ : Fin 1 ↦ (![0] : Fin 1 → ℤ)) ⟨i.val, i.isLt.trans r.isLt⟩ y = m} : Set ℤ) =
      ∅ := by
    subst hr
    ext m
    simp
  rw [hset]
  exact kDividesOver_empty_int_eq 0

/-- Positive non-vacuity witness for `HasDividingChain` on `(ℤ, Language.empty)`:
`eqParamFormula` (`x = y`) has a `2`-dividing chain of length `1`. -/
theorem hasDividingChain_empty_int_eq :
    HasDividingChain ℤ eqParamFormula 2 1 :=
  hasDividingChainOver_empty_int_eq

/-- Negative non-tautology witness for `HasDividingChain` on `(ℤ, Language.empty)`:
the reflexive equality `x = x` has no `2`-dividing chain of length `1`. -/
theorem not_hasDividingChain_empty_int_refl :
    ¬ HasDividingChain ℤ
      (((Term.var (Sum.inl ())).equal (Term.var (Sum.inl ())) :
        Language.empty.Formula (Unit ⊕ Fin 1))) 2 1 := by
  rintro ⟨_, _, b, _, hdiv⟩
  rcases hdiv 0 with ⟨_, seq, _, hinc⟩
  refine hinc (Finset.range 2) (Finset.card_range 2) ⟨fun _ ↦ 0, fun i _ ↦ ?_⟩
  simp

/-- Joint unconditional non-degenerate witness for `FirstOrder.Language.IsStronglyHomogeneous`,
`HasDividingChainOver`, and `HasDividingChain` on `(ℤ, Language.empty)`. -/
theorem exists_isStronglyHomogeneous_hasDividingChain :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (φ : L.Formula (Unit ⊕ Fin 1)),
      Nontrivial ℤ ∧ L.IsStronglyHomogeneous ℤ Cardinal.aleph0 ∧
        HasDividingChainOver ℤ ∅ φ 2 1 ∧ HasDividingChain ℤ φ 2 1 :=
  ⟨Language.empty, inferInstance, eqParamFormula, inferInstance,
    isStronglyHomogeneous_empty_int, hasDividingChainOver_empty_int_eq,
    hasDividingChain_empty_int_eq⟩

end DividingChainWitnesses

end TreePropertyAndSimplicity

end PaperLib.ModelTheory.TypesNIPSimple
