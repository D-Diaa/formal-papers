module

public import PaperLib.ModelTheory.NIP.VCDimensionAlternation.SauerShelah
public import PaperLib.ModelTheory.Simple.DividingForkingKim.DividingForking
public import PaperLib.ModelTheory.Stability.Independence

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.Simple.DividingForkingKim.LocalRank
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Simple Theories: Rado Graph vs. DLO Separations and Adler–Kim–Pillay Axioms

Canonical examples, separations, and abstract independence calculus for simple first-order
theories under standard Lean axioms:

1. **Canonical Separations (Rado Random Graph and DLO)**:
   - `PaperLib.ModelTheory.TypesNIPSimple.openIntervalFormula`,
     `PaperLib.ModelTheory.TypesNIPSimple.hasTP1Witness_openIntervalFormula_rat`,
     `PaperLib.ModelTheory.TypesNIPSimple.hasTP1_openIntervalFormula_dlo`, and
     `PaperLib.ModelTheory.TypesNIPSimple.not_isSimpleTheory_dlo`: `Language.order.dlo` has `TP₁`
     (hence the tree property) via nested open intervals in `ℚ` and is not simple (despite being
     NIP).
   - `PaperLib.ModelTheory.TypesNIPSimple.isSimpleTheory_radoGraph`: the complete theory of the
     countable Rado random graph `TauCeti.radoGraph` is simple (every partitioned formula has
     finite local `D`-rank bounded by the number of object variables).
   - `PaperLib.ModelTheory.TypesNIPSimple.exists_simple_not_nip_theory`: explicit separation of
     simplicity from NIP via the complete theory of the Rado random graph.
2. **Adler–Kim–Pillay Independence Calculus**:
   - `PaperLib.ModelTheory.TypesNIPSimple.IsAutInvariant`,
     `PaperLib.ModelTheory.TypesNIPSimple.HasFiniteExtension`,
     `PaperLib.ModelTheory.TypesNIPSimple.HasFiniteLocalCharacter`, and
     `PaperLib.ModelTheory.TypesNIPSimple.IsAdlerKimPillayIndependence`.
   - Derived calculus theorems (invariance, two-sided monotonicity, base monotonicity, symmetry,
     left/right transitivity, union-base normality equivalence, and independent conjugates).
   - Concrete non-vacuity instantiations on infinite pure sets
     (`PaperLib.ModelTheory.TypesNIPSimple.isAdlerKimPillayIndependence_disjoint_empty`) and the
     countable Rado random graph
     (`PaperLib.ModelTheory.TypesNIPSimple.isAdlerKimPillayIndependence_disjoint_radoGraph`), plus
     a negative witness
     (`PaperLib.ModelTheory.TypesNIPSimple.exists_not_isAdlerKimPillayIndependence`).
-/

public section

universe u v w

open ModelTheory.TypesNIPSimple

namespace PaperLib.ModelTheory.TypesNIPSimple

open FirstOrder FirstOrder.Language

/-! ### 1. Canonical Separations: DLO (¬Simple) and Rado Random Graph (Simple ∧ ¬NIP) -/

section CanonicalSeparations

section DLO

/-- Open-interval formula `y₀ < x < y₁` in `Language.order.Formula (Fin 1 ⊕ Fin 2)`. -/
def openIntervalFormula : Language.order.Formula (Fin 1 ⊕ Fin 2) :=
  (Term.le (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inl 0))) ⊓
    ∼((Term.var (Sum.inl (Sum.inr 0))).bdEqual (Term.var (Sum.inl (Sum.inl 0))))) ⊓
  (Term.le (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 1))) ⊓
    ∼((Term.var (Sum.inl (Sum.inl 0))).bdEqual (Term.var (Sum.inl (Sum.inr 1)))))

/-- Definitional equality for `openIntervalFormula`. -/
theorem openIntervalFormula_def : openIntervalFormula =
    (Term.le (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inl 0))) ⊓
      ∼((Term.var (Sum.inl (Sum.inr 0))).bdEqual (Term.var (Sum.inl (Sum.inl 0))))) ⊓
    (Term.le (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 1))) ⊓
      ∼((Term.var (Sum.inl (Sum.inl 0))).bdEqual (Term.var (Sum.inl (Sum.inr 1))))) := by rfl

private lemma realize_openIntervalFormula_rat (a : Fin 1 → ℚ) (b : Fin 2 → ℚ) :
    @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ openIntervalFormula
      (Sum.elim a b) ↔ b 0 < a 0 ∧ a 0 < b 1 := by
  let _ := Language.orderStructure ℚ
  simp only [openIntervalFormula, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_le,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨lt_of_le_of_ne h1 h2, lt_of_le_of_ne h3 h4⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨le_of_lt h1, ne_of_lt h1⟩, ⟨le_of_lt h2, ne_of_lt h2⟩⟩⟩

private def subintervalRat (m : ℕ) (l r : ℚ) (j : Fin m) : ℚ × ℚ :=
  (l + (j.val : ℚ) * (r - l) / (m : ℚ), l + ((j.val : ℚ) + 1) * (r - l) / (m : ℚ))

private lemma subintervalRat_lt {m : ℕ} {l r : ℚ} (hlr : l < r) (j : Fin m) :
    (subintervalRat m l r j).1 < (subintervalRat m l r j).2 := by
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hd : (0 : ℚ) < (r - l) / m := div_pos (sub_pos.mpr hlr) hm
  dsimp only [subintervalRat]
  have hstep : l + ((j.val : ℚ) + 1) * (r - l) / (m : ℚ) =
      l + (j.val : ℚ) * (r - l) / (m : ℚ) + (r - l) / (m : ℚ) := by ring
  rw [hstep]; exact lt_add_of_pos_right _ hd

private lemma subintervalRat_subset {m : ℕ} {l r : ℚ} (hlr : l < r) (j : Fin m) :
    l ≤ (subintervalRat m l r j).1 ∧ (subintervalRat m l r j).2 ≤ r := by
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hsub : 0 < r - l := sub_pos.mpr hlr
  have hj1 : ((j.val : ℚ) + 1) ≤ (m : ℚ) := by exact_mod_cast j.isLt
  dsimp only [subintervalRat]
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub.le) hm.le), ?_⟩
  have hdiv : ((j.val : ℚ) + 1) * (r - l) / (m : ℚ) ≤ r - l := by
    rw [div_le_iff₀ hm, mul_comm (r - l)]; exact mul_le_mul_of_nonneg_right hj1 hsub.le
  linarith

private lemma subintervalRat_disjoint {m : ℕ} {l r : ℚ} (hlr : l < r) {j₁ j₂ : Fin m}
    (hlt : j₁ < j₂) : (subintervalRat m l r j₁).2 ≤ (subintervalRat m l r j₂).1 := by
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j₁).ne')
  have hsub : 0 < r - l := sub_pos.mpr hlr
  have hle : ((j₁.val : ℚ) + 1) ≤ (j₂.val : ℚ) := by exact_mod_cast hlt
  have hdiv : ((j₁.val : ℚ) + 1) * (r - l) / (m : ℚ) ≤ (j₂.val : ℚ) * (r - l) / (m : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hsub.le) hm.le
  dsimp only [subintervalRat]; linarith

private def treeIntervalRat (m : ℕ) : ∀ r : ℕ, (Fin r → Fin m) → ℚ × ℚ
  | 0, _ => (0, 1)
  | r + 1, s =>
    let p := treeIntervalRat m r (fun i ↦ s i.castSucc)
    subintervalRat m p.1 p.2 (s (Fin.last r))

private lemma treeIntervalRat_lt (m : ℕ) : ∀ (r : ℕ) (s : Fin r → Fin m),
    (treeIntervalRat m r s).1 < (treeIntervalRat m r s).2
  | 0, _ => zero_lt_one
  | r + 1, _ => subintervalRat_lt (treeIntervalRat_lt m r _) _

private lemma treeIntervalRat_prefix (m : ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (s₂ : Fin r₂ → Fin m) :
    (treeIntervalRat m r₁ (fun i ↦ s₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)).1 ≤
      (treeIntervalRat m r₂ s₂).1 ∧
    (treeIntervalRat m r₂ s₂).2 ≤
      (treeIntervalRat m r₁ (fun i ↦ s₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)).2 := by
  induction hle with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step k _ ih =>
    obtain ⟨h1, h2⟩ := ih (fun i ↦ s₂ i.castSucc)
    obtain ⟨h3, h4⟩ := subintervalRat_subset
      (treeIntervalRat_lt m k (fun i ↦ s₂ i.castSucc)) (s₂ (Fin.last k))
    exact ⟨h1.trans h3, h4.trans h2⟩

/-- Concrete `TP₁` witness in `(ℚ, ≤)` for `openIntervalFormula` with `k = 2` and arbitrary height
`h` and branching `m`: pairwise incomparable nodes in the recursive subdivision of `(0, 1)` have
disjoint open intervals, while every branch is realized by the midpoint of its leaf interval. -/
theorem hasTP1Witness_openIntervalFormula_rat (h m : ℕ) :
    @HasTP1Witness Language.order (Fin 1) (Fin 2) ℚ (Language.orderStructure ℚ)
      openIntervalFormula 2 h m := by
  classical
  let _ := Language.orderStructure ℚ
  rw [hasTP1Witness_iff]
  let b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → Fin 2 → ℚ := fun r s j ↦
    let p := subintervalRat m (treeIntervalRat m r.val s).1 (treeIntervalRat m r.val s).2 j
    ![p.1, p.2]
  refine ⟨b, fun η ↦ ?_, fun J hJ hincomp ⟨a, ha⟩ ↦ ?_⟩
  · let top := treeIntervalRat m h η
    have htop : top.1 < top.2 := treeIntervalRat_lt m h η
    refine ⟨fun _ ↦ (top.1 + top.2) / 2, fun r ↦ (realize_openIntervalFormula_rat _ _).mpr ?_⟩
    have hpre := treeIntervalRat_prefix m (Nat.succ_le_of_lt r.isLt) η
    change (subintervalRat m (treeIntervalRat m r.val (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩)).1
        (treeIntervalRat m r.val (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩)).2 (η r)).1 ≤ top.1 ∧
      top.2 ≤ (subintervalRat m (treeIntervalRat m r.val
        (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩)).1 (treeIntervalRat m r.val
        (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩)).2 (η r)).2 at hpre
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> linarith [hpre.1, hpre.2, htop]
  · rcases Finset.card_eq_two.mp hJ with ⟨u₁, u₂, hne, rfl⟩
    have h1 := (realize_openIntervalFormula_rat _ _).mp (ha u₁ (by simp))
    have h2 := (realize_openIntervalFormula_rat _ _).mp (ha u₂ (by simp))
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    change (treeIntervalRat m (u₁.1.val + 1) u₁.2).1 < a 0 ∧
      a 0 < (treeIntervalRat m (u₁.1.val + 1) u₁.2).2 at h1
    change (treeIntervalRat m (u₂.1.val + 1) u₂.2).1 < a 0 ∧
      a 0 < (treeIntervalRat m (u₂.1.val + 1) u₂.2).2 at h2
    have hex : ∃ d : ℕ, ∃ (h₁ : d < u₁.1.val + 1) (h₂ : d < u₂.1.val + 1),
        u₁.2 ⟨d, h₁⟩ ≠ u₂.2 ⟨d, h₂⟩ := by
      by_contra hall; push Not at hall
      rcases le_total u₁.1.val u₂.1.val with hle | hle
      · exact hincomp u₁ (by simp) u₂ (by simp) hne
          ⟨hle, fun i ↦ hall i.val i.isLt (Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle))⟩
      · exact hincomp u₂ (by simp) u₁ (by simp) hne.symm
          ⟨hle, fun i ↦ (hall i.val (Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)) i.isLt).symm⟩
    let d := Nat.find hex
    obtain ⟨hd1, hd2, hdne⟩ := Nat.find_spec hex
    let s₀ : Fin d → Fin m := fun i ↦ u₁.2 ⟨i.val, i.isLt.trans hd1⟩
    have hs₂ : (fun i : Fin d ↦ u₂.2 ⟨i.val, i.isLt.trans hd2⟩) = s₀ := funext fun i ↦ by
      have hmin := Nat.find_min hex i.isLt
      push Not at hmin
      exact (hmin (i.isLt.trans hd1) (i.isLt.trans hd2)).symm
    have hpre1 := treeIntervalRat_prefix m hd1 u₁.2
    have hpre2 := treeIntervalRat_prefix m hd2 u₂.2
    change (subintervalRat m (treeIntervalRat m d s₀).1 (treeIntervalRat m d s₀).2
        (u₁.2 ⟨d, hd1⟩)).1 ≤ _ ∧ _ ≤ (subintervalRat m (treeIntervalRat m d s₀).1
        (treeIntervalRat m d s₀).2 (u₁.2 ⟨d, hd1⟩)).2 at hpre1
    change (subintervalRat m (treeIntervalRat m d (fun i ↦ u₂.2 ⟨i.val, i.isLt.trans hd2⟩)).1
        (treeIntervalRat m d (fun i ↦ u₂.2 ⟨i.val, i.isLt.trans hd2⟩)).2 (u₂.2 ⟨d, hd2⟩)).1 ≤ _ ∧
      _ ≤ (subintervalRat m (treeIntervalRat m d (fun i ↦ u₂.2 ⟨i.val, i.isLt.trans hd2⟩)).1
        (treeIntervalRat m d (fun i ↦ u₂.2 ⟨i.val, i.isLt.trans hd2⟩)).2 (u₂.2 ⟨d, hd2⟩)).2 at hpre2
    rw [hs₂] at hpre2
    rcases lt_or_gt_of_ne hdne with hlt | hlt
    · have hdisj := subintervalRat_disjoint (treeIntervalRat_lt m d s₀) hlt; linarith
    · have hdisj := subintervalRat_disjoint (treeIntervalRat_lt m d s₀) hlt; linarith

/-- **DLO has `TP₁`**: the open-interval formula `y₀ < x < y₁` has the tree property of the first
kind (`TP₁`) relative to `Language.order.dlo`. -/
theorem hasTP1_openIntervalFormula_dlo : HasTP1 Language.order.dlo openIntervalFormula :=
  hasTP1_iff.mpr ⟨2, le_rfl, fun h m ↦
    ⟨ℚ, Language.orderStructure ℚ, ⟨0⟩, Rat.model_dlo_order,
      hasTP1Witness_openIntervalFormula_rat h m⟩⟩

/-- **DLO is Not Simple**: the theory `Language.order.dlo` of dense linear orders without endpoints
has `TP₁` (hence the tree property, via open intervals `y₀ < x < y₁` in `ℚ`) and is therefore not
simple. -/
theorem not_isSimpleTheory_dlo : ¬ IsSimpleTheory Language.order.dlo := fun hsimp ↦
  isSimpleFormula_iff.mp (isSimpleTheory_iff.mp hsimp 1 2 openIntervalFormula)
    hasTP1_openIntervalFormula_dlo.hasTreeProperty

end DLO

section RadoSimplicity

private lemma radoGraph_isUltrahomogeneous :
    @Language.IsUltrahomogeneous Language.graph ℕ TauCeti.radoGraph.structure := by
  let _ := TauCeti.radoGraph.structure
  rw [isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable]
  exact @SimpleGraph.HasExtensionProperty.isExtensionPair ℕ ℕ
    TauCeti.radoGraph TauCeti.radoGraph TauCeti.hasExtensionProperty_radoGraph

private structure QFGraphType (m n : ℕ) where
  eqRel : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool
  adjRel : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool
  deriving DecidableEq

private instance (m n : ℕ) : Finite (QFGraphType m n) :=
  Finite.of_injective (fun τ : QFGraphType m n ↦ (τ.eqRel, τ.adjRel))
    fun τ₁ τ₂ h ↦ by cases τ₁; cases τ₂; cases h; rfl

private noncomputable def qfTypeOf {M : Type w} [Language.graph.Structure M] {m n : ℕ}
    (v : Fin m ⊕ Fin n → M) : QFGraphType m n := by
  classical
  exact ⟨fun i j ↦ decide (v i = v j),
    fun i j ↦ decide (Structure.RelMap Language.adj ![v i, v j])⟩

private noncomputable def qfDiagramFormula {m n : ℕ} (τ : QFGraphType m n) :
    Language.graph.Formula (Fin m ⊕ Fin n) :=
  Formula.iInf fun p : (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) ↦
    (if τ.eqRel p.1 p.2 then (Term.var (Sum.inl p.1)).bdEqual (Term.var (Sum.inl p.2))
      else ∼((Term.var (Sum.inl p.1)).bdEqual (Term.var (Sum.inl p.2)))) ⊓
    (if τ.adjRel p.1 p.2 then
        Relations.boundedFormula₂ Language.adj (Term.var (Sum.inl p.1)) (Term.var (Sum.inl p.2))
      else ∼(Relations.boundedFormula₂ Language.adj
        (Term.var (Sum.inl p.1)) (Term.var (Sum.inl p.2))))

private lemma realize_adj_boundedFormula₂ {M : Type w} [Language.graph.Structure M] {α : Type*}
    {n : ℕ} (t₁ t₂ : Language.graph.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (Relations.boundedFormula₂ Language.adj t₁ t₂).Realize v xs ↔
      Structure.RelMap Language.adj ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  rw [Relations.boundedFormula₂, BoundedFormula.realize_rel]
  exact iff_of_eq (congrArg (Structure.RelMap Language.adj) (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_qfDiagramFormula {M : Type w} [Language.graph.Structure M] {m n : ℕ}
    (τ : QFGraphType m n) (v : Fin m ⊕ Fin n → M) :
    (qfDiagramFormula τ).Realize v ↔ qfTypeOf v = τ := by
  classical
  rw [qfDiagramFormula, Formula.realize_iInf]
  constructor
  · intro h
    cases τ with | mk eqR adjR =>
    simp only [qfTypeOf, QFGraphType.mk.injEq]
    constructor <;> funext i j
    · have hij := (Formula.realize_inf.mp (h (i, j))).1
      cases heq : eqR i j
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, Formula.Realize, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl] at hij
        simp [hij]
      · simp only [heq, ↓reduceIte, Formula.Realize, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inl] at hij
        simp [hij]
    · have hij := (Formula.realize_inf.mp (h (i, j))).2
      cases hadj : adjR i j
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte, Formula.Realize,
          BoundedFormula.realize_not, realize_adj_boundedFormula₂, Term.realize_var,
          Sum.elim_inl] at hij
        simp [hij]
      · simp only [hadj, ↓reduceIte, Formula.Realize, realize_adj_boundedFormula₂,
          Term.realize_var, Sum.elim_inl] at hij
        simp [hij]
  · rintro rfl ⟨i, j⟩
    rw [Formula.realize_inf]
    constructor
    · by_cases hij : v i = v j <;> simp [qfTypeOf, hij, Formula.Realize]
    · by_cases hij : Structure.RelMap Language.adj ![v i, v j] <;>
        simp [qfTypeOf, hij, Formula.Realize]

private lemma radoGraph_exists_equiv_of_qfType_eq {m n : ℕ} {v w : Fin m ⊕ Fin n → ℕ}
    (h : @qfTypeOf ℕ TauCeti.radoGraph.structure m n v =
         @qfTypeOf ℕ TauCeti.radoGraph.structure m n w) :
    ∃ σ : @Language.Equiv Language.graph ℕ ℕ TauCeti.radoGraph.structure
      TauCeti.radoGraph.structure, ∀ z, σ (w z) = v z := by
  let _ := TauCeti.radoGraph.structure
  have heq : ∀ i j, v i = v j ↔ w i = w j := fun i j ↦ by
    have h1 := congrFun (congrFun (congrArg QFGraphType.eqRel h) i) j
    simpa [qfTypeOf] using h1
  have hadj : ∀ i j, TauCeti.radoGraph.Adj (v i) (v j) ↔ TauCeti.radoGraph.Adj (w i) (w j) :=
    fun i j ↦ by
      have h1 := congrFun (congrFun (congrArg QFGraphType.adjRel h) i) j
      simp only [qfTypeOf, decide_eq_decide] at h1
      exact h1
  let A : Language.graph.Substructure ℕ :=
    { carrier := Set.range w
      fun_mem := fun {l} f _ _ ↦ Empty.elim f }
  have hFG : A.FG := by
    refine ⟨Finset.univ.image w, ?_⟩
    apply SetLike.ext; intro x
    have hcoe : ((Finset.univ.image w : Finset ℕ) : Set ℕ) = Set.range w := by
      simp [Finset.coe_image]
    rw [hcoe]
    exact ⟨fun hx ↦ Language.Substructure.closure_le.mpr
        (show Set.range w ⊆ (A : Set ℕ) from le_rfl) hx,
      fun hx ↦ Language.Substructure.subset_closure hx⟩
  let toFun : A → ℕ := fun x ↦ v (Classical.choose x.2)
  have htoFun : ∀ z, toFun ⟨w z, ⟨z, rfl⟩⟩ = v z := fun z ↦
    (heq _ _).mpr (Classical.choose_spec (⟨z, rfl⟩ : w z ∈ Set.range w))
  have hinj : Function.Injective toFun := fun x₁ x₂ hx ↦ by
    have h1 := Classical.choose_spec x₁.2
    have h2 := Classical.choose_spec x₂.2
    exact Subtype.ext (h1.symm.trans (((heq _ _).mp hx).trans h2))
  let emb : A ↪[Language.graph] ℕ :=
    { toFun := toFun
      inj' := hinj
      map_fun' := fun {l} f _ ↦ Empty.elim f
      map_rel' := fun {l} r xs ↦ by
        cases r
        have h0 := Classical.choose_spec (xs 0).2
        have h1 := Classical.choose_spec (xs 1).2
        change TauCeti.radoGraph.Adj (toFun (xs 0)) (toFun (xs 1)) ↔
          TauCeti.radoGraph.Adj (xs 0).1 (xs 1).1
        rw [← h0, ← h1]
        exact hadj _ _ }
  obtain ⟨σ, hσ⟩ := radoGraph_isUltrahomogeneous A hFG emb
  refine ⟨σ, fun z ↦ ?_⟩
  have hz := congrArg (fun f : A ↪[Language.graph] ℕ ↦ f ⟨w z, ⟨z, rfl⟩⟩) hσ
  exact hz.symm.trans (htoFun z)

private lemma radoGraph_model_qe_and_ext {M : Type w} [Language.graph.Structure M]
    [M ⊨ (@Language.completeTheory Language.graph ℕ TauCeti.radoGraph.structure)] :
    (∃ G : SimpleGraph M,
      (∀ x y : M, Structure.RelMap Language.adj ![x, y] ↔ G.Adj x y) ∧ G.HasExtensionProperty) ∧
    ∀ {m n : ℕ} (φ : Language.graph.Formula (Fin m ⊕ Fin n)),
      ∃ good : Finset (QFGraphType m n),
        ∀ v : Fin m ⊕ Fin n → M, φ.Realize v ↔ qfTypeOf v ∈ good := by
  classical
  let T_Rado := @Language.completeTheory Language.graph ℕ TauCeti.radoGraph.structure
  have hM_mem : ∀ σ : Language.graph.Sentence,
      (@Sentence.Realize Language.graph ℕ TauCeti.radoGraph.structure σ) → M ⊨ σ := fun σ hσ ↦
    Theory.realize_sentence_of_mem T_Rado hσ
  have hirr : ∀ x : M, ¬ Structure.RelMap Language.adj ![x, x] := by
    let σ : Language.graph.Sentence :=
      (∼(Relations.boundedFormula₂ Language.adj (Term.var (Sum.inr 0))
        (Term.var (Sum.inr 0))) : Language.graph.BoundedFormula Empty 1).alls
    have hN : @Sentence.Realize Language.graph ℕ TauCeti.radoGraph.structure σ := by
      let _ := TauCeti.radoGraph.structure
      simp only [σ, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_not,
        realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inr]
      intro xs; exact TauCeti.radoGraph.loopless.irrefl (xs 0)
    have hM := hM_mem σ hN
    simp only [σ, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_not,
      realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inr] at hM
    exact fun x ↦ hM ![x]
  have hsym : ∀ x y : M, Structure.RelMap Language.adj ![x, y] →
      Structure.RelMap Language.adj ![y, x] := by
    let σ : Language.graph.Sentence :=
      ((Relations.boundedFormula₂ Language.adj (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⟹
        (Relations.boundedFormula₂ Language.adj (Term.var (Sum.inr 1))
          (Term.var (Sum.inr 0))) : Language.graph.BoundedFormula Empty 2).alls
    have hN : @Sentence.Realize Language.graph ℕ TauCeti.radoGraph.structure σ := by
      let _ := TauCeti.radoGraph.structure
      simp only [σ, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
        realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inr]
      intro xs h; exact TauCeti.radoGraph.adj_symm h
    have hM := hM_mem σ hN
    simp only [σ, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inr] at hM
    exact fun x y h ↦ hM ![x, y] h
  let G : SimpleGraph M :=
    { Adj := fun x y ↦ Structure.RelMap Language.adj ![x, y]
      symm := ⟨fun x y h ↦ hsym x y h⟩
      loopless := ⟨hirr⟩ }
  have hExt : G.HasExtensionProperty := by
    rw [SimpleGraph.hasExtensionProperty_def]
    intro s t hdisj
    let r := s.card; let k := t.card
    let es : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let et : Fin k ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let witBody : Language.graph.Formula ((Fin r ⊕ Fin k) ⊕ Unit) :=
      (Formula.iInf fun i : Fin r ↦
        Relations.boundedFormula₂ Language.adj (Term.var (Sum.inl (Sum.inr ())))
          (Term.var (Sum.inl (Sum.inl (Sum.inl i))))) ⊓
      (Formula.iInf fun j : Fin k ↦
        ∼(Relations.boundedFormula₂ Language.adj (Term.var (Sum.inl (Sum.inr ())))
          (Term.var (Sum.inl (Sum.inl (Sum.inr j))))) ⊓
        ∼((Term.var (Sum.inl (Sum.inr ()))).bdEqual (Term.var (Sum.inl (Sum.inl (Sum.inr j))))))
    let extForm : Language.graph.Formula (Fin r ⊕ Fin k) :=
      (Formula.iInf fun p : Fin r × Fin k ↦
        ∼((Term.var (Sum.inl (Sum.inl p.1))).bdEqual (Term.var (Sum.inl (Sum.inr p.2))))) ⟹
      (witBody.iExs Unit)
    let σ : Language.graph.Sentence := (extForm.relabel Sum.inr).iAlls (Fin r ⊕ Fin k)
    have hN : @Sentence.Realize Language.graph ℕ TauCeti.radoGraph.structure σ := by
      let _ := TauCeti.radoGraph.structure
      rw [Sentence.Realize, Formula.realize_iAlls]
      intro v
      rw [Formula.realize_relabel, Formula.realize_imp, Formula.realize_iInf, Formula.realize_iExs]
      intro hne
      let sN : Finset ℕ := Finset.univ.image (fun i : Fin r ↦ v (Sum.inl i))
      let tN : Finset ℕ := Finset.univ.image (fun j : Fin k ↦ v (Sum.inr j))
      have hdN : Disjoint sN tN := Finset.disjoint_left.mpr fun x hxs hxt ↦ by
        rcases Finset.mem_image.mp hxs with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hxt with ⟨j, _, hj⟩
        have h := hne (i, j)
        simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inl, Function.comp_apply, Sum.elim_inr] at h
        exact h hj.symm
      obtain ⟨z, hzt, hzs, hzn⟩ := SimpleGraph.hasExtensionProperty_def.mp
        TauCeti.hasExtensionProperty_radoGraph sN tN hdN
      refine ⟨fun _ ↦ z, Formula.realize_inf.mpr ⟨Formula.realize_iInf.mpr fun i ↦ ?_,
        Formula.realize_iInf.mpr fun j ↦ Formula.realize_inf.mpr ⟨?_, ?_⟩⟩⟩
      · simp only [Formula.Realize, realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inl,
          Sum.elim_inr, Function.comp_apply]
        exact hzs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · simp only [Formula.Realize, BoundedFormula.realize_not, realize_adj_boundedFormula₂,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        exact hzn _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        exact fun heq ↦ hzt (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hM := hM_mem σ hN
    rw [Sentence.Realize, Formula.realize_iAlls] at hM
    have hinst := Formula.realize_imp.mp
      (Formula.realize_relabel.mp (hM (Sum.elim (fun i ↦ (es i).1) (fun j ↦ (et j).1))))
    rw [Formula.realize_iInf, Formula.realize_iExs] at hinst
    obtain ⟨zf, hzf⟩ := hinst fun ⟨i, j⟩ ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      exact fun heq ↦ Finset.disjoint_left.mp hdisj (es i).2 (heq ▸ (et j).2)
    obtain ⟨hzs, hzt⟩ := Formula.realize_inf.mp hzf
    rw [Formula.realize_iInf] at hzs hzt
    refine ⟨zf (), fun hz ↦ ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · have h := (Formula.realize_inf.mp (hzt (et.symm ⟨zf (), hz⟩))).2
      simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Equiv.apply_symm_apply] at h
      exact h trivial
    · have h := hzs (es.symm ⟨u, hu⟩)
      simp only [Formula.Realize, realize_adj_boundedFormula₂, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, Equiv.apply_symm_apply] at h
      exact h
    · have h := (Formula.realize_inf.mp (hzt (et.symm ⟨w, hw⟩))).1
      simp only [Formula.Realize, BoundedFormula.realize_not, realize_adj_boundedFormula₂,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Equiv.apply_symm_apply] at h
      exact h
  refine ⟨⟨G, fun _ _ ↦ Iff.rfl, hExt⟩, fun {m n} φ ↦ ?_⟩
  let _ : Fintype (QFGraphType m n) := Fintype.ofFinite _
  let good : Finset (QFGraphType m n) := Finset.univ.filter fun τ ↦
    ∃ v : Fin m ⊕ Fin n → ℕ,
      @qfTypeOf ℕ TauCeti.radoGraph.structure m n v = τ ∧
      @Formula.Realize Language.graph ℕ TauCeti.radoGraph.structure _ φ v
  let φ_qf : Language.graph.Formula (Fin m ⊕ Fin n) :=
    Formula.iSup fun τ : good ↦ qfDiagramFormula τ.1
  let eqForm : Language.graph.Formula (Fin m ⊕ Fin n) := φ ⇔ φ_qf
  let σ : Language.graph.Sentence := (eqForm.relabel Sum.inr).iAlls (Fin m ⊕ Fin n)
  have hN : @Sentence.Realize Language.graph ℕ TauCeti.radoGraph.structure σ := by
    let _ := TauCeti.radoGraph.structure
    rw [Sentence.Realize, Formula.realize_iAlls]
    intro v
    rw [Formula.realize_relabel, Formula.realize_iff, Formula.realize_iSup]
    change φ.Realize v ↔ ∃ b : good, (qfDiagramFormula b.1).Realize v
    constructor
    · intro hv
      refine ⟨⟨qfTypeOf v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hv⟩⟩,
        (realize_qfDiagramFormula _ _).mpr rfl⟩
    · rintro ⟨⟨τ, hτ⟩, hreal⟩
      have hvτ : qfTypeOf v = τ := (realize_qfDiagramFormula τ v).mp hreal
      obtain ⟨w, hwτ, hwφ⟩ := (Finset.mem_filter.mp hτ).2
      obtain ⟨σe, hσe⟩ := radoGraph_exists_equiv_of_qfType_eq (hvτ.trans hwτ.symm)
      have heq : v = σe ∘ w := funext fun z ↦ (hσe z).symm
      rw [heq, StrongHomClass.realize_formula]; exact hwφ
  have hM := hM_mem σ hN
  rw [Sentence.Realize, Formula.realize_iAlls] at hM
  refine ⟨good, fun v ↦ ?_⟩
  have hv := Formula.realize_relabel.mp (hM v)
  change eqForm.Realize v at hv
  rw [Formula.realize_iff.mp hv, Formula.realize_iSup]
  constructor
  · rintro ⟨⟨τ, hτ⟩, hreal⟩; rwa [(realize_qfDiagramFormula τ v).mp hreal]
  · intro hv'; exact ⟨⟨qfTypeOf v, hv'⟩, (realize_qfDiagramFormula _ _).mpr rfl⟩

private lemma exists_const_or_finite_fiber_subseq {M : Type w} {n : ℕ} (b : ℕ → Fin n → M) :
    ∃ (e : ℕ → ℕ) (C : Finset (Fin n)), StrictMono e ∧
      (∀ q ∈ C, ∀ i : ℕ, b (e i) q = b (e 0) q) ∧
      (∀ q ∉ C, ∀ v : M, {i : ℕ | b (e i) q = v}.Finite) := by
  classical
  have step : ∀ k ≤ n, ∃ (e : ℕ → ℕ) (C : Finset (Fin n)), StrictMono e ∧
      (∀ q ∈ C, ∀ i : ℕ, b (e i) q = b (e 0) q) ∧
      (∀ q : Fin n, q.val < k → q ∉ C → ∀ v : M, {i : ℕ | b (e i) q = v}.Finite) := by
    intro k hk
    induction k with
    | zero => exact ⟨id, ∅, strictMono_id, by simp, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨e, C, he, hC, hfin⟩ := ih (Nat.le_of_succ_le hk)
      let q₀ : Fin n := ⟨k, hk⟩
      by_cases hex : ∃ v : M, {i : ℕ | b (e i) q₀ = v}.Infinite
      · rcases hex with ⟨v, hv⟩
        let e' : ℕ → ℕ := e ∘ Nat.nth (· ∈ {i : ℕ | b (e i) q₀ = v})
        have he' : StrictMono e' := he.comp (Nat.nth_strictMono hv)
        refine ⟨e', insert q₀ C, he', fun q hq i ↦ ?_, fun q hqk hqC w ↦ ?_⟩
        · rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact (Nat.nth_mem_of_infinite hv i).trans (Nat.nth_mem_of_infinite hv 0).symm
          · exact (hC q hq' _).trans (hC q hq' _).symm
        · have hqlt : q.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hqk) fun heq ↦
            hqC (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
          exact (hfin q hqlt (fun h ↦ hqC (Finset.mem_insert_of_mem h)) w).preimage
            (Nat.nth_strictMono hv).injective.injOn
      · push Not at hex
        refine ⟨e, C, he, hC, fun q hqk hqC w ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hqk) with hlt | heq
        · exact hfin q hlt hqC w
        · have hqq : q = q₀ := Fin.ext heq
          exact hqq ▸ hex w
  obtain ⟨e, C, he, hC, hfin⟩ := step n le_rfl
  exact ⟨e, C, he, hC, fun q hq ↦ hfin q q.isLt hq⟩

private lemma exists_clean_subseq {M : Type w} {n : ℕ} (F : Finset M) (b : ℕ → Fin n → M) :
    ∃ (e : ℕ → ℕ) (C : Finset (Fin n)), StrictMono e ∧
      (∀ q ∈ C, ∀ i : ℕ, b (e i) q = b (e 0) q) ∧
      (∀ q ∉ C, ∀ i : ℕ, b (e i) q ∉ F) ∧
      (∀ q ∉ C, ∀ q' ∈ C, ∀ i : ℕ, b (e i) q ≠ b (e 0) q') ∧
      (∀ {i j : ℕ}, i < j → ∀ q₁ ∉ C, ∀ q₂ ∉ C, b (e i) q₁ ≠ b (e j) q₂) := by
  classical
  obtain ⟨e₁, C, he₁, hC₁, hfin₁⟩ := exists_const_or_finite_fiber_subseq b
  have hex_next : ∀ (N : ℕ) (U : Finset M),
      ∃ s : ℕ, N < s ∧ ∀ q ∉ C, b (e₁ s) q ∉ U := fun N U ↦ by
    let bad : Set ℕ := ⋃ q ∈ (Finset.univ \ C), ⋃ v ∈ U, {s : ℕ | b (e₁ s) q = v}
    have hbad_fin : bad.Finite :=
      (Finset.finite_toSet _).biUnion fun q hq ↦
        (Finset.finite_toSet U).biUnion fun v _ ↦ hfin₁ q (Finset.mem_sdiff.mp hq).2 v
    obtain ⟨B, hB⟩ := hbad_fin.bddAbove
    refine ⟨max N B + 1, by omega, fun q hq hmem ↦ ?_⟩
    have hle : max N B + 1 ≤ B := hB (Set.mem_biUnion
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩) (Set.mem_biUnion hmem rfl))
    omega
  let F₀ : Finset M := F ∪ C.image (fun q ↦ b (e₁ 0) q)
  let step : List ℕ → List ℕ := fun l ↦
    let used : Finset M := F₀ ∪ l.toFinset.biUnion fun s ↦
      (Finset.univ \ C).image fun q ↦ b (e₁ s) q
    l ++ [Classical.choose (hex_next (l.getD (l.length - 1) 0) used)]
  let chain : ℕ → List ℕ := fun k ↦ step^[k] [Classical.choose (hex_next 0 F₀)]
  have hlen : ∀ k, (chain k).length = k + 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show chain (k + 1) = step (chain k) from Function.iterate_succ_apply' step k _]
      simp [step, ih]
  let g : ℕ → ℕ := fun i ↦ (chain i).getD i 0
  have hpref : ∀ {i k : ℕ}, i ≤ k → (chain k).getD i 0 = g i := by
    intro i k hik
    induction hik with
    | refl => rfl
    | @step m hm ih =>
      rw [show chain (m + 1) = step (chain m) from Function.iterate_succ_apply' step m _]
      dsimp only [step]
      have hlt : i < (chain m).length := by rw [hlen]; exact Nat.lt_succ_of_le hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih
  have hstep_val : ∀ k, g (k + 1) =
      Classical.choose (hex_next (g k) (F₀ ∪ (chain k).toFinset.biUnion fun s ↦
        (Finset.univ \ C).image fun q ↦ b (e₁ s) q)) := fun k ↦ by
    dsimp only [g]
    rw [show chain (k + 1) = step (chain k) from Function.iterate_succ_apply' step k _]
    dsimp only [step]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen])]
    simp [hlen]
  refine ⟨e₁ ∘ g, C, he₁.comp (strictMono_nat_of_lt_succ fun i ↦ ?_),
    fun q hq i ↦ (hC₁ q hq (g i)).trans (hC₁ q hq (g 0)).symm,
    fun q hq i hmem ↦ ?_, fun q hq q' hq' i heq ↦ ?_, fun {i j} hij q₁ hq₁ q₂ hq₂ heq ↦ ?_⟩
  · rw [hstep_val]; exact (Classical.choose_spec (hex_next (g i) _)).1
  · dsimp only [Function.comp_apply] at hmem
    cases i with
    | zero => exact (Classical.choose_spec (hex_next 0 F₀)).2 q hq (Finset.mem_union_left _ hmem)
    | succ i =>
      rw [hstep_val] at hmem
      exact (Classical.choose_spec (hex_next (g i) _)).2 q hq
        (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
  · dsimp only [Function.comp_apply] at heq
    have hmem : b (e₁ (g i)) q ∈ F₀ := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q', hq', (hC₁ q' hq' (g 0)).symm.trans heq.symm⟩)
    cases i with
    | zero => exact (Classical.choose_spec (hex_next 0 F₀)).2 q hq hmem
    | succ i =>
      rw [hstep_val] at hmem
      exact (Classical.choose_spec (hex_next (g i) _)).2 q hq (Finset.mem_union_left _ hmem)
  · dsimp only [Function.comp_apply] at heq
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hij)) with
      ⟨j', rfl⟩
    rw [hstep_val] at heq
    have hgi_mem : g i ∈ (chain j').toFinset := by
      have hlt : i < (chain j').length := by
        rw [hlen]; exact Nat.lt_succ_of_le (Nat.lt_succ_iff.mp hij)
      have hget : (chain j')[i]? = some (g i) := by
        rw [List.getElem?_eq_getElem hlt]
        have hp := hpref (Nat.lt_succ_iff.mp hij)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hp
        simpa using hp
      exact List.mem_toFinset.mpr (List.mem_of_getElem? hget)
    let Uj : Finset M := F₀ ∪ (chain j').toFinset.biUnion fun s ↦
      (Finset.univ \ C).image fun q ↦ b (e₁ s) q
    have hmem : b (e₁ (Classical.choose (hex_next (g j') Uj))) q₂ ∈ Uj := by
      rw [← heq]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g i, hgi_mem,
        Finset.mem_image.mpr ⟨q₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq₁⟩, rfl⟩⟩)
    exact (Classical.choose_spec (hex_next (g j') Uj)).2 q₂ hq₂ hmem

private lemma not_hasLocalDRankAtLeast_of_rado_ext {M : Type w} [Language.graph.Structure M]
    {G : SimpleGraph M} (hG : ∀ x y : M, Structure.RelMap Language.adj ![x, y] ↔ G.Adj x y)
    (hExt : G.HasExtensionProperty) {m n : ℕ} {φ : Language.graph.Formula (Fin m ⊕ Fin n)}
    (good : Finset (QFGraphType m n))
    (hφ : ∀ v : Fin m ⊕ Fin n → M, φ.Realize v ↔ qfTypeOf v ∈ good) {k : ℕ} :
    ∀ (d : ℕ) (S : Finset (Fin m)) (c : Fin m → M), m - S.card = d →
      ¬ HasLocalDRankAtLeast M φ k {a : Fin m → M | ∀ p ∈ S, a p = c p} (d + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro S c hd hr
    have hcard : S.card = m := by
      have hle : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      omega
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    rcases hasLocalDRankAtLeast_succ.mp hr with ⟨_, b, hinc, hsub⟩
    refine Formula.isKInconsistentIn_iff.mp hinc (Finset.range k) (Finset.card_range k)
      ⟨c, fun i _ ↦ ?_⟩
    obtain ⟨a, haX, haφ⟩ := (hsub i).nonempty
    have hac : a = c := funext fun p ↦ haX p (hS ▸ Finset.mem_univ p)
    exact hac ▸ haφ
  | succ d ih =>
    intro S c hd hr
    rcases hasLocalDRankAtLeast_succ.mp hr with ⟨_, b, hinc, hsub⟩
    have hgood_ne : good.Nonempty := by
      obtain ⟨a, _, haφ⟩ := (hsub 0).nonempty
      exact ⟨qfTypeOf (Sum.elim a (b 0)), (hφ _).mp haφ⟩
    have hsplit_i : ∀ i : ℕ, ∃ τ ∈ good,
        HasLocalDRankAtLeast M φ k
          ({a : Fin m → M | ∀ p ∈ S, a p = c p} ∩
            {a | qfTypeOf (Sum.elim a (b i)) = τ}) (d + 1) := fun i ↦ by
      have hcov : ({a : Fin m → M | ∀ p ∈ S, a p = c p} ∩ {a | φ.Realize (Sum.elim a (b i))}) =
          ⋃ τ ∈ good, ({a : Fin m → M | ∀ p ∈ S, a p = c p} ∩
            {a | qfTypeOf (Sum.elim a (b i)) = τ}) := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hφ]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, h2, h1, rfl⟩, fun ⟨_, hτ, h1, h2⟩ ↦ ⟨h1, h2 ▸ hτ⟩⟩
      have hsi := hsub i; rw [hcov] at hsi
      exact hsi.biUnion_finset_split hgood_ne
    choose τi hτi_mem hτi_rk using hsplit_i
    have hinf_ex : ∃ τ ∈ good, {i : ℕ | τi i = τ}.Infinite := by
      by_contra hnot; push Not at hnot
      have huniv : (Set.univ : Set ℕ) ⊆ ⋃ τ ∈ good, {i : ℕ | τi i = τ} := fun i _ ↦
        Set.mem_biUnion (hτi_mem i) rfl
      exact Set.infinite_univ (((Finset.finite_toSet good).biUnion hnot).subset huniv)
    rcases hinf_ex with ⟨τ, hτ_good, hI_inf⟩
    let b₁ : ℕ → Fin n → M := b ∘ Nat.nth (· ∈ {i : ℕ | τi i = τ})
    have hinc₁ : φ.IsKInconsistentIn M k b₁ :=
      isKInconsistentIn_comp_inj hinc (Nat.nth_strictMono hI_inf).injective
    have hrk₁ : ∀ i : ℕ, HasLocalDRankAtLeast M φ k
        ({a : Fin m → M | ∀ p ∈ S, a p = c p} ∩
          {a | qfTypeOf (Sum.elim a (b₁ i)) = τ}) (d + 1) := fun i ↦ by
      have hi : τi (Nat.nth (· ∈ {i : ℕ | τi i = τ}) i) = τ := Nat.nth_mem_of_infinite hI_inf i
      exact hi ▸ hτi_rk (Nat.nth (· ∈ {i : ℕ | τi i = τ}) i)
    by_cases hpin : ∃ p ∉ S, ∃ q : Fin n, τ.eqRel (Sum.inl p) (Sum.inr q) = true
    · rcases hpin with ⟨p, hpS, q, hpq⟩
      let S' := insert p S
      let c' := Function.update c p (b₁ 0 q)
      have hsub' : ({a : Fin m → M | ∀ p' ∈ S, a p' = c p'} ∩
          {a | qfTypeOf (Sum.elim a (b₁ 0)) = τ}) ⊆
          {a : Fin m → M | ∀ p' ∈ S', a p' = c' p'} := fun a ⟨haS, haτ⟩ p' hp' ↦ by
        rcases Finset.mem_insert.mp hp' with rfl | hp'S
        · simp only [c', Function.update_self]
          have h1 := congrFun (congrFun (congrArg QFGraphType.eqRel haτ) (Sum.inl p')) (Sum.inr q)
          rw [hpq] at h1
          dsimp only [qfTypeOf, Sum.elim_inl, Sum.elim_inr] at h1
          exact of_decide_eq_true h1
        · dsimp only [c']
          rw [Function.update_of_ne (fun heq : p' = p ↦ hpS (heq ▸ hp'S))]; exact haS p' hp'S
      have hcard' : m - S'.card = d := by rw [Finset.card_insert_of_notMem hpS]; omega
      exact ih S' c' hcard' ((hrk₁ 0).mono_set hsub')
    · push Not at hpin
      obtain ⟨e, C, he, hC_const, _, hC_notC, hC_disj⟩ :=
        exists_clean_subseq (S.image c) b₁
      let b₂ : ℕ → Fin n → M := b₁ ∘ e
      have hinc₂ : φ.IsKInconsistentIn M k b₂ := isKInconsistentIn_comp_inj hinc₁ he.injective
      have hex_a : ∀ i : ℕ, ∃ a : Fin m → M,
          (∀ p ∈ S, a p = c p) ∧ qfTypeOf (Sum.elim a (b₂ i)) = τ := fun i ↦
        (hrk₁ (e i)).nonempty
      choose aWit haWitS haWitτ using hex_a
      have hτ_eq : ∀ (i : ℕ) (z₁ z₂ : Fin m ⊕ Fin n),
          τ.eqRel z₁ z₂ = true ↔ Sum.elim (aWit i) (b₂ i) z₁ = Sum.elim (aWit i) (b₂ i) z₂ :=
        fun i z₁ z₂ ↦ by
          have h1 := congrFun (congrFun (congrArg QFGraphType.eqRel (haWitτ i)) z₁) z₂
          rw [← h1]; simp [qfTypeOf]
      have hτ_adj : ∀ (i : ℕ) (z₁ z₂ : Fin m ⊕ Fin n),
          τ.adjRel z₁ z₂ = true ↔ G.Adj (Sum.elim (aWit i) (b₂ i) z₁)
            (Sum.elim (aWit i) (b₂ i) z₂) := fun i z₁ z₂ ↦ by
        have h1 := congrFun (congrFun (congrArg QFGraphType.adjRel (haWitτ i)) z₁) z₂
        rw [← h1]; simp [qfTypeOf, hG]
      have build_a : ∀ r ≤ m, ∃ a : Fin m → M,
          (∀ p ∈ S, a p = c p) ∧
          (∀ p₁ p₂ : Fin m, (p₁.val < r ∨ p₁ ∈ S) → (p₂.val < r ∨ p₂ ∈ S) →
            (a p₁ = a p₂ ↔ τ.eqRel (Sum.inl p₁) (Sum.inl p₂) = true) ∧
            (G.Adj (a p₁) (a p₂) ↔ τ.adjRel (Sum.inl p₁) (Sum.inl p₂) = true)) ∧
          (∀ (p : Fin m), (p.val < r ∨ p ∈ S) → ∀ (j : Fin k) (q : Fin n),
            (a p = b₂ j.val q ↔ τ.eqRel (Sum.inl p) (Sum.inr q) = true) ∧
            (G.Adj (a p) (b₂ j.val q) ↔ τ.adjRel (Sum.inl p) (Sum.inr q) = true)) := by
        intro r hr_le
        induction r with
        | zero =>
          refine ⟨c, fun _ _ ↦ rfl, fun p₁ p₂ h₁ h₂ ↦ ?_, fun p hp j q ↦ ?_⟩
          · have hp₁ : p₁ ∈ S := h₁.resolve_left (Nat.not_lt_zero _)
            have hp₂ : p₂ ∈ S := h₂.resolve_left (Nat.not_lt_zero _)
            rw [← haWitS 0 p₁ hp₁, ← haWitS 0 p₂ hp₂]
            exact ⟨(hτ_eq 0 (Sum.inl p₁) (Sum.inl p₂)).symm,
              (hτ_adj 0 (Sum.inl p₁) (Sum.inl p₂)).symm⟩
          · have hpS : p ∈ S := hp.resolve_left (Nat.not_lt_zero _)
            rw [← haWitS j.val p hpS]
            exact ⟨(hτ_eq j.val (Sum.inl p) (Sum.inr q)).symm,
              (hτ_adj j.val (Sum.inl p) (Sum.inr q)).symm⟩
        | succ r ihr =>
          obtain ⟨a, haS, ha_xx, ha_xy⟩ := ihr (Nat.le_of_succ_le hr_le)
          let p₀ : Fin m := ⟨r, hr_le⟩
          by_cases hp₀S : p₀ ∈ S
          · refine ⟨a, haS, fun p₁ p₂ h₁ h₂ ↦ ha_xx p₁ p₂ ?_ ?_,
              fun p hp j q ↦ ha_xy p ?_ j q⟩
            · exact h₁.elim (fun h ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
                Or.inl (fun heq ↦ Or.inr ((Fin.ext (show p₁.val = p₀.val from heq)) ▸ hp₀S))) Or.inr
            · exact h₂.elim (fun h ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
                Or.inl (fun heq ↦ Or.inr ((Fin.ext (show p₂.val = p₀.val from heq)) ▸ hp₀S))) Or.inr
            · exact hp.elim (fun h ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
                Or.inl (fun heq ↦ Or.inr ((Fin.ext (show p.val = p₀.val from heq)) ▸ hp₀S))) Or.inr
          · by_cases hdup : ∃ p' : Fin m, (p'.val < r ∨ p' ∈ S) ∧
                τ.eqRel (Sum.inl p₀) (Sum.inl p') = true
            · rcases hdup with ⟨p', hp'D, hp'eq⟩
              have haje : ∀ j : ℕ, aWit j p₀ = aWit j p' := fun j ↦
                (hτ_eq j (Sum.inl p₀) (Sum.inl p')).mp hp'eq
              refine ⟨Function.update a p₀ (a p'), fun p hp ↦ by
                rw [Function.update_of_ne (fun h : p = p₀ ↦ hp₀S (h ▸ hp))]; exact haS p hp, ?_, ?_⟩
              · have hred : ∀ p : Fin m, p.val < r + 1 ∨ p ∈ S →
                    ∃ p₁ : Fin m, (p₁.val < r ∨ p₁ ∈ S) ∧
                      Function.update a p₀ (a p') p = a p₁ ∧
                      ∀ j : ℕ, aWit j p = aWit j p₁ := fun p hp ↦ by
                  by_cases hpp : p = p₀
                  · subst hpp; exact ⟨p', hp'D, Function.update_self _ _ _, haje⟩
                  · refine ⟨p, hp.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                      (Nat.lt_succ_iff.mp h) (fun h' ↦ hpp (Fin.ext h')))) Or.inr,
                      Function.update_of_ne hpp _ _, fun _ ↦ rfl⟩
                intro p₁ p₂ h₁ h₂
                obtain ⟨q₁, hq₁D, hq₁a, hq₁w⟩ := hred p₁ h₁
                obtain ⟨q₂, hq₂D, hq₂a, hq₂w⟩ := hred p₂ h₂
                rw [hq₁a, hq₂a, (ha_xx q₁ q₂ hq₁D hq₂D).1, (ha_xx q₁ q₂ hq₁D hq₂D).2]
                exact ⟨by rw [hτ_eq 0, hτ_eq 0]; simp [hq₁w 0, hq₂w 0],
                  by rw [hτ_adj 0, hτ_adj 0]; simp [hq₁w 0, hq₂w 0]⟩
              · intro p hp j q
                by_cases hpp : p = p₀
                · subst hpp
                  rw [Function.update_self, (ha_xy p' hp'D j q).1, (ha_xy p' hp'D j q).2]
                  exact ⟨by rw [hτ_eq j.val, hτ_eq j.val]; simp [haje j.val],
                    by rw [hτ_adj j.val, hτ_adj j.val]; simp [haje j.val]⟩
                · have hpD : p.val < r ∨ p ∈ S := hp.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ hpp (Fin.ext h')))) Or.inr
                  rw [Function.update_of_ne hpp]; exact ha_xy p hpD j q
            · push Not at hdup
              let D : Finset (Fin m) := Finset.univ.filter fun p ↦ p.val < r ∨ p ∈ S
              let Idx := ↥D ⊕ (Fin k × Fin n)
              let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
              let vals : Fin (Fintype.card Idx) → M := fun t ↦ match eIdx t with
                | Sum.inl p => a p.1
                | Sum.inr (j, q) => b₂ j.val q
              let req : Fin (Fintype.card Idx) → Prop := fun t ↦ match eIdx t with
                | Sum.inl p => τ.adjRel (Sum.inl p₀) (Sum.inl p.1) = true
                | Sum.inr (_, q) => τ.adjRel (Sum.inl p₀) (Sum.inr q) = true
              have hreq_compat : ∀ t₁ t₂, vals t₁ = vals t₂ → (req t₁ ↔ req t₂) := by
                intro t₁ t₂ hval
                dsimp only [vals, req] at hval ⊢
                cases h1 : eIdx t₁ <;> cases h2 : eIdx t₂ <;> rw [h1, h2] at hval
                · rename_i p₁ p₂
                  dsimp only at hval ⊢
                  have hp₁ := (Finset.mem_filter.mp p₁.2).2
                  have hp₂ := (Finset.mem_filter.mp p₂.2).2
                  have he : aWit 0 p₁.1 = aWit 0 p₂.1 :=
                    (hτ_eq 0 (Sum.inl p₁.1) (Sum.inl p₂.1)).mp ((ha_xx p₁.1 p₂.1 hp₁ hp₂).1.mp hval)
                  rw [hτ_adj 0, hτ_adj 0]; simp [he]
                · rename_i p₁ jq₂; rcases jq₂ with ⟨j₂, q₂⟩
                  dsimp only at hval ⊢
                  have hp₁ := (Finset.mem_filter.mp p₁.2).2
                  have he : aWit j₂.val p₁.1 = b₂ j₂.val q₂ :=
                    (hτ_eq j₂.val (Sum.inl p₁.1) (Sum.inr q₂)).mp
                      ((ha_xy p₁.1 hp₁ j₂ q₂).1.mp hval)
                  rw [hτ_adj j₂.val, hτ_adj j₂.val]; simp [he]
                · rename_i jq₁ p₂; rcases jq₁ with ⟨j₁, q₁⟩
                  dsimp only at hval ⊢
                  have hp₂ := (Finset.mem_filter.mp p₂.2).2
                  have he : aWit j₁.val p₂.1 = b₂ j₁.val q₁ :=
                    (hτ_eq j₁.val (Sum.inl p₂.1) (Sum.inr q₁)).mp
                      ((ha_xy p₂.1 hp₂ j₁ q₁).1.mp hval.symm)
                  rw [hτ_adj j₁.val, hτ_adj j₁.val]; simp [he]
                · rename_i jq₁ jq₂; rcases jq₁ with ⟨j₁, q₁⟩; rcases jq₂ with ⟨j₂, q₂⟩
                  dsimp only at hval ⊢
                  by_cases hj : j₁ = j₂
                  · subst hj
                    rw [hτ_adj j₁.val, hτ_adj j₁.val]; simp [hval]
                  · have hq₁C : q₁ ∈ C := by
                      by_contra hq₁
                      by_cases hq₂ : q₂ ∈ C
                      · exact hC_notC q₁ hq₁ q₂ hq₂ j₁.val
                          (hval.trans (hC_const q₂ hq₂ j₂.val))
                      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
                        · exact hC_disj hlt q₁ hq₁ q₂ hq₂ hval
                        · exact hC_disj hlt q₂ hq₂ q₁ hq₁ hval.symm
                    have hq₂C : q₂ ∈ C := by
                      by_contra hq₂
                      exact hC_notC q₂ hq₂ q₁ hq₁C j₂.val
                        (hval.symm.trans (hC_const q₁ hq₁C j₁.val))
                    have h0 : b₂ 0 q₁ = b₂ 0 q₂ :=
                      (hC_const q₁ hq₁C j₁.val).symm.trans (hval.trans (hC_const q₂ hq₂C j₂.val))
                    rw [hτ_adj 0, hτ_adj 0]; simp [h0]
              obtain ⟨w, hw_ne, hw_adj⟩ := hExt.exists_adj_iff vals req hreq_compat
              refine ⟨Function.update a p₀ w, fun p hp ↦ by
                rw [Function.update_of_ne (fun h : p = p₀ ↦ hp₀S (h ▸ hp))]; exact haS p hp, ?_, ?_⟩
              · intro p₁ p₂ h₁ h₂
                by_cases h1p : p₁ = p₀ <;> by_cases h2p : p₂ = p₀
                · subst h1p; subst h2p
                  simp only [Function.update_self, true_iff, G.loopless.irrefl, false_iff]
                  exact ⟨(hτ_eq 0 (Sum.inl p₀) (Sum.inl p₀)).mpr rfl,
                    fun h ↦ G.loopless.irrefl _ ((hτ_adj 0 (Sum.inl p₀) (Sum.inl p₀)).mp h)⟩
                · subst h1p
                  have hp₂D : p₂.val < r ∨ p₂ ∈ S := h₂.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ h2p (Fin.ext h')))) Or.inr
                  rw [Function.update_self, Function.update_of_ne h2p]
                  let t₂ := eIdx.symm
                    (Sum.inl ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂D⟩⟩)
                  have hne := hw_ne t₂
                  have had := hw_adj t₂
                  simp only [vals, req, t₂, Equiv.apply_symm_apply] at hne had
                  exact ⟨⟨fun h ↦ absurd h hne, fun h ↦ absurd h (hdup p₂ hp₂D)⟩, had⟩
                · subst h2p
                  have hp₁D : p₁.val < r ∨ p₁ ∈ S := h₁.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ h1p (Fin.ext h')))) Or.inr
                  rw [Function.update_self, Function.update_of_ne h1p]
                  let t₁ := eIdx.symm
                    (Sum.inl ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁D⟩⟩)
                  have hne := hw_ne t₁
                  have had := hw_adj t₁
                  simp only [vals, req, t₁, Equiv.apply_symm_apply] at hne had
                  have hsym_eq : τ.eqRel (Sum.inl p₁) (Sum.inl p₀) = true ↔
                      τ.eqRel (Sum.inl p₀) (Sum.inl p₁) = true := by
                    rw [hτ_eq 0, hτ_eq 0]; exact eq_comm
                  have hsym_adj : τ.adjRel (Sum.inl p₁) (Sum.inl p₀) = true ↔
                      τ.adjRel (Sum.inl p₀) (Sum.inl p₁) = true := by
                    rw [hτ_adj 0, hτ_adj 0]; exact G.adj_comm _ _
                  exact ⟨⟨fun h ↦ absurd h.symm hne,
                    fun h ↦ absurd (hsym_eq.mp h) (hdup p₁ hp₁D)⟩,
                    by rw [G.adj_comm, hsym_adj]; exact had⟩
                · have hp₁D : p₁.val < r ∨ p₁ ∈ S := h₁.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ h1p (Fin.ext h')))) Or.inr
                  have hp₂D : p₂.val < r ∨ p₂ ∈ S := h₂.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ h2p (Fin.ext h')))) Or.inr
                  rw [Function.update_of_ne h1p, Function.update_of_ne h2p]
                  exact ha_xx p₁ p₂ hp₁D hp₂D
              · intro p hp j q
                by_cases hpp : p = p₀
                · subst hpp
                  rw [Function.update_self]
                  let t := eIdx.symm (Sum.inr (j, q))
                  have hne := hw_ne t
                  have had := hw_adj t
                  simp only [vals, req, t, Equiv.apply_symm_apply] at hne had
                  exact ⟨⟨fun h ↦ absurd h hne, fun h ↦ absurd h (hpin p₀ hp₀S q)⟩, had⟩
                · have hpD : p.val < r ∨ p ∈ S := hp.elim (fun h ↦ Or.inl (Nat.lt_of_le_of_ne
                    (Nat.lt_succ_iff.mp h) (fun h' ↦ hpp (Fin.ext h')))) Or.inr
                  rw [Function.update_of_ne hpp]; exact ha_xy p hpD j q
      obtain ⟨aStar, _, haStar_xx, haStar_xy⟩ := build_a m le_rfl
      refine Formula.isKInconsistentIn_iff.mp hinc₂ (Finset.range k) (Finset.card_range k)
        ⟨aStar, fun j hj ↦ ?_⟩
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [hφ]
      have htype : qfTypeOf (Sum.elim aStar (b₂ j)) = τ := by
        cases hτ : τ with | mk eqR adjR =>
        simp only [qfTypeOf, QFGraphType.mk.injEq]
        constructor <;> funext z₁ z₂
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          cases z₁ with
          | inl p₁ => cases z₂ with
            | inl p₂ => simpa [hτ] using (haStar_xx p₁ p₂ (Or.inl p₁.isLt) (Or.inl p₂.isLt)).1
            | inr q₂ => simpa [hτ] using (haStar_xy p₁ (Or.inl p₁.isLt) ⟨j, hjlt⟩ q₂).1
          | inr q₁ => cases z₂ with
            | inl p₂ =>
              have h := (haStar_xy p₂ (Or.inl p₂.isLt) ⟨j, hjlt⟩ q₁).1
              have hsym := (hτ_eq j (Sum.inr q₁) (Sum.inl p₂)).trans
                (eq_comm.trans (hτ_eq j (Sum.inl p₂) (Sum.inr q₁)).symm)
              rw [hτ] at h hsym; exact eq_comm.trans (h.trans hsym.symm)
            | inr q₂ => simpa [hτ] using (hτ_eq j (Sum.inr q₁) (Sum.inr q₂)).symm
        · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hG]
          cases z₁ with
          | inl p₁ => cases z₂ with
            | inl p₂ => simpa [hτ] using (haStar_xx p₁ p₂ (Or.inl p₁.isLt) (Or.inl p₂.isLt)).2
            | inr q₂ => simpa [hτ] using (haStar_xy p₁ (Or.inl p₁.isLt) ⟨j, hjlt⟩ q₂).2
          | inr q₁ => cases z₂ with
            | inl p₂ =>
              have h := (haStar_xy p₂ (Or.inl p₂.isLt) ⟨j, hjlt⟩ q₁).2
              have hsym := (hτ_adj j (Sum.inr q₁) (Sum.inl p₂)).trans
                ((G.adj_comm _ _).trans (hτ_adj j (Sum.inl p₂) (Sum.inr q₁)).symm)
              rw [hτ] at h hsym; exact (G.adj_comm _ _).trans (h.trans hsym.symm)
            | inr q₂ => simpa [hτ] using (hτ_adj j (Sum.inr q₁) (Sum.inr q₂)).symm
      rwa [htype]

/-- **Simplicity of the Rado Random Graph**: the complete first-order theory of the countable
Rado random graph `TauCeti.radoGraph` is simple (every partitioned formula has local `D`-rank
at most the number of object variables). -/
theorem isSimpleTheory_radoGraph :
    IsSimpleTheory (@Language.completeTheory Language.graph ℕ TauCeti.radoGraph.structure) := by
  rw [isSimpleTheory_iff]
  intro m n φ
  rw [isSimpleFormula_iff, hasTreeProperty_iff]
  rintro ⟨k, htp⟩
  have hk : 2 ≤ k := (hasTreePropertyAt_iff.mp htp).1
  have hle : theoryLocalDRank (@Language.completeTheory Language.graph ℕ
      TauCeti.radoGraph.structure) φ k ≤ (m : ℕ∞) := by
    rw [theoryLocalDRank_le_coe_iff]
    rintro ⟨M, hS, hN, hM, hr⟩
    let _ : Language.graph.Structure M := hS
    have _ : Nonempty M := hN
    have _ : M ⊨ (@Language.completeTheory Language.graph ℕ TauCeti.radoGraph.structure) := hM
    obtain ⟨⟨G, hG, hExt⟩, hQE⟩ := radoGraph_model_qe_and_ext (M := M)
    obtain ⟨good, hgood⟩ := hQE φ
    have hX : ({a : Fin m → M | ∀ p ∈ (∅ : Finset (Fin m)), a p = Classical.arbitrary M}) =
        Set.univ := by ext a; simp
    exact not_hasLocalDRankAtLeast_of_rado_ext hG hExt good hgood m ∅
      (fun _ ↦ Classical.arbitrary M) (by simp) (hX.symm ▸ hr)
  exact (not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top hk).mpr
    (hle.trans_lt (ENat.natCast_lt_top m)) htp

/-- **Separation of Simplicity from NIP**: there exists a satisfiable complete first-order theory
that is simple yet fails to be NIP (witnessed by the Rado random graph). -/
theorem exists_simple_not_nip_theory :
    ∃ (T : Language.graph.Theory),
      T.IsSatisfiable ∧ T.IsComplete ∧ IsSimpleTheory T ∧ ¬ IsNIPTheory T := by
  let _ := TauCeti.radoGraph.structure
  exact ⟨Language.graph.completeTheory ℕ,
    ⟨Theory.ModelType.of (Language.graph.completeTheory ℕ) ℕ⟩,
    completeTheory.isComplete Language.graph ℕ, isSimpleTheory_radoGraph,
    not_isNIPTheory_radoGraph⟩

end RadoSimplicity

end CanonicalSeparations

/-! ### 2. Abstract Adler–Kim–Pillay Independence Axioms -/

section AdlerKimPillay

variable {L : Language.{u, v}}

/-- Automorphism invariance of a ternary independence relation `Ind A B C` ($A \perp_C B$) on
subsets of an `L`-structure `M`. -/
def IsAutInvariant (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : Prop :=
  ∀ (σ : M ≃[L] M) (A B C : Set M), Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C

/-- Definitional equality for `IsAutInvariant`. -/
theorem isAutInvariant_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : IsAutInvariant L Ind =
      (∀ (σ : M ≃[L] M) (A B C : Set M), Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C) := by rfl

/-- Unfolding equivalence for `IsAutInvariant`. -/
@[grind =] theorem isAutInvariant_iff {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} : IsAutInvariant L Ind ↔
      ∀ (σ : M ≃[L] M) (A B C : Set M), Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C := by rfl

/-- Finite-set extension axiom for a ternary independence relation on an `L`-structure `M`:
whenever `A, B, C, D` are finite subsets with `B ⊆ D` and `Ind A B C`, there exists an
`L`-automorphism fixing `B ∪ C` pointwise that moves `A` to be independent from `D` over `C`. -/
def HasFiniteExtension (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : Prop :=
  ∀ ⦃A B C D : Set M⦄, A.Finite → B.Finite → C.Finite → D.Finite →
    B ⊆ D → Ind A B C →
    ∃ σ : M ≃[L] M, (∀ x ∈ B ∪ C, σ x = x) ∧ Ind (σ '' A) D C

/-- Definitional equality for `HasFiniteExtension`. -/
theorem hasFiniteExtension_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : HasFiniteExtension L Ind =
      (∀ ⦃A B C D : Set M⦄, A.Finite → B.Finite → C.Finite → D.Finite →
        B ⊆ D → Ind A B C →
        ∃ σ : M ≃[L] M, (∀ x ∈ B ∪ C, σ x = x) ∧ Ind (σ '' A) D C) := by rfl

/-- Unfolding equivalence for `HasFiniteExtension`. -/
@[grind =] theorem hasFiniteExtension_iff {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} : HasFiniteExtension L Ind ↔
      ∀ ⦃A B C D : Set M⦄, A.Finite → B.Finite → C.Finite → D.Finite →
        B ⊆ D → Ind A B C →
        ∃ σ : M ≃[L] M, (∀ x ∈ B ∪ C, σ x = x) ∧ Ind (σ '' A) D C := by rfl

/-- Finite local character for a ternary independence relation: for every finite `A` and every
set `B`, there exists a finite subset `B₀ ⊆ B` with `Ind A B B₀`. -/
def HasFiniteLocalCharacter {M : Type w} (Ind : Set M → Set M → Set M → Prop) : Prop :=
  ∀ ⦃A B : Set M⦄, A.Finite → ∃ B₀ ⊆ B, B₀.Finite ∧ Ind A B B₀

/-- Definitional equality for `HasFiniteLocalCharacter`. -/
theorem hasFiniteLocalCharacter_def {M : Type w} (Ind : Set M → Set M → Set M → Prop) :
    HasFiniteLocalCharacter Ind =
      (∀ ⦃A B : Set M⦄, A.Finite → ∃ B₀ ⊆ B, B₀.Finite ∧ Ind A B B₀) := by rfl

/-- Unfolding equivalence for `HasFiniteLocalCharacter`. -/
@[grind =] theorem hasFiniteLocalCharacter_iff {M : Type w}
    {Ind : Set M → Set M → Set M → Prop} : HasFiniteLocalCharacter Ind ↔
      ∀ ⦃A B : Set M⦄, A.Finite → ∃ B₀ ⊆ B, B₀.Finite ∧ Ind A B B₀ := by rfl

/-- **Adler–Kim–Pillay Abstract Independence Axioms**: packages automorphism invariance,
Kim–Pillay abstract independence (base reflexivity, monotonicity, base monotonicity, transitivity,
symmetry, finite character), Adler normality, finite-set extension, and finite local character. -/
def IsAdlerKimPillayIndependence (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : Prop :=
  IsAutInvariant L Ind ∧
  FirstOrder.Independence.IsAbstractIndependence Ind ∧
  FirstOrder.Independence.IsNormal Ind ∧
  HasFiniteExtension L Ind ∧
  HasFiniteLocalCharacter Ind

/-- Definitional equality for `IsAdlerKimPillayIndependence`. -/
theorem isAdlerKimPillayIndependence_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (Ind : Set M → Set M → Set M → Prop) : IsAdlerKimPillayIndependence L Ind =
      (IsAutInvariant L Ind ∧
       FirstOrder.Independence.IsAbstractIndependence Ind ∧
       FirstOrder.Independence.IsNormal Ind ∧
       HasFiniteExtension L Ind ∧
       HasFiniteLocalCharacter Ind) := by rfl

/-- Unfolding equivalence for `IsAdlerKimPillayIndependence`. -/
@[grind =] theorem isAdlerKimPillayIndependence_iff {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} : IsAdlerKimPillayIndependence L Ind ↔
      IsAutInvariant L Ind ∧
      FirstOrder.Independence.IsAbstractIndependence Ind ∧
      FirstOrder.Independence.IsNormal Ind ∧
      HasFiniteExtension L Ind ∧
      HasFiniteLocalCharacter Ind := by rfl

/-- Derived calculus for `IsAdlerKimPillayIndependence`: automorphism invariance. -/
theorem IsAdlerKimPillayIndependence.aut_invariant {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    (σ : M ≃[L] M) {A B C : Set M} : Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C :=
  h.1 σ A B C

/-- Derived calculus for `IsAdlerKimPillayIndependence`: two-sided monotonicity. -/
theorem IsAdlerKimPillayIndependence.mono {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A A' B B' C : Set M} (hA : A' ⊆ A) (hB : B' ⊆ B) (hInd : Ind A B C) : Ind A' B' C :=
  h.2.1.mono hInd hA hB

/-- Derived calculus for `IsAdlerKimPillayIndependence`: right base monotonicity. -/
theorem IsAdlerKimPillayIndependence.base_mono {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A B C D : Set M} (hCD : C ⊆ D) (hDB : D ⊆ B ∪ C) (hInd : Ind A B C) : Ind A B D :=
  h.2.1.2.2.1 hInd hCD hDB

/-- Derived calculus for `IsAdlerKimPillayIndependence`: symmetry. -/
theorem IsAdlerKimPillayIndependence.symm {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A B C : Set M} (hInd : Ind A B C) : Ind B A C :=
  h.2.1.2.2.2.2.1 hInd

/-- Derived calculus for `IsAdlerKimPillayIndependence`: unrestricted right transitivity using
normality. -/
theorem IsAdlerKimPillayIndependence.trans_right {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A B C D : Set M} (hCD : C ⊆ D) (hAD : Ind A D C) (hAB : Ind A B D) :
    Ind A B C :=
  h.2.1.right_trans_of_isNormal h.2.2.1 hCD hAD hAB

/-- Derived calculus for `IsAdlerKimPillayIndependence`: unrestricted left transitivity using
normality. -/
theorem IsAdlerKimPillayIndependence.trans_left {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A B C D : Set M} (hCD : C ⊆ D) (hDB : Ind D B C) (hAB : Ind A B D) :
    Ind A B C :=
  h.2.1.left_trans_of_isNormal h.2.2.1 hCD hDB hAB

/-- Derived calculus for `IsAdlerKimPillayIndependence`: normality union-base equivalence. -/
theorem IsAdlerKimPillayIndependence.iff_union_base {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A B C : Set M} : Ind A B C ↔ Ind (A ∪ C) (B ∪ C) C :=
  (h.2.1.isNormal_iff_forall_union_base.mp h.2.2.1) A B C

/-- Derived calculus for `IsAdlerKimPillayIndependence`: unconditional existence of an
independent conjugate of any finite `A` over any finite `C` against any finite `D`. -/
theorem IsAdlerKimPillayIndependence.exists_independent_over_finite {M : Type w} [L.Structure M]
    {Ind : Set M → Set M → Set M → Prop} (h : IsAdlerKimPillayIndependence L Ind)
    {A C D : Set M} (hA : A.Finite) (hC : C.Finite) (hD : D.Finite) :
    ∃ σ : M ≃[L] M, (∀ x ∈ C, σ x = x) ∧ Ind (σ '' A) D C := by
  have hBase : Ind A C C := h.2.1.1.1 A C
  obtain ⟨σ, hσ, hInd⟩ := h.2.2.2.1 hA hC hC (hD.union hC) Set.subset_union_right hBase
  exact ⟨σ, fun x hx ↦ hσ x (Set.mem_union_left _ hx),
    h.mono Set.Subset.rfl Set.subset_union_left hInd⟩

private lemma isAutInvariant_disjointIndependence {M : Type w} [L.Structure M] :
    IsAutInvariant L (FirstOrder.Independence.disjointIndependence (U := M)) := fun σ A B C ↦ by
  simp only [FirstOrder.Independence.disjointIndependence_iff]
  exact ⟨fun h x ⟨hxA, hxB⟩ ↦ by
      rcases h ⟨Set.mem_image_of_mem σ hxA, Set.mem_image_of_mem σ hxB⟩ with ⟨c, hc, hce⟩
      exact (σ.injective hce) ▸ hc,
    fun h y ⟨⟨a, ha, hya⟩, ⟨b, hb, hba⟩⟩ ↦
      hya ▸ Set.mem_image_of_mem σ (h ⟨ha, σ.injective (hba.trans hya.symm) ▸ hb⟩)⟩

/-- **Pure-Set Instantiation**: in any infinite pure set `(M, Language.empty)`, disjointness
independence `FirstOrder.Independence.disjointIndependence` satisfies all Adler–Kim–Pillay
axioms. -/
theorem isAdlerKimPillayIndependence_disjoint_empty (M : Type w) [Infinite M] :
    @IsAdlerKimPillayIndependence Language.empty M Language.emptyStructure
      FirstOrder.Independence.disjointIndependence := by
  classical
  let _ := @Language.emptyStructure M
  refine ⟨isAutInvariant_disjointIndependence,
    FirstOrder.Independence.isAbstractIndependence_disjointIndependence,
    FirstOrder.Independence.isNormal_disjointIndependence,
    fun {A B C D} hA hB hC hD _ hInd ↦ ?_,
    fun {A B} hA ↦ ⟨A ∩ B, Set.inter_subset_right, hA.subset Set.inter_subset_left,
      fun _ hx ↦ hx⟩⟩
  have hAdiff : (A \ (B ∪ C)).Finite := hA.subset Set.sdiff_subset
  let A' : Finset M := hAdiff.toFinset
  let F : Finset M := (hA.union (hB.union (hC.union hD))).toFinset
  have hinf : (Set.univ \ (F : Set M)).Infinite := Set.infinite_univ.sdiff (Finset.finite_toSet F)
  let eA : Fin A'.card ≃ A' := (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
  have hpick : ∀ k : ℕ, ∃ g : Fin k → M, Function.Injective g ∧ ∀ i, g i ∉ (F : Set M) := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨g, hginj, hgF⟩ := ih
      obtain ⟨w, hw⟩ := (hinf.sdiff (Set.finite_range g)).nonempty
      refine ⟨Fin.snoc (α := fun _ ↦ M) g w, fun i j ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          intro hij
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨j', hij.symm⟩ hw.2
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨i', hij⟩ hw.2
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hginj hij)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]; exact hw.1.2
        · rw [Fin.snoc_castSucc]; exact hgF i'
  obtain ⟨g, hginj, hgF⟩ := hpick A'.card
  let f : A' → M := fun x ↦ g (eA.symm x)
  have hf_inj : Function.Injective f := hginj.comp eA.symm.injective
  have hf_notF : ∀ x : A', f x ∉ (F : Set M) := fun x ↦ hgF (eA.symm x)
  have hST : Disjoint (A' : Set M) (Set.range f) := Set.disjoint_left.mpr fun x hxS ⟨y, hy⟩ ↦
    hf_notF y (hy.symm ▸ (hA.union (hB.union (hC.union hD))).mem_toFinset.mpr
      (Or.inl (hAdiff.mem_toFinset.mp hxS).1))
  let swapFun : M → M := fun x ↦
    if hx : x ∈ A' then f ⟨x, hx⟩
    else if hy : ∃ y : A', f y = x then (Classical.choose hy).1
    else x
  have hinv : Function.Involutive swapFun := fun x ↦ by
    by_cases hx : x ∈ A'
    · have h1 : swapFun x = f ⟨x, hx⟩ := dite_eq_left hx
      have hnotA : f ⟨x, hx⟩ ∉ A' := fun h ↦ Set.disjoint_left.mp hST h ⟨⟨x, hx⟩, rfl⟩
      have hex : ∃ y : A', f y = f ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
      rw [h1]; dsimp only [swapFun]; rw [dite_eq_right hnotA, dite_eq_left hex]
      exact congrArg Subtype.val (hf_inj (Classical.choose_spec hex))
    · by_cases hy : ∃ y : A', f y = x
      · have h1 : swapFun x = (Classical.choose hy).1 := by
          dsimp only [swapFun]; rw [dite_eq_right hx, dite_eq_left hy]
        rw [h1]; dsimp only [swapFun]; rw [dite_eq_left (Classical.choose hy).2]
        exact Classical.choose_spec hy
      · have h1 : swapFun x = x := by
          dsimp only [swapFun]; rw [dite_eq_right hx, dite_eq_right hy]
        rw [h1]; exact h1
  let σ : M ≃[Language.empty] M :=
    { toEquiv := hinv.toPerm swapFun
      map_fun' := fun {l} fn _ ↦ Empty.elim fn
      map_rel' := fun {l} r _ ↦ Empty.elim r }
  have hfix : ∀ x ∈ B ∪ C, σ x = x := fun x hxBC ↦ by
    have hxNotA' : x ∉ A' := fun h ↦ (hAdiff.mem_toFinset.mp h).2 hxBC
    have hxF : x ∈ (F : Set M) := (hA.union (hB.union (hC.union hD))).mem_toFinset.mpr
      (Or.inr (hxBC.elim Or.inl (fun hc ↦ Or.inr (Or.inl hc))))
    have hxNotT : ¬ ∃ y : A', f y = x := fun ⟨y, hy⟩ ↦ hf_notF y (hy.symm ▸ hxF)
    change swapFun x = x; dsimp only [swapFun]; rw [dite_eq_right hxNotA', dite_eq_right hxNotT]
  refine ⟨σ, hfix, fun y ⟨⟨a, haA, hya⟩, hyD⟩ ↦ ?_⟩
  by_cases haBC : a ∈ B ∪ C
  · rw [← hya, hfix a haBC]; exact haBC.elim (fun haB ↦ hInd ⟨haA, haB⟩) id
  · exfalso
    have haA' : a ∈ A' := hAdiff.mem_toFinset.mpr ⟨haA, haBC⟩
    have hfa : σ a = f ⟨a, haA'⟩ := dite_eq_left haA'
    have hyF : y ∈ (F : Set M) := (hA.union (hB.union (hC.union hD))).mem_toFinset.mpr
      (Or.inr (Or.inr (Or.inr hyD)))
    exact hf_notF ⟨a, haA'⟩ ((hfa.symm.trans hya).symm ▸ hyF)

/-- **Rado Random Graph Instantiation**: in the countable Rado random graph
`(ℕ, TauCeti.radoGraph.structure)` (a non-stable, non-NIP simple structure), disjointness
independence `FirstOrder.Independence.disjointIndependence` satisfies all Adler–Kim–Pillay
axioms via ultrahomogeneity and the extension property. -/
theorem isAdlerKimPillayIndependence_disjoint_radoGraph :
    @IsAdlerKimPillayIndependence Language.graph ℕ TauCeti.radoGraph.structure
      FirstOrder.Independence.disjointIndependence := by
  classical
  let _ := TauCeti.radoGraph.structure
  refine ⟨isAutInvariant_disjointIndependence,
    FirstOrder.Independence.isAbstractIndependence_disjointIndependence,
    FirstOrder.Independence.isNormal_disjointIndependence,
    fun {A B C D} hA hB hC hD _ hInd ↦ ?_,
    fun {A B} hA ↦ ⟨A ∩ B, Set.inter_subset_right, hA.subset Set.inter_subset_left,
      fun _ hx ↦ hx⟩⟩
  have hAdiff : (A \ (B ∪ C)).Finite := hA.subset Set.sdiff_subset
  let A' : Finset ℕ := hAdiff.toFinset
  let BC : Finset ℕ := (hB.union hC).toFinset
  let DF : Finset ℕ := hD.toFinset
  let eA : Fin A'.card ≃ A' := (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
  have hbuild : ∀ (k : ℕ) (hk : k ≤ A'.card), ∃ g : Fin k → ℕ,
      Function.Injective g ∧
      (∀ i, g i ∉ BC ∧ g i ∉ DF) ∧
      (∀ (i : Fin k) (x : BC),
        TauCeti.radoGraph.Adj (g i) x.1 ↔
          TauCeti.radoGraph.Adj (eA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1 x.1) ∧
      (∀ i j : Fin k,
        TauCeti.radoGraph.Adj (g i) (g j) ↔
          TauCeti.radoGraph.Adj (eA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1
            (eA ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).1) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨g, hginj, hgNot, hgBC, hgPair⟩ := ih (Nat.le_of_succ_le hk)
      let ak : ℕ := (eA ⟨k, hk⟩).1
      let Idx := ↥BC ⊕ ↥DF ⊕ Fin k
      let eI : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
      let vals : Fin (Fintype.card Idx) → ℕ := fun t ↦ match eI t with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl y) => y.1
        | Sum.inr (Sum.inr i) => g i
      let req : Fin (Fintype.card Idx) → Prop := fun t ↦ match eI t with
        | Sum.inl x => TauCeti.radoGraph.Adj ak x.1
        | Sum.inr (Sum.inl y) => TauCeti.radoGraph.Adj ak y.1
        | Sum.inr (Sum.inr i) =>
          TauCeti.radoGraph.Adj ak (eA ⟨i.val, Nat.lt_trans i.isLt hk⟩).1
      have hcompat : ∀ t₁ t₂, vals t₁ = vals t₂ → (req t₁ ↔ req t₂) := by
        intro t₁ t₂ hval; dsimp only [vals, req] at hval ⊢
        rcases h1 : eI t₁ with x₁ | d₁ | i₁ <;> rcases h2 : eI t₂ with x₂ | d₂ | i₂ <;>
          rw [h1, h2] at hval <;> dsimp only at hval ⊢
        · rw [hval]
        · rw [hval]
        · exact absurd (hval ▸ x₁.2) (hgNot i₂).1
        · rw [hval]
        · rw [hval]
        · exact absurd (hval ▸ d₁.2) (hgNot i₂).2
        · exact absurd (hval.symm ▸ x₂.2) (hgNot i₁).1
        · exact absurd (hval.symm ▸ d₂.2) (hgNot i₁).2
        · rw [hginj hval]
      obtain ⟨w, hw_ne, hw_adj⟩ := TauCeti.hasExtensionProperty_radoGraph.exists_adj_iff
        vals req hcompat
      have hwBC : w ∉ BC := fun hw ↦ by simpa [vals] using hw_ne (eI.symm (Sum.inl ⟨w, hw⟩))
      have hwDF : w ∉ DF := fun hw ↦ by
        simpa [vals] using hw_ne (eI.symm (Sum.inr (Sum.inl ⟨w, hw⟩)))
      have hwg : ∀ i : Fin k, w ≠ g i := fun i ↦ by
        simpa [vals] using hw_ne (eI.symm (Sum.inr (Sum.inr i)))
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) g w, fun i j ↦ ?_, fun i ↦ ?_,
        fun i x ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          intro hij
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij (hwg j')
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (hwg i')
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hginj hij)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]; exact ⟨hwBC, hwDF⟩
        · rw [Fin.snoc_castSucc]; exact hgNot i'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]; simpa [vals, req, ak] using hw_adj (eI.symm (Sum.inl x))
        · rw [Fin.snoc_castSucc]; exact hgBC i' x
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          simpa [vals, req, ak] using hw_adj (eI.symm (Sum.inr (Sum.inr j')))
        · rw [Fin.snoc_last, Fin.snoc_castSucc, TauCeti.radoGraph.adj_comm,
            TauCeti.radoGraph.adj_comm (eA _).1]
          simpa [vals, req, ak] using hw_adj (eI.symm (Sum.inr (Sum.inr i')))
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hgPair i' j'
  obtain ⟨g, hginj, hgNot, hgBC, hgPair⟩ := hbuild A'.card le_rfl
  let domFin : Finset ℕ := A' ∪ BC
  let Sub : Language.graph.Substructure ℕ :=
    { carrier := (domFin : Set ℕ)
      fun_mem := fun {l} f _ _ ↦ Empty.elim f }
  have hFG : Sub.FG := by
    refine ⟨domFin, ?_⟩
    apply SetLike.ext; intro x
    change x ∈ Language.Substructure.closure Language.graph (domFin : Set ℕ) ↔ x ∈ domFin
    exact ⟨fun hx ↦ Language.Substructure.closure_le.mpr (show (domFin : Set ℕ) ⊆ Sub from le_rfl)
      hx, fun hx ↦ Language.Substructure.subset_closure hx⟩
  let toFun : Sub → ℕ := fun x ↦ if hx : x.1 ∈ A' then g (eA.symm ⟨x.1, hx⟩) else x.1
  have hA'BC : Disjoint A' BC := Finset.disjoint_left.mpr fun x hxA hxBC ↦
    (hAdiff.mem_toFinset.mp hxA).2 ((hB.union hC).mem_toFinset.mp hxBC)
  have hinj : Function.Injective toFun := fun x₁ x₂ hx ↦ by
    dsimp only [toFun] at hx
    by_cases h1 : x₁.1 ∈ A' <;> by_cases h2 : x₂.1 ∈ A'
    · rw [dite_eq_left h1, dite_eq_left h2] at hx
      exact Subtype.ext (congrArg (Subtype.val : ↥A' → ℕ) (eA.symm.injective (hginj hx)))
    · rw [dite_eq_left h1, dite_eq_right h2] at hx
      exact absurd (hx ▸ (Finset.mem_union.mp x₂.2).resolve_left h2) (hgNot _).1
    · rw [dite_eq_right h1, dite_eq_left h2] at hx
      exact absurd (hx.symm ▸ (Finset.mem_union.mp x₁.2).resolve_left h1) (hgNot _).1
    · rw [dite_eq_right h1, dite_eq_right h2] at hx; exact Subtype.ext hx
  let emb : Sub ↪[Language.graph] ℕ :=
    { toFun := toFun
      inj' := hinj
      map_fun' := fun {l} f _ ↦ Empty.elim f
      map_rel' := fun {l} r xs ↦ by
        cases r
        change TauCeti.radoGraph.Adj (toFun (xs 0)) (toFun (xs 1)) ↔
          TauCeti.radoGraph.Adj (xs 0).1 (xs 1).1
        dsimp only [toFun]
        by_cases h0 : (xs 0).1 ∈ A' <;> by_cases h1 : (xs 1).1 ∈ A'
        · rw [dite_eq_left h0, dite_eq_left h1]
          simpa using hgPair (eA.symm ⟨(xs 0).1, h0⟩) (eA.symm ⟨(xs 1).1, h1⟩)
        · rw [dite_eq_left h0, dite_eq_right h1]
          have hx1BC : (xs 1).1 ∈ BC := (Finset.mem_union.mp (xs 1).2).resolve_left h1
          simpa using hgBC (eA.symm ⟨(xs 0).1, h0⟩) ⟨(xs 1).1, hx1BC⟩
        · rw [dite_eq_right h0, dite_eq_left h1]
          have hx0BC : (xs 0).1 ∈ BC := (Finset.mem_union.mp (xs 0).2).resolve_left h0
          rw [TauCeti.radoGraph.adj_comm, TauCeti.radoGraph.adj_comm (xs 0).1]
          simpa using hgBC (eA.symm ⟨(xs 1).1, h1⟩) ⟨(xs 0).1, hx0BC⟩
        · rw [dite_eq_right h0, dite_eq_right h1] }
  obtain ⟨σ, hσ⟩ := radoGraph_isUltrahomogeneous Sub hFG emb
  have hσ_eq : ∀ (x : ℕ) (hx : x ∈ domFin), σ x = toFun ⟨x, hx⟩ := fun x hx ↦
    (congrArg (fun f : Sub ↪[Language.graph] ℕ ↦ f ⟨x, hx⟩) hσ).symm
  have hfix : ∀ x ∈ B ∪ C, σ x = x := fun x hxBC ↦ by
    have hxB : x ∈ BC := (hB.union hC).mem_toFinset.mpr hxBC
    exact (hσ_eq x (Finset.mem_union_right _ hxB)).trans
      (dite_eq_right (Finset.disjoint_right.mp hA'BC hxB))
  refine ⟨σ, hfix, fun y ⟨⟨a, haA, hya⟩, hyD⟩ ↦ ?_⟩
  by_cases haBC : a ∈ B ∪ C
  · rw [← hya, hfix a haBC]; exact haBC.elim (fun haB' ↦ hInd ⟨haA, haB'⟩) id
  · exfalso
    have haA' : a ∈ A' := hAdiff.mem_toFinset.mpr ⟨haA, haBC⟩
    have hga : σ a = g (eA.symm ⟨a, haA'⟩) :=
      (hσ_eq a (Finset.mem_union_left _ haA')).trans (dite_eq_left haA')
    exact (hgNot (eA.symm ⟨a, haA'⟩)).2
      ((hga.symm.trans hya).symm ▸ hD.mem_toFinset.mpr hyD)

/-- Negative non-vacuity witness for `IsAdlerKimPillayIndependence`: the always-false ternary
relation fails `IsAdlerKimPillayIndependence` on every structure (violating base reflexivity and
local character). -/
theorem exists_not_isAdlerKimPillayIndependence :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M)
      (Ind : Set M → Set M → Set M → Prop),
      Nontrivial M ∧ ¬ IsAdlerKimPillayIndependence L Ind :=
  ⟨Language.empty, ℤ, Language.emptyStructure, fun _ _ _ ↦ False, inferInstance,
    fun h ↦ h.2.1.1.1 ∅ ∅⟩

end AdlerKimPillay

end PaperLib.ModelTheory.TypesNIPSimple
