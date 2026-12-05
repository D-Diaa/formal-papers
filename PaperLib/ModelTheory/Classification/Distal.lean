module

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.Classification.DistalCell
public import Mathlib.ModelTheory.Order

import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.FinCases

/-!
# Distal Cut Indiscernibility, Cell-Decomposition Criterion, and Ordered Distality

Simon's distality via indiscernible cut extensions (`distalCutEmbed`, `IsDistalIn`), the
cell-decomposition criterion (`isDistalIn_of_forall_admitsWeakDistalDecompIn`), weak distal cell
decompositions and the strong Erdős–Hajnal property for quantifier-free `Language.order`-formulas,
distality of countable dense linear orders without endpoints (`isDistalIn_order_of_countable_dlo`),
non-distality of infinite pure sets (`not_isDistalIn_empty_of_infinite`), and `[Nontrivial]`
separation witnesses on `(ℚ, ≤)` and `(ℤ, ∅)`.

## Main declarations

- `FirstOrder.Language.distalCutEmbed`, `FirstOrder.Language.strictMono_distalCutEmbed`,
  `FirstOrder.Language.IsDistalIn`: cut-avoiding inclusion and Simon's distality in `M`.
- `FirstOrder.Language.isDistalIn_of_forall_admitsWeakDistalDecompIn`: cell-decomposition criterion.
- `FirstOrder.Language.Formula.admitsWeakDistalDecompIn_of_isQF_order`,
  `FirstOrder.Language.Formula.exists_strong_erdos_hajnal_of_isQF_order`: quantifier-free order
  cell decompositions and strong Erdős–Hajnal property.
- `FirstOrder.Language.isDistalIn_order_of_countable_dlo`,
  `FirstOrder.Language.not_isDistalIn_empty_of_infinite`,
  `FirstOrder.Language.isDistalIn_order_rat`,
  `FirstOrder.Language.not_isDistalIn_empty_int`: DLO distality, pure-set non-distality, witnesses.
-/

@[expose] public section

universe u v w u₁ u₂

open FirstOrder

namespace FirstOrder.Language

/-! ### 1. Distal Cut Inclusion and Simon's Distality -/

section DistalCut

/-- The canonical cut-avoiding inclusion `(I₁ ⊕ₗ I₂) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)` omitting the middle
cut point `toLex (Sum.inl (toLex (Sum.inr ())))`. -/
def distalCutEmbed {I₁ I₂ : Type*} (x : I₁ ⊕ₗ I₂) : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ :=
  match ofLex x with
  | Sum.inl i₁ => toLex (Sum.inl (toLex (Sum.inl i₁)))
  | Sum.inr i₂ => toLex (Sum.inr i₂)

/-- Definitional equality for `distalCutEmbed`. -/
theorem distalCutEmbed_def {I₁ I₂ : Type*} (x : I₁ ⊕ₗ I₂) :
    distalCutEmbed x = match ofLex x with
      | Sum.inl i₁ => toLex (Sum.inl (toLex (Sum.inl i₁)))
      | Sum.inr i₂ => toLex (Sum.inr i₂) := rfl

/-- Evaluation of `distalCutEmbed` on the left summand `I₁`. -/
@[simp, grind =] theorem distalCutEmbed_inl {I₁ I₂ : Type*} (i₁ : I₁) :
    distalCutEmbed (toLex (Sum.inl i₁) : I₁ ⊕ₗ I₂) = toLex (Sum.inl (toLex (Sum.inl i₁))) := rfl

/-- Evaluation of `distalCutEmbed` on the right summand `I₂`. -/
@[simp, grind =] theorem distalCutEmbed_inr {I₁ I₂ : Type*} (i₂ : I₂) :
    distalCutEmbed (toLex (Sum.inr i₂) : I₁ ⊕ₗ I₂) = toLex (Sum.inr i₂) := rfl

/-- The cut-avoiding inclusion `distalCutEmbed` is strictly monotone. -/
theorem strictMono_distalCutEmbed {I₁ I₂ : Type*} [Preorder I₁] [Preorder I₂] :
    StrictMono (distalCutEmbed (I₁ := I₁) (I₂ := I₂)) := by
  intro x y hxy
  rcases hx : ofLex x with i₁ | i₂ <;> rcases hy : ofLex y with j₁ | j₂ <;>
    rw [Sum.Lex.lt_def, hx, hy] at hxy
  · cases hxy with
    | inl h => rw [distalCutEmbed, distalCutEmbed]; simp only [hx, hy]; exact Sum.Lex.inl (.inl h)
  · rw [distalCutEmbed, distalCutEmbed]; simp only [hx, hy]; exact Sum.Lex.inl_lt_inr _ _
  · cases hxy
  · cases hxy with
    | inr h => rw [distalCutEmbed, distalCutEmbed]; simp only [hx, hy]; exact Sum.Lex.inr h

/-- The image of `distalCutEmbed` avoids the inserted cut point. -/
@[simp]
theorem distalCutEmbed_ne_cut {I₁ I₂ : Type*} (x : I₁ ⊕ₗ I₂) :
    distalCutEmbed x ≠ toLex (Sum.inl (toLex (Sum.inr ()))) := by
  rcases hx : ofLex x with _ | _ <;> simp [distalCutEmbed, hx]

/-- An `L`-structure `M : Type w` is distal if for every tuple arity `m : ℕ`, every non-empty linear
order `I₁ : Type w` without greatest element and non-empty linear order `I₂ : Type w` without least
element, every parameter set `A : Set M`, and every sequence `a : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin m → M`
that is `∅`-indiscernible on `(I₁ ⊕ₗ Unit) ⊕ₗ I₂` and `A`-indiscernible along `distalCutEmbed`, the
full sequence `a` is `A`-indiscernible. -/
def IsDistalIn (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (m : ℕ) (I₁ I₂ : Type w) [LinearOrder I₁] [NoMaxOrder I₁] [Nonempty I₁]
    [LinearOrder I₂] [NoMinOrder I₂] [Nonempty I₂] (A : Set M)
    (a : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin m → M),
    L.IsIndiscernibleSeq (∅ : Set M) a → L.IsIndiscernibleSeq A (a ∘ distalCutEmbed) →
    L.IsIndiscernibleSeq A a

/-- Definitional equality for `IsDistalIn`. -/
theorem isDistalIn_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.IsDistalIn M = (∀ (m : ℕ) (I₁ I₂ : Type w) [LinearOrder I₁] [NoMaxOrder I₁] [Nonempty I₁]
      [LinearOrder I₂] [NoMinOrder I₂] [Nonempty I₂] (A : Set M)
      (a : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin m → M),
      L.IsIndiscernibleSeq (∅ : Set M) a → L.IsIndiscernibleSeq A (a ∘ distalCutEmbed) →
      L.IsIndiscernibleSeq A a) := rfl

/-- Unfolding equivalence for `IsDistalIn`. -/
@[simp, grind =] theorem isDistalIn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    L.IsDistalIn M ↔ ∀ (m : ℕ) (I₁ I₂ : Type w) [LinearOrder I₁] [NoMaxOrder I₁] [Nonempty I₁]
      [LinearOrder I₂] [NoMinOrder I₂] [Nonempty I₂] (A : Set M)
      (a : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin m → M),
      L.IsIndiscernibleSeq (∅ : Set M) a → L.IsIndiscernibleSeq A (a ∘ distalCutEmbed) →
      L.IsIndiscernibleSeq A a := Iff.rfl

end DistalCut

/-! ### 2. Cell-Decomposition Criterion, Ordered Structures, and Pure-Set Non-Distality -/

section CriterionAndOrders

private theorem le_foldr_max_of_mem_cells {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} :
    ∀ {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))} {c},
      c ∈ Ψ → c.1 + 1 ≤ (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  | [], _, hc => by cases hc
  | _ :: _, _, hc => (List.mem_cons.mp hc).elim (fun h ↦ h ▸ le_max_left _ _) fun h ↦
      (le_foldr_max_of_mem_cells h).trans (le_max_right _ _)

private theorem exists_formula_of_constants {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {n m : ℕ} (ψ : L[[A]].Formula (Fin n × Fin m)) :
    ∃ (k : ℕ) (d : Fin k → M), (∀ u, d u ∈ A) ∧
      ∃ δ : L.Formula (Fin k ⊕ (Fin n × Fin m)),
        ∀ w : Fin n × Fin m → M, ψ.Realize w ↔ δ.Realize (Sum.elim d w) := by
  classical
  let φ₀ : L.Formula (A ⊕ (Fin n × Fin m)) := BoundedFormula.constantsVarsEquiv ψ
  let S : Finset A := φ₀.freeVarFinset.toLeft
  let e : S ≃ Fin S.card := S.equivFin
  let d : Fin S.card → M := fun u ↦ (e.symm u).1.1
  let f : φ₀.freeVarFinset → Fin S.card ⊕ (Fin n × Fin m) := fun x ↦
    match hx : x.1 with
    | Sum.inl a => Sum.inl (e ⟨a, Finset.mem_toLeft.mpr (hx ▸ x.2)⟩)
    | Sum.inr p => Sum.inr p
  refine ⟨S.card, d, fun u ↦ (e.symm u).1.2, φ₀.restrictFreeVar f, fun w ↦ ?_⟩
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  refine (BoundedFormula.realize_restrictFreeVar (L := L) (φ := φ₀) (f := f)
    (v := Sum.elim d w) (v' := Sum.elim (fun a : A ↦ (L.con a : M)) w) ?_).symm
  rintro ⟨a | p, _⟩ <;> simp [f, d]

private theorem exists_strictMono_above {I : Type*} [LinearOrder I] [NoMaxOrder I] [Nonempty I]
    (o : Option I) (K : ℕ) :
    ∃ g : Fin K → I, StrictMono g ∧ ∀ y ∈ o, ∀ j : Fin K, y < g j := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ j ↦ j.elim0⟩
  | succ K ih =>
    obtain ⟨g, hg_mono, hg_above⟩ := ih
    rcases K with _ | K'
    · cases o with
      | none => exact ⟨fun _ ↦ Classical.arbitrary I, fun _ _ hij ↦ by omega, by simp⟩
      | some y => obtain ⟨z, hyz⟩ := exists_gt y
                  exact ⟨fun _ ↦ z, fun _ _ hij ↦ by omega, by simp [hyz]⟩
    · obtain ⟨z, hz⟩ := exists_gt (g (Fin.last K'))
      refine ⟨Fin.snoc g z, fun i j ↦ Fin.lastCases (fun hij ↦ ?_) (fun j₀ hij ↦ ?_) j,
        fun y hy j ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j⟩
      · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hij.ne
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
          (hg_mono.monotone (Fin.le_last i₀)).trans_lt hz
      · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans (Fin.castSucc_lt_last j₀)).ne
        simpa only [Fin.snoc_castSucc] using hg_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simpa only [Fin.snoc_last] using (hg_above y hy (Fin.last K')).trans hz
      · simpa only [Fin.snoc_castSucc] using hg_above y hy j₀

private theorem exists_strictMono_below {I : Type*} [LinearOrder I] [NoMinOrder I] [Nonempty I]
    (o : Option I) (K : ℕ) :
    ∃ g : Fin K → I, StrictMono g ∧ ∀ y ∈ o, ∀ j : Fin K, g j < y := by
  obtain ⟨g, hg_mono, hg_above⟩ :=
    exists_strictMono_above (I := Iᵒᵈ) (o.map OrderDual.toDual) K
  exact ⟨fun j ↦ OrderDual.ofDual (g (Fin.rev j)),
    fun _ _ hij ↦ hg_mono (Fin.rev_lt_rev.mpr hij),
    fun y hy j ↦ hg_above (OrderDual.toDual y) (Option.mem_map_of_mem _ hy) (Fin.rev j)⟩

private def spliceIdx {n : ℕ} (p : Fin n) (K : ℕ) :
    Fin (p.1 + K + (n - (p.1 + 1))) → Fin n ⊕ Fin K := fun t ↦
  if ht₁ : t.1 < p.1 then Sum.inl ⟨t.1, ht₁.trans p.2⟩
  else if ht₂ : t.1 < p.1 + K then Sum.inr ⟨t.1 - p.1, by omega⟩
  else Sum.inl ⟨t.1 - K + 1, by have := p.2; have : t.1 < p.1 + K + (n - (p.1 + 1)) := t.2; omega⟩

private def splicePos {n : ℕ} (p : Fin n) (K : ℕ) (hK : 1 ≤ K) (q : Fin K) (u : Fin n) :
    Fin (p.1 + K + (n - (p.1 + 1))) :=
  if u.1 < p.1 then ⟨u.1, by omega⟩
  else if u.1 = p.1 then ⟨p.1 + q.1, by have := q.2; omega⟩
  else ⟨u.1 + K - 1, by have := p.2; have := u.2; omega⟩

private theorem spliceIdx_splicePos {J : Type*} {n K : ℕ} (f : Fin n → J) (p : Fin n)
    (g : Fin K → J) (hK : 1 ≤ K) (q : Fin K) (u : Fin n) :
    Sum.elim f g (spliceIdx p K (splicePos p K hK q u)) = if u = p then g q else f u := by
  dsimp only [spliceIdx, splicePos]
  by_cases hlt : u.1 < p.1
  · simp [hlt, Fin.ne_of_lt hlt]
  · by_cases heq : u.1 = p.1
    · have h1 : ¬ (p.1 + q.1 < p.1) := by omega
      have h2 : p.1 + q.1 < p.1 + K := by have := q.2; omega
      have hsub : p.1 + q.1 - p.1 = q.1 := by omega
      simp [Fin.ext heq, h1, h2, hsub]
    · have hup : u ≠ p := fun h ↦ heq (congrArg Fin.val h)
      have h1 : ¬ (u.1 + K - 1 < p.1) := by omega
      have h2 : ¬ (u.1 + K - 1 < p.1 + K) := by omega
      have hsub : u.1 + K - 1 - K + 1 = u.1 := by omega
      simp [hlt, heq, hup, h1, h2, hsub]

private theorem splice_strictMono_of_bounds {J : Type*} [LinearOrder J] {n K : ℕ}
    {f : Fin n → J} (hf : StrictMono f) (p : Fin n) {g : Fin K → J} (hg : StrictMono g)
    (hlow : ∀ u : Fin n, u < p → ∀ q : Fin K, f u < g q)
    (hhigh : ∀ u : Fin n, p < u → ∀ q : Fin K, g q < f u) :
    StrictMono (Sum.elim f g ∘ spliceIdx p K) := by
  intro t₁ t₂ ht
  have := p.2; have := t₁.2; have := t₂.2
  dsimp only [Function.comp_apply, spliceIdx]
  by_cases h1a : t₁.1 < p.1
  · simp only [h1a, ↓reduceDIte, Sum.elim_inl]
    by_cases h2a : t₂.1 < p.1
    · simp only [h2a, ↓reduceDIte, Sum.elim_inl]; exact hf (Fin.mk_lt_mk.mpr ht)
    · simp only [h2a, ↓reduceDIte]; split_ifs with h2b
      · exact hlow ⟨t₁.1, h1a.trans p.2⟩ (Fin.mk_lt_mk.mpr h1a) _
      · exact hf (Fin.mk_lt_mk.mpr (by omega))
  · have h2a : ¬ t₂.1 < p.1 := by omega
    simp only [h1a, h2a, ↓reduceDIte]; split_ifs with h1b h2b h2b
    · exact hg (Fin.mk_lt_mk.mpr (by omega))
    · exact hhigh ⟨t₂.1 - K + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) _
    · omega
    · exact hf (Fin.mk_lt_mk.mpr (by omega))

private theorem exists_unembedCut {I₁ I₂ : Type*} (z : (I₁ ⊕ₗ Unit) ⊕ₗ I₂)
    (hz : z ≠ toLex (Sum.inl (toLex (Sum.inr ())))) :
    ∃ x : I₁ ⊕ₗ I₂, distalCutEmbed x = z := by
  rcases hx : ofLex z with y | i₂
  · rcases hy : ofLex y with i₁ | ⟨⟩
    · exact ⟨toLex (Sum.inl i₁),
        (ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))).symm⟩
    · exact False.elim (hz (ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))))
  · exact ⟨toLex (Sum.inr i₂), (ofLex.injective hx).symm⟩

private theorem exists_unembedSeq {I₁ I₂ : Type*} [LinearOrder I₁] [LinearOrder I₂]
    {n : ℕ} {f : Fin n → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)} (hf : StrictMono f)
    (hne : ∀ u, f u ≠ toLex (Sum.inl (toLex (Sum.inr ())))) :
    ∃ f₀ : Fin n → (I₁ ⊕ₗ I₂), StrictMono f₀ ∧ f = distalCutEmbed ∘ f₀ := by
  let f₀ : Fin n → I₁ ⊕ₗ I₂ := fun u ↦ Classical.choose (exists_unembedCut (f u) (hne u))
  have hcomp : f = distalCutEmbed ∘ f₀ :=
    funext fun u ↦ (Classical.choose_spec (exists_unembedCut (f u) (hne u))).symm
  refine ⟨f₀, fun u₁ u₂ hu ↦ ?_, hcomp⟩
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · exact (hf hu).ne (by rw [hcomp]; exact congrArg distalCutEmbed heq.symm)
  · exact (hf hu).not_gt (by rw [hcomp]; exact strictMono_distalCutEmbed hlt)

private theorem exists_cut_witnesses {I₁ I₂ : Type*} [LinearOrder I₁] [NoMaxOrder I₁]
    [Nonempty I₁] [LinearOrder I₂] [NoMinOrder I₂] [Nonempty I₂]
    {n : ℕ} {f : Fin n → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)} (hf : StrictMono f) {p : Fin n}
    (hp : f p = toLex (Sum.inl (toLex (Sum.inr ())))) (r : ℕ) :
    ∃ gW : Fin (r + 1) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂),
      StrictMono gW ∧ (∀ q, gW q ≠ toLex (Sum.inl (toLex (Sum.inr ())))) ∧
      (∀ u : Fin n, u < p → ∀ q, f u < gW q) ∧ (∀ u : Fin n, p < u → ∀ q, gW q < f u) ∧
      ∀ qStar : Fin (r + 1), ∃ σ : Fin (r + 1) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂),
        σ qStar = toLex (Sum.inl (toLex (Sum.inr ()))) ∧ StrictMono σ ∧
        (∀ u : Fin n, u < p → ∀ q, f u < σ q) ∧ (∀ u : Fin n, p < u → ∀ q, σ q < f u) := by
  let cut : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
  have hlow : ∀ u < p, ∃ x₁ : I₁, f u = toLex (Sum.inl (toLex (Sum.inl x₁))) := fun u hup ↦ by
    have hlt : f u < cut := by dsimp only [cut]; rw [← hp]; exact hf hup
    rcases hx : ofLex (f u) with y | i₂
    · rcases hy : ofLex y with i₁ | ⟨⟩
      · exact ⟨i₁, ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))⟩
      · exact absurd (ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))) hlt.ne
    · rw [show f u = toLex (Sum.inr i₂) from ofLex.injective hx] at hlt
      exact absurd (Sum.Lex.inl_lt_inr _ _) hlt.not_gt
  have hhigh : ∀ u, p < u → ∃ x₂ : I₂, f u = toLex (Sum.inr x₂) := fun u hpu ↦ by
    have hgt : cut < f u := by dsimp only [cut]; rw [← hp]; exact hf hpu
    rcases hx : ofLex (f u) with y | i₂
    · rcases hy : ofLex y with i₁ | ⟨⟩
      · rw [show f u = toLex (Sum.inl (toLex (Sum.inl i₁))) from
          ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))] at hgt
        exact absurd (Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inr _ _)) hgt.not_gt
      · exact absurd (ofLex.injective (hx.trans (congrArg Sum.inl (ofLex.injective hy)))).symm
          hgt.ne
    · exact ⟨i₂, ofLex.injective hx⟩
  let lowOpt : Option I₁ := if hp0 : 0 < p.1 then
    some (Classical.choose (hlow ⟨p.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))) else none
  let highOpt : Option I₂ := if hpn : p.1 + 1 < n then
    some (Classical.choose (hhigh ⟨p.1 + 1, hpn⟩ (Fin.mk_lt_mk.mpr (by omega)))) else none
  have hlowB : ∀ x₁ : I₁, (∀ y ∈ lowOpt, y < x₁) →
      ∀ u < p, f u < toLex (Sum.inl (toLex (Sum.inl x₁))) := fun x₁ hx₁ u hup ↦ by
    have : u.1 < p.1 := hup; have hp0 : 0 < p.1 := by omega
    calc f u ≤ f ⟨p.1 - 1, by omega⟩ := hf.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      _ = toLex (Sum.inl (toLex (Sum.inl _))) :=
          Classical.choose_spec (hlow ⟨p.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      _ < _ := Sum.Lex.inl_lt_inl_iff.mpr
          (Sum.Lex.inl_lt_inl_iff.mpr (hx₁ _ (by simp [lowOpt, hp0])))
  have hhighB : ∀ x₂ : I₂, (∀ y ∈ highOpt, x₂ < y) →
      ∀ u, p < u → toLex (Sum.inr x₂) < f u := fun x₂ hx₂ u hpu ↦ by
    have hpn : p.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hpu) u.2
    calc toLex (Sum.inr x₂) < toLex (Sum.inr _) :=
          Sum.Lex.inr_lt_inr_iff.mpr (hx₂ _ (by simp [highOpt, hpn]))
      _ = f ⟨p.1 + 1, hpn⟩ := (Classical.choose_spec (hhigh _ (Fin.mk_lt_mk.mpr (by omega)))).symm
      _ ≤ f u := hf.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hpu))
  obtain ⟨w, hw_mono, hw_above⟩ := exists_strictMono_above lowOpt (r + 1)
  refine ⟨fun q ↦ distalCutEmbed (toLex (Sum.inl (w q))),
    strictMono_distalCutEmbed.comp (Sum.Lex.inl_strictMono.comp hw_mono),
    fun _ ↦ distalCutEmbed_ne_cut _,
    fun u hup q ↦ hlowB (w q) (fun y hy ↦ hw_above y hy q) u hup,
    fun u hpu _ ↦ by obtain ⟨x₂, hx₂⟩ := hhigh u hpu; rw [hx₂]; exact Sum.Lex.inl_lt_inr _ _,
    fun qStar ↦ ?_⟩
  obtain ⟨σL, hσL_mono, hσL_above⟩ := exists_strictMono_above lowOpt qStar.1
  obtain ⟨σR, hσR_mono, hσR_below⟩ := exists_strictMono_below highOpt (r - qStar.1)
  let σ : Fin (r + 1) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) := fun q ↦
    if hlt : q.1 < qStar.1 then toLex (Sum.inl (toLex (Sum.inl (σL ⟨q.1, hlt⟩))))
    else if heq : q.1 = qStar.1 then cut
    else toLex (Sum.inr (σR ⟨q.1 - (qStar.1 + 1), by have : q.1 < r + 1 := q.2; omega⟩))
  refine ⟨σ, by simp [σ, cut], fun q₁ q₂ hq ↦ ?_, fun u hup q ↦ ?_, fun u hpu q ↦ ?_⟩
  · have hq_val : q₁.1 < q₂.1 := hq; have := q₁.2; have := q₂.2; dsimp only [σ]
    by_cases h1 : q₁.1 < qStar.1
    · simp only [h1, ↓reduceDIte]; split_ifs
      · exact Sum.Lex.inl_lt_inl_iff.mpr
          (Sum.Lex.inl_lt_inl_iff.mpr (hσL_mono (Fin.mk_lt_mk.mpr hq_val)))
      · exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inr _ _)
      · exact Sum.Lex.inl_lt_inr _ _
    · have h2 : ¬ q₂.1 < qStar.1 := by omega
      have heq2 : ¬ q₂.1 = qStar.1 := by omega
      simp only [h1, h2, heq2, ↓reduceDIte]; split_ifs
      · exact Sum.Lex.inl_lt_inr _ _
      · exact Sum.Lex.inr_lt_inr_iff.mpr (hσR_mono (Fin.mk_lt_mk.mpr (by omega)))
  · dsimp only [σ]; split_ifs
    · exact hlowB _ (fun y hy ↦ hσL_above y hy _) u hup
    · dsimp only [cut]; rw [← hp]; exact hf hup
    · obtain ⟨x₁, hx₁⟩ := hlow u hup; rw [hx₁]; exact Sum.Lex.inl_lt_inr _ _
  · dsimp only [σ]; split_ifs
    · obtain ⟨x₂, hx₂⟩ := hhigh u hpu; rw [hx₂]; exact Sum.Lex.inl_lt_inr _ _
    · dsimp only [cut]; rw [← hp]; exact hf hpu
    · exact hhighB _ (fun y hy ↦ hσR_below y hy _) u hpu

private def spliceTuple {J M : Type*} {n m : ℕ} (a : J → Fin m → M) (f : Fin n → J) (p : Fin n)
    (z : J) (idx : Fin (n * m)) : M :=
  a (if (finProdFinEquiv.symm idx).1 = p then z else f (finProdFinEquiv.symm idx).1)
    (finProdFinEquiv.symm idx).2

private theorem realize_cut_iff_of_cell_witness {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {I₁ I₂ : Type w} [LinearOrder I₁] [LinearOrder I₂] {m n k s r : ℕ} (hr_pos : 1 ≤ r)
    {A : Set M} {a : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin m → M}
    (hind0 : L.IsIndiscernibleSeq (∅ : Set M) a)
    (hindA : L.IsIndiscernibleSeq A (a ∘ distalCutEmbed))
    {f : Fin n → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)} (hf : StrictMono f) {p : Fin n}
    (hp : f p = toLex (Sum.inl (toLex (Sum.inr ()))))
    {d : Fin k → M} (hdA : ∀ u, d u ∈ A) (φ : L.Formula (Fin k ⊕ Fin (n * m)))
    (θ : L.Formula (Fin k ⊕ (Fin s × Fin (n * m)))) (tIdx : Fin s → Fin (r + 1))
    {gW σ : Fin (r + 1) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)} (hgW_mono : StrictMono gW)
    (hgW_ne : ∀ q, gW q ≠ toLex (Sum.inl (toLex (Sum.inr ()))))
    (hgW_low : ∀ u < p, ∀ q, f u < gW q) (hgW_high : ∀ u, p < u → ∀ q, gW q < f u)
    {qStar : Fin (r + 1)} (hqStar_ne : ∀ j, tIdx j ≠ qStar)
    (hσ_qStar : σ qStar = toLex (Sum.inl (toLex (Sum.inr ())))) (hσ_mono : StrictMono σ)
    (hσ_low : ∀ u < p, ∀ q, f u < σ q) (hσ_high : ∀ u, p < u → ∀ q, σ q < f u)
    (hd_cell : θ.Realize (Sum.elim d (fun q ↦ spliceTuple a f p (gW (tIdx q.1)) q.2)))
    (huniv : ∀ y' : Fin k → M,
      θ.Realize (Sum.elim y' (fun q ↦ spliceTuple a f p (gW (tIdx q.1)) q.2)) →
      (φ.Realize (Sum.elim y' (spliceTuple a f p (gW qStar))) ↔
        φ.Realize (Sum.elim d (spliceTuple a f p (gW 0))))) :
    φ.Realize (Sum.elim d (spliceTuple a f p (toLex (Sum.inl (toLex (Sum.inr ())))))) ↔
      φ.Realize (Sum.elim d (spliceTuple a f p (gW 0))) := by
  classical
  let cut : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
  let eNM : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let tupleAt := spliceTuple a f p
  let Mlen := p.1 + (r + 1) + (n - (p.1 + 1))
  have hspliceW_mono : StrictMono (Sum.elim f gW ∘ spliceIdx p (r + 1)) :=
    splice_strictMono_of_bounds hf p hgW_mono hgW_low hgW_high
  have hspliceσ_mono : StrictMono (Sum.elim f σ ∘ spliceIdx p (r + 1)) :=
    splice_strictMono_of_bounds hf p hσ_mono hσ_low hσ_high
  let ε : Bool := decide (φ.Realize (Sum.elim d (tupleAt (gW 0))))
  let φSigned : L.Formula (Fin k ⊕ Fin (n * m)) := if ε then φ else ∼φ
  have hφSigned_realize : ∀ (y : Fin k → M) (tup : Fin (n * m) → M),
      φSigned.Realize (Sum.elim y tup) ↔ (φ.Realize (Sum.elim y tup) ↔ ε = true) := fun _ _ ↦ by
    by_cases hε : ε = true <;> [simp [φSigned, hε]; simp [φSigned, Bool.eq_false_iff.mpr hε] ]
  let cellRel : L.Formula ((Fin Mlen × Fin m) ⊕ Fin k) := θ.relabel fun
    | Sum.inl u => Sum.inr u
    | Sum.inr ⟨j, idx⟩ =>
        Sum.inl (splicePos p (r + 1) (Nat.succ_pos r) (tIdx j) (eNM.symm idx).1, (eNM.symm idx).2)
  let phiRel : L.Formula ((Fin Mlen × Fin m) ⊕ Fin k) := φSigned.relabel fun
    | Sum.inl u => Sum.inr u
    | Sum.inr idx =>
        Sum.inl (splicePos p (r + 1) (Nat.succ_pos r) qStar (eNM.symm idx).1, (eNM.symm idx).2)
  let univImpl : L[[(∅ : Set M)]].Formula (Fin Mlen × Fin m) :=
    (L.lhomWithConstants (∅ : Set M)).onFormula ((cellRel.imp phiRel).iAlls (Fin k))
  have hunivImpl_realize : ∀ (g : Fin (r + 1) → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)),
      univImpl.Realize (fun x ↦ a ((Sum.elim f g ∘ spliceIdx p (r + 1)) x.1) x.2) ↔
        ∀ y' : Fin k → M, θ.Realize (Sum.elim y' (fun q ↦ tupleAt (g (tIdx q.1)) q.2)) →
          φSigned.Realize (Sum.elim y' (tupleAt (g qStar))) := fun g ↦ by
    simp only [univImpl, LHom.realize_onFormula, Formula.realize_iAlls, Formula.realize_imp,
      cellRel, phiRel, Formula.realize_relabel]
    refine forall_congr' fun _ ↦ imp_congr
      (Eq.to_iff (congrArg θ.Realize ?_)) (Eq.to_iff (congrArg φSigned.Realize ?_))
    · ext (_ | ⟨_, _⟩); · rfl
      · dsimp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, tupleAt, spliceTuple, eNM]
        rw [spliceIdx_splicePos]
    · ext (_ | _); · rfl
      · dsimp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, tupleAt, spliceTuple, eNM]
        rw [spliceIdx_splicePos]
  have hunivW : univImpl.Realize (fun x ↦ a ((Sum.elim f gW ∘ spliceIdx p (r + 1)) x.1) x.2) := by
    rw [hunivImpl_realize]; intro y' hy'
    rw [hφSigned_realize, huniv y' hy']; exact decide_eq_true_iff.symm
  have himplσ := (hunivImpl_realize σ).mp
    (((isIndiscernibleSeq_iff.mp hind0) Mlen (Sum.elim f gW ∘ spliceIdx p (r + 1))
      (Sum.elim f σ ∘ spliceIdx p (r + 1)) hspliceW_mono hspliceσ_mono univImpl).mp hunivW) d
  let skip : Fin r → Fin (r + 1) := qStar.succAbove
  let preIdx : Fin s → Fin r := fun j ↦ Classical.choose (Fin.exists_succAbove_eq (hqStar_ne j))
  have hpre : ∀ j, skip (preIdx j) = tIdx j := fun j ↦
    Classical.choose_spec (Fin.exists_succAbove_eq (hqStar_ne j))
  have hsp_avoid : ∀ (g : Fin r → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)), (∀ i, g i ≠ cut) →
      ∀ t, (Sum.elim f g ∘ spliceIdx p r) t ≠ cut := fun g hg t ↦ by
    have := p.2; have : t.1 < p.1 + r + (n - (p.1 + 1)) := t.2
    dsimp only [Function.comp_apply, spliceIdx]; split_ifs with ht₁
    · exact fun heq ↦ (Fin.mk_lt_mk.mpr ht₁).ne (hf.injective (heq.trans hp.symm))
    · exact hg _
    · exact fun heq ↦ (by omega : t.1 - r + 1 ≠ p.1)
        (congrArg Fin.val (hf.injective (heq.trans hp.symm)))
  obtain ⟨hW₀, hhW₀_mono, hhW₀_eq⟩ := exists_unembedSeq
    (splice_strictMono_of_bounds hf p (hgW_mono.comp (Fin.strictMono_succAbove qStar))
      (fun u hup i ↦ hgW_low u hup (skip i)) (fun u hpu i ↦ hgW_high u hpu (skip i)))
    (hsp_avoid (gW ∘ skip) fun i ↦ hgW_ne (skip i))
  obtain ⟨hσ₀, hhσ₀_mono, hhσ₀_eq⟩ := exists_unembedSeq
    (splice_strictMono_of_bounds hf p (hσ_mono.comp (Fin.strictMono_succAbove qStar))
      (fun u hup i ↦ hσ_low u hup (skip i)) (fun u hpu i ↦ hσ_high u hpu (skip i)))
    (hsp_avoid (σ ∘ skip) fun _ heq ↦
      Fin.succAbove_ne qStar _ (hσ_mono.injective (heq.trans hσ_qStar.symm)))
  let cellOverA : L[[A]].Formula (Fin (p.1 + r + (n - (p.1 + 1))) × Fin m) :=
    BoundedFormula.constantsVarsEquiv.symm (θ.relabel fun
      | Sum.inl u => Sum.inl ⟨d u, hdA u⟩
      | Sum.inr ⟨j, idx⟩ =>
          Sum.inr (splicePos p r hr_pos (preIdx j) (eNM.symm idx).1, (eNM.symm idx).2))
  have hcellA : ∀ (g : Fin r → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)),
      cellOverA.Realize (fun x ↦ a ((Sum.elim f g ∘ spliceIdx p r) x.1) x.2) ↔
        θ.Realize (Sum.elim d (fun q ↦ tupleAt (g (preIdx q.1)) q.2)) := fun g ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    simp only [cellOverA, _root_.Equiv.apply_symm_apply]
    change Formula.Realize (θ.relabel _) (Sum.elim (fun x : A ↦ (L.con x : M))
      (fun x : Fin (p.1 + r + (n - (p.1 + 1))) × Fin m ↦
        a ((Sum.elim f g ∘ spliceIdx p r) x.1) x.2)) ↔ _
    rw [Formula.realize_relabel]; refine Eq.to_iff (congrArg θ.Realize ?_)
    ext (_ | ⟨_, _⟩); · simp
    · dsimp only [Function.comp_apply, Sum.elim_inr, tupleAt, spliceTuple, eNM]
      rw [spliceIdx_splicePos]
  have hcell_d_W : cellOverA.Realize (fun x ↦ a (distalCutEmbed (hW₀ x.1)) x.2) := by
    rw [show (fun x : Fin _ × Fin m ↦ a (distalCutEmbed (hW₀ x.1)) x.2) =
        fun x ↦ a ((Sum.elim f (gW ∘ skip) ∘ spliceIdx p r) x.1) x.2 from
        funext fun x ↦ congrArg (fun g ↦ a (g x.1) x.2) hhW₀_eq.symm, hcellA]
    refine (Eq.to_iff (congrArg θ.Realize ?_)).mpr hd_cell
    ext (_ | ⟨_, _⟩) <;> [rfl; simp [Function.comp_apply, hpre, tupleAt] ]
  have hcell_d_σ' : cellOverA.Realize (fun x ↦ a (distalCutEmbed (hσ₀ x.1)) x.2) :=
    ((isIndiscernibleSeq_iff.mp hindA) _ hW₀ hσ₀ hhW₀_mono hhσ₀_mono cellOverA).mp hcell_d_W
  rw [show (fun x : Fin _ × Fin m ↦ a (distalCutEmbed (hσ₀ x.1)) x.2) =
      fun x ↦ a ((Sum.elim f (σ ∘ skip) ∘ spliceIdx p r) x.1) x.2 from
      funext fun x ↦ congrArg (fun g ↦ a (g x.1) x.2) hhσ₀_eq.symm, hcellA] at hcell_d_σ'
  have hcell_d_σ : θ.Realize (Sum.elim d (fun q ↦ tupleAt (σ (tIdx q.1)) q.2)) :=
    (Eq.to_iff (congrArg θ.Realize (by
      ext (_ | ⟨_, _⟩) <;> [rfl; simp [Function.comp_apply, hpre] ]))).mp hcell_d_σ'
  exact ((hφSigned_realize d (tupleAt cut)).mp
    (by dsimp only [cut]; rw [← hσ_qStar]; exact himplσ hcell_d_σ)).trans decide_eq_true_iff

/-- **Cell-Decomposition Criterion for Distality**: if for every `k, N : ℕ`, every partitioned
`L`-formula `φ : L.Formula (Fin k ⊕ Fin N)` admits a weak distal cell decomposition in `M`, then
`M` is distal (`L.IsDistalIn M`). -/
theorem isDistalIn_of_forall_admitsWeakDistalDecompIn {L : Language.{u, v}} {M : Type w}
    [L.Structure M]
    (hcell : ∀ (k N : ℕ) (φ : L.Formula (Fin k ⊕ Fin N)), φ.AdmitsWeakDistalDecompIn M) :
    L.IsDistalIn M := by
  classical
  rw [isDistalIn_iff]; intro m I₁ I₂ _ _ _ _ _ _ A a hind0 hindA; rw [isIndiscernibleSeq_iff]
  let cut : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
  suffices hstep : ∀ (n : ℕ) (f : Fin n → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)), StrictMono f →
      ∀ (ψ : L[[A]].Formula (Fin n × Fin m)),
      ∃ f₀ : Fin n → (I₁ ⊕ₗ I₂), StrictMono f₀ ∧
        (ψ.Realize (fun q ↦ a (f q.1) q.2) ↔
          ψ.Realize (fun q ↦ a (distalCutEmbed (f₀ q.1)) q.2)) by
    intro n f g hf hg ψ
    obtain ⟨f₀, hf₀, hψf⟩ := hstep n f hf ψ; obtain ⟨g₀, hg₀, hψg⟩ := hstep n g hg ψ
    exact hψf.trans (((isIndiscernibleSeq_iff.mp hindA) n f₀ g₀ hf₀ hg₀ ψ).trans hψg.symm)
  intro n f hf ψ
  by_cases hhit : ∃ p : Fin n, f p = cut
  · obtain ⟨p, hp⟩ := hhit
    obtain ⟨k, d, hdA, δ, hδ⟩ := exists_formula_of_constants ψ
    let eNM : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
    let φ : L.Formula (Fin k ⊕ Fin (n * m)) := δ.relabel (Sum.map id eNM)
    have hφ_realize : ∀ (y : Fin k → M) (v : Fin n × Fin m → M),
        φ.Realize (Sum.elim y (v ∘ eNM.symm)) ↔ δ.Realize (Sum.elim y v) := fun y v ↦ by
      simp only [φ, Formula.realize_relabel]
      exact Eq.to_iff (congrArg δ.Realize (by ext (_ | _) <;> simp))
    obtain ⟨Ψ, hΨ_raw⟩ := Formula.admitsWeakDistalDecompIn_iff.mp (hcell k (n * m) φ)
    obtain ⟨_, hΨ⟩ := Formula.isWeakDistalDecompIn_iff.mp hΨ_raw
    let r : ℕ := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
    obtain ⟨gW, hgW_mono, hgW_ne, hgW_low, hgW_high, hex_σ⟩ := exists_cut_witnesses hf hp r
    let fReplace : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin n → ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) :=
      fun z u ↦ if u = p then z else f u
    have hfReplace_cut : fReplace cut = f := funext fun u ↦ by
      dsimp only [fReplace]; split_ifs with hup <;> [exact hup ▸ hp.symm; rfl]
    have hfReplace_w_mono : ∀ q : Fin (r + 1), StrictMono (fReplace (gW q)) := fun q _ u₂ hu ↦ by
      dsimp only [fReplace]; split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hu.ne
      · subst h1; exact hgW_high u₂ hu q
      · subst h2; exact hgW_low _ hu q
      · exact hf hu
    have hfReplace_w_avoid : ∀ (q : Fin (r + 1)) (u : Fin n), fReplace (gW q) u ≠ cut :=
      fun q u ↦ by
        dsimp only [fReplace]; split_ifs with hup
        · exact hgW_ne q
        · exact fun heq ↦ hup (hf.injective (heq.trans hp.symm))
    obtain ⟨f₀, hf₀_mono, hf₀_eq⟩ := exists_unembedSeq (hfReplace_w_mono 0) (hfReplace_w_avoid 0)
    refine ⟨f₀, hf₀_mono, ?_⟩
    let tupleAt : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin (n * m) → M := spliceTuple a f p
    have hψ_iff_φ : ∀ z : (I₁ ⊕ₗ Unit) ⊕ₗ I₂,
        ψ.Realize (fun q ↦ a (fReplace z q.1) q.2) ↔ φ.Realize (Sum.elim d (tupleAt z)) :=
      fun z ↦ by rw [hδ, ← hφ_realize]; rfl
    have hφ_w_const : ∀ q : Fin (r + 1),
        φ.Realize (Sum.elim d (tupleAt (gW q))) ↔ φ.Realize (Sum.elim d (tupleAt (gW 0))) := by
      intro q; rw [← hψ_iff_φ, ← hψ_iff_φ]
      obtain ⟨fq, hfq_mono, hfq_eq⟩ := exists_unembedSeq (hfReplace_w_mono q) (hfReplace_w_avoid q)
      rw [show (fun x : Fin n × Fin m ↦ a (fReplace (gW q) x.1) x.2) =
            fun x ↦ a (distalCutEmbed (fq x.1)) x.2 from
            funext fun x ↦ congrArg (fun g ↦ a (g x.1) x.2) hfq_eq,
          show (fun x : Fin n × Fin m ↦ a (fReplace (gW 0) x.1) x.2) =
            fun x ↦ a (distalCutEmbed (f₀ x.1)) x.2 from
            funext fun x ↦ congrArg (fun g ↦ a (g x.1) x.2) hf₀_eq]
      exact (isIndiscernibleSeq_iff.mp hindA) n fq f₀ hfq_mono hf₀_mono ψ
    let B₀ : Finset (Fin (n * m) → M) := Finset.univ.image (fun q : Fin (r + 1) ↦ tupleAt (gW q))
    obtain ⟨c, hc, bBar, hbBar, hd_cell, hcell_const⟩ :=
      hΨ B₀ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (r + 1)))⟩ d
    have hc_le : c.1 + 1 ≤ r := le_foldr_max_of_mem_cells hc
    have hr_pos : 1 ≤ r := by omega
    let tIdx : Fin (c.1 + 1) → Fin (r + 1) := fun j ↦
      Classical.choose (Finset.mem_image.mp (hbBar j))
    have htIdx_spec : ∀ j : Fin (c.1 + 1), tupleAt (gW (tIdx j)) = bBar j := fun j ↦
      (Classical.choose_spec (Finset.mem_image.mp (hbBar j))).2
    obtain ⟨qStar, hqStar_not_mem⟩ : ∃ qStar : Fin (r + 1), qStar ∉ Finset.univ.image tIdx := by
      by_contra! hall
      have hcard := (Finset.card_le_card (fun q _ ↦ hall q :
        (Finset.univ : Finset (Fin (r + 1))) ⊆ _)).trans Finset.card_image_le
      simp only [Finset.card_fin] at hcard; omega
    have hqStar_ne : ∀ j : Fin (c.1 + 1), tIdx j ≠ qStar :=
      fun j hj ↦ hqStar_not_mem (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨σ, hσ_qStar, hσ_mono, hspliceσ_mono_low, hspliceσ_mono_high⟩ := hex_σ qStar
    have hbBar_eq : (fun q : Fin (c.1 + 1) × Fin (n * m) ↦ tupleAt (gW (tIdx q.1)) q.2) =
        fun q ↦ bBar q.1 q.2 := funext fun q ↦ congrFun (htIdx_spec q.1) q.2
    have hφ_agree : φ.Realize (Sum.elim d (tupleAt cut)) ↔
        φ.Realize (Sum.elim d (tupleAt (gW 0))) :=
      realize_cut_iff_of_cell_witness hr_pos hind0 hindA hf hp hdA φ c.2 tIdx hgW_mono hgW_ne
        hgW_low hgW_high hqStar_ne hσ_qStar hσ_mono hspliceσ_mono_low hspliceσ_mono_high
        (by rwa [hbBar_eq]) fun y' hy' ↦ (hcell_const y' (tupleAt (gW qStar))
          (Finset.mem_image_of_mem _ (Finset.mem_univ qStar)) (by rwa [← hbBar_eq])).trans
          (hφ_w_const qStar)
    rw [show (fun q : Fin n × Fin m ↦ a (f q.1) q.2) = fun q ↦ a (fReplace cut q.1) q.2 by
          simp [hfReplace_cut],
        show (fun q : Fin n × Fin m ↦ a (distalCutEmbed (f₀ q.1)) q.2) =
          fun q ↦ a (fReplace (gW 0) q.1) q.2 from
          funext fun q ↦ congrArg (fun g ↦ a (g q.1) q.2) hf₀_eq.symm,
        hψ_iff_φ cut, hψ_iff_φ (gW 0)]
    exact hφ_agree
  · push Not at hhit; obtain ⟨f₀, hf₀_mono, hf₀_eq⟩ := exists_unembedSeq hf hhit
    exact ⟨f₀, hf₀_mono, Eq.to_iff (congrArg ψ.Realize
      (funext fun q ↦ congrArg (fun g ↦ a (g q.1) q.2) hf₀_eq))⟩

private theorem term_order_eq_var {γ : Type*} (t : Language.order.Term γ) :
    ∃ v : γ, t = Term.var v := by cases t with | var v => exact ⟨v, rfl⟩ | func f _ => exact f.elim

private theorem admitsWeakDistalDecompIn_order_cross {α : Type u₁} {β : Type u₂}
    {M : Type w} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    (i : α) (j : β) {φ : Language.order.Formula (α ⊕ β)}
    (hφ : ∀ (a a' : α → M) (d : β → M),
      (a' i = d j ↔ a i = d j) → (a' i < d j ↔ a i < d j) → (d j < a' i ↔ d j < a i) →
        (φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d))) :
    φ.AdmitsWeakDistalDecompIn M := by
  classical
  let tx : ∀ {r : ℕ}, Language.order.Term ((α ⊕ (Fin (r + 1) × β)) ⊕ Fin 0) :=
    Term.var (Sum.inl (Sum.inl i))
  let tz : ∀ {r : ℕ} (k : Fin (r + 1)), Language.order.Term ((α ⊕ (Fin (r + 1) × β)) ⊕ Fin 0) :=
    fun k ↦ Term.var (Sum.inl (Sum.inr (k, j)))
  let cEq : Σ r : ℕ, Language.order.Formula (α ⊕ (Fin (r + 1) × β)) := ⟨0, tx.bdEqual (tz 0)⟩
  let cLt : Σ r : ℕ, Language.order.Formula (α ⊕ (Fin (r + 1) × β)) := ⟨0, tx.lt (tz 0)⟩
  let cGt : Σ r : ℕ, Language.order.Formula (α ⊕ (Fin (r + 1) × β)) := ⟨0, (tz 0).lt tx⟩
  let cBt : Σ r : ℕ, Language.order.Formula (α ⊕ (Fin (r + 1) × β)) :=
    ⟨1, (tz 0).lt tx ⊓ tx.lt (tz 1)⟩
  rw [Formula.admitsWeakDistalDecompIn_iff]
  refine ⟨[cEq, cLt, cGt, cBt], Formula.isWeakDistalDecompIn_iff.mpr
    ⟨List.cons_ne_nil _ _, fun B₀ hB₀ a ↦ ?_⟩⟩
  let S : Finset M := B₀.image (fun d ↦ d j)
  have hS_ne : S.Nonempty := hB₀.image _
  by_cases hmem : a i ∈ S
  · rcases Finset.mem_image.mp hmem with ⟨b₁, hb₁, hb₁_eq⟩
    refine ⟨cEq, by simp, fun _ ↦ b₁, fun _ ↦ hb₁,
      by simp [cEq, tx, tz, Formula.Realize, hb₁_eq], fun a' d _ ha' ↦ ?_⟩
    have ha'_eq : a' i = a i :=
      (by simpa [cEq, tx, tz, Formula.Realize] using ha' : a' i = b₁ j).trans hb₁_eq
    exact hφ a a' d (by rw [ha'_eq]) (by rw [ha'_eq]) (by rw [ha'_eq])
  · let Slow : Finset M := S.filter (· < a i); let Shigh : Finset M := S.filter (a i < ·)
    by_cases hlow : Slow.Nonempty
    · by_cases hhigh : Shigh.Nonempty
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem Slow hlow)).1 with
          ⟨b₁, hb₁, hb₁_eq⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem Shigh hhigh)).1 with
          ⟨b₂, hb₂, hb₂_eq⟩
        have ha_gt : b₁ j < a i := hb₁_eq ▸ (Finset.mem_filter.mp (Finset.max'_mem Slow hlow)).2
        have ha_lt : a i < b₂ j := hb₂_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem Shigh hhigh)).2
        refine ⟨cBt, by simp, ![b₁, b₂], fun k ↦ by fin_cases k <;> [exact hb₁; exact hb₂],
          by simp [cBt, tx, tz, Formula.Realize, ha_gt, ha_lt], fun a' d hd ha' ↦ ?_⟩
        have ha'_b : b₁ j < a' i ∧ a' i < b₂ j := by simpa [cBt, tx, tz, Formula.Realize] using ha'
        have hdj_S : d j ∈ S := Finset.mem_image_of_mem _ hd
        rcases lt_or_gt_of_ne (fun h : d j = a i ↦ hmem (h ▸ hdj_S)) with hdj_lt | hdj_gt
        · have ha'_gt : d j < a' i := lt_of_le_of_lt
            (hb₁_eq ▸ Finset.le_max' Slow (d j) (Finset.mem_filter.mpr ⟨hdj_S, hdj_lt⟩)) ha'_b.1
          exact hφ a a' d (iff_of_false ha'_gt.ne' hdj_lt.ne')
            (iff_of_false ha'_gt.not_gt hdj_lt.not_gt) (iff_of_true ha'_gt hdj_lt)
        · have ha'_lt : a' i < d j := lt_of_lt_of_le ha'_b.2
            (hb₂_eq ▸ Finset.min'_le Shigh (d j) (Finset.mem_filter.mpr ⟨hdj_S, hdj_gt⟩))
          exact hφ a a' d (iff_of_false ha'_lt.ne hdj_gt.ne)
            (iff_of_true ha'_lt hdj_gt) (iff_of_false ha'_lt.not_gt hdj_gt.not_gt)
      · rcases Finset.mem_image.mp (Finset.max'_mem S hS_ne) with ⟨b₁, hb₁, hb₁_eq⟩
        have hall_lt : ∀ d ∈ B₀, d j < a i := fun d hd ↦ by
          have hdS : d j ∈ S := Finset.mem_image_of_mem _ hd
          rcases lt_trichotomy (d j) (a i) with hlt | heq | hgt
          · exact hlt
          · exact absurd (heq ▸ hdS) hmem
          · exact absurd ⟨d j, Finset.mem_filter.mpr ⟨hdS, hgt⟩⟩ hhigh
        refine ⟨cGt, by simp, fun _ ↦ b₁, fun _ ↦ hb₁,
          by simp [cGt, tx, tz, Formula.Realize, hall_lt b₁ hb₁], fun a' d hd ha' ↦ ?_⟩
        have ha'_gt : d j < a' i := lt_of_le_of_lt
          (hb₁_eq ▸ Finset.le_max' S (d j) (Finset.mem_image_of_mem _ hd))
          (by simpa [cGt, tx, tz, Formula.Realize] using ha')
        have ha_gt := hall_lt d hd
        exact hφ a a' d (iff_of_false ha'_gt.ne' ha_gt.ne')
          (iff_of_false ha'_gt.not_gt ha_gt.not_gt) (iff_of_true ha'_gt ha_gt)
    · rcases Finset.mem_image.mp (Finset.min'_mem S hS_ne) with ⟨b₁, hb₁, hb₁_eq⟩
      have hall_gt : ∀ d ∈ B₀, a i < d j := fun d hd ↦ by
        have hdS : d j ∈ S := Finset.mem_image_of_mem _ hd
        rcases lt_trichotomy (a i) (d j) with hlt | heq | hgt
        · exact hlt
        · exact absurd (heq.symm ▸ hdS) hmem
        · exact absurd ⟨d j, Finset.mem_filter.mpr ⟨hdS, hgt⟩⟩ hlow
      refine ⟨cLt, by simp, fun _ ↦ b₁, fun _ ↦ hb₁,
        by simp [cLt, tx, tz, Formula.Realize, hall_gt b₁ hb₁], fun a' d hd ha' ↦ ?_⟩
      have ha'_lt : a' i < d j := lt_of_lt_of_le
        (by simpa [cLt, tx, tz, Formula.Realize] using ha')
        (hb₁_eq ▸ Finset.min'_le S (d j) (Finset.mem_image_of_mem _ hd))
      have ha_lt := hall_gt d hd
      exact hφ a a' d (iff_of_false ha'_lt.ne ha_lt.ne)
        (iff_of_true ha'_lt ha_lt) (iff_of_false ha'_lt.not_gt ha_lt.not_gt)

private theorem admitsWeakDistalDecompIn_order_xOnly {α : Type u₁} {β : Type u₂}
    {M : Type w} [Language.order.Structure M] {φ : Language.order.Formula (α ⊕ β)}
    (θ : Language.order.Formula α)
    (hθ : ∀ (a : α → M) (d : β → M), φ.Realize (Sum.elim a d) ↔ θ.Realize a) :
    φ.AdmitsWeakDistalDecompIn M := by
  let θ' : Language.order.Formula (α ⊕ (Fin 1 × β)) := θ.relabel Sum.inl
  rw [Formula.admitsWeakDistalDecompIn_iff]
  refine ⟨[⟨0, θ'⟩, ⟨0, ∼θ'⟩], Formula.isWeakDistalDecompIn_iff.mpr
    ⟨List.cons_ne_nil _ _, fun _ ⟨b₀, hb₀⟩ a ↦ ?_⟩⟩
  by_cases ha : θ.Realize a
  · exact ⟨⟨0, θ'⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, by simpa [θ'] using ha,
      fun a' d _ ha' ↦ by rw [hθ a' d, hθ a d]; exact iff_of_true (by simpa [θ'] using ha') ha⟩
  · exact ⟨⟨0, ∼θ'⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, by simpa [θ'] using ha,
      fun a' d _ ha' ↦ by rw [hθ a' d, hθ a d]; exact iff_of_false (by simpa [θ'] using ha') ha⟩

private theorem admitsWeakDistalDecompIn_order_yOnly {α : Type u₁} {β : Type u₂}
    {M : Type w} [Language.order.Structure M] {φ : Language.order.Formula (α ⊕ β)}
    (hconst : ∀ (a a' : α → M) (d : β → M),
      φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d)) :
    φ.AdmitsWeakDistalDecompIn M :=
  Formula.admitsWeakDistalDecompIn_iff.mpr ⟨[⟨0, ⊤⟩], Formula.isWeakDistalDecompIn_iff.mpr
    ⟨List.cons_ne_nil _ _, fun _ ⟨b₀, hb₀⟩ a ↦
      ⟨⟨0, ⊤⟩, List.mem_singleton.mpr rfl, fun _ ↦ b₀, fun _ ↦ hb₀, by simp,
        fun a' d _ _ ↦ hconst a a' d⟩⟩⟩

private theorem admitsWeakDistalDecompIn_of_isAtomic_order {α : Type u₁} {β : Type u₂}
    {M : Type w} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    {φ : Language.order.Formula (α ⊕ β)} (hφ : BoundedFormula.IsAtomic φ) :
    φ.AdmitsWeakDistalDecompIn M := by
  cases hφ with
  | equal t₁ t₂ =>
    obtain ⟨v₁ | b₁, rfl⟩ := term_order_eq_var t₁; swap; · exact b₁.elim0
    obtain ⟨v₂ | b₂, rfl⟩ := term_order_eq_var t₂; swap; · exact b₂.elim0
    rcases v₁ with i₁ | j₁ <;> rcases v₂ with i₂ | j₂
    · exact admitsWeakDistalDecompIn_order_xOnly
        ((Term.var (Sum.inl i₁)).bdEqual (Term.var (Sum.inl i₂)))
        (fun _ _ ↦ by simp [Formula.Realize])
    · exact admitsWeakDistalDecompIn_order_cross i₁ j₂ fun _ _ _ heq _ _ ↦ by
        simpa [Formula.Realize] using heq
    · refine admitsWeakDistalDecompIn_order_cross i₂ j₁ fun _ _ _ heq _ _ ↦ ?_
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun h ↦ (heq.mp h.symm).symm, fun h ↦ (heq.mpr h.symm).symm⟩
    · exact admitsWeakDistalDecompIn_order_yOnly fun _ _ _ ↦ by simp [Formula.Realize]
  | @rel l R ts =>
    have hl : (⟨l, R⟩ : Σ n, Language.order.Relations n) = ⟨2, leSymb⟩ := Subsingleton.elim _ _
    cases hl
    obtain ⟨v₁ | b₁, hv₁⟩ := term_order_eq_var (ts 0); swap; · exact b₁.elim0
    obtain ⟨v₂ | b₂, hv₂⟩ := term_order_eq_var (ts 1); swap; · exact b₂.elim0
    have hbf : leSymb.boundedFormula ts = Term.le (ts 0) (ts 1) := by
      change leSymb.boundedFormula ts = leSymb.boundedFormula ![ts 0, ts 1]
      congr 1; ext k; fin_cases k <;> rfl
    have hreal : ∀ (a : α → M) (d : β → M),
        Formula.Realize (leSymb.boundedFormula ts) (Sum.elim a d) ↔
          Sum.elim a d v₁ ≤ Sum.elim a d v₂ := fun a d ↦ by
      rw [hbf, hv₁, hv₂]; simp [Formula.Realize]
    rcases v₁ with i₁ | j₁ <;> rcases v₂ with i₂ | j₂
    · exact admitsWeakDistalDecompIn_order_xOnly
        (Term.le (Term.var (Sum.inl i₁)) (Term.var (Sum.inl i₂)))
        (fun a d ↦ by rw [hreal]; simp [Formula.Realize])
    · refine admitsWeakDistalDecompIn_order_cross i₁ j₂ fun a a' d heq hlt _ ↦ ?_
      rw [hreal, hreal]; simp only [Sum.elim_inl, Sum.elim_inr, le_iff_lt_or_eq]
      exact or_congr hlt heq
    · refine admitsWeakDistalDecompIn_order_cross i₂ j₁ fun a a' d heq _ hgt ↦ ?_
      rw [hreal, hreal]; simp only [Sum.elim_inl, Sum.elim_inr, le_iff_lt_or_eq]
      exact or_congr hgt ⟨fun h ↦ (heq.mp h.symm).symm, fun h ↦ (heq.mpr h.symm).symm⟩
    · exact admitsWeakDistalDecompIn_order_yOnly fun a a' d ↦ by rw [hreal, hreal]; simp

/-- In `Language.order`, on any linearly ordered structure `M`, every quantifier-free partitioned
formula `φ : Language.order.Formula (α ⊕ β)` admits a weak distal cell decomposition in `M`. -/
theorem Formula.admitsWeakDistalDecompIn_of_isQF_order {α : Type u₁} {β : Type u₂}
    {M : Type w} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    {φ : Language.order.Formula (α ⊕ β)} (hφ : BoundedFormula.IsQF φ) :
    φ.AdmitsWeakDistalDecompIn M := by
  induction hφ with
  | falsum => exact admitsWeakDistalDecompIn_bot M
  | of_isAtomic h => exact admitsWeakDistalDecompIn_of_isAtomic_order h
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Every quantifier-free partitioned formula `φ : Language.order.Formula (α ⊕ β)` on a linearly
ordered structure `M` satisfies the Chernikov–Starchenko strong Erdős–Hajnal property. -/
theorem Formula.exists_strong_erdos_hajnal_of_isQF_order {α : Type u₁} {β : Type u₂}
    {M : Type w} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    {φ : Language.order.Formula (α ⊕ β)} (hφ : BoundedFormula.IsQF φ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ (A : Finset (α → M)), A.Nonempty → ∀ (B : Finset (β → M)), B.Nonempty →
        ∃ (A' : Finset (α → M)) (B' : Finset (β → M)),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
          δ * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ δ * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
          ((∀ a ∈ A', ∀ b ∈ B', φ.Realize (Sum.elim a b)) ∨
            (∀ a ∈ A', ∀ b ∈ B', ¬ φ.Realize (Sum.elim a b))) :=
  (Formula.admitsWeakDistalDecompIn_of_isQF_order hφ).exists_strong_erdos_hajnal

private theorem exists_orderIso_extending_tuple {M : Type w} [LinearOrder M] [Countable M]
    [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] {γ : Type*} [Finite γ]
    (v w : γ → M) (hvw : ∀ x y : γ, v x ≤ v y ↔ w x ≤ w y) :
    ∃ σ : M ≃o M, ∀ x : γ, σ (v x) = w x := by
  let _ : Fintype γ := Fintype.ofFinite γ
  have hcmp : ∀ x y : γ, cmp (v x) (v y) = cmp (w x) (w y) := fun x y ↦ by
    rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
    · have hw : w x < w y := by
        rw [lt_iff_le_not_ge, ← hvw x y, ← hvw y x, ← lt_iff_le_not_ge]; exact hlt
      rw [(cmp_eq_lt_iff _ _).mpr hlt, (cmp_eq_lt_iff _ _).mpr hw]
    · have hw : w x = w y := by
        rw [le_antisymm_iff, ← hvw x y, ← hvw y x, ← le_antisymm_iff]; exact heq
      rw [(cmp_eq_eq_iff _ _).mpr heq, (cmp_eq_eq_iff _ _).mpr hw]
    · have hw : w y < w x := by
        rw [lt_iff_le_not_ge, ← hvw y x, ← hvw x y, ← lt_iff_le_not_ge]; exact hgt
      rw [(cmp_eq_gt_iff _ _).mpr hgt, (cmp_eq_gt_iff _ _).mpr hw]
  let f₀ : Order.PartialIso M M :=
    ⟨Finset.univ.image fun x : γ ↦ (v x, w x), fun p hp q hq ↦ by
      rcases Finset.mem_image.mp hp with ⟨x, -, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, -, rfl⟩
      exact hcmp x y⟩
  cases nonempty_encodable M
  let toCof : M ⊕ M → Order.Cofinal (Order.PartialIso M M) := fun p ↦
    Sum.recOn p (Order.PartialIso.definedAtLeft M) (Order.PartialIso.definedAtRight M)
  let ideal : Order.Ideal (Order.PartialIso M M) := Order.idealOfCofinals f₀ toCof
  let F (a : M) := Order.PartialIso.funOfIdeal a ideal
    (Order.cofinal_meets_idealOfCofinals f₀ toCof (Sum.inl a))
  let G (b : M) := Order.PartialIso.invOfIdeal b ideal
    (Order.cofinal_meets_idealOfCofinals f₀ toCof (Sum.inr b))
  let σ : M ≃o M := OrderIso.ofCmpEqCmp (fun a ↦ (F a).val) (fun b ↦ (G b).val) fun a b ↦ by
    rcases (F a).prop with ⟨f, hf, ha⟩
    rcases (G b).prop with ⟨g, hg, hb⟩
    rcases ideal.directed f hf g hg with ⟨m, -, fm, gm⟩
    exact m.prop (a, _) (fm ha) (_, b) (gm hb)
  refine ⟨σ, fun x ↦ ?_⟩
  rcases (F (v x)).prop with ⟨f, hf, hvx⟩
  have hf₀ : f₀ ∈ ideal := Order.mem_idealOfCofinals f₀ toCof
  rcases ideal.directed f hf f₀ hf₀ with ⟨m, -, fm, f₀m⟩
  have hm_eq := m.prop (v x, (F (v x)).val) (fm hvx) (v x, w x)
    (f₀m (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  rw [cmp_self_eq_eq] at hm_eq
  exact (cmp_eq_eq_iff _ _).mp hm_eq.symm

private theorem isQF_foldr_inf {L : Language.{u, v}} {γ ι : Type*} (l : List ι)
    (f : ι → L.Formula γ) (hf : ∀ x ∈ l, BoundedFormula.IsQF (f x)) :
    BoundedFormula.IsQF (l.foldr (fun x acc ↦ f x ⊓ acc) ⊤) := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons x _ ih =>
    exact (hf x List.mem_cons_self).inf (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))

private theorem realize_foldr_inf {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {γ ι : Type*} (l : List ι) (f : ι → L.Formula γ) (v : γ → M) :
    (l.foldr (fun x acc ↦ f x ⊓ acc) ⊤).Realize v ↔ ∀ x ∈ l, (f x).Realize v := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private theorem isQF_foldr_sup {L : Language.{u, v}} {γ ι : Type*} (l : List ι)
    (f : ι → L.Formula γ) (hf : ∀ x ∈ l, BoundedFormula.IsQF (f x)) :
    BoundedFormula.IsQF (l.foldr (fun x acc ↦ f x ⊔ acc) ⊥) := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons x _ ih =>
    exact (hf x List.mem_cons_self).sup (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))

private theorem realize_foldr_sup {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {γ ι : Type*} (l : List ι) (f : ι → L.Formula γ) (v : γ → M) :
    (l.foldr (fun x acc ↦ f x ⊔ acc) ⊥).Realize v ↔ ∃ x ∈ l, (f x).Realize v := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Every countable non-empty dense linear order without endpoints `M`, equipped with an
`OrderedStructure` for `Language.order`, is distal (`Language.order.IsDistalIn M`). -/
theorem isDistalIn_order_of_countable_dlo (M : Type w) [LinearOrder M] [Countable M]
    [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] :
    Language.order.IsDistalIn M := by
  classical
  refine isDistalIn_of_forall_admitsWeakDistalDecompIn fun k N φ ↦ ?_
  let γ := Fin k ⊕ Fin N
  let relOf (v : γ → M) : γ × γ → Bool := fun p ↦ decide (v p.1 ≤ v p.2)
  let lit (r : γ × γ → Bool) (p : γ × γ) : Language.order.Formula γ :=
    if r p then Term.le (Term.var (Sum.inl p.1)) (Term.var (Sum.inl p.2))
    else ∼(Term.le (Term.var (Sum.inl p.1)) (Term.var (Sum.inl p.2)))
  have hlit_qf : ∀ (r : γ × γ → Bool) (p : γ × γ), BoundedFormula.IsQF (lit r p) := fun r p ↦ by
    dsimp only [lit]; split_ifs <;>
      [exact (BoundedFormula.IsAtomic.rel _ _).isQF;
       exact (BoundedFormula.IsAtomic.rel _ _).isQF.not]
  have hlit_real : ∀ (r : γ × γ → Bool) (p : γ × γ) (v : γ → M),
      (lit r p).Realize v ↔ decide (v p.1 ≤ v p.2) = r p := fun r p v ↦ by
    dsimp only [lit]; by_cases hr : r p = true <;>
      [simp [hr, Formula.Realize]; simp [Bool.eq_false_iff.mpr hr, Formula.Realize] ]
  let pairList : List (γ × γ) := (Finset.univ : Finset (γ × γ)).toList
  let diag (r : γ × γ → Bool) : Language.order.Formula γ :=
    pairList.foldr (fun p acc ↦ lit r p ⊓ acc) ⊤
  let goodRels : List (γ × γ → Bool) :=
    ((Finset.univ : Finset (γ × γ → Bool)).filter fun r ↦
      ∃ w : γ → M, relOf w = r ∧ φ.Realize w).toList
  let ψ : Language.order.Formula γ := goodRels.foldr (fun r acc ↦ diag r ⊔ acc) ⊥
  have hψ_qf : BoundedFormula.IsQF ψ :=
    isQF_foldr_sup goodRels diag fun r _ ↦ isQF_foldr_inf pairList (lit r) fun p _ ↦ hlit_qf r p
  refine (Formula.admitsWeakDistalDecompIn_of_isQF_order hψ_qf).congr fun a b ↦ ?_
  change ψ.Realize (Sum.elim a b) ↔ φ.Realize (Sum.elim a b)
  rw [show ψ = goodRels.foldr (fun r acc ↦ diag r ⊔ acc) ⊥ from rfl, realize_foldr_sup]
  constructor
  · rintro ⟨r, hr, hvr⟩
    rcases Finset.mem_filter.mp (Finset.mem_toList.mp hr) with ⟨-, w, rfl, hw⟩
    rw [show diag (relOf w) = pairList.foldr (fun p acc ↦ lit (relOf w) p ⊓ acc) ⊤ from rfl,
      realize_foldr_inf] at hvr
    have hvw : ∀ x y : γ, Sum.elim a b x ≤ Sum.elim a b y ↔ w x ≤ w y := fun x y ↦ by
      have hp := (hlit_real (relOf w) (x, y) (Sum.elim a b)).mp
        (hvr (x, y) (Finset.mem_toList.mpr (Finset.mem_univ _)))
      simpa only [relOf, decide_eq_decide] using hp
    obtain ⟨σ, hσ⟩ := exists_orderIso_extending_tuple (Sum.elim a b) w hvw
    have hcomp : (σ : M → M) ∘ Sum.elim a b = w := funext hσ
    rwa [← hcomp, StrongHomClass.realize_formula] at hw
  · intro hv
    refine ⟨relOf (Sum.elim a b), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sum.elim a b, rfl, hv⟩), ?_⟩
    rw [show diag (relOf (Sum.elim a b)) =
      pairList.foldr (fun p acc ↦ lit (relOf (Sum.elim a b)) p ⊓ acc) ⊤ from rfl, realize_foldr_inf]
    exact fun p _ ↦ (hlit_real _ p _).mpr rfl

private theorem isIndiscernibleSeq_empty_of_injective_avoid {M : Type w}
    [Language.empty.Structure M] {I : Type*} [LinearOrder I] {A : Set M}
    {d : I → M} (hd : Function.Injective d) (hdisj : ∀ i, d i ∉ A) :
    Language.empty.IsIndiscernibleSeq A (fun i (_ : Fin 1) ↦ d i) := by
  classical
  rw [isIndiscernibleSeq_iff]; intro n f g hf hg ψ
  have hfinj : Function.Injective (d ∘ f) := hd.comp hf.injective
  have hginj : Function.Injective (d ∘ g) := hd.comp hg.injective
  have : Finite {x : {y : M // y ∉ A} | x.1 ∈ Set.range (d ∘ f)} :=
    Finite.of_surjective (fun k : Fin n ↦ ⟨⟨d (f k), hdisj (f k)⟩, ⟨k, rfl⟩⟩)
      fun ⟨⟨_, _⟩, k, hk⟩ ↦ ⟨k, Subtype.ext (Subtype.ext hk)⟩
  obtain ⟨τ, hτ⟩ := _root_.Equiv.Perm.exists_extending_pair
    (fun k : Fin n ↦ (⟨d (f k), hdisj (f k)⟩ : {y : M // y ∉ A}))
    (fun k : Fin n ↦ (⟨d (g k), hdisj (g k)⟩ : {y : M // y ∉ A}))
    (fun _ _ h ↦ hfinj (congrArg Subtype.val h)) (fun _ _ h ↦ hginj (congrArg Subtype.val h))
  let σ : M ≃[Language.empty] M :=
    { toEquiv := _root_.Equiv.Perm.subtypeCongr (_root_.Equiv.refl {y : M // y ∈ A}) τ
      map_fun' := fun fn ↦ fn.elim
      map_rel' := fun rl ↦ rl.elim }
  have hσ_fix : σ.FixesPointwise A := Equiv.fixesPointwise_iff.mpr fun _ ha ↦
    _root_.Equiv.Perm.subtypeCongr.left_apply _ _ ha
  have hσ_map : ∀ k : Fin n, σ (d (f k)) = d (g k) := fun k ↦
    (_root_.Equiv.Perm.subtypeCongr.right_apply (_root_.Equiv.refl _) τ (hdisj (f k))).trans
      (congrArg Subtype.val (hτ k))
  rw [show (fun p : Fin n × Fin 1 ↦ d (g p.1)) = σ ∘ fun p : Fin n × Fin 1 ↦ d (f p.1) from
    funext fun p ↦ (hσ_map p.1).symm]
  exact (hσ_fix.realize_formula_iff ψ _).symm

/-- Any infinite structure `M` over the empty language `Language.empty` is not distal. -/
theorem not_isDistalIn_empty_of_infinite (M : Type w) [Language.empty.Structure M] [Infinite M] :
    ¬ Language.empty.IsDistalIn M := by
  classical
  intro hdist
  let I₁ : Type w := ULift.{w} {q : ℚ // q < 0}
  let I₂ : Type w := ULift.{w} {q : ℚ // 0 < q}
  let i₀ : I₁ := ⟨⟨-1, by norm_num⟩⟩
  have hI₁_ne : Nonempty I₁ := ⟨i₀⟩; have hI₂_ne : Nonempty I₂ := ⟨⟨⟨1, by norm_num⟩⟩⟩
  have hI₁_noMax : NoMaxOrder I₁ :=
    ⟨fun ⟨⟨q, hq⟩⟩ ↦ ⟨⟨⟨q / 2, by linarith⟩⟩, show (q : ℚ) < q / 2 by linarith⟩⟩
  have hI₂_noMin : NoMinOrder I₂ :=
    ⟨fun ⟨⟨q, hq⟩⟩ ↦ ⟨⟨⟨q / 2, by linarith⟩⟩, show (q / 2 : ℚ) < q by linarith⟩⟩
  let toRat : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → ℚ := fun x ↦ match ofLex x with
    | Sum.inl y => match ofLex y with | Sum.inl q => q.down.1 | Sum.inr () => 0
    | Sum.inr q => q.down.1
  have htoRat_inj : Function.Injective toRat := fun x₁ x₂ h ↦ by
    rcases hx₁ : ofLex x₁ with y₁ | q₁ <;> rcases hx₂ : ofLex x₂ with y₂ | q₂
    · rcases hy₁ : ofLex y₁ with q₁ | ⟨⟩ <;> rcases hy₂ : ofLex y₂ with q₂ | ⟨⟩
      · have hq : q₁ = q₂ := ULift.ext_iff.mpr (Subtype.ext
          (by simpa [toRat, hx₁, hy₁, hx₂, hy₂] using h))
        exact ofLex.injective (hx₁.trans ((congrArg Sum.inl
          (ofLex.injective (hy₁.trans ((congrArg Sum.inl hq).trans hy₂.symm)))).trans hx₂.symm))
      · have := q₁.down.2;
        linarith [show q₁.down.1 = 0 by simpa [toRat, hx₁, hy₁, hx₂, hy₂] using h]
      · have := q₂.down.2;
        linarith [show (0 : ℚ) = q₂.down.1 by simpa [toRat, hx₁, hy₁, hx₂, hy₂] using h]
      · exact ofLex.injective (hx₁.trans ((congrArg Sum.inl
          (ofLex.injective (hy₁.trans hy₂.symm))).trans hx₂.symm))
    · have := q₂.down.2; rcases hy₁ : ofLex y₁ with q₁ | ⟨⟩
      · have := q₁.down.2;
        linarith [show q₁.down.1 = q₂.down.1 by simpa [toRat, hx₁, hy₁, hx₂] using h]
      · linarith [show (0 : ℚ) = q₂.down.1 by simpa [toRat, hx₁, hy₁, hx₂] using h]
    · have := q₁.down.2; rcases hy₂ : ofLex y₂ with q₂ | ⟨⟩
      · have := q₂.down.2;
        linarith [show q₁.down.1 = q₂.down.1 by simpa [toRat, hx₁, hx₂, hy₂] using h]
      · linarith [show q₁.down.1 = 0 by simpa [toRat, hx₁, hx₂, hy₂] using h]
    · have hq : q₁ = q₂ := ULift.ext_iff.mpr (Subtype.ext (by simpa [toRat, hx₁, hx₂] using h))
      exact ofLex.injective (hx₁.trans ((congrArg Sum.inr hq).trans hx₂.symm))
  let e : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → M :=
    fun x ↦ Infinite.natEmbedding M (Encodable.encode (toRat x))
  have he_inj : Function.Injective e :=
    (Infinite.natEmbedding M).injective.comp (Encodable.encode_injective.comp htoRat_inj)
  let cut : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
  let aStar : M := e cut
  let seq : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin 1 → M := fun x _ ↦ e x
  have hind0 : Language.empty.IsIndiscernibleSeq (∅ : Set M) seq :=
    isIndiscernibleSeq_empty_of_injective_avoid he_inj fun _ ↦ Set.notMem_empty _
  have hindA_sub : Language.empty.IsIndiscernibleSeq {aStar} (seq ∘ distalCutEmbed) :=
    isIndiscernibleSeq_empty_of_injective_avoid (he_inj.comp strictMono_distalCutEmbed.injective)
      fun x hx ↦ distalCutEmbed_ne_cut x (he_inj (Set.mem_singleton_iff.mp hx))
  rw [isDistalIn_iff] at hdist
  have hindA : Language.empty.IsIndiscernibleSeq {aStar} seq :=
    @hdist 1 I₁ I₂ inferInstance hI₁_noMax hI₁_ne inferInstance hI₂_noMin hI₂_ne
      {aStar} seq hind0 hindA_sub
  have heq := (hindA.sameTupleTypeOver cut (distalCutEmbed (toLex (Sum.inl i₀)))).eq_mem_iff
    (i := 0) (Set.mem_singleton aStar)
  exact distalCutEmbed_ne_cut (toLex (Sum.inl i₀)) (he_inj (heq.mp rfl))

end CriterionAndOrders

/-! ### 3. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: on `(ℤ, ≤)` in `Language.order`, the atomic order formula
`x ≤ y` admits a weak distal cell decomposition. -/
theorem admitsWeakDistalDecompIn_leFormula_int :
    let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
    Formula.AdmitsWeakDistalDecompIn
      (Term.le (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ()))) :
        Language.order.Formula (Unit ⊕ Unit)) ℤ := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  have : Language.order.OrderedStructure ℤ := ⟨fun _ ↦ Iff.rfl⟩
  exact Formula.admitsWeakDistalDecompIn_of_isQF_order (BoundedFormula.IsAtomic.rel _ _).isQF

/-- Positive `[Nontrivial]` witness: `(ℚ, ≤)` with `Language.orderStructure ℚ` is distal. -/
theorem isDistalIn_order_rat :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    Language.order.IsDistalIn ℚ := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  exact isDistalIn_order_of_countable_dlo ℚ

/-- Negative `[Nontrivial]` witness: `ℤ` equipped with `Language.empty` is not distal. -/
theorem not_isDistalIn_empty_int :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ¬ Language.empty.IsDistalIn ℤ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact not_isDistalIn_empty_of_infinite ℤ

/-- Existential non-vacuity witness for `Language.IsDistalIn` on `ℚ`. -/
theorem exists_nontrivial_isDistalIn :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℚ), Nontrivial ℚ ∧ L.IsDistalIn ℚ :=
  ⟨Language.order, Language.orderStructure ℚ, inferInstance, isDistalIn_order_rat⟩

/-- Existential non-tautology witness for `Language.IsDistalIn` on `ℤ`. -/
theorem exists_nontrivial_not_isDistalIn :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ), Nontrivial ℤ ∧ ¬ L.IsDistalIn ℤ :=
  ⟨Language.empty, Language.emptyStructure, inferInstance, not_isDistalIn_empty_int⟩

end Witnesses

end FirstOrder.Language
