module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Sum.Order
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential

/-!
# Join Künneth Theorem, Reduced Simplicial Homology of Joins, and Graph Disjoint Unions

Lexicographic sum orders, canonical Koszul-signed chain complex isomorphism for simplicial joins,
the reduced Künneth theorem over arbitrary fields with universe-polymorphic reduced Betti formulas,
and reduced Betti positivity for iterated simplicial joins and independence complexes of graph
disjoint unions.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.sumLexLinearOrder`: lexicographic linear order on `α ⊕ β`
  (`inl a < inr b`).
- `PaperLib.AbstractSimplicialComplex.augmentedJoinChainIso`: canonical isomorphism between the
  augmented ordered chain complex of `K.join L` (with `sumLexLinearOrder`) and the tensor product
  of the augmented ordered chain complexes of `K` and `L`.
- `PaperLib.AbstractSimplicialComplex.reducedKunnethHomologyIso`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_join_pos`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_join_zero`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_join_succ_eq_sum`: reduced Künneth
  isomorphism and Betti formulas for simplicial joins over arbitrary fields.
- `PaperLib.AbstractSimplicialComplex.iteratedJoin`,
  `PaperLib.SimpleGraph.indepComplex_sum_eq_join`,
  `PaperLib.SimpleGraph.indepComplex_disjointUnion_eq_iteratedJoin`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_iteratedJoin_pos`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_indepComplex_disjointUnion_pos`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_indepComplex_sum_pos`: iterated joins,
  independence complexes of graph disjoint unions (`_root_.SimpleGraph.disjointUnion`), and their
  reduced Betti positivity.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped DirectSum TensorProduct

universe u v w

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

/-! ### 1. Lexicographic linear order on sum types -/

section SumLexOrder

/-- Lexicographic (ordinal sum) linear order on `α ⊕ β`, extending the linear orders on `α` and
`β` by declaring every `Sum.inl a` strictly smaller than every `Sum.inr b`. -/
@[instance_reducible, expose] def sumLexLinearOrder (α β : Type*)
    [LinearOrder α] [LinearOrder β] : LinearOrder (α ⊕ β) :=
  LinearOrder.lift' (toLex : α ⊕ β → α ⊕ₗ β) fun _ _ h ↦ h

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Under `sumLexLinearOrder`, `Sum.inl a₁ < Sum.inl a₂` iff `a₁ < a₂`. -/
@[simp]
theorem sumLexLinearOrder_lt_inl_inl (a₁ a₂ : α) :
    (sumLexLinearOrder α β).lt (.inl a₁) (.inl a₂) ↔ a₁ < a₂ :=
  Sum.Lex.inl_lt_inl_iff

/-- Under `sumLexLinearOrder`, every `Sum.inl a` is strictly less than every `Sum.inr b`. -/
@[simp]
theorem sumLexLinearOrder_lt_inl_inr (a : α) (b : β) :
    (sumLexLinearOrder α β).lt (.inl a) (.inr b) :=
  Sum.Lex.inl_lt_inr a b

/-- Under `sumLexLinearOrder`, no `Sum.inr b` is strictly less than `Sum.inl a`. -/
@[simp]
theorem sumLexLinearOrder_not_lt_inr_inl (a : α) (b : β) :
    ¬ (sumLexLinearOrder α β).lt (.inr b) (.inl a) :=
  Sum.Lex.not_inr_lt_inl

/-- Under `sumLexLinearOrder`, `Sum.inr b₁ < Sum.inr b₂` iff `b₁ < b₂`. -/
@[simp]
theorem sumLexLinearOrder_lt_inr_inr (b₁ b₂ : β) :
    (sumLexLinearOrder α β).lt (.inr b₁) (.inr b₂) ↔ b₁ < b₂ :=
  Sum.Lex.inr_lt_inr_iff

/-- Under `sumLexLinearOrder`, `Sum.inl a₁ ≤ Sum.inl a₂` iff `a₁ ≤ a₂`. -/
@[simp]
theorem sumLexLinearOrder_le_inl_inl (a₁ a₂ : α) :
    (sumLexLinearOrder α β).le (.inl a₁) (.inl a₂) ↔ a₁ ≤ a₂ :=
  Sum.Lex.inl_le_inl_iff

/-- Under `sumLexLinearOrder`, every `Sum.inl a` is less than or equal to every `Sum.inr b`. -/
@[simp]
theorem sumLexLinearOrder_le_inl_inr (a : α) (b : β) :
    (sumLexLinearOrder α β).le (.inl a) (.inr b) :=
  Sum.Lex.inl_le_inr a b

/-- Under `sumLexLinearOrder`, no `Sum.inr b` is less than or equal to `Sum.inl a`. -/
@[simp]
theorem sumLexLinearOrder_not_le_inr_inl (a : α) (b : β) :
    ¬ (sumLexLinearOrder α β).le (.inr b) (.inl a) :=
  Sum.Lex.not_inr_le_inl

/-- Under `sumLexLinearOrder`, `Sum.inr b₁ ≤ Sum.inr b₂` iff `b₁ ≤ b₂`. -/
@[simp]
theorem sumLexLinearOrder_le_inr_inr (b₁ b₂ : β) :
    (sumLexLinearOrder α β).le (.inr b₁) (.inr b₂) ↔ b₁ ≤ b₂ :=
  Sum.Lex.inr_le_inr_iff

end SumLexOrder

/-! ### 2. Canonical chain complex isomorphism for simplicial joins -/

section JoinChainIso

private def augFace {ι : Type u} (K : _root_.AbstractSimplicialComplex ι) :
    {p : ℕ} → AugmentedCell K p → Finset ι
  | 0, _ => ∅
  | _ + 1, c => c.1.1

private lemma augFace_card {ι : Type u} (K : AbstractSimplicialComplex ι) :
    {p : ℕ} → (c : AugmentedCell K p) → (augFace K c).card = p
  | 0, _ => Finset.card_empty
  | _ + 1, c => c.2

private def joinCell {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {p q n : ℕ} (hpq : p + q = n)
    (a : AugmentedCell K p) (b : AugmentedCell L q) : AugmentedCell (K.join L) n :=
  match n with
  | 0 => PUnit.unit
  | m + 1 =>
    let σ : Finset (α ⊕ β) := (augFace K a).disjSum (augFace L b)
    have hcard : σ.card = m + 1 := by
      simp only [σ, Finset.card_disjSum, augFace_card, hpq]
    have hmem : σ ∈ K.join L := by
      refine mem_join_iff.mpr ⟨Finset.card_pos.mp (by omega), ?_, ?_⟩
      · have hL : σ.toLeft = augFace K a := Finset.toLeft_disjSum
        rw [hL]
        cases p with
        | zero => exact Or.inl rfl
        | succ _ => exact Or.inr a.1.2
      · have hR : σ.toRight = augFace L b := Finset.toRight_disjSum
        rw [hR]
        cases q with
        | zero => exact Or.inl rfl
        | succ _ => exact Or.inr b.1.2
    ⟨⟨σ, hmem⟩, hcard⟩

private lemma joinCell_val {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {p q m : ℕ} (hpq : p + q = m + 1)
    (a : AugmentedCell K p) (b : AugmentedCell L q) :
    (joinCell hpq a b).1.1 = (augFace K a).disjSum (augFace L b) :=
  rfl

private def augVertexEmbedding {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} :
    {p : ℕ} → AugmentedCell K p → Fin p → ι
  | 0, _ => Fin.elim0
  | _ + 1, c => c.vertexEmbedding

private lemma augVertexEmbedding_mem {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} : {p : ℕ} → (c : AugmentedCell K p) →
    ∀ i : Fin p, augVertexEmbedding c i ∈ augFace K c
  | 0, _, i => i.elim0
  | _ + 1, c, i => c.vertexEmbedding_mem i

private lemma augVertexEmbedding_strictMono {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} :
    {p : ℕ} → (c : AugmentedCell K p) → StrictMono (augVertexEmbedding c)
  | 0, _ => fun i ↦ i.elim0
  | _ + 1, c => c.strictMono_vertexEmbedding

private lemma vertexEmbedding_joinCell {α β : Type u} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {p q m : ℕ} (hpq : p + q = m + 1) (a : AugmentedCell K p) (b : AugmentedCell L q) :
    ⇑(@RealizationCell.vertexEmbedding (α ⊕ β) (sumLexLinearOrder α β) (K.join L) m
        (joinCell hpq a b)) =
      Fin.append (Sum.inl ∘ augVertexEmbedding a) (Sum.inr ∘ augVertexEmbedding b) ∘
        Fin.cast hpq.symm := by
  let ordSum : LinearOrder (α ⊕ β) := sumLexLinearOrder α β
  let c := joinCell hpq a b
  let g : Fin (m + 1) → α ⊕ β :=
    Fin.append (Sum.inl ∘ augVertexEmbedding a) (Sum.inr ∘ augVertexEmbedding b) ∘
      Fin.cast hpq.symm
  have hg_mem : ∀ i : Fin (m + 1), g i ∈ c.1.1 := fun i ↦ by
    rw [joinCell_val]
    rcases lt_or_ge i.val p with hlt | hge
    · let i' : Fin p := ⟨i.val, hlt⟩
      have hcast : i.cast hpq.symm = i'.castAdd q := Fin.ext rfl
      simp only [g, Function.comp_apply, hcast, Fin.append_left, Finset.inl_mem_disjSum]
      exact augVertexEmbedding_mem a i'
    · let j' : Fin q := ⟨i.val - p, by omega⟩
      have hcast : i.cast hpq.symm = j'.natAdd p := Fin.ext (by simp [j']; omega)
      simp only [g, Function.comp_apply, hcast, Fin.append_right, Finset.inr_mem_disjSum]
      exact augVertexEmbedding_mem b j'
  have hg_strict : @StrictMono _ _ _ ordSum.toPreorder g := fun i j hij ↦ by
    have hij_val : i.val < j.val := hij
    rcases lt_or_ge i.val p with hi | hi <;> rcases lt_or_ge j.val p with hj | hj
    · let i' : Fin p := ⟨i.val, hi⟩
      let j' : Fin p := ⟨j.val, hj⟩
      have hci : i.cast hpq.symm = i'.castAdd q := Fin.ext rfl
      have hcj : j.cast hpq.symm = j'.castAdd q := Fin.ext rfl
      simp only [g, Function.comp_apply, hci, hcj, Fin.append_left]
      exact (sumLexLinearOrder_lt_inl_inl _ _).mpr (augVertexEmbedding_strictMono a hij_val)
    · let i' : Fin p := ⟨i.val, hi⟩
      let j' : Fin q := ⟨j.val - p, by omega⟩
      have hci : i.cast hpq.symm = i'.castAdd q := Fin.ext rfl
      have hcj : j.cast hpq.symm = j'.natAdd p := Fin.ext (by simp [j']; omega)
      simp only [g, Function.comp_apply, hci, hcj, Fin.append_left, Fin.append_right]
      exact sumLexLinearOrder_lt_inl_inr _ _
    · omega
    · let i' : Fin q := ⟨i.val - p, by omega⟩
      let j' : Fin q := ⟨j.val - p, by omega⟩
      have hci : i.cast hpq.symm = i'.natAdd p := Fin.ext (by simp [i']; omega)
      have hcj : j.cast hpq.symm = j'.natAdd p := Fin.ext (by simp [j']; omega)
      simp only [g, Function.comp_apply, hci, hcj, Fin.append_right]
      refine (sumLexLinearOrder_lt_inr_inr _ _).mpr (augVertexEmbedding_strictMono b ?_)
      change i.val - p < j.val - p
      omega
  have hc_strict : @StrictMono _ _ _ ordSum.toPreorder
      (@RealizationCell.vertexEmbedding (α ⊕ β) ordSum (K.join L) m c) :=
    @RealizationCell.strictMono_vertexEmbedding (α ⊕ β) ordSum (K.join L) m c
  refine (@StrictMono.range_inj_of_wellFoundedLT _ _ _ ordSum.toPreorder _ _ _
      hc_strict hg_strict).mp (Set.ext fun y ↦ ?_)
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : (@RealizationCell.vertexEmbedding (α ⊕ β) ordSum (K.join L) m c) i ∈ c.1.1 :=
      @RealizationCell.vertexEmbedding_mem (α ⊕ β) ordSum (K.join L) m c i
    rw [joinCell_val, Finset.mem_disjSum] at hmem
    rcases hmem with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · rw [← hxy]
      have himg : x ∈ Finset.univ.image (augVertexEmbedding a) := by
        cases p with
        | zero => simp [augFace] at hx
        | succ _ =>
          change x ∈ Finset.univ.image a.vertexEmbedding
          rwa [RealizationCell.image_vertexEmbedding]
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨(i'.castAdd q).cast hpq, ?_⟩
      simp [g]
    · rw [← hxy]
      have himg : x ∈ Finset.univ.image (augVertexEmbedding b) := by
        cases q with
        | zero => simp [augFace] at hx
        | succ _ =>
          change x ∈ Finset.univ.image b.vertexEmbedding
          rwa [RealizationCell.image_vertexEmbedding]
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨(j'.natAdd p).cast hpq, ?_⟩
      simp [g]
  · rintro ⟨i, rfl⟩
    have hmem : g i ∈ c.1.1 := hg_mem i
    rw [← @RealizationCell.image_vertexEmbedding (α ⊕ β) ordSum (K.join L) m c,
      Finset.mem_image] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    exact ⟨j, hj⟩

private def joinChainInvSummand {α β : Type u}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (R : Type u) [CommRing R] {p q n : ℕ} (hpq : p + q = n) :
    AugmentedChain K R p ⊗[R] AugmentedChain L R q →ₗ[R] AugmentedChain (K.join L) R n :=
  TensorProduct.lift
    (Finsupp.linearCombination R fun a ↦
      Finsupp.linearCombination R fun b ↦ Finsupp.single (joinCell hpq a b) (1 : R))

@[simp]
private lemma joinChainInvSummand_single_tmul_single {α β : Type u}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (R : Type u) [CommRing R]
    {p q n : ℕ} (hpq : p + q = n) (a : AugmentedCell K p) (b : AugmentedCell L q)
    (r₁ r₂ : R) :
    joinChainInvSummand R hpq (Finsupp.single a r₁ ⊗ₜ[R] Finsupp.single b r₂) =
      Finsupp.single (joinCell hpq a b) (r₁ * r₂) := by
  simp [joinChainInvSummand, Finsupp.smul_single]

private def joinChainInv {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    (n : ℕ) :
    (HomologicalComplex.tensorObj (augmentedOrderedSimplicialChainComplex K R)
      (augmentedOrderedSimplicialChainComplex L R)).X n ⟶
      (@augmentedOrderedSimplicialChainComplex (α ⊕ β) (sumLexLinearOrder α β)
        (K.join L) R _).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q hpq ↦
    (eqToHom (augmentedOrderedSimplicialChainComplex_X K R p) ⊗ₘ
      eqToHom (augmentedOrderedSimplicialChainComplex_X L R q)) ≫
      ModuleCat.ofHom (joinChainInvSummand R hpq) ≫
      eqToHom (@augmentedOrderedSimplicialChainComplex_X (α ⊕ β) (sumLexLinearOrder α β)
        (K.join L) R _ n).symm

private lemma joinChainInv_ιTensorObj {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    {p q n : ℕ} (hpq : p + q = n)
    (x : AugmentedChain K R p) (y : AugmentedChain L R q) :
    joinChainInv K L R n
        (HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
          (augmentedOrderedSimplicialChainComplex L R) p q n hpq
          ((x : (augmentedOrderedSimplicialChainComplex K R).X p) ⊗ₜ[R]
            (y : (augmentedOrderedSimplicialChainComplex L R).X q))) =
      joinChainInvSummand R hpq (x ⊗ₜ[R] y) := by
  dsimp only [joinChainInv]
  rw [← ModuleCat.comp_apply, HomologicalComplex.ι_mapBifunctorDesc]
  rfl

private def mkAugCellAux {ι : Type u} (K : AbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s = ∅ ∨ s ∈ K) : (k : ℕ) → s.card = k → AugmentedCell K k
  | 0, _ => PUnit.unit
  | _ + 1, hk =>
    have hsne : s ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
    ⟨⟨s, hs.resolve_left hsne⟩, hk⟩

private lemma augFace_mkAugCellAux {ι : Type u} (K : AbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s = ∅ ∨ s ∈ K) :
    (k : ℕ) → (hk : s.card = k) → augFace K (mkAugCellAux K s hs k hk) = s
  | 0, hk => (Finset.card_eq_zero.mp hk).symm
  | _ + 1, _ => rfl

private def splitJoinCell {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} :
    (n : ℕ) → AugmentedCell (K.join L) n →
      Σ p : ℕ, Σ q : ℕ, PLift (p + q = n) × AugmentedCell K p × AugmentedCell L q
  | 0, _ => ⟨0, 0, ⟨rfl⟩, PUnit.unit, PUnit.unit⟩
  | m + 1, c =>
    let s := c.1.1.toLeft
    let t := c.1.1.toRight
    have hst : s.card + t.card = m + 1 := by
      have hc : s.disjSum t = c.1.1 := Finset.toLeft_disjSum_toRight
      rw [← Finset.card_disjSum, hc]
      exact c.2
    have hjoin := mem_join_iff.mp c.1.2
    ⟨s.card, t.card, ⟨hst⟩, mkAugCellAux K s hjoin.2.1 s.card rfl,
      mkAugCellAux L t hjoin.2.2 t.card rfl⟩

private lemma augFace_splitJoinCell_fst {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {m : ℕ} (c : AugmentedCell (K.join L) (m + 1)) :
    augFace K (splitJoinCell (m + 1) c).2.2.2.1 = c.1.1.toLeft :=
  augFace_mkAugCellAux K c.1.1.toLeft (mem_join_iff.mp c.1.2).2.1 _ rfl

private lemma augFace_splitJoinCell_snd {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {m : ℕ} (c : AugmentedCell (K.join L) (m + 1)) :
    augFace L (splitJoinCell (m + 1) c).2.2.2.2 = c.1.1.toRight :=
  augFace_mkAugCellAux L c.1.1.toRight (mem_join_iff.mp c.1.2).2.2 _ rfl

private lemma joinCell_splitJoinCell {α β : Type u} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} :
    (n : ℕ) → (c : AugmentedCell (K.join L) n) →
      let s := splitJoinCell n c
      joinCell s.2.2.1.down s.2.2.2.1 s.2.2.2.2 = c
  | 0, _ => PUnit.ext _ _
  | m + 1, c => by
    apply RealizationCell.ext
    rw [joinCell_val, augFace_splitJoinCell_fst, augFace_splitJoinCell_snd]
    exact Finset.toLeft_disjSum_toRight

private lemma ιTensorObj_single_congr {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    {p₁ p₂ q₁ q₂ n : ℕ} (hpq₁ : p₁ + q₁ = n) (hpq₂ : p₂ + q₂ = n)
    (a₁ : AugmentedCell K p₁) (a₂ : AugmentedCell K p₂)
    (b₁ : AugmentedCell L q₁) (b₂ : AugmentedCell L q₂)
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    (ha : augFace K a₁ = augFace K a₂) (hb : augFace L b₁ = augFace L b₂) :
    HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) p₁ q₁ n hpq₁
        ((Finsupp.single a₁ (1 : R) : (augmentedOrderedSimplicialChainComplex K R).X p₁) ⊗ₜ[R]
          (Finsupp.single b₁ (1 : R) : (augmentedOrderedSimplicialChainComplex L R).X q₁)) =
      HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) p₂ q₂ n hpq₂
        ((Finsupp.single a₂ (1 : R) : (augmentedOrderedSimplicialChainComplex K R).X p₂) ⊗ₜ[R]
          (Finsupp.single b₂ (1 : R) : (augmentedOrderedSimplicialChainComplex L R).X q₂)) := by
  subst hp hq
  have ha' : a₁ = a₂ := by
    cases p₁ with
    | zero => exact PUnit.ext _ _
    | succ _ => exact RealizationCell.ext ha
  have hb' : b₁ = b₂ := by
    cases q₁ with
    | zero => exact PUnit.ext _ _
    | succ _ => exact RealizationCell.ext hb
  subst ha' hb'
  rfl

private def joinChainHom {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    (n : ℕ) :
    (@augmentedOrderedSimplicialChainComplex (α ⊕ β) (sumLexLinearOrder α β)
      (K.join L) R _).X n ⟶
      (HomologicalComplex.tensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R)).X n :=
  eqToHom (@augmentedOrderedSimplicialChainComplex_X (α ⊕ β) (sumLexLinearOrder α β)
    (K.join L) R _ n) ≫
    ModuleCat.ofHom (Finsupp.linearCombination R fun c : AugmentedCell (K.join L) n ↦
      let s := splitJoinCell n c
      HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) s.1 s.2.1 n s.2.2.1.down
        ((Finsupp.single s.2.2.2.1 (1 : R) :
            (augmentedOrderedSimplicialChainComplex K R).X s.1) ⊗ₜ[R]
          (Finsupp.single s.2.2.2.2 (1 : R) :
            (augmentedOrderedSimplicialChainComplex L R).X s.2.1)))

private lemma tensor_finsupp_single_ext {R : Type u} [CommRing R] {A B : Type u}
    {P : ModuleCat.{u} R}
    {f g : ModuleCat.of R (A →₀ R) ⊗ ModuleCat.of R (B →₀ R) ⟶ P}
    (h : ∀ (a : A) (b : B),
      f (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R)) =
        g (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R)))
    (a : A) (y : B →₀ R) :
    f (Finsupp.single a (1 : R) ⊗ₜ[R] y) =
      g (Finsupp.single a (1 : R) ⊗ₜ[R] y) := by
  induction y using Finsupp.induction with
  | zero => simp
  | @single_add b s y _ _ ihy =>
    have hsy : Finsupp.single a (1 : R) ⊗ₜ[R] (Finsupp.single b s + y) =
        s • (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R)) +
          Finsupp.single a (1 : R) ⊗ₜ[R] y := by
      have hs1 : Finsupp.single b s = s • Finsupp.single b (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs1, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    rw [hsy, map_add, map_add, map_smul, map_smul, h a b, ihy]

private lemma tensor_finsupp_ext {R : Type u} [CommRing R] {A B : Type u}
    {P : ModuleCat.{u} R}
    {f g : ModuleCat.of R (A →₀ R) ⊗ ModuleCat.of R (B →₀ R) ⟶ P}
    (h : ∀ (a : A) (b : B),
      f (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R)) =
        g (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R))) :
    f = g := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  induction x using Finsupp.induction with
  | zero => simp
  | @single_add a r x _ _ ihx =>
    have hrx : (Finsupp.single a r + x) ⊗ₜ[R] y =
        r • (Finsupp.single a (1 : R) ⊗ₜ[R] y) + x ⊗ₜ[R] y := by
      have hr1 : Finsupp.single a r = r • Finsupp.single a (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hr1, TensorProduct.add_tmul, TensorProduct.smul_tmul']
    rw [hrx, map_add, map_add, map_smul, map_smul, tensor_finsupp_single_ext h a y, ihx]

private lemma joinChainHom_comp_joinChainInv {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    (n : ℕ) :
    joinChainHom K L R n ≫ joinChainInv K L R n = 𝟙 _ := by
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_)
  change joinChainInv K L R n (joinChainHom K L R n (Finsupp.single c (1 : R))) =
    Finsupp.single c (1 : R)
  have hhom : joinChainHom K L R n (Finsupp.single c (1 : R)) =
      let s := splitJoinCell n c
      HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) s.1 s.2.1 n s.2.2.1.down
        ((Finsupp.single s.2.2.2.1 (1 : R) :
            (augmentedOrderedSimplicialChainComplex K R).X s.1) ⊗ₜ[R]
          (Finsupp.single s.2.2.2.2 (1 : R) :
            (augmentedOrderedSimplicialChainComplex L R).X s.2.1)) := by
    change (Finsupp.linearCombination R fun c' : AugmentedCell (K.join L) n ↦ _)
      (Finsupp.single c (1 : R)) = _
    rw [Finsupp.linearCombination_single, one_smul]
  rw [hhom]
  change joinChainInv K L R n
      (HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) (splitJoinCell n c).1
        (splitJoinCell n c).2.1 n (splitJoinCell n c).2.2.1.down
        ((Finsupp.single (splitJoinCell n c).2.2.2.1 (1 : R) :
            (augmentedOrderedSimplicialChainComplex K R).X (splitJoinCell n c).1) ⊗ₜ[R]
          (Finsupp.single (splitJoinCell n c).2.2.2.2 (1 : R) :
            (augmentedOrderedSimplicialChainComplex L R).X (splitJoinCell n c).2.1))) =
    Finsupp.single c (1 : R)
  rw [joinChainInv_ιTensorObj, joinChainInvSummand_single_tmul_single, mul_one,
    joinCell_splitJoinCell]

private lemma joinChainInv_comp_joinChainHom {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    (n : ℕ) :
    joinChainInv K L R n ≫ joinChainHom K L R n = 𝟙 _ := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  change HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
      (augmentedOrderedSimplicialChainComplex L R) p q n hpq ≫
      (joinChainInv K L R n ≫ joinChainHom K L R n) =
    HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
      (augmentedOrderedSimplicialChainComplex L R) p q n hpq ≫ 𝟙 _
  refine tensor_finsupp_ext (A := AugmentedCell K p) (B := AugmentedCell L q) fun a b ↦ ?_
  change joinChainHom K L R n (joinChainInv K L R n
      (HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) p q n hpq
        ((Finsupp.single a (1 : R) :
            (augmentedOrderedSimplicialChainComplex K R).X p) ⊗ₜ[R]
          (Finsupp.single b (1 : R) :
            (augmentedOrderedSimplicialChainComplex L R).X q)))) =
    HomologicalComplex.ιTensorObj (augmentedOrderedSimplicialChainComplex K R)
      (augmentedOrderedSimplicialChainComplex L R) p q n hpq
      ((Finsupp.single a (1 : R) :
          (augmentedOrderedSimplicialChainComplex K R).X p) ⊗ₜ[R]
        (Finsupp.single b (1 : R) :
          (augmentedOrderedSimplicialChainComplex L R).X q))
  rw [joinChainInv_ιTensorObj, joinChainInvSummand_single_tmul_single, mul_one]
  change (Finsupp.linearCombination R fun c : AugmentedCell (K.join L) n ↦ _)
      (Finsupp.single (joinCell hpq a b) (1 : R)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  cases n with
  | zero =>
    dsimp [ComplexShape.π] at hpq
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    exact ιTensorObj_single_congr K L R _ hpq _ a _ b hp.symm hq.symm
      (by subst hp; rfl) (by subst hq; rfl)
  | succ m =>
    have ha : augFace K (splitJoinCell (m + 1) (joinCell hpq a b)).2.2.2.1 = augFace K a := by
      rw [augFace_splitJoinCell_fst, joinCell_val, Finset.toLeft_disjSum]
    have hb : augFace L (splitJoinCell (m + 1) (joinCell hpq a b)).2.2.2.2 = augFace L b := by
      rw [augFace_splitJoinCell_snd, joinCell_val, Finset.toRight_disjSum]
    have hp : (splitJoinCell (m + 1) (joinCell hpq a b)).1 = p := by
      rw [← augFace_card K (splitJoinCell (m + 1) (joinCell hpq a b)).2.2.2.1, ha, augFace_card]
    have hq : (splitJoinCell (m + 1) (joinCell hpq a b)).2.1 = q := by
      rw [← augFace_card L (splitJoinCell (m + 1) (joinCell hpq a b)).2.2.2.2, hb, augFace_card]
    exact ιTensorObj_single_congr K L R _ hpq _ a _ b hp hq ha hb

private lemma joinCell_face_left {α β : Type u} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {r q m : ℕ} (hpq : r + 1 + q = m + 2)
    (a : AugmentedCell K (r + 1)) (b : AugmentedCell L q) (i : Fin (r + 1)) :
    @RealizationCell.face (α ⊕ β) (sumLexLinearOrder α β) (K.join L) m
        (joinCell hpq a b) ((i.castAdd q).cast hpq) =
      match r, a, i with
      | 0, _, _ => joinCell (by omega : 0 + q = m + 1) PUnit.unit b
      | r' + 1, a', i' => joinCell (by omega : r' + 1 + q = m + 1) (a'.face i') b := by
  let := sumLexLinearOrder α β
  have hve := congrFun (vertexEmbedding_joinCell hpq a b) ((i.castAdd q).cast hpq)
  have hidx : ((i.castAdd q).cast hpq).cast hpq.symm = i.castAdd q := Fin.ext rfl
  simp only [Function.comp_apply, hidx, Fin.append_left] at hve
  apply RealizationCell.ext
  rw [RealizationCell.face_val, hve, joinCell_val]
  cases r with
  | zero =>
    have ha : a.1.1 = {a.vertexEmbedding i} := by
      rw [Fin.eq_zero i]
      exact (congrArg (fun d ↦ d.1.1) a.eq_vertex).trans (RealizationCell.vertex_val _ _)
    have hres : ((augFace K a).disjSum (augFace L b)).erase (Sum.inl (augVertexEmbedding a i)) =
        (∅ : Finset α).disjSum (augFace L b) := by
      change (a.1.1.disjSum (augFace L b)).erase (Sum.inl (a.vertexEmbedding i)) = _
      rw [ha]
      ext x
      rcases x with u | v <;> simp
    exact hres
  | succ r' =>
    have hres : ((augFace K a).disjSum (augFace L b)).erase (Sum.inl (augVertexEmbedding a i)) =
        (a.face i).1.1.disjSum (augFace L b) := by
      change (a.1.1.disjSum (augFace L b)).erase (Sum.inl (a.vertexEmbedding i)) = _
      rw [RealizationCell.face_val]
      ext x
      rcases x with u | v <;> simp [Finset.mem_erase]
    exact hres

private lemma joinCell_face_right {α β : Type u} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {p s m : ℕ} (hpq : p + (s + 1) = m + 2)
    (a : AugmentedCell K p) (b : AugmentedCell L (s + 1)) (j : Fin (s + 1)) :
    @RealizationCell.face (α ⊕ β) (sumLexLinearOrder α β) (K.join L) m
        (joinCell hpq a b) ((j.natAdd p).cast hpq) =
      match s, b, j with
      | 0, _, _ => joinCell (by omega : p + 0 = m + 1) a PUnit.unit
      | s' + 1, b', j' => joinCell (by omega : p + (s' + 1) = m + 1) a (b'.face j') := by
  let := sumLexLinearOrder α β
  have hve := congrFun (vertexEmbedding_joinCell hpq a b) ((j.natAdd p).cast hpq)
  have hidx : ((j.natAdd p).cast hpq).cast hpq.symm = j.natAdd p := Fin.ext rfl
  simp only [Function.comp_apply, hidx, Fin.append_right] at hve
  apply RealizationCell.ext
  rw [RealizationCell.face_val, hve, joinCell_val]
  cases s with
  | zero =>
    have hb : b.1.1 = {b.vertexEmbedding j} := by
      rw [Fin.eq_zero j]
      exact (congrArg (fun d ↦ d.1.1) b.eq_vertex).trans (RealizationCell.vertex_val _ _)
    have hres : ((augFace K a).disjSum (augFace L b)).erase (Sum.inr (augVertexEmbedding b j)) =
        (augFace K a).disjSum (∅ : Finset β) := by
      change ((augFace K a).disjSum b.1.1).erase (Sum.inr (b.vertexEmbedding j)) = _
      rw [hb]
      ext x
      rcases x with u | v <;> simp
    exact hres
  | succ s' =>
    have hres : ((augFace K a).disjSum (augFace L b)).erase (Sum.inr (augVertexEmbedding b j)) =
        (augFace K a).disjSum (b.face j).1.1 := by
      change ((augFace K a).disjSum b.1.1).erase (Sum.inr (b.vertexEmbedding j)) = _
      rw [RealizationCell.face_val]
      ext x
      rcases x with u | v <;> simp [Finset.mem_erase]
    exact hres

private def joinD₁Term {α β : Type u} [LinearOrder α] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (R : Type u) [CommRing R] :
    {p q n : ℕ} → p + q = n + 1 → AugmentedCell K p → AugmentedCell L q →
      AugmentedChain (K.join L) R n
  | 0, _, _, _, _, _ => 0
  | 1, q, n, hpq, _, b => Finsupp.single (joinCell (by omega : 0 + q = n) PUnit.unit b) (1 : R)
  | r' + 2, q, n, hpq, a', b =>
    ∑ i : Fin (r' + 2), (-1 : R) ^ (i : ℕ) •
      Finsupp.single (joinCell (by omega : r' + 1 + q = n) (a'.face i) b) (1 : R)

private def joinD₂Term {α β : Type u} [LinearOrder β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (R : Type u) [CommRing R] :
    {p q n : ℕ} → p + q = n + 1 → AugmentedCell K p → AugmentedCell L q →
      AugmentedChain (K.join L) R n
  | _, 0, _, _, _, _ => 0
  | p, 1, n, hpq, a, _ =>
    (-1 : R) ^ p • Finsupp.single (joinCell (by omega : p + 0 = n) a PUnit.unit) (1 : R)
  | p, s' + 2, n, hpq, a, b' =>
    ∑ j : Fin (s' + 2), (-1 : R) ^ (p + (j : ℕ)) •
      Finsupp.single (joinCell (by omega : p + (s' + 1) = n) a (b'.face j)) (1 : R)

private lemma joinChainInv_comm {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (R : Type u) [CommRing R]
    (n : ℕ) :
    joinChainInv K L R (n + 1) ≫
        (@augmentedOrderedSimplicialChainComplex (α ⊕ β) (sumLexLinearOrder α β)
          (K.join L) R _).d (n + 1) n =
      (HomologicalComplex.tensorObj (augmentedOrderedSimplicialChainComplex K R)
          (augmentedOrderedSimplicialChainComplex L R)).d (n + 1) n ≫
        joinChainInv K L R n := by
  let := sumLexLinearOrder α β
  let C_K := augmentedOrderedSimplicialChainComplex K R
  let C_L := augmentedOrderedSimplicialChainComplex L R
  let C_J := augmentedOrderedSimplicialChainComplex (K.join L) R
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  dsimp [ComplexShape.π] at hpq
  change HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
      (joinChainInv K L R (n + 1) ≫ C_J.d (n + 1) n) =
    HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
      ((HomologicalComplex.tensorObj C_K C_L).d (n + 1) n ≫ joinChainInv K L R n)
  refine tensor_finsupp_ext (A := AugmentedCell K p) (B := AugmentedCell L q) fun a b ↦ ?_
  have h_lhs :
      joinChainInv K L R (n + 1)
          (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq
            ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q))) =
        joinChainInvSummand R hpq (Finsupp.single a (1 : R) ⊗ₜ[R] Finsupp.single b (1 : R)) :=
    joinChainInv_ιTensorObj K L R hpq _ _
  have h_lhs' :
      (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
        joinChainInv K L R (n + 1) ≫ C_J.d (n + 1) n)
          ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q)) =
        augmentedChainBoundary (K.join L) R n
          (Finsupp.single (joinCell hpq a b) (1 : R)) := by
    change C_J.d (n + 1) n (joinChainInv K L R (n + 1)
      (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq
        ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q)))) = _
    rw [h_lhs, joinChainInvSummand_single_tmul_single, mul_one,
      augmentedOrderedSimplicialChainComplex_d]
    rfl
  change (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
      joinChainInv K L R (n + 1) ≫ C_J.d (n + 1) n)
        ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q)) =
    (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
      (HomologicalComplex.tensorObj C_K C_L).d (n + 1) n ≫ joinChainInv K L R n)
        ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q))
  rw [h_lhs']
  have h_rhs_split :
      (HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
        (HomologicalComplex.tensorObj C_K C_L).d (n + 1) n ≫ joinChainInv K L R n)
          ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q)) =
        joinChainInv K L R n
          ((HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
            HomologicalComplex.mapBifunctor.D₁ C_K C_L (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.down ℕ) (n + 1) n)
              ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q))) +
        joinChainInv K L R n
          ((HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
            HomologicalComplex.mapBifunctor.D₂ C_K C_L (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.down ℕ) (n + 1) n)
              ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R]
                (Finsupp.single b (1 : R) : C_L.X q))) := by
    rw [← Category.assoc, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      Preadditive.add_comp]
    rfl
  rw [h_rhs_split]
  have hD₁ :
      joinChainInv K L R n
          ((HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
            HomologicalComplex.mapBifunctor.D₁ C_K C_L
              (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.down ℕ) (n + 1) n)
              ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q))) =
        joinD₁Term R hpq a b := by
    cases p with
    | zero =>
      have hpq0 : q = n + 1 := by omega
      subst hpq0
      rw [ChainComplex.ιTensorObj_D₁_zero]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      rfl
    | succ r =>
      rw [ChainComplex.ιTensorObj_D₁_succ C_K C_L r q n hpq, ModuleCat.comp_apply]
      change joinChainInv K L R n
          (HomologicalComplex.ιTensorObj C_K C_L r q n (by omega)
            ((C_K.d (r + 1) r (Finsupp.single a (1 : R) : C_K.X (r + 1))) ⊗ₜ[R]
              (Finsupp.single b (1 : R) : C_L.X q))) = _
      have hd : (C_K.d (r + 1) r (Finsupp.single a (1 : R) : C_K.X (r + 1))) =
          ((augmentedChainBoundary K R r (Finsupp.single a (1 : R)) : AugmentedChain K R r) :
            C_K.X r) := by
        rw [augmentedOrderedSimplicialChainComplex_d]
        rfl
      rw [hd, joinChainInv_ιTensorObj]
      cases r with
      | zero =>
        rw [augmentedChainBoundary_zero, Finsupp.linearCombination_single, one_smul,
          joinChainInvSummand_single_tmul_single, mul_one]
        rfl
      | succ r' =>
        rw [augmentedChainBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single,
          TensorProduct.sum_tmul, map_sum]
        change (∑ i : Fin (r' + 2), joinChainInvSummand R (by omega : r' + 1 + q = n)
            (((-1 : R) ^ (i : ℕ) • Finsupp.single (a.face i) (1 : R)) ⊗ₜ[R]
              Finsupp.single b (1 : R))) =
          joinD₁Term R hpq a b
        dsimp only [joinD₁Term]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.smul_tmul', map_smul, joinChainInvSummand_single_tmul_single, mul_one]
  have hD₂ :
      joinChainInv K L R n
          ((HomologicalComplex.ιTensorObj C_K C_L p q (n + 1) hpq ≫
            HomologicalComplex.mapBifunctor.D₂ C_K C_L
              (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.down ℕ) (n + 1) n)
              ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R] (Finsupp.single b (1 : R) : C_L.X q))) =
        joinD₂Term R hpq a b := by
    cases q with
    | zero =>
      have hpq0 : p = n + 1 := by omega
      subst hpq0
      rw [ChainComplex.ιTensorObj_D₂_zero]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      rfl
    | succ s =>
      have hz : ∀ (k : ℤ)
          (f : (C_K.X p ⊗ C_L.X (s + 1) : ModuleCat.{u} R) ⟶
            (HomologicalComplex.tensorObj C_K C_L).X n)
          (v : (C_K.X p ⊗ C_L.X (s + 1) : ModuleCat.{u} R)),
          (k • f) v = k • f v := fun _ _ _ ↦ rfl
      rw [ChainComplex.ιTensorObj_D₂_succ C_K C_L p s n hpq, hz, map_zsmul, ModuleCat.comp_apply]
      change ((-1 : ℤ) ^ p) • joinChainInv K L R n
          (HomologicalComplex.ιTensorObj C_K C_L p s n (by omega)
            ((Finsupp.single a (1 : R) : C_K.X p) ⊗ₜ[R]
              (C_L.d (s + 1) s (Finsupp.single b (1 : R) : C_L.X (s + 1))))) = _
      have hd : (C_L.d (s + 1) s (Finsupp.single b (1 : R) : C_L.X (s + 1))) =
          ((augmentedChainBoundary L R s (Finsupp.single b (1 : R)) : AugmentedChain L R s) :
            C_L.X s) := by
        rw [augmentedOrderedSimplicialChainComplex_d]
        rfl
      rw [hd, joinChainInv_ιTensorObj]
      change (((-1 : ℤ) ^ p) •
          joinChainInvSummand R (by omega : p + s = n)
            (Finsupp.single a (1 : R) ⊗ₜ[R]
              (augmentedChainBoundary L R s (Finsupp.single b (1 : R))))) =
        joinD₂Term R hpq a b
      cases s with
      | zero =>
        rw [augmentedChainBoundary_zero, Finsupp.linearCombination_single, one_smul,
          joinChainInvSummand_single_tmul_single, mul_one, ← Int.cast_smul_eq_zsmul R]
        simp [joinD₂Term]
      | succ s' =>
        rw [augmentedChainBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single,
          TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
        dsimp only [joinD₂Term]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.tmul_smul, map_smul, joinChainInvSummand_single_tmul_single, mul_one,
          ← Int.cast_smul_eq_zsmul R, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          pow_add]
  rw [hD₁, hD₂]
  cases n with
  | zero =>
    rw [augmentedChainBoundary_zero, Finsupp.linearCombination_single, one_smul]
    have hcases : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (Finsupp.single PUnit.unit (1 : R) : AugmentedChain (K.join L) R 0) =
        joinD₁Term R hpq a b + joinD₂Term R hpq a b
      simp only [joinD₁Term, joinD₂Term, add_zero]
    · change (Finsupp.single PUnit.unit (1 : R) : AugmentedChain (K.join L) R 0) =
        joinD₁Term R hpq a b + joinD₂Term R hpq a b
      simp only [joinD₁Term, joinD₂Term, zero_add, pow_zero, one_smul]
  | succ m =>
    rw [augmentedChainBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single]
    let c := joinCell hpq a b
    have hsum : (∑ j : Fin (m + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) (1 : R)) =
        (∑ i : Fin p, (-1 : R) ^ (i : ℕ) •
          Finsupp.single (c.face ((i.castAdd q).cast hpq)) (1 : R)) +
        ∑ j : Fin q, (-1 : R) ^ (p + (j : ℕ)) •
          Finsupp.single (c.face ((j.natAdd p).cast hpq)) (1 : R) := by
      have hcast :
          (∑ j : Fin (m + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) (1 : R)) =
            ∑ j : Fin (p + q), (-1 : R) ^ (j : ℕ) •
              Finsupp.single (c.face (j.cast hpq)) (1 : R) :=
        Fintype.sum_equiv (finCongr hpq.symm) _ _ fun j ↦ rfl
      rw [hcast, Fin.sum_univ_add]
      rfl
    rw [hsum]
    congr 1
    · cases p with
      | zero => simp [joinD₁Term]
      | succ r =>
        cases r with
        | zero =>
          rw [Fin.sum_univ_one]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, joinD₁Term]
          congr 2
          exact joinCell_face_left hpq a b 0
        | succ r' =>
          dsimp only [joinD₁Term]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 3
          exact joinCell_face_left hpq a b i
    · cases q with
      | zero => simp [joinD₂Term]
      | succ s =>
        cases s with
        | zero =>
          rw [Fin.sum_univ_one]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, joinD₂Term]
          congr 2
          exact joinCell_face_right hpq a b 0
        | succ s' =>
          dsimp only [joinD₂Term]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 3
          exact joinCell_face_right hpq a b j

/-- Canonical isomorphism between the augmented ordered simplicial chain complex of the join
`K.join L` (under `sumLexLinearOrder α β`) and the tensor product of the augmented ordered
simplicial chain complexes of `K` and `L`. -/
def augmentedJoinChainIso {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (R : Type u) [CommRing R] :
    @augmentedOrderedSimplicialChainComplex (α ⊕ β) (sumLexLinearOrder α β) (K.join L) R _ ≅
      HomologicalComplex.tensorObj (augmentedOrderedSimplicialChainComplex K R)
        (augmentedOrderedSimplicialChainComplex L R) :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := joinChainInv K L R n
        inv := joinChainHom K L R n
        hom_inv_id := joinChainInv_comp_joinChainHom K L R n
        inv_hom_id := joinChainHom_comp_joinChainInv K L R n })
    fun i j hij ↦ by
      cases hij
      exact joinChainInv_comm K L R j).symm

end JoinChainIso

/-! ### 3. Reduced Künneth theorem and reduced Betti formulas for joins -/

section ReducedKunneth

/-- **Reduced Künneth isomorphism**: over any field `𝔽`, the homology of the augmented chain
complex of `K.join L` (with `sumLexLinearOrder α β`) is canonically isomorphic in each degree `n`
to the degree-`n` summand `⨁_{p + q = n} H_p(C̃(K; 𝔽)) ⊗ H_q(C̃(L; 𝔽))`. -/
def reducedKunnethHomologyIso {α β : Type u} [LinearOrder α] [LinearOrder β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type u) [Field 𝔽] (n : ℕ) :
    (@augmentedOrderedSimplicialChainComplex (α ⊕ β) (sumLexLinearOrder α β)
        (K.join L) 𝔽 _).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (augmentedOrderedSimplicialChainComplex K 𝔽).homology p)
        (fun q ↦ (augmentedOrderedSimplicialChainComplex L 𝔽).homology q) n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{u} 𝔽) (ComplexShape.down ℕ) n).mapIso
      (augmentedJoinChainIso K L 𝔽)).trans
    (asIso (HomologicalComplex.homologyKunneth
      (augmentedOrderedSimplicialChainComplex K 𝔽)
      (augmentedOrderedSimplicialChainComplex L 𝔽) n)).symm

private def gradedTensorEquivDirectSum {𝔽 : Type u} [Field 𝔽]
    (X Y : GradedObject ℕ (ModuleCat.{u} 𝔽)) (n : ℕ) :
    ((GradedObject.Monoidal.tensorObj (C := ModuleCat.{u} 𝔽) X Y n : ModuleCat.{u} 𝔽) :
      Type u) ≃ₗ[𝔽] ⨁ x : Finset.antidiagonal n, (X x.1.1 ⊗[𝔽] Y x.1.2) :=
  let M : Finset.antidiagonal n → ModuleCat.{u} 𝔽 := fun x ↦ X x.1.1 ⊗ Y x.1.2
  let f : GradedObject.Monoidal.tensorObj X Y n ⟶ ModuleCat.of 𝔽 (⨁ x, M x) :=
    GradedObject.Monoidal.tensorObjDesc fun p q hpq ↦
      ModuleCat.ofHom (DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u))
        ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩)
  let g : ModuleCat.of 𝔽 (⨁ x, M x) ⟶ GradedObject.Monoidal.tensorObj X Y n :=
    ModuleCat.ofHom (DirectSum.toModule 𝔽 (Finset.antidiagonal n)
        (GradedObject.Monoidal.tensorObj (C := ModuleCat.{u} 𝔽) X Y n) fun x ↦
      (GradedObject.Monoidal.ιTensorObj X Y x.1.1 x.1.2 n
        (Finset.mem_antidiagonal.mp x.2)).hom)
  let eCat : GradedObject.Monoidal.tensorObj X Y n ≅ ModuleCat.of 𝔽 (⨁ x, M x) :=
    { hom := f
      inv := g
      hom_inv_id := by
        refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
        erw [GradedObject.Monoidal.ι_tensorObjDesc_assoc]
        rw [Category.comp_id]
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
        have h1 : (ModuleCat.ofHom (DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u))
            ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩) ≫ g) z =
          g (DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u))
            ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ z) := rfl
        have h2 : g (DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u))
            ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ z) =
          GradedObject.Monoidal.ιTensorObj X Y p q n hpq z := DirectSum.toModule_lof _ _ _
        exact h1.trans h2
      inv_hom_id := by
        refine ModuleCat.hom_ext (DirectSum.linearMap_ext 𝔽 fun x ↦ LinearMap.ext fun z ↦ ?_)
        have h2 : g (DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u)) x z) =
            GradedObject.Monoidal.ιTensorObj X Y x.1.1 x.1.2 n
              (Finset.mem_antidiagonal.mp x.2) z := DirectSum.toModule_lof _ _ _
        have h3 : f (GradedObject.Monoidal.ιTensorObj X Y x.1.1 x.1.2 n
            (Finset.mem_antidiagonal.mp x.2) z) =
            DirectSum.lof 𝔽 (Finset.antidiagonal n) (fun x ↦ (M x : Type u)) x z := by
          dsimp only [f]
          rw [← ModuleCat.comp_apply, GradedObject.Monoidal.ι_tensorObjDesc]
          rfl
        exact (congrArg f h2).trans h3 }
  eCat.toLinearEquiv

private lemma finite_augmentedCell {ι : Type u} [Finite ι]
    (K : AbstractSimplicialComplex ι) : (p : ℕ) → Finite (AugmentedCell K p)
  | 0 => inferInstanceAs (Finite PUnit)
  | _ + 1 =>
    Finite.of_injective (fun c ↦ c.1.1) fun _ _ h ↦ RealizationCell.ext h

private lemma finite_augmentedHomology {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type u) [Field 𝔽] (p : ℕ) :
    Module.Finite 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).homology p) := by
  let := finite_augmentedCell K p
  let := Fintype.ofFinite (AugmentedCell K p)
  have hchain : Module.Finite 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).X p) := by
    rw [augmentedOrderedSimplicialChainComplex_X K]
    exact Module.Finite.equiv (Finsupp.linearEquivFunOnFinite 𝔽 𝔽 (AugmentedCell K p)).symm
  have hnoeth_chain : IsNoetherian 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).X p) :=
    isNoetherian_of_isNoetherianRing_of_finite 𝔽 _
  let := hnoeth_chain
  have hnoeth : IsNoetherian 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).cycles p) :=
    isNoetherian_of_injective
      ((augmentedOrderedSimplicialChainComplex K 𝔽).iCycles p).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective
    ((augmentedOrderedSimplicialChainComplex K 𝔽).homologyπ p).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

private lemma reducedBettiNumber_join_eq_sum_same {α β : Type u} [LinearOrder α] [LinearOrder β]
    [Finite α] [Finite β] (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type u) [Field 𝔽] (d : ℕ) :
    @reducedBettiNumber (α ⊕ β) (sumLexLinearOrder α β) (K.join L) 𝔽 _ d =
      ∑ p ∈ Finset.antidiagonal (d + 1),
        Module.finrank 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).homology p.1) *
          Module.finrank 𝔽 ((augmentedOrderedSimplicialChainComplex L 𝔽).homology p.2) := by
  let := sumLexLinearOrder α β
  let C_K := augmentedOrderedSimplicialChainComplex K 𝔽
  let C_L := augmentedOrderedSimplicialChainComplex L 𝔽
  let e : (@ReducedSimplicialHomology (α ⊕ β) (sumLexLinearOrder α β) (K.join L) 𝔽 _ d) ≃ₗ[𝔽]
      ⨁ x : Finset.antidiagonal (d + 1), (C_K.homology x.1.1 ⊗[𝔽] C_L.homology x.1.2) :=
    (reducedKunnethHomologyIso K L 𝔽 (d + 1)).toLinearEquiv.trans
      (gradedTensorEquivDirectSum (fun p ↦ C_K.homology p) (fun q ↦ C_L.homology q) (d + 1))
  have hfin : ∀ x : Finset.antidiagonal (d + 1),
      Module.Finite 𝔽 (C_K.homology x.1.1 ⊗[𝔽] C_L.homology x.1.2) := fun x ↦ by
    let := finite_augmentedHomology K 𝔽 x.1.1
    let := finite_augmentedHomology L 𝔽 x.1.2
    infer_instance
  rw [@reducedBettiNumber_def (α ⊕ β) (sumLexLinearOrder α β) (K.join L) 𝔽 _ d,
    e.finrank_eq, Module.finrank_directSum]
  simp_rw [Module.finrank_tensorProduct]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.antidiagonal (d + 1)) fun p ↦
    Module.finrank 𝔽 (C_K.homology p.1) * Module.finrank 𝔽 (C_L.homology p.2)

private lemma finrank_augmentedHomology_zero_of_nonempty {ι : Type u} [LinearOrder ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽] :
    Module.finrank 𝔽 ((augmentedOrderedSimplicialChainComplex K 𝔽).homology 0) = 0 := by
  let C := augmentedOrderedSimplicialChainComplex K 𝔽
  have hsurj : Function.Surjective (C.d 1 0).hom := fun z ↦ by
    obtain ⟨v⟩ := ‹Nonempty ι›
    let c : K.RealizationCell 0 := RealizationCell.vertex K v
    let z' : AugmentedChain K 𝔽 0 := z
    refine ⟨Finsupp.single c (z' PUnit.unit), ?_⟩
    change augmentedChainBoundary K 𝔽 0 (Finsupp.single c (z' PUnit.unit)) = z'
    rw [augmentedChainBoundary_zero, Finsupp.linearCombination_single, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    exact Finsupp.ext fun p ↦ by cases p; exact Finsupp.single_eq_same
  have hepi_d : Epi (C.d 1 0) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hiso_i : IsIso (C.iCycles 0) :=
    (HomologicalComplex.iCyclesIso C 0 0 (by simp) (by simp)).isIso_hom
  have hepi_tc : Epi (C.toCycles 1 0) := by
    have hfac : C.toCycles 1 0 = C.d 1 0 ≫ inv (C.iCycles 0) := by
      rw [IsIso.eq_comp_inv, HomologicalComplex.toCycles_i]
    rw [hfac]
    infer_instance
  have hpi_zero : C.homologyπ 0 = 0 := by
    rw [← cancel_epi (C.toCycles 1 0), HomologicalComplex.toCycles_comp_homologyπ,
      CategoryTheory.Limits.comp_zero]
  have hid : 𝟙 (C.homology 0) = 0 := by
    rw [← cancel_epi (C.homologyπ 0), hpi_zero, CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero]
  have hsub : Subsingleton (C.homology 0) :=
    ⟨fun x y ↦ by
      have hx : x = (𝟙 (C.homology 0)) x := rfl
      have hy : y = (𝟙 (C.homology 0)) y := rfl
      rw [hx, hy, hid]; rfl⟩
  exact Module.finrank_zero_of_subsingleton

private def uliftComplex' {ι : Type*} (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (ULift.{w} ι) where
  faces := {σ : Finset (ULift.{w} ι) | σ.map Equiv.ulift.toEmbedding ∈ K}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτne ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτne.map⟩
  singleton_mem v := by
    rw [Set.mem_ofPred_eq, Finset.map_singleton]
    exact K.singleton_mem v.down

private def uliftHomologyFinrank {ι : Type*}
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽] (p : ℕ) : ℕ :=
  Module.finrank (ULift.{u} 𝔽)
    ((@augmentedOrderedSimplicialChainComplex (ULift.{u} ι)
      (IsWellOrder.linearOrder WellOrderingRel)
      (uliftComplex'.{u} K) (ULift.{u} 𝔽) _).homology p)

private lemma orderFreeReducedBetti_join_ulift_sum {α : Type u} {β : Type w}
    [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type v) [Field 𝔽] (d : ℕ) :
    orderFreeReducedBetti (K.join L) 𝔽 d =
      ∑ p ∈ Finset.antidiagonal (d + 1),
        uliftHomologyFinrank.{max u v w} K 𝔽 p.1 *
          uliftHomologyFinrank.{max u v w} L 𝔽 p.2 := by
  let α' := ULift.{max u v w} α
  let β' := ULift.{max u v w} β
  let 𝔽' := ULift.{max u v w} 𝔽
  let K' : AbstractSimplicialComplex α' := uliftComplex' K
  let L' : AbstractSimplicialComplex β' := uliftComplex' L
  let ordα' : LinearOrder α' := IsWellOrder.linearOrder WellOrderingRel
  let ordβ' : LinearOrder β' := IsWellOrder.linearOrder WellOrderingRel
  let eJoin : α' ⊕ β' ≃ α ⊕ β := Equiv.sumCongr Equiv.ulift Equiv.ulift
  have heJoin : ∀ σ : Finset (α' ⊕ β'), σ.map eJoin.toEmbedding ∈ K.join L ↔ σ ∈ K'.join L' := by
    intro σ
    rw [mem_join_iff, mem_join_iff]
    have hLmap : (σ.map eJoin.toEmbedding).toLeft = σ.toLeft.map Equiv.ulift.toEmbedding := by
      ext x
      simp only [Finset.mem_toLeft, Finset.mem_map, Equiv.coe_toEmbedding, eJoin]
      exact ⟨fun ⟨y, hy, h⟩ ↦ match y, h with | Sum.inl u, h => ⟨u, hy, Sum.inl.inj h⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨Sum.inl u, hu, congrArg Sum.inl h⟩⟩
    have hRmap : (σ.map eJoin.toEmbedding).toRight = σ.toRight.map Equiv.ulift.toEmbedding := by
      ext y
      simp only [Finset.mem_toRight, Finset.mem_map, Equiv.coe_toEmbedding, eJoin]
      exact ⟨fun ⟨x, hx, h⟩ ↦ match x, h with | Sum.inr v, h => ⟨v, hx, Sum.inr.inj h⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨Sum.inr v, hv, congrArg Sum.inr h⟩⟩
    simp only [Finset.map_nonempty, hLmap, hRmap, Finset.map_eq_empty]
    rfl
  rw [← orderFreeReducedBetti_eq_of_equiv eJoin (fun σ ↦ heJoin σ) 𝔽 d,
    orderFreeReducedBetti_eq_of_ringEquiv (K'.join L') ULift.ringEquiv.symm d]
  let := @sumLexLinearOrder α' β' ordα' ordβ'
  rw [orderFreeReducedBetti_eq_reducedBettiNumber]
  exact @reducedBettiNumber_join_eq_sum_same α' β' ordα' ordβ' _ _ K' L' 𝔽' _ d

private lemma uliftHomologyFinrank_zero {ι : Type*} [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽] :
    uliftHomologyFinrank.{u} K 𝔽 0 = 0 := by
  dsimp only [uliftHomologyFinrank]
  exact @finrank_augmentedHomology_zero_of_nonempty (ULift.{u} ι)
    (IsWellOrder.linearOrder WellOrderingRel) ⟨⟨Classical.arbitrary ι⟩⟩
    (uliftComplex'.{u} K) (ULift.{u} 𝔽) _

private lemma uliftHomologyFinrank_succ {ι : Type*}
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽] (a : ℕ) :
    uliftHomologyFinrank.{u} K 𝔽 (a + 1) = orderFreeReducedBetti K 𝔽 a := by
  let ord' : LinearOrder (ULift.{u} ι) := IsWellOrder.linearOrder WellOrderingRel
  have h1 : uliftHomologyFinrank.{u} K 𝔽 (a + 1) =
      @reducedBettiNumber (ULift.{u} ι) ord' (uliftComplex'.{u} K)
        (ULift.{u} 𝔽) _ a :=
    @reducedBettiNumber_def (ULift.{u} ι) ord' (uliftComplex'.{u} K)
      (ULift.{u} 𝔽) _ a
  rw [h1, ← @orderFreeReducedBetti_eq_reducedBettiNumber (ULift.{u} ι) ord',
    orderFreeReducedBetti_eq_of_ringEquiv _ ULift.ringEquiv a,
    orderFreeReducedBetti_eq_of_equiv (K := uliftComplex' K) (L := K)
      Equiv.ulift (fun _ ↦ Iff.rfl) 𝔽 a]

/-- **Join Betti positivity**: if `0 < K.orderFreeReducedBetti 𝔽 d₁` and
`0 < L.orderFreeReducedBetti 𝔽 d₂`, then
`0 < (K.join L).orderFreeReducedBetti 𝔽 (d₁ + d₂ + 1)`. -/
theorem orderFreeReducedBetti_join_pos {α : Type u} {β : Type w} [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type v) [Field 𝔽] {d₁ d₂ : ℕ}
    (h₁ : 0 < orderFreeReducedBetti K 𝔽 d₁) (h₂ : 0 < orderFreeReducedBetti L 𝔽 d₂) :
    0 < orderFreeReducedBetti (K.join L) 𝔽 (d₁ + d₂ + 1) := by
  rw [orderFreeReducedBetti_join_ulift_sum]
  have hmem : (d₁ + 1, d₂ + 1) ∈ Finset.antidiagonal (d₁ + d₂ + 1 + 1) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦
      uliftHomologyFinrank.{max u v w} K 𝔽 p.1 * uliftHomologyFinrank.{max u v w} L 𝔽 p.2)
    (fun _ _ ↦ Nat.zero_le _) hmem
  rw [uliftHomologyFinrank_succ.{max u v w}, uliftHomologyFinrank_succ.{max u v w}] at hle
  exact lt_of_lt_of_le (Nat.mul_pos h₁ h₂) hle

/-- For nonempty finite complexes `K` and `L`, the `0`-th order-free reduced Betti number of
`K.join L` vanishes over any field `𝔽`. -/
theorem orderFreeReducedBetti_join_zero {α : Type u} {β : Type w}
    [Nonempty α] [Nonempty β] [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type v) [Field 𝔽] :
    orderFreeReducedBetti (K.join L) 𝔽 0 = 0 := by
  rw [orderFreeReducedBetti_join_ulift_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases (by omega : p.1 = 0 ∨ p.2 = 0) with h | h
  · rw [h, uliftHomologyFinrank_zero, zero_mul]
  · rw [h, uliftHomologyFinrank_zero, mul_zero]

/-- **Exact reduced Künneth Betti formula**: for nonempty finite complexes `K` and `L`,
`\tilde{β}_{n + 1}(K * L; 𝔽) = ∑_{a + b = n} \tilde{β}_a(K; 𝔽) · \tilde{β}_b(L; 𝔽)`. -/
theorem orderFreeReducedBetti_join_succ_eq_sum {α : Type u} {β : Type w}
    [Nonempty α] [Nonempty β] [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (𝔽 : Type v) [Field 𝔽] (n : ℕ) :
    orderFreeReducedBetti (K.join L) 𝔽 (n + 1) =
      ∑ p ∈ Finset.antidiagonal n,
        orderFreeReducedBetti K 𝔽 p.1 * orderFreeReducedBetti L 𝔽 p.2 := by
  rw [orderFreeReducedBetti_join_ulift_sum]
  have hsub_zero : n + 1 + 1 - (n + 1 + 1) = 0 := by omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      uliftHomologyFinrank.{max u v w} K 𝔽 a * uliftHomologyFinrank.{max u v w} L 𝔽 b),
    Finset.sum_range_succ', Finset.sum_range_succ, hsub_zero,
    uliftHomologyFinrank_zero.{max u v w}, uliftHomologyFinrank_zero.{max u v w},
    zero_mul, mul_zero, add_zero, add_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ orderFreeReducedBetti K 𝔽 a * orderFreeReducedBetti L 𝔽 b)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  have hsub : n + 1 + 1 - (a + 1) = (n - a) + 1 := by omega
  rw [hsub, uliftHomologyFinrank_succ.{max u v w}, uliftHomologyFinrank_succ.{max u v w}]

end ReducedKunneth

/-! ### 4. Iterated joins and graph disjoint unions -/

section IteratedJoin

private lemma mem_preimage_sigma_mk {I : Type*} {V : I → Type*}
    (ω : Finset (Σ s, V s)) (s : I) (v : V s)
    (h : Set.InjOn (Sigma.mk s) (Sigma.mk s ⁻¹' (ω : Set (Σ t, V t)))) :
    v ∈ ω.preimage (Sigma.mk s) h ↔ ⟨s, v⟩ ∈ ω :=
  Finset.mem_preimage

/-- The iterated simplicial join `*_{s ∈ I} K_s` on the disjoint union `Σ s, V s`, whose faces
are the nonempty finite subsets `ω` such that for every `s`, the slice of `ω` over `s` is either
empty or a face of `K s`. -/
def iteratedJoin {I : Type*} {V : I → Type*}
    (K : ∀ s, AbstractSimplicialComplex (V s)) :
    AbstractSimplicialComplex (Σ s, V s) where
  faces := {ω : Finset (Σ s, V s) | ω.Nonempty ∧
    ∀ s : I,
      let σ := ω.preimage (Sigma.mk s) fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
      σ = ∅ ∨ σ ∈ K s}
  isRelLowerSet_faces := by
    rintro ω ⟨hω, hslice⟩
    refine ⟨hω, fun τ hτω hτ ↦ ⟨hτ, fun s ↦ ?_⟩⟩
    have hsub :
        τ.preimage (Sigma.mk s) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) ⊆
          ω.preimage (Sigma.mk s) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) :=
      fun x hx ↦ (mem_preimage_sigma_mk _ _ _ _).mpr
        (hτω ((mem_preimage_sigma_mk _ _ _ _).mp hx))
    rcases hslice s with hemp | hmem
    · exact Or.inl (Finset.subset_empty.mp (hemp ▸ hsub))
    · by_cases hne : (τ.preimage (Sigma.mk s)
          fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2).Nonempty
      · exact Or.inr ((K s).isRelLowerSet_faces.mem_of_le hmem hsub hne)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, fun s ↦ ?_⟩
    by_cases hs : v.1 = s
    · right
      have hpre : ({v} : Finset (Σ s, V s)).preimage (Sigma.mk s)
            (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) = {hs ▸ v.2} := by
        ext x
        erw [Finset.mem_preimage]
        rw [Finset.mem_singleton, Finset.mem_singleton]
        rcases v with ⟨t, w⟩
        dsimp at hs
        subst hs
        constructor
        · intro h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        · rintro rfl
          rfl
      rw [hpre]
      exact (K s).singleton_mem _
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      erw [Finset.mem_preimage] at hx
      rw [Finset.mem_singleton] at hx
      exact hs (congrArg Sigma.fst hx).symm

/-- Membership in `PaperLib.AbstractSimplicialComplex.iteratedJoin K`. -/
@[grind =]
theorem mem_iteratedJoin_iff {I : Type*} {V : I → Type*}
    {K : ∀ s, _root_.AbstractSimplicialComplex (V s)} {ω : Finset (Σ s, V s)} :
    ω ∈ iteratedJoin K ↔ ω.Nonempty ∧
      ∀ s : I,
        let σ := ω.preimage (Sigma.mk s) fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
        σ = ∅ ∨ σ ∈ K s :=
  Iff.rfl

/-- **Iterated join Betti positivity**: for a nonempty finite family of finite abstract simplicial
complexes `K s` each with positive reduced Betti number in degree `d s`, the iterated join has
positive reduced Betti number over any field `𝔽` in degree `∑ s, d s + Fintype.card I - 1`. -/
theorem orderFreeReducedBetti_iteratedJoin_pos {I : Type u} [Fintype I] [Nonempty I]
    {V : I → Type w} [∀ s, Finite (V s)]
    (K : ∀ s, _root_.AbstractSimplicialComplex (V s))
    (𝔽 : Type v) [Field 𝔽] (d : I → ℕ)
    (h : ∀ s, 0 < orderFreeReducedBetti (K s) 𝔽 (d s)) :
    0 < orderFreeReducedBetti (iteratedJoin K) 𝔽 (∑ s, d s + Fintype.card I - 1) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card I = m + 1 :=
    ⟨Fintype.card I - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  induction m generalizing I with
  | zero =>
    have hcard1 : Fintype.card I = 1 := hm
    obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    have huniv : Finset.univ = ({s₀} : Finset I) :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ s₀, fun s _ ↦ hs₀ s⟩
    rw [huniv, Finset.sum_singleton, hcard1, Nat.add_sub_cancel]
    let e : V s₀ ≃ Σ s, V s :=
      { toFun := fun v ↦ ⟨s₀, v⟩
        invFun := fun p ↦ (hs₀ p.1).symm ▸ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨s, v⟩ ↦ by
          have hs := hs₀ s
          subst hs
          rfl }
    have he : ∀ σ : Finset (V s₀), σ.map e.toEmbedding ∈ iteratedJoin K ↔ σ ∈ K s₀ := fun σ ↦ by
      have hpre : (σ.map e.toEmbedding).preimage (Sigma.mk s₀)
          (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) = σ := by
        ext v
        erw [Finset.mem_preimage]
        rw [Finset.mem_map]
        exact ⟨fun ⟨u, hu, hue⟩ ↦ (eq_of_heq (Sigma.mk.inj_iff.mp hue).2) ▸ hu,
          fun hv ↦ ⟨v, hv, rfl⟩⟩
      rw [mem_iteratedJoin_iff, Finset.map_nonempty]
      constructor
      · rintro ⟨hσne, hslice⟩
        rcases hslice s₀ with hemp | hmem
        · exact absurd (hpre ▸ hemp) hσne.ne_empty
        · rwa [hpre] at hmem
      · intro hσ
        refine ⟨(K s₀).isRelLowerSet_faces hσ |>.1, fun s ↦ ?_⟩
        have hs := hs₀ s
        subst hs
        right
        rwa [hpre]
    rw [← orderFreeReducedBetti_eq_of_equiv e he 𝔽 (d s₀)]
    exact h s₀
  | succ m ih =>
    obtain ⟨s₀⟩ := ‹Nonempty I›
    let I' := {s : I // s ≠ s₀}
    have hcardI' : Fintype.card I' = m + 1 := by
      have hcard := Fintype.card_subtype_compl (fun s : I ↦ s = s₀)
      rw [Fintype.card_subtype_eq, hm] at hcard
      exact by simpa [I'] using hcard
    have hneI' : Nonempty I' := Fintype.card_pos_iff.mp (by omega)
    let K' : ∀ s : I', _root_.AbstractSimplicialComplex (V s.1) := fun s ↦ K s.1
    have ih' := ih K' (fun s ↦ d s.1) (fun s ↦ h s.1) hcardI'
    let e : (Σ s : I', V s.1) ⊕ V s₀ ≃ Σ s, V s :=
      { toFun := Sum.elim (fun p ↦ ⟨p.1.1, p.2⟩) (fun v ↦ ⟨s₀, v⟩)
        invFun := fun p ↦ if hs : p.1 = s₀ then Sum.inr (hs ▸ p.2) else Sum.inl ⟨⟨p.1, hs⟩, p.2⟩
        left_inv := by
          rintro (⟨⟨s, hs⟩, v⟩ | v)
          · simp [hs]
          · simp
        right_inv := by
          rintro ⟨s, v⟩
          by_cases hs : s = s₀
          · subst hs; simp
          · simp [hs] }
    have he : ∀ σ : Finset ((Σ s : I', V s.1) ⊕ V s₀),
        σ.map e.toEmbedding ∈ iteratedJoin K ↔ σ ∈ (iteratedJoin K').join (K s₀) := by
      intro σ
      rw [mem_iteratedJoin_iff, _root_.AbstractSimplicialComplex.mem_join_iff, Finset.map_nonempty]
      refine and_congr_right fun _ ↦ ?_
      have hR : (σ.map e.toEmbedding).preimage (Sigma.mk s₀)
            (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) = σ.toRight := by
        ext v
        erw [Finset.mem_preimage]
        rw [Finset.mem_map, Finset.mem_toRight]
        constructor
        · rintro ⟨x, hx, hxe⟩
          rcases x with ⟨⟨s, hs⟩, u⟩ | u
          · exact absurd (congrArg Sigma.fst hxe) hs
          · have : u = v := eq_of_heq (Sigma.mk.inj_iff.mp hxe).2
            rwa [← this]
        · intro hv
          exact ⟨Sum.inr v, hv, rfl⟩
      have hL : ∀ s : I',
          (σ.map e.toEmbedding).preimage (Sigma.mk s.1)
              (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) =
            σ.toLeft.preimage (Sigma.mk s)
              (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) := by
        rintro ⟨s, hs⟩
        ext v
        erw [Finset.mem_preimage, Finset.mem_preimage]
        rw [Finset.mem_map, Finset.mem_toLeft]
        constructor
        · rintro ⟨x, hx, hxe⟩
          rcases x with ⟨⟨t, ht⟩, u⟩ | u
          · have hts : t = s := congrArg Sigma.fst hxe
            subst hts
            have huv : u = v := eq_of_heq (Sigma.mk.inj_iff.mp hxe).2
            subst huv
            exact hx
          · exact absurd (congrArg Sigma.fst hxe).symm hs
        · intro hv
          exact ⟨Sum.inl ⟨⟨s, hs⟩, v⟩, hv, rfl⟩
      constructor
      · intro hslice
        refine ⟨?_, ?_⟩
        · by_cases hne : σ.toLeft.Nonempty
          · right
            rw [mem_iteratedJoin_iff]
            refine ⟨hne, fun s ↦ ?_⟩
            rw [← hL s]
            exact hslice s.1
          · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
        · rw [← hR]
          exact hslice s₀
      · rintro ⟨hLmem, hRmem⟩ s
        by_cases hs : s = s₀
        · subst hs
          rwa [hR]
        · have hs' : (⟨s, hs⟩ : I').1 = s := rfl
          rw [← hs', hL ⟨s, hs⟩]
          rcases hLmem with hemp | hmem
          · left; simp [hemp]
          · exact (mem_iteratedJoin_iff.mp hmem).2 ⟨s, hs⟩
    have hsum : ∑ s : I, d s + Fintype.card I - 1 =
        (∑ s : I', d s.1 + Fintype.card I' - 1) + d s₀ + 1 := by
      have hsplit : ∑ s : I, d s = (∑ s : I', d s.1) + d s₀ := by
        rw [← Finset.sum_erase_add Finset.univ d (Finset.mem_univ s₀),
          Finset.sum_subtype (p := fun s ↦ s ≠ s₀) (Finset.univ.erase s₀)
            (fun _ ↦ by simp [Finset.mem_erase]) d]
      rw [hsplit, hcardI', hm]
      omega
    rw [hsum, ← orderFreeReducedBetti_eq_of_equiv e he 𝔽 _]
    exact orderFreeReducedBetti_join_pos (iteratedJoin K') (K s₀) 𝔽 ih' (h s₀)

end IteratedJoin

end PaperLib.AbstractSimplicialComplex

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Binary independence complex of a graph disjoint sum equals the simplicial join of the
independence complexes: `(G ⊕g H).indepComplex = G.indepComplex.join H.indepComplex`. -/
@[simp]
theorem indepComplex_sum_eq_join {V W : Type*}
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (G ⊕g H).indepComplex = G.indepComplex.join H.indepComplex := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_indepComplex_iff, _root_.AbstractSimplicialComplex.mem_join_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hind
    constructor
    · by_cases hne : ω.toLeft.Nonempty
      · right
        refine mem_indepComplex_iff.mpr ⟨hne, fun u hu v hv hne' hadj ↦ ?_⟩
        rw [Finset.mem_coe, Finset.mem_toLeft] at hu hv
        exact hind hu hv (fun h ↦ hne' (Sum.inl.inj h)) (sum_adj_inl.mpr hadj)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    · by_cases hne : ω.toRight.Nonempty
      · right
        refine mem_indepComplex_iff.mpr ⟨hne, fun u hu v hv hne' hadj ↦ ?_⟩
        rw [Finset.mem_coe, Finset.mem_toRight] at hu hv
        exact hind hu hv (fun h ↦ hne' (Sum.inr.inj h)) (sum_adj_inr.mpr hadj)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  · rintro ⟨hL, hR⟩ x hx y hy hne hadj
    rcases x with u | u <;> rcases y with v | v
    · rcases hL with hemp | hmem
      · have hu : u ∈ ω.toLeft := Finset.mem_toLeft.mpr hx
        simp [hemp] at hu
      · exact (mem_indepComplex_iff.mp hmem).2 (Finset.mem_toLeft.mpr hx)
          (Finset.mem_toLeft.mpr hy) (fun h ↦ hne (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
    · exact not_adj_sum_inl_inr u v hadj
    · exact not_adj_sum_inl_inr v u hadj.symm
    · rcases hR with hemp | hmem
      · have hu : u ∈ ω.toRight := Finset.mem_toRight.mpr hx
        simp [hemp] at hu
      · exact (mem_indepComplex_iff.mp hmem).2 (Finset.mem_toRight.mpr hx)
          (Finset.mem_toRight.mpr hy) (fun h ↦ hne (congrArg Sum.inr h)) (sum_adj_inr.mp hadj)

/-- Independence complex of a graph disjoint union equals the iterated simplicial join
`(disjointUnion G).indepComplex = iteratedJoin (fun s ↦ (G s).indepComplex)`. -/
@[simp]
theorem indepComplex_disjointUnion_eq_iteratedJoin {I : Type*} {V : I → Type*}
    (G : ∀ s, _root_.SimpleGraph (V s)) :
    (disjointUnion G).indepComplex =
      PaperLib.AbstractSimplicialComplex.iteratedJoin (fun s ↦ (G s).indepComplex) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_indepComplex_iff, PaperLib.AbstractSimplicialComplex.mem_iteratedJoin_iff]
  refine and_congr_right fun _ ↦ ⟨fun hind s ↦ ?_, ?_⟩
  · by_cases hne : (ω.preimage (Sigma.mk s)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)).Nonempty
    · refine Or.inr (mem_indepComplex_iff.mpr ⟨hne, fun a ha b hb hab hadj ↦ ?_⟩)
      rw [Finset.mem_coe] at ha hb
      erw [Finset.mem_preimage] at ha hb
      exact hind ha hb (fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        ((disjointUnion_adj_mk_mk G s a b).mpr hadj)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  · rintro hslice ⟨s, a⟩ ha ⟨t, b⟩ hb hne ⟨hst, hadj⟩
    dsimp at hst hadj
    subst hst
    rcases hslice s with hemp | hmem
    · have ha' : a ∈ ω.preimage (Sigma.mk s)
          (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) := by
        erw [Finset.mem_preimage]; exact ha
      simp [hemp] at ha'
    · refine (mem_indepComplex_iff.mp hmem).2 ?_ ?_ (fun h ↦ hne (congrArg (Sigma.mk s) h)) hadj
      · rw [Finset.mem_coe]; erw [Finset.mem_preimage]; exact ha
      · rw [Finset.mem_coe]; erw [Finset.mem_preimage]; exact hb

end PaperLib.SimpleGraph

namespace PaperLib.AbstractSimplicialComplex

/-- Positivity of reduced Betti numbers for the independence complex of an arbitrary finite
disjoint union of finite simple graphs. -/
theorem orderFreeReducedBetti_indepComplex_disjointUnion_pos
    {I : Type u} [Fintype I] [Nonempty I] {V : I → Type w} [∀ s, Finite (V s)]
    (G : ∀ s, _root_.SimpleGraph (V s)) (𝔽 : Type v) [Field 𝔽] (d : I → ℕ)
    (h : ∀ s, 0 < orderFreeReducedBetti (G s).indepComplex 𝔽 (d s)) :
    0 < orderFreeReducedBetti (_root_.SimpleGraph.disjointUnion G).indepComplex 𝔽
      (∑ s, d s + Fintype.card I - 1) := by
  rw [PaperLib.SimpleGraph.indepComplex_disjointUnion_eq_iteratedJoin]
  exact orderFreeReducedBetti_iteratedJoin_pos _ 𝔽 d h

/-- Binary positivity of reduced Betti numbers for the independence complex of a graph disjoint
sum `G ⊕g H`. -/
theorem orderFreeReducedBetti_indepComplex_sum_pos
    {V : Type u} {W : Type w} [Finite V] [Finite W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) (𝔽 : Type v) [Field 𝔽] {d₁ d₂ : ℕ}
    (h₁ : 0 < orderFreeReducedBetti G.indepComplex 𝔽 d₁)
    (h₂ : 0 < orderFreeReducedBetti H.indepComplex 𝔽 d₂) :
    0 < orderFreeReducedBetti (G ⊕g H).indepComplex 𝔽 (d₁ + d₂ + 1) := by
  rw [PaperLib.SimpleGraph.indepComplex_sum_eq_join]
  exact orderFreeReducedBetti_join_pos _ _ 𝔽 h₁ h₂

end PaperLib.AbstractSimplicialComplex

end
