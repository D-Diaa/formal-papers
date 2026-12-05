module

public import PaperLib.Topology.Order.LinearContinuum
public import PaperLib.Topology.Order.SuslinLine.Defs
public import Mathlib.Order.Sigma
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.Order.Hom.SigmaLex
import PaperLib.Topology.Cardinal.ProductSuslin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Set
import Mathlib.Order.Ideal
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Hausdorff $\eta_\alpha$-Sets, Colored Dense Shuffles, and Cantor--Suslin Characterizations

This module develops classical and set-theoretic structure theorems for dense linear orders,
saturated universal homogeneous chains, colored dense shuffles, and linearly ordered topological
spaces (LOTS) under standard Lean axioms:

1. **Hausdorff $\eta_\alpha$-sets** (`IsHausdorffEtaAlphaSet`): definition, unfolding APIs,
   order-isomorphism and order-dual invariance, $\aleph_\alpha \le \#L$, and the $\eta_0$
   characterization as nonempty dense linear orders without endpoints.
2. **Back-and-forth universality, uniqueness, and $\aleph_\alpha$-homogeneity**:
   `etaAlpha_embed_of_card_le`, `etaAlpha_partialIso_extend`,
   `etaAlpha_unique_universalHomogeneous`, and the $\eta_0$-specialization to $\mathbb{Q}$.
3. **Hausdorff's binary sequence space** (`HausdorffBinarySeq`): lexicographically ordered
   $\{0, 1\}^{\omega_\alpha}$-sequences with a last $1$, proving `IsHausdorffEtaAlphaSet` for
   regular $\aleph_\alpha$, the cardinal upper bound, and $\mathrm{HausdorffBinarySeq}\ 0 \simeq_o
   \mathbb{Q}$.
4. **Colored dense linear orders and Skolem--Cantor dense shuffles**: `IsColorDense`, the $2$-adic
   coloring `ratDenseColoring` of $\mathbb{Q}$, color-preserving uniqueness
   (`denseShuffle_coloredLinearOrder_cantor`), and shuffle invariance (`denseShuffle_sigmaLex_iso`).
5. **Cantor's characterization of $(\mathbb{R}, <)$**: `cantor_real_characterization`,
   `cantor_real_characterization_of_separableSpace`, and
   `cantor_real_characterization_of_isLinearContinuum`.
6. **Order-theoretic characterizations of real-embeddable LOTS and Suslin lines**:
   `suslinProperty_separable_countableJumps_iff_realEmbed`,
   `suslinProperty_separable_iff_realEmbed`, `separableSpace_iff_realEmbed_of_denselyOrdered`,
   `isSuslinLine_iff_isEmpty_realEmbed`, and sharpness witnesses on
   $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Fin}\ 2$ and $\mathbb{R}$.

## Main definitions

- `PaperLib.Order.LinearOrder.HausdorffDenseShuffle.IsHausdorffEtaAlphaSet`: Hausdorff
  $\eta_\alpha$-sets.
- `PaperLib.Order.LinearOrder.HausdorffDenseShuffle.HausdorffBinarySeq`: lexicographically ordered
  binary sequences $\omega_\alpha \to \mathrm{Fin}\ 2$ with a greatest coordinate equal to $1$.
- `PaperLib.Order.LinearOrder.HausdorffDenseShuffle.IsColorDense`, `twoAdicVal`,
  `ratDenseColoring`: color-dense linear orders and the $2$-adic coloring of $\mathbb{Q}$.

## Main results

- `etaAlpha_embed_of_card_le`, `etaAlpha_partialIso_extend`, `etaAlpha_unique_iso`,
  `etaAlpha_homogeneous`, `etaAlpha_unique_universalHomogeneous`: universality, uniqueness, and
  $\aleph_\alpha$-homogeneity of $\eta_\alpha$-sets of cardinality $\aleph_\alpha$.
- `isHausdorffEtaAlphaSet_hausdorffBinarySeq`, `card_hausdorffBinarySeq_le`,
  `card_hausdorffBinarySeq_eq_aleph`, `nonempty_hausdorffBinarySeq_zero_orderIso_rat`: existence
  and cardinality bounds via `HausdorffBinarySeq`.
- `isColorDense_ratDenseColoring`, `denseShuffle_coloredLinearOrder_cantor`,
  `denseShuffle_sigmaLex_iso`: Skolem--Cantor uniqueness and shuffle invariance of countable colored
  dense linear orders.
- `cantor_real_characterization`, `cantor_real_characterization_of_separableSpace`,
  `cantor_real_characterization_of_isLinearContinuum`: Cantor's characterization of
  $(\mathbb{R}, <)$.
- `suslinProperty_separable_countableJumps_iff_realEmbed`,
  `suslinProperty_separable_iff_realEmbed`, `separableSpace_iff_realEmbed_of_denselyOrdered`,
  `isSuslinLine_iff_isEmpty_realEmbed`: characterizations of real-embeddable LOTS and Suslin lines.

## References

- G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Math. Ann. **46** (1895),
  481--512, DOI `10.1007/bf02124929`.
- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. **65** (1908),
  435--505, DOI `10.1007/bf01451165`.
- M. Souslin, *Problèmes*, Fund. Math. **1** (1920), 223--224, DOI `10.4064/fm-1-1-223-224`.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics **98**, Academic Press, New
  York, 1982, DOI `10.1016/s0079-8169(08)x6040-4`.
- R. Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics **118**,
  North-Holland, Amsterdam, 1986.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  DOI `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
-/

public section

open Filter Set Topology TopologicalSpace Cardinal Ordinal OrderDual
open scoped Ordinal

namespace PaperLib.Order.LinearOrder.HausdorffDenseShuffle

universe u v w

/-! ### 1. Hausdorff $\eta_\alpha$-Sets and Basic Invariance -/

section EtaAlphaDef

/-- A linear order $L$ is a *Hausdorff $\eta_\alpha$-set* if any two subsets $A, B \subseteq L$
with $\#A < \aleph_\alpha$, $\#B < \aleph_\alpha$, and $a < b$ for all $a \in A$, $b \in B$ admit
an element $z \in L$ strictly between $A$ and $B$. -/
@[expose]
def IsHausdorffEtaAlphaSet (α : Ordinal.{u}) (L : Type u) [LinearOrder L] : Prop :=
  ∀ A B : Set L, #A < Cardinal.aleph α → #B < Cardinal.aleph α →
    (∀ a ∈ A, ∀ b ∈ B, a < b) → ∃ z : L, (∀ a ∈ A, a < z) ∧ (∀ b ∈ B, z < b)

/-- Definitional expansion of `IsHausdorffEtaAlphaSet`. -/
theorem isHausdorffEtaAlphaSet_def (α : Ordinal.{u}) (L : Type u) [LinearOrder L] :
    IsHausdorffEtaAlphaSet α L =
      (∀ A B : Set L, #A < Cardinal.aleph α → #B < Cardinal.aleph α →
        (∀ a ∈ A, ∀ b ∈ B, a < b) → ∃ z : L, (∀ a ∈ A, a < z) ∧ (∀ b ∈ B, z < b)) := rfl

/-- Characterization of `IsHausdorffEtaAlphaSet`. -/
theorem isHausdorffEtaAlphaSet_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L] :
    IsHausdorffEtaAlphaSet α L ↔
      ∀ A B : Set L, #A < Cardinal.aleph α → #B < Cardinal.aleph α →
        (∀ a ∈ A, ∀ b ∈ B, a < b) → ∃ z : L, (∀ a ∈ A, a < z) ∧ (∀ b ∈ B, z < b) := Iff.rfl

/-- Separation witness extracted from `IsHausdorffEtaAlphaSet`. -/
theorem IsHausdorffEtaAlphaSet.exists_between {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) {A B : Set L}
    (hA : #A < Cardinal.aleph α) (hB : #B < Cardinal.aleph α)
    (hab : ∀ a ∈ A, ∀ b ∈ B, a < b) : ∃ z : L, (∀ a ∈ A, a < z) ∧ (∀ b ∈ B, z < b) :=
  h A B hA hB hab

private lemma card_empty_lt_aleph {α : Ordinal.{u}} {L : Type u} :
    #(∅ : Set L) < Cardinal.aleph α := by
  rw [Cardinal.mk_eq_zero]
  exact lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_aleph α)

private lemma card_singleton_lt_aleph {α : Ordinal.{u}} {L : Type u} (x : L) :
    #({x} : Set L) < Cardinal.aleph α := by
  rw [Cardinal.mk_singleton]
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_aleph α)

/-- Every $\eta_\alpha$-set is nonempty. -/
theorem IsHausdorffEtaAlphaSet.nonempty {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : Nonempty L :=
  let ⟨z, _⟩ := h ∅ ∅ card_empty_lt_aleph card_empty_lt_aleph fun _ ha ↦ False.elim ha
  ⟨z⟩

/-- Every $\eta_\alpha$-set is densely ordered. -/
theorem IsHausdorffEtaAlphaSet.denselyOrdered {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : DenselyOrdered L := ⟨fun a b hab ↦ by
  obtain ⟨z, haz, hzb⟩ := h {a} {b} (card_singleton_lt_aleph a) (card_singleton_lt_aleph b)
    fun _ ha _ hb ↦ by rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact hab
  exact ⟨z, haz a rfl, hzb b rfl⟩⟩

/-- Every $\eta_\alpha$-set has no minimum element. -/
theorem IsHausdorffEtaAlphaSet.noMinOrder {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : NoMinOrder L := ⟨fun b ↦ by
  obtain ⟨z, -, hzb⟩ := h ∅ {b} card_empty_lt_aleph (card_singleton_lt_aleph b)
    fun _ ha ↦ False.elim ha
  exact ⟨z, hzb b rfl⟩⟩

/-- Every $\eta_\alpha$-set has no maximum element. -/
theorem IsHausdorffEtaAlphaSet.noMaxOrder {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : NoMaxOrder L := ⟨fun a ↦ by
  obtain ⟨z, haz, -⟩ := h {a} ∅ (card_singleton_lt_aleph a) card_empty_lt_aleph
    fun _ _ _ hb ↦ False.elim hb
  exact ⟨z, haz a rfl⟩⟩

/-- Transport of `IsHausdorffEtaAlphaSet` along an order isomorphism. -/
theorem IsHausdorffEtaAlphaSet.of_orderIso {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (h : IsHausdorffEtaAlphaSet α L₁) (e : L₁ ≃o L₂) :
    IsHausdorffEtaAlphaSet α L₂ := by
  intro A B hA hB hab
  obtain ⟨z, haz, hzb⟩ := h (e.symm '' A) (e.symm '' B)
    (Cardinal.mk_image_le.trans_lt hA) (Cardinal.mk_image_le.trans_lt hB) <| by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact e.symm.lt_iff_lt.mpr (hab a ha b hb)
  refine ⟨e z, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact e.symm_apply_lt.mp (haz (e.symm a) (Set.mem_image_of_mem _ ha))
  · exact e.lt_symm_apply.mp (hzb (e.symm b) (Set.mem_image_of_mem _ hb))

/-- Order-isomorphism invariance of `IsHausdorffEtaAlphaSet`. -/
theorem isHausdorffEtaAlphaSet_orderIso_iff {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsHausdorffEtaAlphaSet α L₁ ↔ IsHausdorffEtaAlphaSet α L₂ :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩

private lemma isHausdorffEtaAlphaSet_of_orderDual {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : IsHausdorffEtaAlphaSet α Lᵒᵈ := by
  intro A B hA hB hab
  obtain ⟨z, hbz, hza⟩ := h (OrderDual.ofDual '' B) (OrderDual.ofDual '' A)
    (Cardinal.mk_image_le.trans_lt hB) (Cardinal.mk_image_le.trans_lt hA) <| by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact hab a ha b hb
  refine ⟨OrderDual.toDual z, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact hza (OrderDual.ofDual a) (Set.mem_image_of_mem _ ha)
  · exact hbz (OrderDual.ofDual b) (Set.mem_image_of_mem _ hb)

/-- Order-dual invariance of `IsHausdorffEtaAlphaSet`. -/
@[simp]
theorem isHausdorffEtaAlphaSet_orderDual_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L] :
    IsHausdorffEtaAlphaSet α Lᵒᵈ ↔ IsHausdorffEtaAlphaSet α L :=
  ⟨fun h ↦ isHausdorffEtaAlphaSet_of_orderDual (L := Lᵒᵈ) h, isHausdorffEtaAlphaSet_of_orderDual⟩

/-- Every $\eta_\alpha$-set has cardinality at least $\aleph_\alpha$. -/
theorem aleph_le_card_of_isHausdorffEtaAlphaSet {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffEtaAlphaSet α L) : Cardinal.aleph α ≤ #L := by
  by_contra! hlt
  have hU : #(Set.univ : Set L) < Cardinal.aleph α := by simpa using hlt
  obtain ⟨z, haz, -⟩ := h Set.univ ∅ hU card_empty_lt_aleph fun _ _ _ hb ↦ False.elim hb
  exact lt_irrefl z (haz z trivial)

/-- A linear order is a Hausdorff $\eta_0$-set if and only if it is nonempty, densely ordered,
and has neither a minimum nor a maximum element. -/
theorem isHausdorffEtaAlphaSet_zero_iff {L : Type u} [LinearOrder L] :
    IsHausdorffEtaAlphaSet 0 L ↔ DenselyOrdered L ∧ NoMinOrder L ∧ NoMaxOrder L ∧ Nonempty L := by
  refine ⟨fun h ↦ ⟨h.denselyOrdered, h.noMinOrder, h.noMaxOrder, h.nonempty⟩, ?_⟩
  rintro ⟨hd, hmin, hmax, hne⟩ A B hA hB hab
  rw [Cardinal.aleph_zero, Cardinal.lt_aleph0_iff_set_finite] at hA hB
  obtain ⟨z, hAz, hzB⟩ := Order.exists_between_finsets hA.toFinset hB.toFinset fun x hx y hy ↦
    hab x (hA.mem_toFinset.mp hx) y (hB.mem_toFinset.mp hy)
  exact ⟨z, fun a ha ↦ hAz a (hA.mem_toFinset.mpr ha), fun b hb ↦ hzB b (hB.mem_toFinset.mpr hb)⟩

/-- $\mathbb{Q}$ is an $\eta_0$-set. -/
theorem isHausdorffEtaAlphaSet_rat : IsHausdorffEtaAlphaSet 0 ℚ :=
  isHausdorffEtaAlphaSet_zero_iff.mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- $\mathbb{R}$ is an $\eta_0$-set. -/
theorem isHausdorffEtaAlphaSet_real : IsHausdorffEtaAlphaSet 0 ℝ :=
  isHausdorffEtaAlphaSet_zero_iff.mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- For every $\alpha \ge 1$, $\mathbb{R}$ is not an $\eta_\alpha$-set because $\mathbb{N}$
is unbounded above in $\mathbb{R}$ while $\#\mathbb{N} = \aleph_0 < \aleph_\alpha$. -/
theorem not_isHausdorffEtaAlphaSet_of_one_le_real {α : Ordinal.{0}} (hα : 1 ≤ α) :
    ¬ IsHausdorffEtaAlphaSet α ℝ := by
  intro h
  have hA : #(Set.range ((↑) : ℕ → ℝ)) < Cardinal.aleph α := by
    refine (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans_lt ?_
    rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
    exact lt_of_lt_of_le zero_lt_one hα
  obtain ⟨z, hz, -⟩ := h (Set.range ((↑) : ℕ → ℝ)) ∅ hA card_empty_lt_aleph
    fun _ _ _ hb ↦ False.elim hb
  obtain ⟨n, hn⟩ := exists_nat_gt z
  exact hn.not_gt (hz (n : ℝ) ⟨n, rfl⟩)

/-- $\mathbb{R}$ is not an $\eta_1$-set. -/
theorem not_isHausdorffEtaAlphaSet_one_real : ¬ IsHausdorffEtaAlphaSet 1 ℝ :=
  not_isHausdorffEtaAlphaSet_of_one_le_real le_rfl

end EtaAlphaDef

/-! ### 2. Back-and-Forth Universality, Uniqueness, and $\aleph_\alpha$-Homogeneity -/

section BackAndForth

/-- Hausdorff back-and-forth universality: every linear order $M$ with $\#M \le \aleph_\alpha$
admits an order embedding into any $\eta_\alpha$-set $L$. -/
theorem etaAlpha_embed_of_card_le {α : Ordinal.{u}} {M L : Type u}
    [LinearOrder M] [LinearOrder L]
    (hL : IsHausdorffEtaAlphaSet α L) (hM : #M ≤ Cardinal.aleph α) :
    Nonempty (M ↪o L) := by
  classical
  let κ : Cardinal.{u} := #M
  have hcard : #κ.ord.ToType = #M := Cardinal.mk_ord_toType κ
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hIio : ∀ i : κ.ord.ToType, #(Set.Iio i) < Cardinal.aleph α := fun i ↦
    ((Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      hcard).trans_le hM
  let : Nonempty L := hL.nonempty
  let stepSet (i : κ.ord.ToType) (prev : ∀ j < i, L) (p : M → M → Prop) : Set L :=
    (fun j : Set.Iio i ↦ prev j.1 j.2) '' {j : Set.Iio i | p (e j.1) (e i)}
  have hstepCard : ∀ i prev p, #(stepSet i prev p) < Cardinal.aleph α := fun i prev p ↦
    (Cardinal.mk_image_le.trans (Cardinal.mk_subtype_le _)).trans_lt (hIio i)
  let recFun : (i : κ.ord.ToType) → (∀ j < i, L) → L := fun i prev ↦
    if hpres : ∀ j₁ (h₁ : j₁ < i) j₂ (h₂ : j₂ < i), e j₁ < e j₂ → prev j₁ h₁ < prev j₂ h₂ then
      Classical.choose <| hL.exists_between (hstepCard i prev (· < ·)) (hstepCard i prev (· > ·)) <|
        by
          rintro _ ⟨⟨j₁, hj₁⟩, hj₁lt, rfl⟩ _ ⟨⟨j₂, hj₂⟩, hj₂lt, rfl⟩
          exact hpres j₁ hj₁ j₂ hj₂ (lt_trans hj₁lt hj₂lt)
    else
      Classical.arbitrary L
  let g : κ.ord.ToType → L := WellFoundedLT.fix recFun
  have hg : ∀ i : κ.ord.ToType, ∀ j < i, (e j < e i → g j < g i) ∧ (e i < e j → g i < g j) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hpres : ∀ j₁ < i, ∀ j₂ < i,
          e j₁ < e j₂ → g j₁ < g j₂ := fun j₁ h₁ j₂ h₂ he ↦ by
        rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
        · exact (ih j₂ h₂ j₁ h12).1 he
        · exact absurd he (lt_irrefl _)
        · exact (ih j₁ h₁ j₂ h21).2 he
      have hab : ∀ a ∈ stepSet i (fun j _ ↦ g j) (· < ·),
          ∀ b ∈ stepSet i (fun j _ ↦ g j) (· > ·), a < b := by
        rintro _ ⟨⟨j₁, hj₁⟩, hj₁lt, rfl⟩ _ ⟨⟨j₂, hj₂⟩, hj₂lt, rfl⟩
        exact hpres j₁ hj₁ j₂ hj₂ (lt_trans hj₁lt hj₂lt)
      have hgi : g i = Classical.choose (hL.exists_between
          (hstepCard i (fun j _ ↦ g j) (· < ·)) (hstepCard i (fun j _ ↦ g j) (· > ·)) hab) := by
        dsimp only [g]; rw [WellFoundedLT.fix_eq recFun i]; dsimp only [recFun]
        split_ifs with h
        · rfl
        · exact absurd hpres h
      have hspec := Classical.choose_spec (hL.exists_between
        (hstepCard i (fun j _ ↦ g j) (· < ·)) (hstepCard i (fun j _ ↦ g j) (· > ·)) hab)
      rw [hgi]
      exact fun j hj ↦ ⟨fun hlt ↦ hspec.1 (g j) ⟨⟨j, hj⟩, hlt, rfl⟩,
        fun hlt ↦ hspec.2 (g j) ⟨⟨j, hj⟩, hlt, rfl⟩⟩
  refine ⟨OrderEmbedding.ofStrictMono (fun m ↦ g (e.symm m)) fun m₁ m₂ hm ↦ ?_⟩
  have he : e (e.symm m₁) < e (e.symm m₂) := by simpa using hm
  rcases lt_trichotomy (e.symm m₁) (e.symm m₂) with hlt | heq | hgt
  · exact (hg (e.symm m₂) (e.symm m₁) hlt).1 he
  · exact absurd (congrArg e heq) he.ne
  · exact (hg (e.symm m₁) (e.symm m₂) hgt).2 he

private def IsOrderCompat {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (P : Set (L₁ × L₂)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, cmp p.1 q.1 = cmp p.2 q.2

private lemma exists_across_left_of_etaAlpha {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (h₂ : IsHausdorffEtaAlphaSet α L₂)
    {P : Set (L₁ × L₂)} (hPcard : #P < Cardinal.aleph α) (hP : IsOrderCompat P)
    (a : L₁) : ∃ y : L₂, ∀ p ∈ P, cmp p.1 a = cmp p.2 y := by
  classical
  by_cases hmem : ∃ y : L₂, (a, y) ∈ P
  · obtain ⟨y, hy⟩ := hmem; exact ⟨y, fun p hp ↦ hP p hp (a, y) hy⟩
  let A : Set L₂ := Prod.snd '' {p ∈ P | p.1 < a}
  let B : Set L₂ := Prod.snd '' {p ∈ P | a < p.1}
  have hA : #A < Cardinal.aleph α :=
    (Cardinal.mk_image_le.trans
      (Cardinal.mk_le_mk_of_subset (s := {p ∈ P | p.1 < a}) (t := P) fun _ h ↦ h.1)).trans_lt hPcard
  have hB : #B < Cardinal.aleph α :=
    (Cardinal.mk_image_le.trans
      (Cardinal.mk_le_mk_of_subset (s := {p ∈ P | a < p.1}) (t := P) fun _ h ↦ h.1)).trans_lt hPcard
  have hab : ∀ u ∈ A, ∀ v ∈ B, u < v := by
    rintro _ ⟨p, ⟨hpP, hpa⟩, rfl⟩ _ ⟨q, ⟨hqP, haq⟩, rfl⟩
    exact (lt_iff_lt_of_cmp_eq_cmp (hP p hpP q hqP)).mp (lt_trans hpa haq)
  obtain ⟨y, hAy, hyB⟩ := h₂.exists_between hA hB hab
  refine ⟨y, fun p hp ↦ ?_⟩
  have hne : p.1 ≠ a := fun heq ↦ hmem ⟨p.2, heq ▸ hp⟩
  rcases lt_or_gt_of_ne hne with hpa | hap
  · rw [(cmp_eq_lt_iff _ _).mpr hpa, (cmp_eq_lt_iff _ _).mpr (hAy p.2 ⟨p, ⟨hp, hpa⟩, rfl⟩)]
  · rw [(cmp_eq_gt_iff _ _).mpr hap, (cmp_eq_gt_iff _ _).mpr (hyB p.2 ⟨p, ⟨hp, hap⟩, rfl⟩)]

private lemma exists_across_right_of_etaAlpha {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (h₁ : IsHausdorffEtaAlphaSet α L₁)
    {P : Set (L₁ × L₂)} (hPcard : #P < Cardinal.aleph α) (hP : IsOrderCompat P)
    (b : L₂) : ∃ x : L₁, ∀ p ∈ P, cmp p.1 x = cmp p.2 b := by
  let Q : Set (L₂ × L₁) := Prod.swap '' P
  have hQ : IsOrderCompat Q := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact (hP p hp q hq).symm
  obtain ⟨x, hx⟩ := exists_across_left_of_etaAlpha h₁ (Cardinal.mk_image_le.trans_lt hPcard) hQ b
  exact ⟨x, fun p hp ↦ (hx (Prod.swap p) (Set.mem_image_of_mem _ hp)).symm⟩

private lemma isOrderCompat_insert {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    {P : Set (L₁ × L₂)} (hP : IsOrderCompat P) {a : L₁} {b : L₂}
    (hab : ∀ p ∈ P, cmp p.1 a = cmp p.2 b) : IsOrderCompat (insert (a, b) P) := by
  rintro p (rfl | hp) q (rfl | hq)
  · simp
  · rw [cmp_eq_cmp_symm]; exact hab q hq
  · exact hab p hp
  · exact hP p hp q hq

/-- Partial-isomorphism extension for $\eta_\alpha$-sets of cardinality $\aleph_\alpha$:
any order isomorphism between subsets $S \subseteq L_1$ and $T \subseteq L_2$ of cardinality
strictly less than $\aleph_\alpha$ extends to a global order isomorphism $L_1 \simeq_o L_2$. -/
theorem etaAlpha_partialIso_extend {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂]
    (h₁ : IsHausdorffEtaAlphaSet α L₁) (h₂ : IsHausdorffEtaAlphaSet α L₂)
    (hc₁ : #L₁ = Cardinal.aleph α) (hc₂ : #L₂ = Cardinal.aleph α)
    {S : Set L₁} {T : Set L₂} (hS : #S < Cardinal.aleph α) (f₀ : ↥S ≃o ↥T) :
    ∃ e : L₁ ≃o L₂, ∀ x : ↥S, e x.1 = (f₀ x).1 := by
  classical
  let κ : Cardinal.{u} := Cardinal.aleph α
  let I : Type u := κ.ord.ToType
  have hI : #I = κ := Cardinal.mk_ord_toType κ
  obtain ⟨aEnum⟩ := Cardinal.eq.mp (hI.trans hc₁.symm)
  obtain ⟨bEnum⟩ := Cardinal.eq.mp (hI.trans hc₂.symm)
  let initP : Set (L₁ × L₂) := Set.range fun x : ↥S ↦ (x.1, (f₀ x).1)
  have hinitCard : #initP < κ := Cardinal.mk_range_le.trans_lt hS
  have hinitCompat : IsOrderCompat initP := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change cmp x.1 y.1 = cmp (f₀ x).1 (f₀ y).1
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [(cmp_eq_lt_iff _ _).mpr (Subtype.coe_lt_coe.mpr hlt),
        (cmp_eq_lt_iff _ _).mpr (Subtype.coe_lt_coe.mpr (f₀.strictMono hlt))]
    · simp
    · rw [(cmp_eq_gt_iff _ _).mpr (Subtype.coe_lt_coe.mpr hgt),
        (cmp_eq_gt_iff _ _).mpr (Subtype.coe_lt_coe.mpr (f₀.strictMono hgt))]
  let buildP : (i : I) → (∀ j < i, L₂ × L₁) → Set (L₁ × L₂) := fun i prev ↦
    initP ∪
      (Set.range fun j : Set.Iio i ↦ (aEnum j.1, (prev j.1 j.2).1)) ∪
      (Set.range fun j : Set.Iio i ↦ ((prev j.1 j.2).2, bEnum j.1))
  have hbuildCard : ∀ i prev, #(buildP i prev) < κ := fun i prev ↦ by
    have hIio : #(Set.Iio i) < κ := by
      simpa [hI] using Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    have hadd := fun {A B : Set (L₁ × L₂)} (hA : #A < κ) (hB : #B < κ) ↦
      (Cardinal.mk_union_le A B).trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph α) hA hB)
    exact hadd (hadd hinitCard (Cardinal.mk_range_le.trans_lt hIio))
      (Cardinal.mk_range_le.trans_lt hIio)
  have hinsertCard : ∀ {P : Set (L₁ × L₂)} {q}, #P < κ → #(↥(insert q P)) < κ := fun hP ↦
    Cardinal.mk_insert_le.trans_lt <| Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph α) hP
      (lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_aleph α))
  let : Nonempty L₁ := h₁.nonempty; let : Nonempty L₂ := h₂.nonempty
  let recFun : (i : I) → (∀ j < i, L₂ × L₁) → L₂ × L₁ := fun i prev ↦
    let P := buildP i prev
    if hP : IsOrderCompat P then
      let ex₁ := exists_across_left_of_etaAlpha h₂ (hbuildCard i prev) hP (aEnum i)
      (Classical.choose ex₁, Classical.choose (exists_across_right_of_etaAlpha h₁
        (hinsertCard (hbuildCard i prev)) (isOrderCompat_insert hP (Classical.choose_spec ex₁))
        (bEnum i)))
    else (Classical.arbitrary L₂, Classical.arbitrary L₁)
  let g : I → L₂ × L₁ := WellFoundedLT.fix recFun
  let P_step : I → Set (L₁ × L₂) := fun i ↦
    insert ((g i).2, bEnum i) (insert (aEnum i, (g i).1) (buildP i fun j _ ↦ g j))
  have hstepCompat : ∀ i : I, IsOrderCompat (P_step i) := fun i ↦ by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hP : IsOrderCompat (buildP i fun j _ ↦ g j) := by
        have hmem : ∀ {p}, p ∈ buildP i (fun j _ ↦ g j) → p ∈ initP ∨ ∃ j < i, p ∈ P_step j := by
          rintro p ((hp | ⟨⟨j, hj⟩, rfl⟩) | ⟨⟨j, hj⟩, rfl⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨j, hj, Or.inr (Or.inl rfl)⟩
          · exact Or.inr ⟨j, hj, Or.inl rfl⟩
        have hmono : ∀ {j₁ j₂ : I}, j₁ ≤ j₂ → P_step j₁ ⊆ P_step j₂ := fun {j₁ j₂} hle p hp ↦ by
          rcases lt_or_eq_of_le hle with hlt | rfl
          · rcases hp with rfl | rfl | (hp | ⟨⟨k, hk⟩, rfl⟩) | ⟨⟨k, hk⟩, rfl⟩
            · exact Or.inr (Or.inr (Or.inr ⟨⟨j₁, hlt⟩, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨j₁, hlt⟩, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inl (Or.inl hp)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨k, hk.trans hlt⟩, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr ⟨⟨k, hk.trans hlt⟩, rfl⟩))
          · exact hp
        intro p hp q hq
        rcases hmem hp with hp0 | ⟨j₁, hj₁, hpj₁⟩ <;> rcases hmem hq with hq0 | ⟨j₂, hj₂, hqj₂⟩
        · exact hinitCompat p hp0 q hq0
        · exact ih j₂ hj₂ p (Or.inr (Or.inr (Or.inl (Or.inl hp0)))) q hqj₂
        · exact ih j₁ hj₁ p hpj₁ q (Or.inr (Or.inr (Or.inl (Or.inl hq0))))
        · exact ih (max j₁ j₂) (max_lt hj₁ hj₂) p (hmono (le_max_left _ _) hpj₁)
            q (hmono (le_max_right _ _) hqj₂)
      have hfix : g i = recFun i (fun j _ ↦ g j) := WellFoundedLT.fix_eq recFun i
      dsimp only [P_step]; rw [hfix]; dsimp only [recFun]; simp only [hP, ↓reduceDIte]
      have hP' := isOrderCompat_insert hP (Classical.choose_spec
        (exists_across_left_of_etaAlpha h₂ (hbuildCard i fun j _ ↦ g j) hP (aEnum i)))
      exact isOrderCompat_insert hP' (Classical.choose_spec
        (exists_across_right_of_etaAlpha h₁ (hinsertCard (hbuildCard i fun j _ ↦ g j))
          hP' (bEnum i)))
  let fwd : L₁ → L₂ := fun a ↦ (g (aEnum.symm a)).1
  let bwd : L₂ → L₁ := fun b ↦ (g (bEnum.symm b)).2
  have hcmp : ∀ (a : L₁) (b : L₂), cmp a (bwd b) = cmp (fwd a) b := fun a b ↦ by
    let i := aEnum.symm a; let j := bEnum.symm b
    have h1 : (a, fwd a) ∈ P_step (max i j) := by
      rcases lt_or_eq_of_le (le_max_left i j) with hlt | heq
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨i, hlt⟩, Prod.ext (aEnum.apply_symm_apply a) rfl⟩)))
      · rw [← heq]; exact Or.inr (Or.inl (Prod.ext (aEnum.apply_symm_apply a).symm rfl))
    have h2 : (bwd b, b) ∈ P_step (max i j) := by
      rcases lt_or_eq_of_le (le_max_right i j) with hlt | heq
      · exact Or.inr (Or.inr (Or.inr ⟨⟨j, hlt⟩, Prod.ext rfl (bEnum.apply_symm_apply b)⟩))
      · rw [← heq]; exact Or.inl (Prod.ext rfl (bEnum.apply_symm_apply b).symm)
    exact hstepCompat (max i j) (a, fwd a) h1 (bwd b, b) h2
  refine ⟨OrderIso.ofCmpEqCmp fwd bwd hcmp, fun x ↦ ?_⟩
  let i := aEnum.symm x.1
  have hc := hstepCompat i (x.1, fwd x.1)
    (Or.inr (Or.inl (Prod.ext (aEnum.apply_symm_apply x.1).symm rfl)))
    (x.1, (f₀ x).1) (Or.inr (Or.inr (Or.inl (Or.inl ⟨x, rfl⟩))))
  simp only [cmp_self_eq_eq] at hc; exact (cmp_eq_eq_iff _ _).mp hc.symm

/-- Hausdorff uniqueness: any two $\eta_\alpha$-sets of cardinality $\aleph_\alpha$ are
order-isomorphic. -/
theorem etaAlpha_unique_iso {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂]
    (h₁ : IsHausdorffEtaAlphaSet α L₁) (h₂ : IsHausdorffEtaAlphaSet α L₂)
    (hc₁ : #L₁ = Cardinal.aleph α) (hc₂ : #L₂ = Cardinal.aleph α) :
    Nonempty (L₁ ≃o L₂) :=
  let ⟨e, _⟩ := etaAlpha_partialIso_extend h₁ h₂ hc₁ hc₂ card_empty_lt_aleph
    (OrderIso.ofIsEmpty ↥(∅ : Set L₁) ↥(∅ : Set L₂))
  ⟨e⟩

/-- $\aleph_\alpha$-homogeneity: every order isomorphism between subsets $S, T \subseteq L$ of
cardinality $< \aleph_\alpha$ extends to an order automorphism of $L$ when $\#L = \aleph_\alpha$. -/
theorem etaAlpha_homogeneous {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (hL : IsHausdorffEtaAlphaSet α L) (hc : #L = Cardinal.aleph α)
    {S T : Set L} (hS : #S < Cardinal.aleph α) (f₀ : ↥S ≃o ↥T) :
    ∃ e : L ≃o L, ∀ x : ↥S, e x.1 = (f₀ x).1 :=
  etaAlpha_partialIso_extend hL hL hc hc hS f₀

/-- Combined Hausdorff uniqueness and $\aleph_\alpha$-homogeneity theorem
(see `etaAlpha_embed_of_card_le` for universality). -/
theorem etaAlpha_unique_universalHomogeneous {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂]
    (h₁ : IsHausdorffEtaAlphaSet α L₁) (h₂ : IsHausdorffEtaAlphaSet α L₂)
    (hc₁ : #L₁ = Cardinal.aleph α) (hc₂ : #L₂ = Cardinal.aleph α) :
    Nonempty (L₁ ≃o L₂) ∧
      (∀ (S : Set L₁) (T : Set L₂), #S < Cardinal.aleph α →
        ∀ f₀ : ↥S ≃o ↥T, ∃ e : L₁ ≃o L₂, ∀ x : ↥S, e x.1 = (f₀ x).1) :=
  ⟨etaAlpha_unique_iso h₁ h₂ hc₁ hc₂, fun _ _ hS f₀ ↦
    etaAlpha_partialIso_extend h₁ h₂ hc₁ hc₂ hS f₀⟩

/-- Specialization of Hausdorff uniqueness at $\alpha = 0$ to $\mathbb{Q}$: $\mathbb{Q}$ is an
$\eta_0$-set of cardinality $\aleph_0$. -/
theorem rat_isHausdorffEtaAlphaSet_and_card :
    IsHausdorffEtaAlphaSet 0 ℚ ∧ #ℚ = Cardinal.aleph 0 :=
  ⟨isHausdorffEtaAlphaSet_rat, by rw [Cardinal.mk_eq_aleph0 ℚ, Cardinal.aleph_zero]⟩

end BackAndForth

/-! ### 3. Hausdorff's Explicit Binary Sequence Construction `HausdorffBinarySeq` -/

section BinarySeq

/-- Hausdorff's truncated lexicographic binary sequence space $\{0, 1\}^{\omega_\alpha}$:
functions $\omega_\alpha \to \mathrm{Fin}\ 2$ possessing a greatest index at which the value is
$1$. -/
@[ext]
structure HausdorffBinarySeq (α : Ordinal.{u}) : Type u where
  /-- Underlying binary transfinite sequence indexed by `(Cardinal.aleph α).ord.ToType`. -/
  toFun : (Cardinal.aleph α).ord.ToType → Fin 2
  /-- Witness that `toFun` has a last coordinate equal to `1`. -/
  exists_last_one : ∃ i, toFun i = 1 ∧ ∀ j, i < j → toFun j = 0

/-- Projection congruence for `HausdorffBinarySeq.mk`. -/
theorem HausdorffBinarySeq.mk_toFun {α : Ordinal.{u}}
    (f : (Cardinal.aleph α).ord.ToType → Fin 2)
    (hf : ∃ i, f i = 1 ∧ ∀ j, i < j → f j = 0) :
    (HausdorffBinarySeq.mk f hf).toFun = f := rfl

/-- The unique greatest coordinate at which `x : HausdorffBinarySeq α` takes the value `1`. -/
noncomputable def HausdorffBinarySeq.lastIndex {α : Ordinal.{u}}
    (x : HausdorffBinarySeq α) : (Cardinal.aleph α).ord.ToType :=
  Classical.choose x.exists_last_one

/-- At `x.lastIndex`, the sequence `x` equals `1`. -/
@[simp, grind =]
theorem HausdorffBinarySeq.toFun_lastIndex {α : Ordinal.{u}} (x : HausdorffBinarySeq α) :
    x.toFun x.lastIndex = 1 :=
  (Classical.choose_spec x.exists_last_one).1

/-- Above `x.lastIndex`, every coordinate of `x` equals `0`. -/
theorem HausdorffBinarySeq.toFun_eq_zero_of_lastIndex_lt {α : Ordinal.{u}}
    (x : HausdorffBinarySeq α) {j : (Cardinal.aleph α).ord.ToType} (hj : x.lastIndex < j) :
    x.toFun j = 0 :=
  (Classical.choose_spec x.exists_last_one).2 j hj

/-- Uniqueness of the last-`1` index in `HausdorffBinarySeq`. -/
theorem HausdorffBinarySeq.lastIndex_eq_iff {α : Ordinal.{u}}
    (x : HausdorffBinarySeq α) {i : (Cardinal.aleph α).ord.ToType} :
    x.lastIndex = i ↔ x.toFun i = 1 ∧ ∀ j, i < j → x.toFun j = 0 := by
  refine ⟨fun h ↦ h ▸ Classical.choose_spec x.exists_last_one, fun ⟨hi1, hi0⟩ ↦ ?_⟩
  rcases lt_trichotomy x.lastIndex i with hlt | rfl | hgt
  · have h0 := x.toFun_eq_zero_of_lastIndex_lt hlt; rw [hi1] at h0; exact absurd h0 (by decide)
  · rfl
  · have h0 := hi0 x.lastIndex hgt; rw [x.toFun_lastIndex] at h0; exact absurd h0 (by decide)

private lemma binarySeq_exists_min_diff {α : Ordinal.{u}} {x y : HausdorffBinarySeq α}
    (hne : x ≠ y) :
    ∃ k, (∀ j < k, x.toFun j = y.toFun j) ∧ x.toFun k ≠ y.toFun k ∧
      ∀ k₀, x.toFun k₀ ≠ y.toFun k₀ → k ≤ k₀ := by
  have hs : {k | x.toFun k ≠ y.toFun k}.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hne (HausdorffBinarySeq.ext (funext fun k ↦
      not_not.mp fun hne' ↦ Set.notMem_empty k (h ▸ hne')))
  let k := WellFounded.min wellFounded_lt {k | x.toFun k ≠ y.toFun k} hs
  exact ⟨k, fun j hj ↦ not_not.mp fun h ↦ WellFounded.not_lt_min wellFounded_lt _ h hj,
    WellFounded.min_mem _ _ hs,
      fun k₀ hk₀ ↦ not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ hk₀)⟩

private lemma binarySeq_lt_asymm {α : Ordinal.{u}} {a b : HausdorffBinarySeq α}
    (h1 : ∃ i, (∀ j < i, a.toFun j = b.toFun j) ∧ a.toFun i < b.toFun i)
    (h2 : ∃ j, (∀ k < j, b.toFun k = a.toFun k) ∧ b.toFun j < a.toFun j) : False := by
  obtain ⟨i, hi, hlti⟩ := h1; obtain ⟨j, hj, hltj⟩ := h2
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hj i hij] at hlti; exact lt_irrefl _ hlti
  · exact hlti.asymm hltj
  · rw [hi j hji] at hltj; exact lt_irrefl _ hltj

/-- Lexicographic linear order on `HausdorffBinarySeq α`. -/
noncomputable instance HausdorffBinarySeq.instLinearOrder (α : Ordinal.{u}) :
    LinearOrder (HausdorffBinarySeq α) where
  lt x y := ∃ i, (∀ j < i, x.toFun j = y.toFun j) ∧ x.toFun i < y.toFun i
  le x y := x = y ∨ ∃ i, (∀ j < i, x.toFun j = y.toFun j) ∧ x.toFun i < y.toFun i
  le_refl _ := Or.inl rfl
  le_trans a b c := by
    rintro (rfl | ⟨i, hi, hlti⟩) (rfl | ⟨j, hj, hltj⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, hltj⟩
    · exact Or.inr ⟨i, hi, hlti⟩
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr ⟨i, fun k hk ↦ (hi k hk).trans (hj k (hk.trans hij)), by rwa [← hj i hij]⟩
      · exact Or.inr ⟨i, fun k hk ↦ (hi k hk).trans (hj k hk), hlti.trans hltj⟩
      · exact Or.inr ⟨j, fun k hk ↦ (hi k (hk.trans hji)).trans (hj k hk), by rwa [hi j hji]⟩
  le_antisymm a b := by
    rintro (rfl | h1) (h2 | h2)
    · rfl
    · rfl
    · exact h2.symm
    · exact (binarySeq_lt_asymm h1 h2).elim
  le_total a b := by
    by_cases heq : a = b
    · exact Or.inl (Or.inl heq)
    · obtain ⟨k, hpref, hk_ne, -⟩ := binarySeq_exists_min_diff heq
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact Or.inl (Or.inr ⟨k, hpref, hlt⟩)
      · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hpref j hj).symm, hgt⟩)
  lt_iff_le_not_ge a b := ⟨fun h ↦ ⟨Or.inr h, by
    rintro (rfl | h2)
    · exact binarySeq_lt_asymm h h
    · exact binarySeq_lt_asymm h h2⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun he ↦ h2 (Or.inl he.symm))⟩
  toDecidableLE := Classical.decRel _

/-- Strict lexicographic comparison characterization for `HausdorffBinarySeq`. -/
theorem HausdorffBinarySeq.lt_iff {α : Ordinal.{u}} {x y : HausdorffBinarySeq α} :
    x < y ↔ ∃ i, (∀ j < i, x.toFun j = y.toFun j) ∧ x.toFun i < y.toFun i := Iff.rfl

/-- Non-strict lexicographic comparison characterization for `HausdorffBinarySeq`. -/
theorem HausdorffBinarySeq.le_iff {α : Ordinal.{u}} {x y : HausdorffBinarySeq α} :
    x ≤ y ↔ x = y ∨ ∃ i, (∀ j < i, x.toFun j = y.toFun j) ∧ x.toFun i < y.toFun i := Iff.rfl

/-- Pointwise-at-first-difference characterization of `≤` on `HausdorffBinarySeq`. -/
theorem HausdorffBinarySeq.le_iff_forall {α : Ordinal.{u}} {x y : HausdorffBinarySeq α} :
    x ≤ y ↔ ∀ i, (∀ j < i, x.toFun j = y.toFun j) → x.toFun i ≤ y.toFun i := by
  refine ⟨fun hxy i hi ↦ ?_, fun h ↦ ?_⟩
  · rcases HausdorffBinarySeq.le_iff.mp hxy with rfl | ⟨k, hjk, hlt⟩
    · exact le_rfl
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact (hjk i hik).le
      · exact hlt.le
      · exact absurd (hi k hki) hlt.ne
  · by_cases heq : x = y
    · exact heq.le
    · obtain ⟨k, hpref, hk_ne, -⟩ := binarySeq_exists_min_diff heq
      exact le_of_lt (HausdorffBinarySeq.lt_iff.mpr ⟨k, hpref, lt_of_le_of_ne (h k hpref) hk_ne⟩)

/-- Canonical singleton-support sequence in `HausdorffBinarySeq α` equal to `1` only at `i₀`. -/
noncomputable def HausdorffBinarySeq.single {α : Ordinal.{u}}
    (i₀ : (Cardinal.aleph α).ord.ToType) : HausdorffBinarySeq α where
  toFun := fun j ↦ by classical exact if j = i₀ then 1 else 0
  exists_last_one := ⟨i₀, by simp, fun j hj ↦ by simp [hj.ne']⟩

/-- Coordinate of `HausdorffBinarySeq.single i₀` at `i₀`. -/
@[simp, grind =]
theorem HausdorffBinarySeq.single_toFun_self {α : Ordinal.{u}}
    (i₀ : (Cardinal.aleph α).ord.ToType) : (HausdorffBinarySeq.single i₀).toFun i₀ = 1 := by
  classical simp [HausdorffBinarySeq.single]

/-- Coordinate of `HausdorffBinarySeq.single i₀` away from `i₀`. -/
@[simp, grind =]
theorem HausdorffBinarySeq.single_toFun_ne {α : Ordinal.{u}}
    {i₀ j : (Cardinal.aleph α).ord.ToType} (h : j ≠ i₀) :
    (HausdorffBinarySeq.single i₀).toFun j = 0 := by
  classical simp [HausdorffBinarySeq.single, h]

/-- Greatest index of `HausdorffBinarySeq.single i₀`. -/
@[simp, grind =]
theorem HausdorffBinarySeq.single_lastIndex {α : Ordinal.{u}}
    (i₀ : (Cardinal.aleph α).ord.ToType) : (HausdorffBinarySeq.single i₀).lastIndex = i₀ :=
  (HausdorffBinarySeq.lastIndex_eq_iff _).mpr
    ⟨single_toFun_self i₀, fun _ hj ↦ single_toFun_ne hj.ne'⟩

/-- `HausdorffBinarySeq.single` is injective. -/
theorem HausdorffBinarySeq.single_injective {α : Ordinal.{u}} :
    Function.Injective (HausdorffBinarySeq.single (α := α)) := fun i₁ i₂ h ↦ by
  have h1 := congrArg HausdorffBinarySeq.lastIndex h; simpa using h1

/-- Default inhabited witness for `HausdorffBinarySeq α` at index `0`. -/
noncomputable instance HausdorffBinarySeq.instInhabited (α : Ordinal.{u}) :
    Inhabited (HausdorffBinarySeq α) :=
  ⟨HausdorffBinarySeq.single (ToType.mk ⟨0,
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph α)).pos⟩)⟩

/-- For every regular cardinal $\aleph_\alpha$, `HausdorffBinarySeq α` is a Hausdorff
$\eta_\alpha$-set. -/
theorem isHausdorffEtaAlphaSet_hausdorffBinarySeq {α : Ordinal.{u}}
    (hreg : Cardinal.IsRegular (Cardinal.aleph α)) :
    IsHausdorffEtaAlphaSet α (HausdorffBinarySeq α) := by
  classical
  intro A B hA hB hab
  let I : Type u := (Cardinal.aleph α).ord.ToType
  have hcardAB : #(↥(A ∪ B)) < (Cardinal.aleph α).ord.cof := by
    rw [hreg.cof_ord]
    exact (Cardinal.mk_union_le A B).trans_lt
      (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph α) hA hB)
  have hδ : (⨆ x : ↥(A ∪ B), x.1.lastIndex.toOrd.1 + 1) < (Cardinal.aleph α).ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcardAB fun x ↦ x.1.lastIndex.toOrd.2
  let γ₀ : I := ToType.mk ⟨⨆ x : ↥(A ∪ B), x.1.lastIndex.toOrd.1 + 1, hδ⟩
  have hlast_lt : ∀ x ∈ A ∪ B, x.lastIndex < γ₀ := fun x hx ↦ by
    have h1 : x.lastIndex.toOrd.1 < x.lastIndex.toOrd.1 + 1 := Order.lt_succ _
    have h2 : x.lastIndex.toOrd.1 + 1 ≤ ⨆ y : ↥(A ∪ B), y.1.lastIndex.toOrd.1 + 1 :=
      Ordinal.le_iSup (fun y : ↥(A ∪ B) ↦ y.1.lastIndex.toOrd.1 + 1) ⟨x, hx⟩
    simpa [γ₀] using ToType.mk.strictMono (show x.lastIndex.toOrd < ⟨_, hδ⟩ from h1.trans_le h2)
  let recFun : (i : I) → (∀ j < i, Fin 2) → Fin 2 := fun i prev ↦
    if _ : i = γ₀ then 1
    else if _ : i < γ₀ then
      let Ai := {a : HausdorffBinarySeq α | a ∈ A ∧ ∀ j (hj : j < i), a.toFun j = prev j hj}
      let Bi := {b : HausdorffBinarySeq α | b ∈ B ∧ ∀ j (hj : j < i), b.toFun j = prev j hj}
      if Ai.Nonempty then
        if Bi.Nonempty then if ∃ a ∈ Ai, a.toFun i = 1 then 1 else 0 else 1
      else 0
    else 0
  let zFun : I → Fin 2 := WellFoundedLT.fix recFun
  have hzγ₀ : zFun γ₀ = 1 := by dsimp only [zFun]; rw [WellFoundedLT.fix_eq]; simp [recFun]
  have hz_gt : ∀ j, γ₀ < j → zFun j = 0 := fun j hj ↦ by
    dsimp only [zFun]; rw [WellFoundedLT.fix_eq]; simp [recFun, hj.ne', hj.not_gt]
  let z : HausdorffBinarySeq α := ⟨zFun, ⟨γ₀, hzγ₀, hz_gt⟩⟩
  have hz_lt_eq : ∀ {k : I}, k < γ₀ →
      zFun k = if ({a ∈ A | ∀ j < k, a.toFun j = zFun j}).Nonempty then
        (if ({b ∈ B | ∀ j < k, b.toFun j = zFun j}).Nonempty then
          (if ∃ a ∈ {a ∈ A | ∀ j < k, a.toFun j = zFun j}, a.toFun k = 1 then 1 else 0)
        else 1) else 0 := fun {k} hk ↦ by
    dsimp only [zFun]; rw [WellFoundedLT.fix_eq]; dsimp only [recFun]
    simp only [hk.ne, hk, ↓reduceDIte]
  have hz_one_of_memB : ∀ {k : I} {b : HausdorffBinarySeq α},
      b ∈ B → k < γ₀ → (∀ l < k, b.toFun l = zFun l) → zFun k = 1 →
      ∃ a ∈ A, (∀ l < k, a.toFun l = zFun l) ∧ a.toFun k = 1 := fun {k b} hb hk hpref hz1 ↦ by
    have hzk := hz_lt_eq hk; rw [hz1] at hzk
    have hBk : {b' ∈ B | ∀ l < k, b'.toFun l = zFun l}.Nonempty := ⟨b, hb, hpref⟩
    by_cases hAk : ({a ∈ A | ∀ j < k, a.toFun j = zFun j}).Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hAk h,
          ite_eq_left_iff.mpr fun h ↦ absurd hBk h] at hzk
      by_cases hex : ∃ a ∈ {a ∈ A | ∀ j < k, a.toFun j = zFun j}, a.toFun k = 1
      · obtain ⟨a, ⟨haA, hapref⟩, ha1⟩ := hex; exact ⟨a, haA, hapref, ha1⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at hzk; exact absurd hzk (by decide)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAk] at hzk; exact absurd hzk (by decide)
  refine ⟨z, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have haγ : a.toFun γ₀ = 0 := a.toFun_eq_zero_of_lastIndex_lt (hlast_lt a (Or.inl ha))
    have hγne : a.toFun γ₀ ≠ z.toFun γ₀ := by
      rw [haγ]; change (0 : Fin 2) ≠ zFun γ₀; rw [hzγ₀]; decide
    obtain ⟨k, hk_pref, hk_ne, hk_min⟩ :=
      binarySeq_exists_min_diff (show a ≠ z from fun he ↦ hγne (he ▸ rfl))
    refine HausdorffBinarySeq.lt_iff.mpr ⟨k, hk_pref, ?_⟩
    rcases eq_or_lt_of_le (hk_min γ₀ hγne) with rfl | hk_lt
    · rw [haγ]; change (0 : Fin 2) < zFun γ₀; rw [hzγ₀]; decide
    · have hzk := hz_lt_eq hk_lt
      have hAk : {a' ∈ A | ∀ j < k, a'.toFun j = zFun j}.Nonempty := ⟨a, ha, hk_pref⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hAk h] at hzk
      by_cases hz1 : zFun k = 1
      · have ha0 : a.toFun k = 0 := by have : a.toFun k ≠ 1 := hz1 ▸ hk_ne; omega
        rw [ha0]; change (0 : Fin 2) < zFun k; rw [hz1]; decide
      · have hz0 : zFun k = 0 := by omega
        have ha1 : a.toFun k = 1 := by have : a.toFun k ≠ 0 := hz0 ▸ hk_ne; omega
        split_ifs at hzk with _ hex
        · exact absurd (hz0.symm.trans hzk) (by decide)
        · exact absurd ⟨a, ⟨ha, hk_pref⟩, ha1⟩ hex
        · exact absurd (hz0.symm.trans hzk) (by decide)
  · have hne_le : ∃ k : I, z.toFun k ≠ b.toFun k ∧ k ≤ b.lastIndex := by
      by_contra! hall
      have hagree : ∀ k ≤ b.lastIndex, zFun k = b.toFun k := fun k hk ↦
        not_not.mp fun hne ↦ (hall k hne).not_ge hk
      let j := b.lastIndex
      have hzj1 : zFun j = 1 := by rw [hagree j le_rfl]; exact b.toFun_lastIndex
      obtain ⟨a, haA, hapref, ha1⟩ := hz_one_of_memB hb (hlast_lt b (Or.inr hb))
        (fun l hl ↦ (hagree l hl.le).symm) hzj1
      have hba : b ≤ a := HausdorffBinarySeq.le_iff_forall.mpr fun l _ ↦ by
        rcases lt_trichotomy l j with hlj | rfl | hjl
        · rw [← hagree l hlj.le, ← hapref l hlj]
        · rw [b.toFun_lastIndex, ha1]
        · rw [b.toFun_eq_zero_of_lastIndex_lt hjl]; exact Fin.zero_le _
      exact (hab a haA b hb).not_ge hba
    obtain ⟨k₀, hk₀ne, hk₀le⟩ := hne_le
    obtain ⟨k, hk_pref, hk_ne, hk_min⟩ :=
      binarySeq_exists_min_diff (show z ≠ b from fun he ↦ hk₀ne (he ▸ rfl))
    have hk_lt : k < γ₀ := (hk_min k₀ hk₀ne).trans_lt (hk₀le.trans_lt (hlast_lt b (Or.inr hb)))
    refine HausdorffBinarySeq.lt_iff.mpr ⟨k, hk_pref, ?_⟩
    by_cases hz1 : zFun k = 1
    · obtain ⟨a, haA, hapref, ha1⟩ :=
        hz_one_of_memB hb hk_lt (fun l hl ↦ (hk_pref l hl).symm) hz1
      have hb0 : b.toFun k = 0 := by have : (1 : Fin 2) ≠ b.toFun k := hz1 ▸ hk_ne; omega
      have hba : b < a := HausdorffBinarySeq.lt_iff.mpr
        ⟨k, fun l hl ↦ (hk_pref l hl).symm.trans (hapref l hl).symm, by rw [hb0, ha1]; decide⟩
      exact absurd (hab a haA b hb) hba.asymm
    · have hz0 : z.toFun k = 0 := by change zFun k = 0; omega
      have hb1 : b.toFun k = 1 := by have : (0 : Fin 2) ≠ b.toFun k := hz0 ▸ hk_ne; omega
      rw [hz0, hb1]; decide

/-- Unconditional $\eta_0$-property of `HausdorffBinarySeq 0`. -/
theorem isHausdorffEtaAlphaSet_hausdorffBinarySeq_zero :
    IsHausdorffEtaAlphaSet 0 (HausdorffBinarySeq.{u} 0) :=
  isHausdorffEtaAlphaSet_hausdorffBinarySeq
    (by rw [Cardinal.aleph_zero]; exact Cardinal.isRegular_aleph0)

/-- For every successor ordinal $\alpha + 1$, `HausdorffBinarySeq (α + 1)` is a Hausdorff
$\eta_{\alpha + 1}$-set. -/
theorem isHausdorffEtaAlphaSet_hausdorffBinarySeq_succ (α : Ordinal.{u}) :
    IsHausdorffEtaAlphaSet (α + 1) (HausdorffBinarySeq (α + 1)) :=
  isHausdorffEtaAlphaSet_hausdorffBinarySeq (Cardinal.isRegular_aleph_add_one α)

/-- Lower bound $\aleph_\alpha \le \#(\mathrm{HausdorffBinarySeq}\ \alpha)$. -/
theorem aleph_le_card_hausdorffBinarySeq (α : Ordinal.{u}) :
    Cardinal.aleph α ≤ #(HausdorffBinarySeq α) := by
  rw [← Cardinal.mk_ord_toType (Cardinal.aleph α)]
  exact Cardinal.mk_le_of_injective (HausdorffBinarySeq.single_injective (α := α))

/-- Upper bound $\#(\mathrm{HausdorffBinarySeq}\ \alpha) \le
\aleph_\alpha \cdot \sup_{i < \omega_\alpha} 2^{\#(<i)}$. -/
theorem card_hausdorffBinarySeq_le (α : Ordinal.{u}) :
    #(HausdorffBinarySeq α) ≤
      Cardinal.aleph α * ⨆ i : (Cardinal.aleph α).ord.ToType, (2 : Cardinal) ^ #(Set.Iio i) := by
  let I := (Cardinal.aleph α).ord.ToType
  let φ : HausdorffBinarySeq α → Σ i : I, (Set.Iio i → Fin 2) :=
    fun x ↦ ⟨x.lastIndex, fun j ↦ x.toFun j.1⟩
  have hφinj : Function.Injective φ := fun x y hxy ↦ by
    have hidx : x.lastIndex = y.lastIndex := congrArg Sigma.fst hxy
    have hcast : ∀ {a b : I} (hab : a = b) (f : Set.Iio a → Fin 2) (g : Set.Iio b → Fin 2),
        HEq f g → ∀ (j : I) (hj : j < a), f ⟨j, hj⟩ = g ⟨j, hab ▸ hj⟩ := by
      rintro a _ rfl f g hfg j hj; cases eq_of_heq hfg; rfl
    refine HausdorffBinarySeq.ext (funext fun j ↦ ?_)
    rcases lt_trichotomy j x.lastIndex with hlt | rfl | hgt
    · exact hcast hidx _ _ (Sigma.ext_iff.mp hxy).2 j hlt
    · rw [x.toFun_lastIndex, hidx, y.toFun_lastIndex]
    · rw [x.toFun_eq_zero_of_lastIndex_lt hgt, y.toFun_eq_zero_of_lastIndex_lt (hidx ▸ hgt)]
  have hbdd : BddAbove (Set.range fun i : I ↦ (2 : Cardinal.{u}) ^ #(Set.Iio i)) :=
    ⟨(2 : Cardinal.{u}) ^ Cardinal.aleph α, by
      rintro _ ⟨i, rfl⟩
      exact Cardinal.power_le_power_left (by norm_num)
        ((Cardinal.mk_set_le (Set.Iio i)).trans_eq (Cardinal.mk_ord_toType _))⟩
  have hpre : ∀ i : I,
      #((Sigma.fst : (Σ k : I, (Set.Iio k → Fin 2)) → I) ⁻¹' ({i} : Set I)) ≤
      ⨆ j : I, (2 : Cardinal.{u}) ^ #(Set.Iio j) := fun i ↦ by
    let e : ↥((Sigma.fst : (Σ k : I, (Set.Iio k → Fin 2)) → I) ⁻¹' ({i} : Set I)) ≃
        (Set.Iio i → Fin 2) :=
      ⟨fun p j ↦ p.1.2 (p.2.symm ▸ j), fun g ↦ ⟨⟨i, g⟩, rfl⟩,
        fun ⟨⟨_, _⟩, hi⟩ ↦ by cases hi; rfl, fun _ ↦ rfl⟩
    have hcard : #((Sigma.fst : (Σ k : I, (Set.Iio k → Fin 2)) → I) ⁻¹' ({i} : Set I)) =
        (2 : Cardinal.{u}) ^ #(Set.Iio i) := by
      rw [Cardinal.mk_congr e, Cardinal.mk_arrow, Cardinal.mk_fin]; norm_num
    exact hcard ▸ le_ciSup hbdd i
  have hle := Cardinal.mk_le_mk_mul_of_mk_preimage_le
    (Sigma.fst : (Σ i : I, (Set.Iio i → Fin 2)) → I) hpre
  rw [Cardinal.mk_ord_toType] at hle
  exact (Cardinal.mk_le_of_injective hφinj).trans hle

/-- Under the cardinal hypothesis $\forall \mu < \aleph_\alpha,\, 2^\mu \le \aleph_\alpha$,
`HausdorffBinarySeq α` has exact cardinality $\aleph_\alpha$. -/
theorem card_hausdorffBinarySeq_eq_aleph {α : Ordinal.{u}}
    (hpow : ∀ μ < Cardinal.aleph α, (2 : Cardinal) ^ μ ≤ Cardinal.aleph α) :
    #(HausdorffBinarySeq α) = Cardinal.aleph α := by
  refine le_antisymm ((card_hausdorffBinarySeq_le α).trans ?_) (aleph_le_card_hausdorffBinarySeq α)
  have hsup : (⨆ i : (Cardinal.aleph α).ord.ToType, (2 : Cardinal) ^ #(Set.Iio i)) ≤
      Cardinal.aleph α := by
    refine ciSup_le' fun i ↦ hpow _ ?_
    simpa [Cardinal.mk_ord_toType] using
      Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  exact (mul_le_mul_right hsup (Cardinal.aleph α)).trans
    (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph α)).le

/-- Unconditionally, `#(HausdorffBinarySeq 0) = ℵ₀`. -/
theorem card_hausdorffBinarySeq_zero : #(HausdorffBinarySeq.{u} 0) = Cardinal.aleph0 := by
  rw [← Cardinal.aleph_zero.{u}]
  refine card_hausdorffBinarySeq_eq_aleph fun μ hμ ↦ ?_
  rw [Cardinal.aleph_zero] at hμ ⊢
  exact Cardinal.power_le_aleph0 (by norm_num) hμ

/-- Unconditional order isomorphism `HausdorffBinarySeq.{0} 0 ≃o ℚ`. -/
theorem nonempty_hausdorffBinarySeq_zero_orderIso_rat :
    Nonempty (HausdorffBinarySeq.{0} 0 ≃o ℚ) :=
  etaAlpha_unique_iso isHausdorffEtaAlphaSet_hausdorffBinarySeq_zero isHausdorffEtaAlphaSet_rat
    (by rw [card_hausdorffBinarySeq_zero, Cardinal.aleph_zero])
    (by rw [Cardinal.mk_eq_aleph0, Cardinal.aleph_zero])

end BinarySeq

/-! ### 4. Colored Dense Linear Orders and Skolem--Cantor Dense Shuffle -/

section ColoredDense

/-- A coloring $c : L \to C$ of a linear order $L$ is *color-dense* if every color $k \in C$
is realized in $L$, strictly below every $a \in L$, strictly above every $a \in L$, and strictly
between every $a < b$ in $L$. -/
@[expose]
def IsColorDense {L C : Type*} [LinearOrder L] (c : L → C) : Prop :=
  (∀ k : C, ∃ x : L, c x = k) ∧
  (∀ k : C, ∀ a : L, ∃ x < a, c x = k) ∧
  (∀ k : C, ∀ a : L, ∃ x, a < x ∧ c x = k) ∧
  (∀ k : C, ∀ a b : L, a < b → ∃ x, a < x ∧ x < b ∧ c x = k)

/-- Definitional expansion of `IsColorDense`. -/
theorem isColorDense_def {L C : Type*} [LinearOrder L] (c : L → C) :
    IsColorDense c =
      ((∀ k : C, ∃ x : L, c x = k) ∧
      (∀ k : C, ∀ a : L, ∃ x < a, c x = k) ∧
      (∀ k : C, ∀ a : L, ∃ x, a < x ∧ c x = k) ∧
      (∀ k : C, ∀ a b : L, a < b → ∃ x, a < x ∧ x < b ∧ c x = k)) := rfl

/-- Characterization of `IsColorDense`. -/
theorem isColorDense_iff {L C : Type*} [LinearOrder L] {c : L → C} :
    IsColorDense c ↔
      (∀ k : C, ∃ x : L, c x = k) ∧
      (∀ k : C, ∀ a : L, ∃ x < a, c x = k) ∧
      (∀ k : C, ∀ a : L, ∃ x, a < x ∧ c x = k) ∧
      (∀ k : C, ∀ a b : L, a < b → ∃ x, a < x ∧ x < b ∧ c x = k) := Iff.rfl

/-- Every color-dense chain over a nonempty palette is nonempty. -/
theorem IsColorDense.nonempty {L C : Type*} [LinearOrder L] {c : L → C}
    (hc : IsColorDense c) [Nonempty C] : Nonempty L :=
  let ⟨x, _⟩ := hc.1 (Classical.arbitrary C); ⟨x⟩

/-- Every color-dense chain over a nonempty palette is densely ordered. -/
theorem IsColorDense.denselyOrdered {L C : Type*} [LinearOrder L] {c : L → C}
    (hc : IsColorDense c) [Nonempty C] : DenselyOrdered L :=
  ⟨fun a b hab ↦ let ⟨x, hax, hxb, _⟩ := hc.2.2.2 (Classical.arbitrary C) a b hab; ⟨x, hax, hxb⟩⟩

/-- Every color-dense chain over a nonempty palette has no minimum element. -/
theorem IsColorDense.noMinOrder {L C : Type*} [LinearOrder L] {c : L → C}
    (hc : IsColorDense c) [Nonempty C] : NoMinOrder L :=
  ⟨fun a ↦ let ⟨x, hxa, _⟩ := hc.2.1 (Classical.arbitrary C) a; ⟨x, hxa⟩⟩

/-- Every color-dense chain over a nonempty palette has no maximum element. -/
theorem IsColorDense.noMaxOrder {L C : Type*} [LinearOrder L] {c : L → C}
    (hc : IsColorDense c) [Nonempty C] : NoMaxOrder L :=
  ⟨fun a ↦ let ⟨x, hax, _⟩ := hc.2.2.1 (Classical.arbitrary C) a; ⟨x, hax⟩⟩

/-- Given finite sets `lo < hi` in a color-dense linear order `L` and any color `k : C`, there
exists `z : L` of color `k` strictly between `lo` and `hi`. -/
theorem IsColorDense.exists_between_finsets {L C : Type*} [LinearOrder L] {c : L → C}
    (hc : IsColorDense c) (lo hi : Finset L) (h : ∀ x ∈ lo, ∀ y ∈ hi, x < y) (k : C) :
    ∃ z : L, (∀ x ∈ lo, x < z) ∧ (∀ y ∈ hi, z < y) ∧ c z = k := by
  by_cases hlo : lo.Nonempty
  · by_cases hhi : hi.Nonempty
    · obtain ⟨z, h1, h2, hcz⟩ := hc.2.2.2 k (lo.max' hlo) (hi.min' hhi)
        (h _ (Finset.max'_mem _ hlo) _ (Finset.min'_mem _ hhi))
      exact ⟨z, fun x hx ↦ (Finset.le_max' _ x hx).trans_lt h1,
        fun y hy ↦ h2.trans_le (Finset.min'_le _ y hy), hcz⟩
    · obtain ⟨z, h1, hcz⟩ := hc.2.2.1 k (lo.max' hlo)
      exact ⟨z, fun x hx ↦ (Finset.le_max' _ x hx).trans_lt h1,
        fun y hy ↦ (hhi ⟨y, hy⟩).elim, hcz⟩
  · by_cases hhi : hi.Nonempty
    · obtain ⟨z, h2, hcz⟩ := hc.2.1 k (hi.min' hhi)
      exact ⟨z, fun x hx ↦ (hlo ⟨x, hx⟩).elim,
        fun y hy ↦ h2.trans_le (Finset.min'_le _ y hy), hcz⟩
    · obtain ⟨z, hcz⟩ := hc.1 k
      exact ⟨z, fun x hx ↦ (hlo ⟨x, hx⟩).elim, fun y hy ↦ (hhi ⟨y, hy⟩).elim, hcz⟩

/-- Elementary $2$-adic valuation on natural numbers, defined recursively by dividing out factors
of $2$ (with `twoAdicVal 0 = 0`). -/
@[expose]
def twoAdicVal (n : ℕ) : ℕ :=
  if h : n ≠ 0 ∧ n % 2 = 0 then twoAdicVal (n / 2) + 1 else 0

/-- On powers of $2$, `twoAdicVal (2 ^ k) = k`. -/
@[simp, grind =]
theorem twoAdicVal_two_pow (k : ℕ) : twoAdicVal (2 ^ k) = k := by
  induction k with
  | zero => simp [twoAdicVal]
  | succ k ih =>
    rw [twoAdicVal, dite_eq_left_iff.mpr (fun h ↦ absurd ⟨by positivity,
      by rw [pow_succ]; omega⟩ h)]
    rw [pow_succ, Nat.mul_div_cancel _ (by decide), ih]

/-- Canonical $m$-coloring of $\mathbb{Q}$ via the $2$-adic valuation of the reduced
denominator: $q \mapsto v_2(\mathrm{den}(q)) \bmod m$. -/
@[expose]
def ratDenseColoring (m : ℕ) [NeZero m] (q : ℚ) : Fin m :=
  ⟨twoAdicVal q.den % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Definitional expansion of `ratDenseColoring`. -/
theorem ratDenseColoring_def (m : ℕ) [NeZero m] (q : ℚ) :
    ratDenseColoring m q = ⟨twoAdicVal q.den % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Evaluation of `(ratDenseColoring m q).val`. -/
@[simp, grind =]
theorem ratDenseColoring_val (m : ℕ) [NeZero m] (q : ℚ) :
    (ratDenseColoring m q).1 = twoAdicVal q.den % m := rfl

private lemma exists_rat_between_ratDenseColoring (m : ℕ) [NeZero m] (k : Fin m)
    {a b : ℚ} (hab : a < b) : ∃ q : ℚ, a < q ∧ q < b ∧ ratDenseColoring m q = k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let s : ℕ := Nat.ceil (2 / (b - a)) + 1
  let K : ℕ := s * m + k.1
  have hs_le_K : s ≤ K := le_trans (Nat.le_mul_of_pos_right s (NeZero.pos m)) (Nat.le_add_right _ _)
  have h2K_gt : (2 : ℚ) / (b - a) < (2 ^ K : ℚ) :=
    (Nat.le_ceil _).trans_lt ((by exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 / (b - a))) :
      (Nat.ceil (2 / (b - a)) : ℚ) < s).trans ((by exact_mod_cast Nat.lt_two_pow_self :
      (s : ℚ) < (2 ^ s : ℚ)).trans_le
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hs_le_K)))
  have h2K_mul : (2 : ℚ) < (2 ^ K : ℚ) * (b - a) := (div_lt_iff₀ hba).mp h2K_gt
  let n : ℤ := ⌊(2 ^ K : ℚ) * a⌋
  let u : ℤ := if n % 2 = 0 then n + 1 else n + 2
  have hu_odd : u % 2 = 1 := by dsimp [u]; split_ifs <;> omega
  have hu_gt : (2 ^ K : ℚ) * a < (u : ℚ) := (Int.lt_floor_add_one _).trans_le
    (by dsimp [u]; split_ifs <;> push_cast <;> linarith)
  have hu_lt : (u : ℚ) < (2 ^ K : ℚ) * b := by
    have hfloor : (n : ℚ) ≤ (2 ^ K : ℚ) * a := Int.floor_le _
    have hle : (u : ℚ) ≤ (n : ℚ) + 2 := by dsimp [u]; split_ifs <;> push_cast <;> linarith
    linarith
  have h2K_pos : (0 : ℚ) < ((2 ^ K : ℤ) : ℚ) := by positivity
  let q : ℚ := (u : ℚ) / ((2 ^ K : ℤ) : ℚ)
  have hqa : a < q := by dsimp [q]; rw [lt_div_iff₀ h2K_pos]; simpa [mul_comm] using hu_gt
  have hqb : q < b := by dsimp [q]; rw [div_lt_iff₀ h2K_pos]; simpa [mul_comm] using hu_lt
  have hcop : Nat.Coprime u.natAbs ((2 ^ K : ℤ)).natAbs := by
    have hnotdvd : ¬ 2 ∣ u.natAbs := fun hdvd ↦ by
      have : (2 : ℤ) ∣ u := Int.ofNat_dvd_left.mpr hdvd; omega
    simpa using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnotdvd).symm.pow_right K
  have hden : q.den = 2 ^ K := by
    have hz : (q.den : ℤ) = (2 ^ K : ℤ) := by
      simpa [q] using Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < 2 ^ K) hcop
    exact_mod_cast hz
  refine ⟨q, hqa, hqb, Fin.ext ?_⟩
  rw [ratDenseColoring_val, hden, twoAdicVal_two_pow]; simp [K, Nat.mod_eq_of_lt k.2]

/-- For every positive integer $m \ge 1$, `ratDenseColoring m` is color-dense on $\mathbb{Q}$. -/
theorem isColorDense_ratDenseColoring (m : ℕ) [NeZero m] : IsColorDense (ratDenseColoring m) :=
  ⟨fun k ↦ let ⟨q, _, _, hq⟩ := exists_rat_between_ratDenseColoring m k (zero_lt_one : (0 : ℚ) < 1)
    ⟨q, hq⟩,
   fun k a ↦ let ⟨q, _, hqa, hq⟩ := exists_rat_between_ratDenseColoring m k (sub_one_lt a)
    ⟨q, hqa, hq⟩,
   fun k a ↦ let ⟨q, haq, _, hq⟩ := exists_rat_between_ratDenseColoring m k (lt_add_one a)
    ⟨q, haq, hq⟩,
   fun k _ _ hab ↦ exists_rat_between_ratDenseColoring m k hab⟩

private def ColorPartialIso {L₁ L₂ C : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (c₁ : L₁ → C) (c₂ : L₂ → C) : Type _ :=
  { f : Finset (L₁ × L₂) //
    (∀ p ∈ f, c₁ p.1 = c₂ p.2) ∧ (∀ p ∈ f, ∀ q ∈ f, cmp p.1 q.1 = cmp p.2 q.2) }

private instance {L₁ L₂ C : Type*} [LinearOrder L₁] [LinearOrder L₂] (c₁ : L₁ → C) (c₂ : L₂ → C) :
    Preorder (ColorPartialIso c₁ c₂) := Subtype.preorder _

private instance {L₁ L₂ C : Type*} [LinearOrder L₁] [LinearOrder L₂] (c₁ : L₁ → C) (c₂ : L₂ → C) :
    Inhabited (ColorPartialIso c₁ c₂) :=
  ⟨⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩

private def ColorPartialIso.comm {L₁ L₂ C : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {c₁ : L₁ → C} {c₂ : L₂ → C} : ColorPartialIso c₁ c₂ → ColorPartialIso c₂ c₁ :=
  Subtype.map (Finset.image (Equiv.prodComm _ _)) fun f ⟨hcol, hcmp⟩ ↦ ⟨fun p hp ↦ by
    rw [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm] at hp
    exact (hcol ((Equiv.prodComm L₁ L₂).symm p) hp).symm, fun p hp q hq ↦ by
    rw [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm] at hp hq
    exact (hcmp _ hp _ hq).symm⟩

private lemma ColorPartialIso.exists_across {L₁ L₂ C : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {c₁ : L₁ → C} {c₂ : L₂ → C} (hc₂ : IsColorDense c₂)
    (f : ColorPartialIso c₁ c₂) (a : L₁) :
    ∃ b : L₂, c₁ a = c₂ b ∧ ∀ p ∈ f.1, cmp p.1 a = cmp p.2 b := by
  classical
  by_cases h : ∃ b, (a, b) ∈ f.1
  · obtain ⟨b, hb⟩ := h; exact ⟨b, f.2.1 (a, b) hb, fun p hp ↦ f.2.2 _ hp _ hb⟩
  have hlt : ∀ x ∈ {p ∈ f.1 | p.1 < a}.image Prod.snd,
      ∀ y ∈ {p ∈ f.1 | a < p.1}.image Prod.snd, x < y := by
    intro x hx y hy; rw [Finset.mem_image] at hx hy
    rcases hx with ⟨p, hp1, rfl⟩; rcases hy with ⟨q, hq1, rfl⟩
    rw [Finset.mem_filter] at hp1 hq1
    exact (lt_iff_lt_of_cmp_eq_cmp (f.2.2 _ hp1.1 _ hq1.1)).mp (lt_trans hp1.2 hq1.2)
  obtain ⟨b, hlo, hhi, hcb⟩ := hc₂.exists_between_finsets _ _ hlt (c₁ a)
  refine ⟨b, hcb.symm, fun ⟨p1, p2⟩ hp ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun he ↦ h ⟨p2, he ▸ hp⟩ : p1 ≠ a) with hl | hr
  · rw [(cmp_eq_lt_iff _ _).mpr hl, (cmp_eq_lt_iff _ _).mpr
      (hlo _ (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hl⟩, rfl⟩))]
  · rw [(cmp_eq_gt_iff _ _).mpr hr, (cmp_eq_gt_iff _ _).mpr
      (hhi _ (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hr⟩, rfl⟩))]

private noncomputable def ColorPartialIso.definedAtLeft {L₁ L₂ C : Type*}
    [LinearOrder L₁] [LinearOrder L₂] {c₁ : L₁ → C} (c₂ : L₂ → C)
    (hc₂ : IsColorDense c₂) (a : L₁) : Order.Cofinal (ColorPartialIso c₁ c₂) where
  carrier := {f | ∃ b : L₂, (a, b) ∈ f.1}
  isCofinal f := by
    classical
    obtain ⟨b, hcol, hcmp⟩ := f.exists_across hc₂ a
    refine ⟨⟨insert (a, b) f.1, ?_, ?_⟩, ⟨b, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | pf
      · exact hcol
      · exact f.2.1 p pf
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | pf <;>
        rcases Finset.mem_insert.mp hq with rfl | qf
      · simp
      · rw [cmp_eq_cmp_symm]; exact hcmp _ qf
      · exact hcmp _ pf
      · exact f.2.2 _ pf _ qf

private noncomputable def ColorPartialIso.definedAtRight {L₁ L₂ C : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (c₁ : L₁ → C) {c₂ : L₂ → C}
    (hc₁ : IsColorDense c₁) (b : L₂) : Order.Cofinal (ColorPartialIso c₁ c₂) where
  carrier := {f | ∃ a : L₁, (a, b) ∈ f.1}
  isCofinal f := by
    rcases (ColorPartialIso.definedAtLeft c₁ hc₁ b).isCofinal f.comm with ⟨f', ⟨a, ha⟩, hl⟩
    refine ⟨f'.comm, ⟨a, ?_⟩, ?_⟩
    · change (a, b) ∈ f'.1.image _
      rwa [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm]
    · change _ ⊆ f'.1.image _
      rwa [← Finset.coe_subset, Finset.coe_image, ← Equiv.symm_image_subset, ← Finset.coe_image,
        Finset.coe_subset]

/-- Skolem--Cantor colored back-and-forth theorem: any two countable linear orders $L_1, L_2$
equipped with color-dense colorings $c_1 : L_1 \to C$ and $c_2 : L_2 \to C$ are related by a
color-preserving order isomorphism. -/
theorem denseShuffle_coloredLinearOrder_cantor {L₁ L₂ C : Type*}
    [LinearOrder L₁] [LinearOrder L₂] [Countable L₁] [Countable L₂]
    {c₁ : L₁ → C} {c₂ : L₂ → C} (hc₁ : IsColorDense c₁) (hc₂ : IsColorDense c₂) :
    ∃ e : L₁ ≃o L₂, ∀ x : L₁, c₂ (e x) = c₁ x := by
  classical
  cases nonempty_encodable L₁; cases nonempty_encodable L₂
  let toCofinal : L₁ ⊕ L₂ → Order.Cofinal (ColorPartialIso c₁ c₂) := fun p ↦
    Sum.recOn p (ColorPartialIso.definedAtLeft c₂ hc₂) (ColorPartialIso.definedAtRight c₁ hc₁)
  let I : Order.Ideal (ColorPartialIso c₁ c₂) := Order.idealOfCofinals default toCofinal
  have hexL : ∀ a : L₁, ∃ b : L₂, ∃ f ∈ I, (a, b) ∈ f.1 := fun a ↦
    let ⟨f, ⟨b, hb⟩, hfI⟩ := Order.cofinal_meets_idealOfCofinals default toCofinal (Sum.inl a)
    ⟨b, f, hfI, hb⟩
  have hexR : ∀ b : L₂, ∃ a : L₁, ∃ f ∈ I, (a, b) ∈ f.1 := fun b ↦
    let ⟨f, ⟨a, ha⟩, hfI⟩ := Order.cofinal_meets_idealOfCofinals default toCofinal (Sum.inr b)
    ⟨a, f, hfI, ha⟩
  let fwd : L₁ → L₂ := fun a ↦ Classical.choose (hexL a)
  let bwd : L₂ → L₁ := fun b ↦ Classical.choose (hexR b)
  have hcmp : ∀ (a : L₁) (b : L₂), cmp a (bwd b) = cmp (fwd a) b := fun a b ↦ by
    obtain ⟨f₁, hf₁I, hf₁⟩ := Classical.choose_spec (hexL a)
    obtain ⟨f₂, hf₂I, hf₂⟩ := Classical.choose_spec (hexR b)
    obtain ⟨f, _, h1, h2⟩ := I.directed f₁ hf₁I f₂ hf₂I
    exact f.2.2 (a, fwd a) (h1 hf₁) (bwd b, b) (h2 hf₂)
  refine ⟨OrderIso.ofCmpEqCmp fwd bwd hcmp, fun x ↦ ?_⟩
  obtain ⟨f, -, hf⟩ := Classical.choose_spec (hexL x)
  exact (f.2.1 (x, fwd x) hf).symm

/-- Invariance of dense lexicographic shuffles: if $c_1 : L_1 \to C$ and $c_2 : L_2 \to C$ are
color-dense colorings of countable linear orders and $F : C \to \mathrm{Type}$ is a family of
preorders, then the lexicographic sums $\sum_{x \in L_1}^{\mathrm{lex}} F(c_1(x))$ and
$\sum_{y \in L_2}^{\mathrm{lex}} F(c_2(y))$ are order-isomorphic. -/
theorem denseShuffle_sigmaLex_iso {L₁ L₂ C : Type*}
    [LinearOrder L₁] [LinearOrder L₂] [Countable L₁] [Countable L₂]
    {c₁ : L₁ → C} {c₂ : L₂ → C} (hc₁ : IsColorDense c₁) (hc₂ : IsColorDense c₂)
    (F : C → Type*) [∀ k, Preorder (F k)] :
    Nonempty ((Σₗ x : L₁, F (c₁ x)) ≃o (Σₗ y : L₂, F (c₂ y))) := by
  obtain ⟨e, he⟩ := denseShuffle_coloredLinearOrder_cantor hc₁ hc₂
  exact ⟨OrderIso.sigmaLexCongr e fun x ↦ by rw [he x]⟩

end ColoredDense

/-! ### 5. Cantor's Characterization of $(\mathbb{R}, <)$ -/

section CantorReal

/-- Cantor's characterization of $(\mathbb{R}, <)$: every nonempty Dedekind-complete linear order
without endpoints having a countable order-dense subset is order-isomorphic to $\mathbb{R}$. -/
theorem cantor_real_characterization {L : Type*} [LinearOrder L]
    [NoMinOrder L] [NoMaxOrder L] [Nonempty L]
    (hLUB : ∀ ⦃A : Set L⦄, A.Nonempty → BddAbove A → ∃ s : L, IsLUB A s)
    (hD : ∃ D : Set L, D.Countable ∧ ∀ ⦃a b : L⦄, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (L ≃o ℝ) := by
  obtain ⟨D, hDcount, hDdense⟩ := hD
  have : Countable ↥D := hDcount.to_subtype
  have : Nonempty ↥D := by
    obtain ⟨x⟩ := ‹Nonempty L›; obtain ⟨y, hxy⟩ := exists_gt x
    obtain ⟨d, hd, -, -⟩ := hDdense hxy; exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered ↥D := ⟨fun _ _ hab ↦
    let ⟨d, hd, had, hdb⟩ := hDdense hab; ⟨⟨d, hd⟩, had, hdb⟩⟩
  have : NoMinOrder ↥D := ⟨fun a ↦
    let ⟨_, hba⟩ := exists_lt a.1; let ⟨d, hd, _, hda⟩ := hDdense hba; ⟨⟨d, hd⟩, hda⟩⟩
  have : NoMaxOrder ↥D := ⟨fun a ↦
    let ⟨_, hab⟩ := exists_gt a.1; let ⟨d, hd, had, _⟩ := hDdense hab; ⟨⟨d, hd⟩, had⟩⟩
  obtain ⟨eD⟩ := Order.iso_of_countable_dense ↥D ℚ
  let S : L → Set ℝ := fun x ↦ (fun d : ↥D ↦ (eD d : ℝ)) '' {d : ↥D | d.1 < x}
  let f : L → ℝ := fun x ↦ sSup (S x)
  have hS_ne : ∀ x : L, (S x).Nonempty := fun x ↦ by
    obtain ⟨_, hax⟩ := exists_lt x; obtain ⟨d, hd, -, hdx⟩ := hDdense hax
    exact ⟨(eD ⟨d, hd⟩ : ℝ), ⟨d, hd⟩, hdx, rfl⟩
  have hS_bdd : ∀ x : L, BddAbove (S x) := fun x ↦ by
    obtain ⟨_, hxb⟩ := exists_gt x; obtain ⟨d₀, hd₀, hxd₀, -⟩ := hDdense hxb
    refine ⟨(eD ⟨d₀, hd₀⟩ : ℝ), ?_⟩
    rintro _ ⟨d, hdx, rfl⟩
    exact Rat.cast_le.mpr (eD.monotone (show d ≤ ⟨d₀, hd₀⟩ from (hdx.trans hxd₀).le))
  have hf_strict : StrictMono f := fun x y hxy ↦ by
    obtain ⟨d₁, hd₁, hxd₁, hd₁y⟩ := hDdense hxy
    obtain ⟨d₂, hd₂, hd₁d₂, hd₂y⟩ := hDdense hd₁y
    have hle1 : f x ≤ (eD ⟨d₁, hd₁⟩ : ℝ) := csSup_le (hS_ne x) <| by
      rintro _ ⟨d, hdx, rfl⟩
      exact Rat.cast_le.mpr (eD.monotone (show d ≤ ⟨d₁, hd₁⟩ from (hdx.trans hxd₁).le))
    have hlt12 : (eD ⟨d₁, hd₁⟩ : ℝ) < (eD ⟨d₂, hd₂⟩ : ℝ) :=
      Rat.cast_lt.mpr (eD.strictMono (show (⟨d₁, hd₁⟩ : ↥D) < ⟨d₂, hd₂⟩ from hd₁d₂))
    have hle2 : (eD ⟨d₂, hd₂⟩ : ℝ) ≤ f y := le_csSup (hS_bdd y) ⟨⟨d₂, hd₂⟩, hd₂y, rfl⟩
    exact (hle1.trans_lt hlt12).trans_le hle2
  have hf_surj : Function.Surjective f := fun r ↦ by
    let A : Set L := {x : L | ∃ d : ↥D, d.1 = x ∧ (eD d : ℝ) < r}
    have hA_ne : A.Nonempty := by
      obtain ⟨q, hqr⟩ := exists_rat_lt r
      exact ⟨(eD.symm q).1, eD.symm q, rfl, by simpa using hqr⟩
    have hA_bdd : BddAbove A := by
      obtain ⟨q, hrq⟩ := exists_rat_gt r
      refine ⟨(eD.symm q).1, ?_⟩
      rintro _ ⟨d, rfl, hdr⟩
      have hlt : eD d < q := Rat.cast_lt.mp (hdr.trans hrq)
      have hle : d ≤ eD.symm q := by simpa using (eD.symm.strictMono hlt).le
      exact hle
    obtain ⟨x, hxLUB⟩ := hLUB hA_ne hA_bdd
    refine ⟨x, le_antisymm ?_ ?_⟩
    · refine csSup_le (hS_ne x) ?_
      rintro _ ⟨d, hdx, rfl⟩
      have hnotub : ¬ d.1 ∈ upperBounds A := fun hub ↦ hdx.not_ge (hxLUB.2 hub)
      simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
      obtain ⟨_, ⟨d', rfl, hd'r⟩, hdd'⟩ := hnotub
      exact ((Rat.cast_lt.mpr (eD.strictMono (show d < d' from hdd'))).trans hd'r).le
    · by_contra! hlt
      obtain ⟨q, hfq, hqr⟩ := exists_rat_btwn hlt
      obtain ⟨q', hqq', hq'r⟩ := exists_rat_btwn hqr
      have hq'mem : (eD.symm q').1 ∈ A := ⟨eD.symm q', rfl, by simpa using hq'r⟩
      have hqlt : (eD.symm q).1 < x :=
        (Subtype.coe_lt_coe.mpr
          (eD.symm.strictMono (Rat.cast_lt.mp hqq'))).trans_le (hxLUB.1 hq'mem)
      exact hfq.not_ge (le_csSup (hS_bdd x) ⟨eD.symm q, hqlt, by simp⟩)
  exact ⟨StrictMono.orderIsoOfSurjective f hf_strict hf_surj⟩

/-- Topological form of Cantor's characterization: every nonempty Dedekind-complete densely
ordered chain without endpoints whose order topology is separable is order-isomorphic to
$\mathbb{R}$. -/
theorem cantor_real_characterization_of_separableSpace {L : Type*} [LinearOrder L]
    [DenselyOrdered L] [NoMinOrder L] [NoMaxOrder L] [Nonempty L]
    [TopologicalSpace L] [OrderTopology L] [SeparableSpace L]
    (hLUB : ∀ ⦃A : Set L⦄, A.Nonempty → BddAbove A → ∃ s : L, IsLUB A s) :
    Nonempty (L ≃o ℝ) := by
  obtain ⟨D, hDcount, hDdense⟩ := SeparableSpace.exists_countable_dense (α := L)
  refine cantor_real_characterization hLUB ⟨D, hDcount, fun a b hab ↦ ?_⟩
  obtain ⟨d, ⟨had, hdb⟩, hdD⟩ :=
    hDdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  exact ⟨d, hdD, had, hdb⟩

/-- Continuum form of Cantor's characterization: every nonempty separable linear continuum without
endpoints is order-isomorphic to $\mathbb{R}$. -/
theorem cantor_real_characterization_of_isLinearContinuum {L : Type*} [LinearOrder L]
    [Order.IsLinearContinuum L] [NoMinOrder L] [NoMaxOrder L] [Nonempty L]
    [TopologicalSpace L] [OrderTopology L] [SeparableSpace L] :
    Nonempty (L ≃o ℝ) :=
  cantor_real_characterization_of_separableSpace Order.IsLinearContinuum.exists_isLUB

end CantorReal

/-! ### 6. Real-Embeddable LOTS, Suslin Lines, and Sharpness Witnesses -/

section SuslinRealEmbed

private lemma separableSpace_of_orderEmbedding_real {L : Type u}
    [LinearOrder L] [t : TopologicalSpace L] [ht : OrderTopology L] (f : L ↪o ℝ) :
    SeparableSpace L := by
  let tInd : TopologicalSpace L := TopologicalSpace.induced f inferInstance
  have h2nd : @SecondCountableTopology L tInd :=
    @Topology.IsInducing.secondCountableTopology L ℝ tInd f inferInstance inferInstance ⟨rfl⟩
  have hsepInd : @SeparableSpace L tInd :=
    @TopologicalSpace.SecondCountableTopology.to_separableSpace L tInd h2nd
  have hcont : @Continuous L L tInd t id := by
    rw [@OrderTopology.topology_eq_generate_intervals L t _ ht]
    refine (continuous_generateFrom_iff (t := tInd)).mpr ?_
    rintro s ⟨a, rfl | rfl⟩
    · have heq : (id ⁻¹' Set.Ioi a : Set L) = f ⁻¹' Set.Ioi (f a) := by ext x; simp
      rw [heq]; exact @isOpen_induced L ℝ inferInstance f _ isOpen_Ioi
    · have heq : (id ⁻¹' Set.Iio a : Set L) = f ⁻¹' Set.Iio (f a) := by ext x; simp
      rw [heq]; exact @isOpen_induced L ℝ inferInstance f _ isOpen_Iio
  have hdense : @DenseRange L t L id :=
    @Function.Surjective.denseRange L t L id Function.surjective_id
  exact @DenseRange.separableSpace L L tInd hsepInd t id hdense hcont

private lemma countable_jumps_of_orderEmbedding_real {L : Type u} [LinearOrder L]
    (f : L ↪o ℝ) : Countable {p : L × L // p.1 ⋖ p.2} := by
  let pick : {p : L × L // p.1 ⋖ p.2} → ℚ := fun p ↦
    Classical.choose (exists_rat_btwn (f.strictMono p.2.lt))
  have hpick : ∀ p, f p.1.1 < (pick p : ℝ) ∧ (pick p : ℝ) < f p.1.2 := fun p ↦
    Classical.choose_spec (exists_rat_btwn (f.strictMono p.2.lt))
  have hinj : Function.Injective pick := fun p₁ p₂ hq ↦ by
    have h1 := hpick p₁; have h2 := hpick p₂; rw [hq] at h1
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq | hgt
    · have hle : p₁.1.2 ≤ p₂.1.1 := by by_contra! h; exact p₁.2.2 hlt h
      exact absurd (h1.2.trans_le (f.monotone hle)) h2.1.not_gt
    · have h2eq : p₁.1.2 = p₂.1.2 := by
        rcases lt_trichotomy p₁.1.2 p₂.1.2 with h12 | h12 | h21
        · exact False.elim (p₂.2.2 (heq ▸ p₁.2.lt) h12)
        · exact h12
        · exact False.elim (p₁.2.2 (heq.symm ▸ p₂.2.lt) h21)
      exact Subtype.ext (Prod.ext heq h2eq)
    · have hle : p₂.1.2 ≤ p₁.1.1 := by by_contra! h; exact p₂.2.2 hgt h
      exact absurd (h2.2.trans_le (f.monotone hle)) h1.1.not_gt
  exact Function.Injective.countable hinj

private lemma nonempty_orderEmbedding_real_of_separable_countableJumps {L : Type u}
    [LinearOrder L] [TopologicalSpace L] [OrderTopology L]
    [SeparableSpace L] (hJ : Countable {p : L × L // p.1 ⋖ p.2}) :
    Nonempty (L ↪o ℝ) := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := SeparableSpace.exists_countable_dense (α := L)
  let J : Set L := Set.range fun p : {p : L × L // p.1 ⋖ p.2} ↦ p.1.1
  have : Countable ↥(D ∪ J) := (hDcount.union (Set.countable_range _)).to_subtype
  obtain ⟨n, hn_inj⟩ := Countable.exists_injective_nat ↥(D ∪ J)
  let w : ↥(D ∪ J) → ℝ := fun e ↦ (1 / 2 : ℝ) ^ (n e)
  have hw_sum : Summable w := summable_geometric_two.comp_injective hn_inj
  have hw_pos : ∀ e, 0 < w e := fun e ↦ by positivity
  let term : L → ↥(D ∪ J) → ℝ := fun x e ↦ if e.1 < x then w e else 0
  have hterm_sum : ∀ x, Summable (term x) := fun x ↦
    Summable.of_nonneg_of_le
      (fun e ↦ by dsimp [term]; split_ifs <;> [exact (hw_pos e).le; exact le_rfl])
      (fun e ↦ by dsimp [term]; split_ifs <;> [exact le_rfl; exact (hw_pos e).le]) hw_sum
  refine ⟨OrderEmbedding.ofStrictMono (fun x ↦ ∑' e : ↥(D ∪ J), term x e) fun x y hxy ↦ ?_⟩
  have hle : term x ≤ term y := fun e ↦ by
    dsimp [term]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (h1.trans hxy))
    · exact (hw_pos e).le
    · exact le_rfl
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ↥(D ∪ J), term x e₀ < term y e₀ := by
    by_cases hIoo : (Set.Ioo x y).Nonempty
    · obtain ⟨d, ⟨hxd, hdy⟩, hdD⟩ := hDdense.inter_open_nonempty (Set.Ioo x y) isOpen_Ioo hIoo
      refine ⟨⟨d, Or.inl hdD⟩, ?_⟩
      dsimp [term]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxd.asymm h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hdy)]
      exact hw_pos _
    · have hcov : x ⋖ y := covBy_iff_Ioo_eq.mpr ⟨hxy, Set.not_nonempty_iff_eq_empty.mp hIoo⟩
      refine ⟨⟨x, Or.inr ⟨⟨(x, y), hcov⟩, rfl⟩⟩, ?_⟩
      dsimp [term]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl x h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hxy)]
      exact hw_pos _
  exact Summable.tsum_lt_tsum hle he₀ (hterm_sum x) (hterm_sum y)

/-- General characterization of real-embeddable linearly ordered topological spaces (LOTS):
a LOTS $L$ embeds order-preservingly into $\mathbb{R}$ if and only if it has the Suslin property,
is separable, and has at most countably many jumps $a \lessdot b$. -/
theorem suslinProperty_separable_countableJumps_iff_realEmbed {L : Type u}
    [LinearOrder L] [TopologicalSpace L] [OrderTopology L] :
    (HasSuslinProperty L ∧ SeparableSpace L ∧ Countable {p : L × L // p.1 ⋖ p.2}) ↔
      Nonempty (L ↪o ℝ) := by
  refine ⟨fun ⟨_, _, hJ⟩ ↦ nonempty_orderEmbedding_real_of_separable_countableJumps hJ, ?_⟩
  rintro ⟨f⟩
  have hsep : SeparableSpace L := separableSpace_of_orderEmbedding_real f
  exact ⟨HasSuslinProperty.of_separableSpace L, hsep, countable_jumps_of_orderEmbedding_real f⟩

/-- Densely ordered LOTS characterization: a densely ordered LOTS $L$ satisfies the Suslin
property and separability if and only if $L$ order-embeds into $\mathbb{R}$. -/
theorem suslinProperty_separable_iff_realEmbed {L : Type u}
    [LinearOrder L] [DenselyOrdered L] [TopologicalSpace L] [OrderTopology L] :
    (HasSuslinProperty L ∧ SeparableSpace L) ↔ Nonempty (L ↪o ℝ) := by
  have hJ : Countable {p : L × L // p.1 ⋖ p.2} := by
    have : IsEmpty {p : L × L // p.1 ⋖ p.2} :=
      ⟨fun ⟨⟨_, _⟩, h⟩ ↦ let ⟨_, hac, hcb⟩ := exists_between h.lt; h.2 hac hcb⟩
    infer_instance
  rw [← suslinProperty_separable_countableJumps_iff_realEmbed]
  exact ⟨fun ⟨hS, hsep⟩ ↦ ⟨hS, hsep, hJ⟩, fun ⟨hS, hsep, _⟩ ↦ ⟨hS, hsep⟩⟩

/-- Separability characterization on densely ordered LOTS: a densely ordered LOTS $L$ is separable
if and only if $L$ admits an order embedding into $\mathbb{R}$. -/
theorem separableSpace_iff_realEmbed_of_denselyOrdered {L : Type u}
    [LinearOrder L] [DenselyOrdered L] [TopologicalSpace L] [OrderTopology L] :
    SeparableSpace L ↔ Nonempty (L ↪o ℝ) := by
  rw [← suslinProperty_separable_iff_realEmbed]
  exact ⟨fun hsep ↦ ⟨HasSuslinProperty.of_separableSpace L, hsep⟩, fun h ↦ h.2⟩

/-- Every Suslin line admits no order embedding into $\mathbb{R}$. -/
theorem isEmpty_realEmbed_of_isSuslinLine {L : Type u} [LinearOrder L] [TopologicalSpace L]
    (h : IsSuslinLine L) : IsEmpty (L ↪o ℝ) := by
  have : OrderTopology L := h.orderTopology
  exact ⟨fun f ↦ h.not_separableSpace (separableSpace_of_orderEmbedding_real f)⟩

/-- On a densely ordered LOTS satisfying the Suslin property, being a Suslin line is equivalent
to admitting no order embedding into $\mathbb{R}$. -/
theorem isSuslinLine_iff_isEmpty_realEmbed {L : Type u}
    [LinearOrder L] [DenselyOrdered L] [TopologicalSpace L] [OrderTopology L]
    (hS : HasSuslinProperty L) : IsSuslinLine L ↔ IsEmpty (L ↪o ℝ) := by
  rw [isSuslinLine_iff, ← not_nonempty_iff, ← separableSpace_iff_realEmbed_of_denselyOrdered]
  exact ⟨fun h ↦ h.2.2, fun hnot ↦ ⟨inferInstance, hS, hnot⟩⟩

/-- Sharpness witness: the double-arrow order $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Fin}\ 2$
is separable in its order topology (with countable dense subset $\mathbb{Q} \times \{0\}$). -/
theorem separableSpace_realProdLexFinTwo :
    @SeparableSpace (ℝ ×ₗ Fin 2) (Preorder.topology (ℝ ×ₗ Fin 2)) := by
  let _ : TopologicalSpace (ℝ ×ₗ Fin 2) := Preorder.topology (ℝ ×ₗ Fin 2)
  have : OrderTopology (ℝ ×ₗ Fin 2) := ⟨rfl⟩
  have : NoMinOrder (ℝ ×ₗ Fin 2) := ⟨fun p ↦
    ⟨toLex ((ofLex p).1 - 1, 0), Prod.Lex.lt_iff.mpr (Or.inl (sub_one_lt _))⟩⟩
  have : NoMaxOrder (ℝ ×ₗ Fin 2) := ⟨fun p ↦
    ⟨toLex ((ofLex p).1 + 1, 0), Prod.Lex.lt_iff.mpr (Or.inl (lt_add_one _))⟩⟩
  let D : Set (ℝ ×ₗ Fin 2) := Set.range fun q : ℚ ↦ toLex ((q : ℝ), (0 : Fin 2))
  refine ⟨⟨D, Set.countable_range _, dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_⟩⟩
  obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset (a := x) (s := U)).mp (hU.mem_nhds hxU)
  have hord : (ofLex a).1 < (ofLex x).1 ∨ (ofLex x).1 < (ofLex b).1 := by
    rcases Prod.Lex.lt_iff.mp hax with h1 | ⟨_, h1i⟩
    · exact Or.inl h1
    · rcases Prod.Lex.lt_iff.mp hxb with h2 | ⟨_, h2i⟩
      · exact Or.inr h2
      · omega
  rcases hord with h1 | h2
  · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn h1
    exact ⟨toLex ((q : ℝ), 0), hsub ⟨Prod.Lex.lt_iff.mpr (Or.inl haq),
      (Prod.Lex.lt_iff.mpr (Or.inl hqx)).trans hxb⟩, ⟨q, rfl⟩⟩
  · obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn h2
    exact ⟨toLex ((q : ℝ), 0), hsub ⟨hax.trans (Prod.Lex.lt_iff.mpr (Or.inl hxq)),
      Prod.Lex.lt_iff.mpr (Or.inl hqb)⟩, ⟨q, rfl⟩⟩

/-- Sharpness witness: despite being separable with the Suslin property,
$\mathbb{R} \times_{\mathrm{lex}} \mathrm{Fin}\ 2$ admits no order embedding into $\mathbb{R}$
because it has uncountably many jumps $((r, 0), (r, 1))$. -/
theorem isEmpty_realProdLexFinTwo_orderEmbedding_real : IsEmpty ((ℝ ×ₗ Fin 2) ↪o ℝ) := by
  refine ⟨fun f ↦ ?_⟩
  have h01 : ∀ r : ℝ, toLex (r, (0 : Fin 2)) < toLex (r, (1 : Fin 2)) := fun r ↦
    Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Nat.zero_lt_one⟩)
  let q : ℝ → ℚ := fun r ↦ Classical.choose (exists_rat_btwn (f.strictMono (h01 r)))
  have hq : ∀ r : ℝ, f (toLex (r, (0 : Fin 2))) < (q r : ℝ) ∧
      (q r : ℝ) < f (toLex (r, (1 : Fin 2))) := fun r ↦
    Classical.choose_spec (exists_rat_btwn (f.strictMono (h01 r)))
  have hinj : Function.Injective q := fun r₁ r₂ heq ↦ by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have h12 : f (toLex (r₁, (1 : Fin 2))) < f (toLex (r₂, (0 : Fin 2))) :=
        f.strictMono (Prod.Lex.lt_iff.mpr (Or.inl hlt))
      exact absurd ((hq r₁).2.trans h12) (heq ▸ (hq r₂).1).not_gt
    · rfl
    · have h21 : f (toLex (r₂, (1 : Fin 2))) < f (toLex (r₁, (0 : Fin 2))) :=
        f.strictMono (Prod.Lex.lt_iff.mpr (Or.inl hgt))
      exact absurd ((hq r₂).2.trans h21) (heq.symm ▸ (hq r₁).1).not_gt
  exact not_countable (Function.Injective.countable hinj)
end SuslinRealEmbed
end PaperLib.Order.LinearOrder.HausdorffDenseShuffle
