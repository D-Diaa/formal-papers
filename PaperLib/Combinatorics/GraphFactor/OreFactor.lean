module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Hoffman

/-!
# Ore's Bipartite $(f, f)$-Factor Theorem

This module proves Ore's characterization of $(f, f)$-factors (spanning subgraphs with prescribed
exact vertex degrees $f : V \to \mathbb{N}$) in finite bipartite simple graphs via Hoffman's
circulation theorem (`TauCeti.ExcessFlow.exists_mem_of_forall_cut_zero`).

Given a finite simple graph $H$ on $V$ equipped with a covering bipartition $X \sqcup Y = V$
(`H.IsBipartiteWith (X : Set V) (Y : Set V)` and `X ∪ Y = Finset.univ`) and a balanced target
degree function `f : V → ℕ` satisfying `∑ x ∈ X, f x = ∑ y ∈ Y, f y`, we form the directed
network on `V' := {x : V // x ∈ X} ⊕ {y : V // y ∈ Y}` with one unit-capacity arrow from `.inl x`
to `.inr y` whenever `H.Adj x.1 y.1` and prescribed excess `-(f x : ℤ)` at `.inl x` and `(f y : ℤ)`
at `.inr y`. Integral feasible assignments take values in `{0, 1}` on every arrow and correspond
directly to spanning subgraphs `F ≤ H` satisfying `F.degree v = f v` for every vertex `v`, while
Hoffman's cut condition reduces to Ore's cut inequality over all `S ⊆ X` and `T ⊆ Y`.

## Main declarations

- `SimpleGraph.isGFFactor_self_iff`, `SimpleGraph.isGFFactor_self_iff_degree`,
  `SimpleGraph.hasGFFactor_self_iff`, `SimpleGraph.hasGFFactor_const_iff_exists_isKFactor`:
  degree and $k$-factor characterizations of $(f, f)$-factors.
- `SimpleGraph.HasGFFactor.sum_eq_of_isBipartiteWith`,
  `SimpleGraph.HasGFFactor.forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.HasGFFactor.forall_interedges_sdiff_of_isBipartiteWith`:
  necessity of the balanced part-sum identity and both forms of Ore's cut condition.
- `SimpleGraph.hasGFFactor_of_forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.hasGFFactor_of_forall_interedges_sdiff_of_isBipartiteWith`,
  `SimpleGraph.hasGFFactor_iff_forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith`,
  `SimpleGraph.hasGFFactor_iff_sum_eq_and_forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.hasGFFactor_iff_sum_eq_and_forall_interedges_sdiff_of_isBipartiteWith`:
  Ore's bipartite $(f, f)$-factor theorem in both total-sum and subtraction-free `Y \ T` forms.
- `SimpleGraph.exists_subgraph_degree_eq_of_isBipartiteWith`,
  `SimpleGraph.exists_subgraph_degree_eq_of_forall_interedges_sdiff_of_isBipartiteWith`,
  `SimpleGraph.exists_kFactor_of_forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.exists_kFactor_iff_forall_interedges_of_isBipartiteWith`,
  `SimpleGraph.exists_kFactor_iff_forall_interedges_sdiff_of_isBipartiteWith`:
  explicit `SimpleGraph.degree` and constant-$k$ factor corollaries.
- Concrete `[Nontrivial]` positive and sharpness witnesses on
  `completeBipartiteGraph (Fin 2) (Fin 2)`.
-/

@[expose] public section

namespace SimpleGraph

section BasicAPI

variable {V : Type*}

/-- A spanning subgraph `F` is an `(f, f)`-factor of `H` if and only if `F ≤ H` and every
vertex `v` has neighbor-set cardinality equal to `f v`. -/
theorem isGFFactor_self_iff {F H : SimpleGraph V} {f : V → ℕ} :
    F.IsGFFactor f f H ↔ F ≤ H ∧ ∀ v : V, (F.neighborSet v).ncard = f v := by
  rw [isGFFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Degree characterization of `SimpleGraph.IsGFFactor f f` for a locally finite subgraph `F`. -/
theorem isGFFactor_self_iff_degree {F H : SimpleGraph V} {f : V → ℕ} [F.LocallyFinite] :
    F.IsGFFactor f f H ↔ F ≤ H ∧ ∀ v : V, F.degree v = f v := by
  simp_rw [isGFFactor_self_iff, F.ncard_neighborSet]

/-- A graph `H` has an `(f, f)`-factor if and only if it admits a spanning subgraph `F ≤ H`
with `(F.neighborSet v).ncard = f v` for every vertex `v`. -/
theorem hasGFFactor_self_iff {H : SimpleGraph V} {f : V → ℕ} :
    H.HasGFFactor f f ↔ ∃ F : SimpleGraph V, F ≤ H ∧ ∀ v : V, (F.neighborSet v).ncard = f v := by
  simp_rw [hasGFFactor_iff, isGFFactor_self_iff]

/-- On a finite vertex type, a constant `(k, k)`-factor is equivalent to a `k`-factor
(`SimpleGraph.IsKFactor H F k`). -/
theorem hasGFFactor_const_iff_exists_isKFactor [Finite V] {H : SimpleGraph V} {k : ℕ} :
    H.HasGFFactor (fun _ ↦ k) (fun _ ↦ k) ↔ ∃ F : SimpleGraph V, H.IsKFactor F k := by
  rw [hasGFFactor_self_iff]
  refine exists_congr fun F ↦ ?_
  rw [isKFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hfin : (F.neighborSet v).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq, Nat.cast_inj]

end BasicAPI

section Necessity

variable {V : Type*}

private lemma isBipartiteWith_of_le {F H : SimpleGraph V} {s t : Set V}
    (hFH : F ≤ H) (hbip : H.IsBipartiteWith s t) : F.IsBipartiteWith s t where
  disjoint := hbip.disjoint
  mem_of_adj _ _ hadj := hbip.mem_of_adj (hFH hadj)

/-- If a bipartite graph `H` with finite parts `X` and `Y` has an `(f, f)`-factor, then the
target degree sums over `X` and `Y` are equal. -/
theorem HasGFFactor.sum_eq_of_isBipartiteWith [Finite V] {H : SimpleGraph V}
    {X Y : Finset V} (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) {f : V → ℕ}
    (hf : H.HasGFFactor f f) : ∑ x ∈ X, f x = ∑ y ∈ Y, f y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨F, hFH, hdeg⟩ := hasGFFactor_self_iff.mp hf
  have hFbip := isBipartiteWith_of_le hFH hbip
  have hFdeg : ∀ v : V, F.degree v = f v := fun v ↦ (F.ncard_neighborSet v).symm.trans (hdeg v)
  calc
    ∑ x ∈ X, f x = ∑ x ∈ X, F.degree x := Finset.sum_congr rfl fun x _ ↦ (hFdeg x).symm
    _ = ∑ y ∈ Y, F.degree y := isBipartiteWith_sum_degrees_eq hFbip
    _ = ∑ y ∈ Y, f y := Finset.sum_congr rfl fun y _ ↦ hFdeg y

private lemma sum_degree_eq_card_interedges [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {X Y S : Finset V}
    (hFbip : F.IsBipartiteWith (X : Set V) (Y : Set V)) (hSX : S ⊆ X) :
    ∑ x ∈ S, F.degree x = (F.interedges S Y).card := by
  classical
  have hpart : ∀ x ∈ S, F.degree x = (Y.filter fun y ↦ F.Adj x y).card := fun x hx ↦ by
    rw [← F.card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hFbip (hSX hx)]
  rw [Finset.sum_congr rfl hpart]
  have hinter : F.interedges S Y =
      S.biUnion fun x ↦
        (Y.filter fun y ↦ F.Adj x y).map ⟨(x, ·), Prod.mk_right_injective x⟩ := by
    ext ⟨a, b⟩
    simp [SimpleGraph.mem_interedges_iff]
  rw [hinter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_map]
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk, Prod.mk.injEq]
      at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, _⟩
    rcases h₂ with ⟨_, _, h2, _⟩
    exact hne h2.symm

private lemma card_interedges_eq_sum_degree_right [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {X Y T : Finset V}
    (hFbip : F.IsBipartiteWith (X : Set V) (Y : Set V)) (hTY : T ⊆ Y) :
    (F.interedges X T).card = ∑ y ∈ T, F.degree y := by
  have : Std.Symm F.Adj := F.symm
  rw [SimpleGraph.interedges, Rel.card_interedges_comm (r := F.Adj) X T]
  exact (sum_degree_eq_card_interedges hFbip.symm hTY).symm

/-- **Necessity of Ore's cut condition (subtraction-free `Y \ T` form)**: if a finite bipartite
graph `H` with parts `X` and `Y` has an `(f, f)`-factor, then every `S ⊆ X` and `T ⊆ Y` satisfy
`∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card`. -/
theorem HasGFFactor.forall_interedges_sdiff_of_isBipartiteWith [Finite V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V}
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) {f : V → ℕ}
    (hf : H.HasGFFactor f f) :
    ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨F, hFH, hdeg⟩ := hasGFFactor_self_iff.mp hf
  have hFbip := isBipartiteWith_of_le hFH hbip
  have hFdeg : ∀ v : V, F.degree v = f v := fun v ↦ (F.ncard_neighborSet v).symm.trans (hdeg v)
  intro S hSX T hTY
  have hS_eq : ∑ x ∈ S, f x = (F.interedges S Y).card := by
    rw [← sum_degree_eq_card_interedges hFbip hSX]
    exact Finset.sum_congr rfl fun x _ ↦ (hFdeg x).symm
  have hsplit : F.interedges S Y = F.interedges S (Y \ T) ∪ F.interedges S T := by
    have hY : Y = (Y \ T) ∪ T := (Finset.sdiff_union_of_subset hTY).symm
    conv_lhs => rw [hY]
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
    tauto
  have hdisj : Disjoint (F.interedges S (Y \ T)) (F.interedges S T) :=
    F.interedges_disjoint_right S Finset.sdiff_disjoint
  have hcard_split : (F.interedges S Y).card =
      (F.interedges S (Y \ T)).card + (F.interedges S T).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hle_left : (F.interedges S (Y \ T)).card ≤ ∑ y ∈ Y \ T, f y := by
    calc
      (F.interedges S (Y \ T)).card ≤ (F.interedges X (Y \ T)).card :=
        Finset.card_le_card (F.interedges_mono hSX Finset.Subset.rfl)
      _ = ∑ y ∈ Y \ T, F.degree y :=
        card_interedges_eq_sum_degree_right hFbip Finset.sdiff_subset
      _ = ∑ y ∈ Y \ T, f y := Finset.sum_congr rfl fun y _ ↦ hFdeg y
  have hle_right : (F.interedges S T).card ≤ (H.interedges S T).card := by
    refine Finset.card_le_card fun e he ↦ ?_
    rw [SimpleGraph.mem_interedges_iff] at he ⊢
    exact ⟨he.1, he.2.1, hFH he.2.2⟩
  omega

/-- **Necessity of Ore's cut condition (total-sum form)**: if a finite bipartite graph `H` with
parts `X` and `Y` has an `(f, f)`-factor, then every `S ⊆ X` and `T ⊆ Y` satisfy
`∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card`. -/
theorem HasGFFactor.forall_interedges_of_isBipartiteWith [Finite V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V}
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) {f : V → ℕ}
    (hf : H.HasGFFactor f f) :
    ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card := by
  classical
  have hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y := hf.sum_eq_of_isBipartiteWith hbip
  intro S hSX T hTY
  have hsdiff := hf.forall_interedges_sdiff_of_isBipartiteWith hbip S hSX T hTY
  have hY : ∑ y ∈ Y \ T, f y + ∑ y ∈ T, f y = ∑ y ∈ Y, f y := Finset.sum_sdiff hTY
  omega

end Necessity

section NetworkSufficiency

open TauCeti

private def oreHom {V : Type*} (H : SimpleGraph V) (X Y : Finset V) :
    {x : V // x ∈ X} ⊕ {y : V // y ∈ Y} →
    {x : V // x ∈ X} ⊕ {y : V // y ∈ Y} → Type
  | .inl x, .inr y => PLift (H.Adj x.1 y.1)
  | _, _ => PEmpty

private def oreArrow {V : Type*} {H : SimpleGraph V} {X Y : Finset V}
    {x : {x : V // x ∈ X}} {y : {y : V // y ∈ Y}} (h : H.Adj x.1 y.1) :
    oreHom H X Y (.inl x) (.inr y) :=
  ⟨h⟩

private instance instIsEmptyOreHomInl {V : Type*} {H : SimpleGraph V} {X Y : Finset V}
    (x x' : {x : V // x ∈ X}) : IsEmpty (oreHom H X Y (.inl x) (.inl x')) :=
  inferInstanceAs (IsEmpty PEmpty)

private instance instIsEmptyOreHomInr {V : Type*} {H : SimpleGraph V} {X Y : Finset V}
    (y : {y : V // y ∈ Y}) (z : {x : V // x ∈ X} ⊕ {y : V // y ∈ Y}) :
    IsEmpty (oreHom H X Y (.inr y) z) :=
  inferInstanceAs (IsEmpty PEmpty)

private instance instFintypeOreHom {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Finset V} : ∀ u v, Fintype (oreHom H X Y u v)
  | .inl x, .inr y => inferInstanceAs (Fintype (PLift (H.Adj x.1 y.1)))
  | .inl _, .inl _ => inferInstanceAs (Fintype PEmpty)
  | .inr _, _ => inferInstanceAs (Fintype PEmpty)

private lemma oreHom_arrowSum_eq {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Finset V} {K : Type*} [AddCommMonoid K] (g : Assignment (oreHom H X Y) K)
    (A B : Finset ({x : V // x ∈ X} ⊕ {y : V // y ∈ Y})) :
    arrowSum g A B =
      ∑ x ∈ A.toLeft, ∑ y ∈ B.toRight, ∑ e : oreHom H X Y (.inl x) (.inr y), g e := by
  simp [arrowSum_def, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]

private lemma oreHom_excessAt_inl {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Finset V} {K : Type*} [AddCommGroup K] (g : Assignment (oreHom H X Y) K)
    (x : {x : V // x ∈ X}) :
    excessAt g (.inl x) = -∑ y, ∑ e : oreHom H X Y (.inl x) (.inr y), g e := by
  simp [excessAt_def, Fintype.sum_sum_type]

private lemma oreHom_excessAt_inr {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Finset V} {K : Type*} [AddCommGroup K] (g : Assignment (oreHom H X Y) K)
    (y : {y : V // y ∈ Y}) :
    excessAt g (.inr y) = ∑ x, ∑ e : oreHom H X Y (.inl x) (.inr y), g e := by
  simp [excessAt_def, Fintype.sum_sum_type]

private lemma sum_subtype_eq {V : Type*} {M : Type*} [AddCommMonoid M]
    (X : Finset V) (g : V → M) : ∑ x : {x : V // x ∈ X}, g x.1 = ∑ x ∈ X, g x := by
  classical
  have himg : (Finset.univ : Finset {x : V // x ∈ X}).image Subtype.val = X := by
    ext x; simp
  conv_rhs => rw [← himg, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]

private lemma oreHom_arrowSum_one_eq_card_interedges {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V}
    (W : Finset ({x : V // x ∈ X} ⊕ {y : V // y ∈ Y})) :
    arrowSum (fun u v (_ : oreHom H X Y u v) ↦ (1 : ℤ)) Wᶜ W =
      ((H.interedges (Wᶜ.toLeft.image Subtype.val) (W.toRight.image Subtype.val)).card : ℤ) := by
  rw [oreHom_arrowSum_eq]
  have hinner : ∀ (x : {x : V // x ∈ X}) (y : {y : V // y ∈ Y}),
      (∑ _ : oreHom H X Y (.inl x) (.inr y), (1 : ℤ)) = if H.Adj x.1 y.1 then 1 else 0 := by
    intro x y
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    by_cases hadj : H.Adj x.1 y.1
    · have : Unique (oreHom H X Y (.inl x) (.inr y)) :=
        { default := oreArrow hadj, uniq := fun _ ↦ rfl }
      simp [hadj]
    · have : IsEmpty (oreHom H X Y (.inl x) (.inr y)) := ⟨fun p ↦ hadj p.down⟩
      simp [hadj]
  simp_rw [hinner]
  rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
  push_cast
  have h1 :
      ∑ x ∈ Wᶜ.toLeft.image (Subtype.val : {x : V // x ∈ X} → V),
          ∑ y ∈ W.toRight.image (Subtype.val : {y : V // y ∈ Y} → V),
            (if H.Adj x y then (1 : ℤ) else 0) =
        ∑ x ∈ Wᶜ.toLeft,
          ∑ y ∈ W.toRight.image (Subtype.val : {y : V // y ∈ Y} → V),
            (if H.Adj x.1 y then (1 : ℤ) else 0) :=
    Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
  rw [h1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (Finset.sum_image (f := fun y : V ↦ if H.Adj x y then (1 : ℤ) else 0)
    (g := (Subtype.val : {y : V // y ∈ Y} → V)) (fun _ _ _ _ h ↦ Subtype.ext h)).symm

private lemma sum_subtype_toLeft_add_compl {V : Type*} [DecidableEq V]
    {X Y : Finset V} (f : V → ℕ)
    (W : Finset ({x : V // x ∈ X} ⊕ {y : V // y ∈ Y})) :
    ∑ x ∈ W.toLeft, (f x.1 : ℤ) + ∑ x ∈ Wᶜ.toLeft, (f x.1 : ℤ) = ∑ x ∈ X, (f x : ℤ) := by
  have hcompl : Wᶜ.toLeft = W.toLeftᶜ := by ext x; simp
  rw [hcompl, Finset.sum_add_sum_compl]
  exact sum_subtype_eq X (fun x ↦ (f x : ℤ))

/-- **Sufficiency of Ore's cut condition (total-sum form)**: if `(X, Y)` partitions `V` as a
bipartition of `H`, `∑ x ∈ X, f x = ∑ y ∈ Y, f y`, and every `S ⊆ X`, `T ⊆ Y` satisfies
`∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card`, then `H` has an
`(f, f)`-factor. -/
theorem hasGFFactor_of_forall_interedges_of_isBipartiteWith
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Finset V} (hcov : X ∪ Y = Finset.univ)
    (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V)) {f : V → ℕ}
    (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y)
    (hcut : ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card) :
    H.HasGFFactor f f := by
  let V' := {x : V // x ∈ X} ⊕ {y : V // y ∈ Y}
  let cap : Assignment (oreHom H X Y) ℤ := fun _ _ _ ↦ 1
  let b : V' → ℤ := Sum.elim (fun x ↦ -(f x.1 : ℤ)) (fun y ↦ (f y.1 : ℤ))
  have hcap : 0 ≤ cap := fun _ _ _ ↦ zero_le_one
  have hb_bal : ∑ v : V', b v = 0 := by
    rw [Fintype.sum_sum_type]
    have hX := sum_subtype_eq X (fun x ↦ (f x : ℤ))
    have hY := sum_subtype_eq Y (fun y ↦ (f y : ℤ))
    simp only [b, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    rw [hX, hY]
    have hsumZ : ∑ x ∈ X, (f x : ℤ) = ∑ y ∈ Y, (f y : ℤ) := by exact_mod_cast hsum
    omega
  have hcut' : ∀ W : Finset V', ∑ v ∈ W, b v ≤ arrowSum cap Wᶜ W := by
    intro W
    let S : Finset V := Wᶜ.toLeft.image Subtype.val
    let T : Finset V := W.toRight.image Subtype.val
    have hSX : S ⊆ X := fun x hx ↦ by
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hx
      exact x'.2
    have hTY : T ⊆ Y := fun y hy ↦ by
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy
      exact y'.2
    have hcutST : ∑ x ∈ S, (f x : ℤ) + ∑ y ∈ T, (f y : ℤ) ≤
        ∑ x ∈ X, (f x : ℤ) + ((H.interedges S T).card : ℤ) := by
      exact_mod_cast hcut S hSX T hTY
    have hsumS : ∑ x ∈ S, (f x : ℤ) = ∑ x ∈ Wᶜ.toLeft, (f x.1 : ℤ) :=
      Finset.sum_image fun a _ b _ h ↦ Subtype.ext h
    have hsumT : ∑ y ∈ T, (f y : ℤ) = ∑ y ∈ W.toRight, (f y.1 : ℤ) :=
      Finset.sum_image fun a _ b _ h ↦ Subtype.ext h
    have hpart := sum_subtype_toLeft_add_compl f W
    have hW_sum : ∑ v ∈ W, b v =
        -(∑ x ∈ W.toLeft, (f x.1 : ℤ)) + ∑ y ∈ W.toRight, (f y.1 : ℤ) := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
      simp [b]
    have har : arrowSum cap Wᶜ W = ((H.interedges S T).card : ℤ) :=
      oreHom_arrowSum_one_eq_card_interedges W
    rw [hW_sum, har]
    omega
  obtain ⟨flow, -⟩ := ExcessFlow.exists_mem_of_forall_cut_zero hcap hb_bal hcut'
    (⊤ : AddSubgroup ℤ) (fun _ _ _ ↦ AddSubgroup.mem_top _) (fun _ ↦ AddSubgroup.mem_top _)
  have hflow_01 : ∀ ⦃u v : V'⦄ (e : oreHom H X Y u v), flow.val e = 0 ∨ flow.val e = 1 := by
    intro u v e
    have h0 : 0 ≤ flow.val e := flow.mem_Icc.1 _ _ e
    have h1 : flow.val e ≤ 1 := flow.mem_Icc.2 _ _ e
    omega
  let F : SimpleGraph V :=
    { Adj := fun u v ↦
        (∃ (hu : u ∈ X) (hv : v ∈ Y) (hadj : H.Adj u v),
          flow.val (oreArrow (H := H) (X := X) (Y := Y)
            (x := ⟨u, hu⟩) (y := ⟨v, hv⟩) hadj) = 1) ∨
        (∃ (hu : u ∈ Y) (hv : v ∈ X) (hadj : H.Adj v u),
          flow.val (oreArrow (H := H) (X := X) (Y := Y)
            (x := ⟨v, hv⟩) (y := ⟨u, hu⟩) hadj) = 1)
      symm.symm := by
        rintro u v (⟨hu, hv, hadj, hf⟩ | ⟨hu, hv, hadj, hf⟩)
        · exact Or.inr ⟨hv, hu, hadj, hf⟩
        · exact Or.inl ⟨hv, hu, hadj, hf⟩
      loopless.irrefl := by
        rintro v (⟨_, _, hadj, _⟩ | ⟨_, _, hadj, _⟩) <;> exact H.loopless.irrefl v hadj }
  have hFH : F ≤ H := by
    rintro u v (⟨_, _, hadj, _⟩ | ⟨_, _, hadj, _⟩)
    · exact hadj
    · exact hadj.symm
  rw [hasGFFactor_self_iff]
  refine ⟨F, hFH, fun v ↦ ?_⟩
  classical
  rw [F.ncard_neighborSet]
  have hXY : v ∈ X ∨ v ∈ Y := by
    have hv : v ∈ X ∪ Y := hcov ▸ Finset.mem_univ v
    exact Finset.mem_union.mp hv
  rcases hXY with hvX | hvY
  · have hv_notY : v ∉ Y := Set.disjoint_left.mp hbip.disjoint hvX
    have hdeg_eq : (F.degree v : ℤ) =
        ∑ y : {y : V // y ∈ Y},
          ∑ e : oreHom H X Y (.inl ⟨v, hvX⟩) (.inr y), flow.val e := by
      have hfilter : F.degree v = ∑ y : {y : V // y ∈ Y}, if F.Adj v y.1 then 1 else 0 := by
        rw [← F.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
        have hdisj_sum :
            ∑ w : V, (if F.Adj v w then 1 else 0) =
              ∑ y ∈ Y, (if F.Adj v y then 1 else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ Y) fun w _ hwY ↦ ?_).symm
          have hnot : ¬ F.Adj v w := by
            rintro (⟨_, hwY', _⟩ | ⟨hvY, _⟩)
            · exact hwY hwY'
            · exact hv_notY hvY
          simp [hnot]
        rw [hdisj_sum, ← sum_subtype_eq Y (fun y ↦ if F.Adj v y then 1 else 0)]
      rw [hfilter]
      push_cast
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : H.Adj v y.1
      · let e : oreHom H X Y (.inl ⟨v, hvX⟩) (.inr y) := oreArrow hadj
        have huniq : Unique (oreHom H X Y (.inl ⟨v, hvX⟩) (.inr y)) :=
          { default := e, uniq := fun _ ↦ rfl }
        have hsum_e : ∑ e' : oreHom H X Y (.inl ⟨v, hvX⟩) (.inr y), flow.val e' = flow.val e :=
          Fintype.sum_unique _
        rw [hsum_e]
        rcases hflow_01 e with he0 | he1
        · have hnot : ¬ F.Adj v y.1 := by
            rintro (⟨hv', hy', hadj', hf'⟩ | ⟨hvY, _⟩)
            · have heq : oreArrow (H := H) (X := X) (Y := Y)
                  (x := ⟨v, hv'⟩) (y := ⟨y.1, hy'⟩) hadj' = e := rfl
              rw [heq, he0] at hf'
              exact zero_ne_one hf'
            · exact hv_notY hvY
          simp [hnot, he0]
        · have hFadj : F.Adj v y.1 := Or.inl ⟨hvX, y.2, hadj, he1⟩
          simp [hFadj, he1]
      · have hempty : IsEmpty (oreHom H X Y (.inl ⟨v, hvX⟩) (.inr y)) := ⟨fun p ↦ hadj p.down⟩
        have hnot : ¬ F.Adj v y.1 := by
          rintro (⟨_, _, hadj', _⟩ | ⟨hvY, _⟩)
          · exact hadj hadj'
          · exact hv_notY hvY
        simp [hnot]
    have hex : excessAt flow.val (.inl ⟨v, hvX⟩) = -(f v : ℤ) := flow.excessAt_eq _
    rw [oreHom_excessAt_inl] at hex
    omega
  · have hv_notX : v ∉ X := Set.disjoint_right.mp hbip.disjoint hvY
    have hdeg_eq : (F.degree v : ℤ) =
        ∑ x : {x : V // x ∈ X},
          ∑ e : oreHom H X Y (.inl x) (.inr ⟨v, hvY⟩), flow.val e := by
      have hfilter : F.degree v = ∑ x : {x : V // x ∈ X}, if F.Adj v x.1 then 1 else 0 := by
        rw [← F.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
        have hdisj_sum :
            ∑ w : V, (if F.Adj v w then 1 else 0) =
              ∑ x ∈ X, (if F.Adj v x then 1 else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ X) fun w _ hwX ↦ ?_).symm
          have hnot : ¬ F.Adj v w := by
            rintro (⟨hvX, _⟩ | ⟨_, hwX', _⟩)
            · exact hv_notX hvX
            · exact hwX hwX'
          simp [hnot]
        rw [hdisj_sum, ← sum_subtype_eq X (fun x ↦ if F.Adj v x then 1 else 0)]
      rw [hfilter]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hadj : H.Adj x.1 v
      · let e : oreHom H X Y (.inl x) (.inr ⟨v, hvY⟩) := oreArrow hadj
        have huniq : Unique (oreHom H X Y (.inl x) (.inr ⟨v, hvY⟩)) :=
          { default := e, uniq := fun _ ↦ rfl }
        have hsum_e : ∑ e' : oreHom H X Y (.inl x) (.inr ⟨v, hvY⟩), flow.val e' = flow.val e :=
          Fintype.sum_unique _
        rw [hsum_e]
        rcases hflow_01 e with he0 | he1
        · have hnot : ¬ F.Adj v x.1 := by
            rintro (⟨hvX, _⟩ | ⟨hv', hx', hadj', hf'⟩)
            · exact hv_notX hvX
            · have heq : oreArrow (H := H) (X := X) (Y := Y)
                  (x := ⟨x.1, hx'⟩) (y := ⟨v, hv'⟩) hadj' = e := rfl
              rw [heq, he0] at hf'
              exact zero_ne_one hf'
          simp [hnot, he0]
        · have hFadj : F.Adj v x.1 := Or.inr ⟨hvY, x.2, hadj, he1⟩
          simp [hFadj, he1]
      · have hempty : IsEmpty (oreHom H X Y (.inl x) (.inr ⟨v, hvY⟩)) := ⟨fun p ↦ hadj p.down⟩
        have hnot : ¬ F.Adj v x.1 := by
          rintro (⟨hvX, _⟩ | ⟨_, _, hadj', _⟩)
          · exact hv_notX hvX
          · exact hadj hadj'
        simp [hnot]
    have hex : excessAt flow.val (.inr ⟨v, hvY⟩) = (f v : ℤ) := flow.excessAt_eq _
    rw [oreHom_excessAt_inr] at hex
    omega

end NetworkSufficiency

section OreTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {X Y : Finset V}

/-- **Ore's bipartite $(f, f)$-factor theorem (total-sum characterization)**: for a finite
bipartite graph `H` with covering bipartition `(X, Y)` and balanced target degrees
`∑ x ∈ X, f x = ∑ y ∈ Y, f y`, `H` has an `(f, f)`-factor if and only if
`∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card` for all `S ⊆ X` and
`T ⊆ Y`. -/
theorem hasGFFactor_iff_forall_interedges_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {f : V → ℕ} (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y) :
    H.HasGFFactor f f ↔
      ∀ S ⊆ X, ∀ T ⊆ Y,
        ∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card :=
  ⟨fun hf ↦ hf.forall_interedges_of_isBipartiteWith hbip,
    hasGFFactor_of_forall_interedges_of_isBipartiteWith hcov hbip hsum⟩

/-- **Ore's bipartite $(f, f)$-factor theorem (subtraction-free `Y \ T` form)**: for a finite
bipartite graph `H` with covering bipartition `(X, Y)` and balanced target degrees
`∑ x ∈ X, f x = ∑ y ∈ Y, f y`, `H` has an `(f, f)`-factor if and only if
`∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card` for all `S ⊆ X` and `T ⊆ Y`. -/
theorem hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {f : V → ℕ} (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y) :
    H.HasGFFactor f f ↔
      ∀ S ⊆ X, ∀ T ⊆ Y,
        ∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card := by
  rw [hasGFFactor_iff_forall_interedges_of_isBipartiteWith hcov hbip hsum]
  refine forall₂_congr fun S _ ↦ forall₂_congr fun T hTY ↦ ?_
  have hsplit : ∑ y ∈ Y \ T, f y + ∑ y ∈ T, f y = ∑ y ∈ Y, f y := Finset.sum_sdiff hTY
  omega

/-- **Sufficiency of Ore's cut condition (`Y \ T` form)**. -/
theorem hasGFFactor_of_forall_interedges_sdiff_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {f : V → ℕ} (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y)
    (hcut : ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card) :
    H.HasGFFactor f f :=
  (hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith hcov hbip hsum).mpr hcut

/-- Unconditional form of Ore's bipartite $(f, f)$-factor theorem combining the part-sum balance
condition and the total-sum cut condition. -/
theorem hasGFFactor_iff_sum_eq_and_forall_interedges_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (f : V → ℕ) :
    H.HasGFFactor f f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ S ⊆ X, ∀ T ⊆ Y,
          ∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card :=
  ⟨fun hf ↦ ⟨hf.sum_eq_of_isBipartiteWith hbip, hf.forall_interedges_of_isBipartiteWith hbip⟩,
    fun ⟨hsum, hcut⟩ ↦ hasGFFactor_of_forall_interedges_of_isBipartiteWith hcov hbip hsum hcut⟩

/-- Unconditional form of Ore's bipartite $(f, f)$-factor theorem combining the part-sum balance
condition and the subtraction-free `Y \ T` cut condition. -/
theorem hasGFFactor_iff_sum_eq_and_forall_interedges_sdiff_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (f : V → ℕ) :
    H.HasGFFactor f f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ S ⊆ X, ∀ T ⊆ Y,
          ∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card :=
  ⟨fun hf ↦ ⟨hf.sum_eq_of_isBipartiteWith hbip,
      hf.forall_interedges_sdiff_of_isBipartiteWith hbip⟩,
    fun ⟨hsum, hcut⟩ ↦
      hasGFFactor_of_forall_interedges_sdiff_of_isBipartiteWith hcov hbip hsum hcut⟩

/-- **Degree-sequence subgraph corollary of Ore's theorem**: under Ore's cut condition and balanced
part sums, `H` admits a decidable spanning subgraph `F ≤ H` satisfying `F.degree v = f v` at every
vertex `v`. -/
theorem exists_subgraph_degree_eq_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {f : V → ℕ} (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y)
    (hcut : ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x + ∑ y ∈ T, f y ≤ ∑ x ∈ X, f x + (H.interedges S T).card) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), F ≤ H ∧ ∀ v : V, F.degree v = f v := by
  classical
  obtain ⟨F, hFH, hdeg⟩ := hasGFFactor_self_iff.mp
    (hasGFFactor_of_forall_interedges_of_isBipartiteWith hcov hbip hsum hcut)
  refine ⟨F, inferInstance, hFH, fun v ↦ ?_⟩
  rw [← F.ncard_neighborSet v]
  exact hdeg v

/-- Subtraction-free `Y \ T` variant of
`SimpleGraph.exists_subgraph_degree_eq_of_isBipartiteWith`. -/
theorem exists_subgraph_degree_eq_of_forall_interedges_sdiff_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {f : V → ℕ} (hsum : ∑ x ∈ X, f x = ∑ y ∈ Y, f y)
    (hcut : ∀ S ⊆ X, ∀ T ⊆ Y,
      ∑ x ∈ S, f x ≤ ∑ y ∈ Y \ T, f y + (H.interedges S T).card) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), F ≤ H ∧ ∀ v : V, F.degree v = f v := by
  refine exists_subgraph_degree_eq_of_isBipartiteWith hcov hbip hsum ?_
  exact (hasGFFactor_iff_forall_interedges_of_isBipartiteWith hcov hbip hsum).mp
    (hasGFFactor_of_forall_interedges_sdiff_of_isBipartiteWith hcov hbip hsum hcut)

/-- **Constant $k$-factor corollary of Ore's theorem**: under `k * X.card = k * Y.card` and Ore's
cut inequality for constant capacity `k`, `H` admits a `k`-factor (`H.IsKFactor F k`). -/
theorem exists_kFactor_of_forall_interedges_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {k : ℕ} (hkcard : k * X.card = k * Y.card)
    (hcut : ∀ S ⊆ X, ∀ T ⊆ Y,
      k * S.card + k * T.card ≤ k * X.card + (H.interedges S T).card) :
    ∃ F : SimpleGraph V, H.IsKFactor F k := by
  rw [← hasGFFactor_const_iff_exists_isKFactor]
  refine hasGFFactor_of_forall_interedges_of_isBipartiteWith hcov hbip ?_ ?_
  · simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hkcard
  · intro S hSX T hTY
    simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hcut S hSX T hTY

/-- Characterization of bipartite `k`-factors via Ore's total-sum cut condition when
`k * X.card = k * Y.card`. -/
theorem exists_kFactor_iff_forall_interedges_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {k : ℕ} (hkcard : k * X.card = k * Y.card) :
    (∃ F : SimpleGraph V, H.IsKFactor F k) ↔
      ∀ S ⊆ X, ∀ T ⊆ Y,
        k * S.card + k * T.card ≤ k * X.card + (H.interedges S T).card := by
  rw [← hasGFFactor_const_iff_exists_isKFactor]
  have hsum : ∑ _x ∈ X, k = ∑ _y ∈ Y, k := by
    simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hkcard
  rw [hasGFFactor_iff_forall_interedges_of_isBipartiteWith hcov hbip hsum]
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Characterization of bipartite `k`-factors via Ore's subtraction-free `Y \ T` cut condition
when `k * X.card = k * Y.card`. -/
theorem exists_kFactor_iff_forall_interedges_sdiff_of_isBipartiteWith
    (hcov : X ∪ Y = Finset.univ) (hbip : H.IsBipartiteWith (X : Set V) (Y : Set V))
    {k : ℕ} (hkcard : k * X.card = k * Y.card) :
    (∃ F : SimpleGraph V, H.IsKFactor F k) ↔
      ∀ S ⊆ X, ∀ T ⊆ Y,
        k * S.card ≤ k * (Y \ T).card + (H.interedges S T).card := by
  rw [← hasGFFactor_const_iff_exists_isKFactor]
  have hsum : ∑ _x ∈ X, k = ∑ _y ∈ Y, k := by
    simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hkcard
  rw [hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith hcov hbip hsum]
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end OreTheorem

section Witnesses

private lemma k22_cov :
    (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) ∪
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ = Finset.univ := by
  ext (x | y) <;> simp

private lemma k22_bip :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartiteWith
      ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) :
        Set (Fin 2 ⊕ Fin 2))
      ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) :
        Set (Fin 2 ⊕ Fin 2)) := by
  have hL :
      ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) :
        Set (Fin 2 ⊕ Fin 2)) = Set.range Sum.inl := by
    ext (x | y) <;> simp
  have hR :
      ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) :
        Set (Fin 2 ⊕ Fin 2)) = Set.range Sum.inr := by
    ext (x | y) <;> simp
  rw [hL, hR]
  exact IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)

private lemma k22_card_interedges
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj]
    {S T : Finset (Fin 2 ⊕ Fin 2)}
    (hS : S ⊆ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    (hT : T ⊆ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) :
    ((completeBipartiteGraph (Fin 2) (Fin 2)).interedges S T).card = S.card * T.card := by
  have heq : (completeBipartiteGraph (Fin 2) (Fin 2)).interedges S T = S ×ˢ T := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_product]
    refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, ?_⟩⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp (hS hu)
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp (hT hv)
    dsimp at hx hy
    rw [← hx, ← hy]
    simp
  rw [heq, Finset.card_product]

/-- Positive witness: `completeBipartiteGraph (Fin 2) (Fin 2)` admits a `1`-factor via Ore's
theorem. -/
theorem exists_kFactor_one_completeBipartiteGraph_fin_two :
    ∃ F : SimpleGraph (Fin 2 ⊕ Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsKFactor F 1 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  refine exists_kFactor_of_forall_interedges_of_isBipartiteWith k22_cov k22_bip (k := 1)
    (by decide) fun S hS T hT ↦ ?_
  rw [k22_card_interedges hS hT]
  have hS_le : S.card ≤ 2 :=
    (Finset.card_le_card hS).trans_eq (by decide)
  have hT_le : T.card ≤ 2 :=
    (Finset.card_le_card hT).trans_eq (by decide)
  have hX_eq :
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)).card = 2 := by
    decide
  rw [hX_eq]
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS1
  · omega
  · have hmul : T.card ≤ S.card * T.card := Nat.le_mul_of_pos_left T.card hS1
    omega

/-- Positive witness: `completeBipartiteGraph (Fin 2) (Fin 2)` admits a `(1, 1)`-factor. -/
theorem hasGFFactor_const_one_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).HasGFFactor (fun _ ↦ 1) (fun _ ↦ 1) :=
  hasGFFactor_const_iff_exists_isKFactor.mpr exists_kFactor_one_completeBipartiteGraph_fin_two

/-- Positive non-constant witness: on `completeBipartiteGraph (Fin 2) (Fin 2)`, the capacity
`f (Sum.inl 0) = 2`, `f (Sum.inl 1) = 0`, `f (Sum.inr _) = 1` satisfies Ore's cut condition and
admits an `(f, f)`-factor. -/
theorem hasGFFactor_nonconst_completeBipartiteGraph_fin_two :
    let f : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun i ↦ if i = 0 then 2 else 0) (fun _ ↦ 1)
    (completeBipartiteGraph (Fin 2) (Fin 2)).HasGFFactor f f := by
  intro f
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  have hsum :
      ∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x =
        ∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f y := by
    simp [f]
  refine hasGFFactor_of_forall_interedges_of_isBipartiteWith k22_cov k22_bip (f := f)
    hsum fun S hS T hT ↦ ?_
  rw [k22_card_interedges hS hT]
  have hX :
      ∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x = 2 := by
    simp [f]
  have hsumS : ∑ x ∈ S, f x ≤ 2 := by
    calc
      ∑ x ∈ S, f x ≤
          ∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x :=
        Finset.sum_le_sum_of_subset hS
      _ = 2 := hX
  have hsumT : ∑ y ∈ T, f y = T.card := by
    calc
      ∑ y ∈ T, f y = ∑ _y ∈ T, 1 := Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (hT hy)
        dsimp at hj
        rw [← hj]
        rfl
      _ = T.card := by simp
  have hT_le : T.card ≤ 2 :=
    (Finset.card_le_card hT).trans_eq (by decide)
  rw [hX, hsumT]
  by_cases h0 : Sum.inl (0 : Fin 2) ∈ S
  · have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨Sum.inl 0, h0⟩
    have hmul : T.card ≤ S.card * T.card := Nat.le_mul_of_pos_left T.card hS_pos
    omega
  · have hS0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero fun x hx ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (hS hx)
      dsimp at hi
      fin_cases i
      · exact (h0 (hi ▸ hx)).elim
      · rw [← hi]; rfl
    omega

/-- Degree-respecting negative/sharpness witness: on `completeBipartiteGraph (Fin 2) (Fin 2)`,
`f (Sum.inl 0) = 2`, `f (Sum.inl 1) = 0`, `f (Sum.inr 0) = 2`, `f (Sum.inr 1) = 0` satisfies both
`∀ v, f v ≤ ((completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet v).ncard` and equal part sums,
yet violates Ore's cut condition at `S = {Sum.inl 0}`, `T = {Sum.inr 0}` and therefore admits no
`(f, f)`-factor. -/
theorem not_hasGFFactor_cut_violator_completeBipartiteGraph_fin_two :
    let f : Fin 2 ⊕ Fin 2 → ℕ :=
      Sum.elim (fun i ↦ if i = 0 then 2 else 0) (fun j ↦ if j = 0 then 2 else 0)
    (∀ v, f v ≤ ((completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet v).ncard) ∧
      (∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x =
        ∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f y) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).HasGFFactor f f := by
  intro f
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  have hsum :
      ∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x =
        ∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f y := by
    simp [f]
  refine ⟨fun v ↦ ?_, hsum, fun hf ↦ ?_⟩
  · have hns : ((completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet v).ncard = 2 := by
      rcases v with i | j
      · have hset : (completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet (Sum.inl i) =
            {Sum.inr 0, Sum.inr 1} := by
          ext (a | b)
          · simp [completeBipartiteGraph_adj]
          · simp only [mem_neighborSet, completeBipartiteGraph_adj, Sum.isLeft_inl,
              Sum.isRight_inr, and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr,
              or_false, Fin.isValue, Set.mem_insert_iff, Sum.inr.injEq, Set.mem_singleton_iff,
              true_iff]
            fin_cases b <;> simp
        rw [hset, Set.ncard_pair (by decide)]
      · have hset : (completeBipartiteGraph (Fin 2) (Fin 2)).neighborSet (Sum.inr j) =
            {Sum.inl 0, Sum.inl 1} := by
          ext (a | b)
          · simp only [mem_neighborSet, completeBipartiteGraph_adj, Sum.isLeft_inr,
              Bool.false_eq_true, Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl,
              or_true, Fin.isValue, Set.mem_insert_iff, Sum.inl.injEq, Set.mem_singleton_iff,
              true_iff]
            fin_cases a <;> simp
          · simp [completeBipartiteGraph_adj]
        rw [hset, Set.ncard_pair (by decide)]
    rw [hns]
    rcases v with i | j
    · fin_cases i <;> simp [f]
    · fin_cases j <;> simp [f]
  · have hcut := (hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith k22_cov k22_bip
      hsum).mp hf {Sum.inl 0} (by decide) {Sum.inr 0} (by decide)
    have hS : (∑ x ∈ ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)), f x) = 2 := by simp [f]
    have hYT :
        (∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) \
          ({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)), f y) = 0 := by
      have hset :
          (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)) \
            ({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)) = {Sum.inr 1} := by
        ext (a | b)
        · simp
        · fin_cases b <;> simp
      rw [hset]
      simp [f]
    have hE :
        ((completeBipartiteGraph (Fin 2) (Fin 2)).interedges
          ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) {Sum.inr 0}).card = 1 := by
      rw [k22_card_interedges (by decide) (by decide)]
      decide
    omega

/-- Degree-exceeding negative witness: on `completeBipartiteGraph (Fin 2) (Fin 2)`, the constant
capacity `f ≡ 3` has balanced part sums (`6 = 6`), yet violates Ore's cut condition and admits no
`(3, 3)`-factor. -/
theorem not_hasGFFactor_const_three_completeBipartiteGraph_fin_two :
    (∑ _x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), 3 =
      ∑ _y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), 3) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).HasGFFactor (fun _ ↦ 3) (fun _ ↦ 3) := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  refine ⟨by decide, fun hf ↦ ?_⟩
  have hcut := (hasGFFactor_iff_forall_interedges_sdiff_of_isBipartiteWith k22_cov k22_bip
    (by decide :
      ∑ _x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), 3 =
        ∑ _y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), 3)).mp
    hf {Sum.inl 0} (by decide) (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) Finset.Subset.rfl
  have hE :
      ((completeBipartiteGraph (Fin 2) (Fin 2)).interedges
        ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2))
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)).card = 2 := by
    rw [k22_card_interedges (by decide) Finset.Subset.rfl]
    decide
  simp [hE] at hcut

/-- Unbalanced-sum negative witness: on `completeBipartiteGraph (Fin 2) (Fin 2)`, the capacity
`f (Sum.inl 0) = 2`, `f (Sum.inl 1) = 0`, `f (Sum.inr 0) = 1`, `f (Sum.inr 1) = 0` has
unequal part sums (`2 ≠ 1`) and therefore admits no `(f, f)`-factor. -/
theorem not_hasGFFactor_unbalanced_completeBipartiteGraph_fin_two :
    let f : Fin 2 ⊕ Fin 2 → ℕ :=
      Sum.elim (fun i ↦ if i = 0 then 2 else 0) (fun j ↦ if j = 0 then 1 else 0)
    (∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x ≠
      ∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f y) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).HasGFFactor f f := by
  intro f
  have hne :
      ∑ x ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f x ≠
        ∑ y ∈ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 2)), f y := by
    simp [f]
  refine ⟨hne, fun hf ↦ ?_⟩
  exact hne (hf.sum_eq_of_isBipartiteWith k22_bip)

end Witnesses

end SimpleGraph
