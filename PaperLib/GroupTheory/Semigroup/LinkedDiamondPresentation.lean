module

public import PaperLib.GroupTheory.Semigroup.FreeIdempotentSemigroup
public import PaperLib.GroupTheory.Semigroup.GrahamHoughton
public import PaperLib.GroupTheory.Semigroup.SingularSquare
public import PaperLib.GroupTheory.Semigroup.SubgroupPresentation

import PaperLib.GroupTheory.Semigroup.PartitionMonoid
import Mathlib.Data.Fintype.Card

/-!
# Linked-Diamond Presentation for $\mathrm{PG}(P)$

Linked diamonds, linked squares, and linked triangles in the $\mathcal{D}$-class $D_{p_0}$ of
a projection $p_0 \in P(S)$, connectedness of the friendliness graph on $P_D$, and the
linked-diamond presentation of the maximal subgroup $H_{x_{p_0}}$ of the free
projection-generated regular $*$-semigroup $\mathrm{PG}(P(S))$, together with `[Nontrivial]`
non-vacuity and separation witnesses.

## Main declarations

- `Semigroup.DProjection`, `Semigroup.DProjection.toProjection`, `Semigroup.DProjection.root`,
  `Semigroup.FriendlyPairD`, `Semigroup.FriendlyPairD.swap`, `Semigroup.FriendlyPairD.diag`.
- `Semigroup.IsDegenerateLinkedDiamond`, `Semigroup.IsLinkedDiamondWith`,
  `Semigroup.IsLinkedDiamond`, `Semigroup.IsLinkedSquareWith`, `Semigroup.IsLinkedSquare`,
  `Semigroup.IsLinkedTriangleWith`, `Semigroup.IsLinkedTriangle`,
  `Semigroup.IsLinkedDiamondWith.areFriendly_right`,
  `Semigroup.IsLinkedDiamondWith.isLinkedSquareWith`,
  `Semigroup.IsLinkedSquareWith.isLinkedDiamondWith`,
  `Semigroup.isLinkedSquare_iff_isLinkedDiamond`.
- `Semigroup.friendlinessGraph`, `Semigroup.friendlinessGraph_connected`,
  `Semigroup.exists_spanningTree_friendlinessGraph`,
  `Semigroup.linkedDiamondRels`, `Semigroup.linkedDiamondPresEquiv`.
- `Semigroup.exists_nontrivial_linkedDiamond_witnesses`.
-/

@[expose] public section

universe u v

namespace Semigroup

open RegularStarSemigroup

/-! ### 1. $\mathcal{D}$-Class Projections, Friendly Pairs, and Linked Configurations -/

section LinkedConfigs

/-- Projections in the $\mathcal{D}$-class $D_{p_0}$ of a projection $p_0 \in P(S)$. -/
abbrev DProjection {S : Type u} [RegularStarSemigroup S] (p₀ : projections S) : Type u :=
  {p : S // p ∈ projections S ∧ GreenD p p₀.1}

/-- Friendly pairs $(p, q) \in \mathcal{F}_D$ of projections in $D_{p_0}$. -/
abbrev FriendlyPairD {S : Type u} [RegularStarSemigroup S] (p₀ : projections S) : Type u :=
  {x : DProjection p₀ × DProjection p₀ // AreFriendly x.1.1 x.2.1}

section DProjectionAPI

variable {S : Type u} [RegularStarSemigroup S]

/-- Coercion of `p : DProjection p₀` to `projections S`. -/
def DProjection.toProjection {p₀ : projections S} (p : DProjection p₀) : projections S :=
  ⟨p.1, p.2.1⟩

@[simp, grind =] lemma DProjection.coe_toProjection {p₀ : projections S} (p : DProjection p₀) :
    (p.toProjection : S) = p.1 := rfl

lemma DProjection.toProjection_injective (p₀ : projections S) :
    Function.Injective (DProjection.toProjection (p₀ := p₀)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun q : projections S ↦ q.1) h)

/-- Base projection $p_0$ viewed in `DProjection p₀`. -/
def DProjection.root (p₀ : projections S) : DProjection p₀ :=
  ⟨p₀.1, p₀.2, GreenD.refl p₀.1⟩

@[simp, grind =] lemma DProjection.val_root (p₀ : projections S) :
    (DProjection.root p₀).1 = p₀.1 := rfl

@[simp, grind =] lemma DProjection.toProjection_root (p₀ : projections S) :
    (DProjection.root p₀).toProjection = p₀ := rfl

/-- Swap the two projections in a friendly pair `FriendlyPairD p₀`. -/
def FriendlyPairD.swap {p₀ : projections S} (x : FriendlyPairD p₀) : FriendlyPairD p₀ :=
  ⟨(x.1.2, x.1.1), x.2.symm⟩

@[simp, grind =] lemma FriendlyPairD.swap_fst {p₀ : projections S} (x : FriendlyPairD p₀) :
    x.swap.1.1 = x.1.2 := rfl

@[simp, grind =] lemma FriendlyPairD.swap_snd {p₀ : projections S} (x : FriendlyPairD p₀) :
    x.swap.1.2 = x.1.1 := rfl

@[simp, grind =] lemma FriendlyPairD.swap_swap {p₀ : projections S} (x : FriendlyPairD p₀) :
    x.swap.swap = x :=
  Subtype.ext (Prod.ext rfl rfl)

/-- Diagonal friendly pair `(p, p)` in `FriendlyPairD p₀`. -/
def FriendlyPairD.diag {p₀ : projections S} (p : DProjection p₀) : FriendlyPairD p₀ :=
  ⟨(p, p), IsIdempotentElem.areFriendly_self p.2.1.1⟩

@[simp, grind =] lemma FriendlyPairD.diag_fst {p₀ : projections S} (p : DProjection p₀) :
    (FriendlyPairD.diag p).1.1 = p := rfl

@[simp, grind =] lemma FriendlyPairD.diag_snd {p₀ : projections S} (p : DProjection p₀) :
    (FriendlyPairD.diag p).1.2 = p := rfl

end DProjectionAPI

section LinkedPredicates

/-- Degeneracy condition for a linked diamond $(s, u; v, w)$: $s = u$, or $v = w$, or
($s = v$ and $u = w$). -/
def IsDegenerateLinkedDiamond {S : Type*} (s u v w : S) : Prop :=
  s = u ∨ v = w ∨ (s = v ∧ u = w)

lemma isDegenerateLinkedDiamond_def {S : Type*} (s u v w : S) :
    IsDegenerateLinkedDiamond s u v w = (s = u ∨ v = w ∨ (s = v ∧ u = w)) := rfl

@[simp, grind =] theorem isDegenerateLinkedDiamond_iff {S : Type*} {s u v w : S} :
    IsDegenerateLinkedDiamond s u v w ↔ s = u ∨ v = w ∨ (s = v ∧ u = w) := Iff.rfl

variable {S : Type*} [RegularStarSemigroup S]

/-- Predicate that $(s, u; v, w)$ is a $p$-linked diamond: $s, u, v, w, p \in P(S)$ with
$(s, v), (s, w), (u, v), (u, w) \in \mathcal{F}$, $p s p = v$, and $p u p = w$. -/
def IsLinkedDiamondWith (s u v w p : S) : Prop :=
  s ∈ projections S ∧ u ∈ projections S ∧ v ∈ projections S ∧ w ∈ projections S ∧
    p ∈ projections S ∧ AreFriendly s v ∧ AreFriendly s w ∧
    AreFriendly u v ∧ AreFriendly u w ∧ p * s * p = v ∧ p * u * p = w

lemma isLinkedDiamondWith_def (s u v w p : S) : IsLinkedDiamondWith s u v w p =
    (s ∈ projections S ∧ u ∈ projections S ∧ v ∈ projections S ∧ w ∈ projections S ∧
      p ∈ projections S ∧ AreFriendly s v ∧ AreFriendly s w ∧
      AreFriendly u v ∧ AreFriendly u w ∧ p * s * p = v ∧ p * u * p = w) := rfl

@[simp, grind =] theorem isLinkedDiamondWith_iff {s u v w p : S} :
    IsLinkedDiamondWith s u v w p ↔
      s ∈ projections S ∧ u ∈ projections S ∧ v ∈ projections S ∧
        w ∈ projections S ∧ p ∈ projections S ∧ AreFriendly s v ∧
        AreFriendly s w ∧ AreFriendly u v ∧ AreFriendly u w ∧
        p * s * p = v ∧ p * u * p = w := Iff.rfl

/-- Predicate that $(s, u; v, w)$ is a linked diamond for some projection $p \in P(S)$. -/
def IsLinkedDiamond (s u v w : S) : Prop := ∃ p : S, IsLinkedDiamondWith s u v w p

lemma isLinkedDiamond_def (s u v w : S) :
    IsLinkedDiamond s u v w = ∃ p : S, IsLinkedDiamondWith s u v w p := rfl

theorem isLinkedDiamond_iff {s u v w : S} :
    IsLinkedDiamond s u v w ↔ ∃ p : S, IsLinkedDiamondWith s u v w p := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a $p$-linked square:
an idempotent square with $p \in P(S)$, $p e e^* p = e^* e$, and $p h h^* p = h^* h$. -/
def IsLinkedSquareWith (e f g h p : S) : Prop :=
  IsIdempotentSquare e f g h ∧ p ∈ projections S ∧
    p * (e * star e) * p = star e * e ∧ p * (h * star h) * p = star h * h

lemma isLinkedSquareWith_def (e f g h p : S) : IsLinkedSquareWith e f g h p =
    (IsIdempotentSquare e f g h ∧ p ∈ projections S ∧
      p * (e * star e) * p = star e * e ∧ p * (h * star h) * p = star h * h) := rfl

@[simp, grind =] theorem isLinkedSquareWith_iff {e f g h p : S} :
    IsLinkedSquareWith e f g h p ↔ IsIdempotentSquare e f g h ∧ p ∈ projections S ∧
      p * (e * star e) * p = star e * e ∧ p * (h * star h) * p = star h * h := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a linked square for some
projection $p \in P(S)$. -/
def IsLinkedSquare (e f g h : S) : Prop := ∃ p : S, IsLinkedSquareWith e f g h p

lemma isLinkedSquare_def (e f g h : S) :
    IsLinkedSquare e f g h = ∃ p : S, IsLinkedSquareWith e f g h p := rfl

theorem isLinkedSquare_iff {e f g h : S} :
    IsLinkedSquare e f g h ↔ ∃ p : S, IsLinkedSquareWith e f g h p := Iff.rfl

/-- Predicate that $(s, u, w)$ is a $p$-linked triangle, i.e., $(s, u; s, w)$ is a $p$-linked
diamond. -/
def IsLinkedTriangleWith (s u w p : S) : Prop := IsLinkedDiamondWith s u s w p

lemma isLinkedTriangleWith_def (s u w p : S) :
    IsLinkedTriangleWith s u w p = IsLinkedDiamondWith s u s w p := rfl

@[simp, grind =] theorem isLinkedTriangleWith_iff {s u w p : S} :
    IsLinkedTriangleWith s u w p ↔
      s ∈ projections S ∧ u ∈ projections S ∧ w ∈ projections S ∧
        p ∈ projections S ∧ AreFriendly s w ∧ AreFriendly u s ∧
        AreFriendly u w ∧ p * s * p = s ∧ p * u * p = w := by
  simp only [IsLinkedTriangleWith, isLinkedDiamondWith_iff]
  refine ⟨fun ⟨hs, hu, _, hw, hp, _, hsw, hus, huw, hps, hpu⟩ ↦
      ⟨hs, hu, hw, hp, hsw, hus, huw, hps, hpu⟩,
    fun ⟨hs, hu, hw, hp, hsw, hus, huw, hps, hpu⟩ ↦
      ⟨hs, hu, hs, hw, hp, IsIdempotentElem.areFriendly_self hs.1, hsw, hus, huw, hps, hpu⟩⟩

/-- Predicate that $(s, u, w)$ is a linked triangle for some projection $p \in P(S)$. -/
def IsLinkedTriangle (s u w : S) : Prop := ∃ p : S, IsLinkedTriangleWith s u w p

lemma isLinkedTriangle_def (s u w : S) :
    IsLinkedTriangle s u w = ∃ p : S, IsLinkedTriangleWith s u w p := rfl

theorem isLinkedTriangle_iff {s u w : S} :
    IsLinkedTriangle s u w ↔ ∃ p : S, IsLinkedTriangleWith s u w p := Iff.rfl

theorem IsLinkedDiamondWith.areFriendly_right {s u v w p : S}
    (h : IsLinkedDiamondWith s u v w p) : AreFriendly v w := by
  rcases isLinkedDiamondWith_iff.mp h with ⟨hs, hu, hv, hw, hp, hsv, hsw, huv, _, hps, hpu⟩
  have hpw : p * w * p = w := by
    calc p * w * p = p * (p * u * p) * p := by rw [hpu]
      _ = (p * p) * u * (p * p) := by simp only [mul_assoc]
      _ = p * u * p := by rw [hp.1]
      _ = w := hpu
  have hpv : p * v * p = v := by
    calc p * v * p = p * (p * s * p) * p := by rw [hps]
      _ = (p * p) * s * (p * p) := by simp only [mul_assoc]
      _ = p * s * p := by rw [hp.1]
      _ = v := hps
  refine ⟨?_, ?_⟩
  · calc v * w * v = (p * s * p) * w * (p * s * p) := by rw [hps]
      _ = p * (s * (p * w * p) * s) * p := by simp only [mul_assoc]
      _ = p * (s * w * s) * p := by rw [hpw]
      _ = p * s * p := by rw [hsw.1]
      _ = v := hps
  · calc w * v * w = (p * u * p) * v * (p * u * p) := by rw [hpu]
      _ = p * (u * (p * v * p) * u) * p := by simp only [mul_assoc]
      _ = p * (u * v * u) * p := by rw [hpv]
      _ = p * u * p := by rw [huv.1]
      _ = w := hpu

theorem IsLinkedDiamondWith.isLinkedSquareWith {s u v w p : S}
    (h : IsLinkedDiamondWith s u v w p) :
    IsLinkedSquareWith (s * v) (s * w) (u * v) (u * w) p := by
  rcases isLinkedDiamondWith_iff.mp h with ⟨hs, hu, hv, hw, hp, hsv, hsw, huv, huw, hps, hpu⟩
  obtain ⟨hRsv, hLsv⟩ := (areFriendly_iff_greenR_and_greenL hs hv).mp hsv
  obtain ⟨hRsw, hLsw⟩ := (areFriendly_iff_greenR_and_greenL hs hw).mp hsw
  obtain ⟨hRuv, hLuv⟩ := (areFriendly_iff_greenR_and_greenL hu hv).mp huv
  obtain ⟨hRuw, hLuw⟩ := (areFriendly_iff_greenR_and_greenL hu hw).mp huw
  have he := eq_mul_star_and_star_mul_of_isIdempotentElem hs hv hsv rfl
  have hh := eq_mul_star_and_star_mul_of_isIdempotentElem hu hw huw rfl
  refine isLinkedSquareWith_iff.mpr ⟨⟨mul_isIdempotentElem_of_mem_projections hs hv,
    mul_isIdempotentElem_of_mem_projections hs hw,
    mul_isIdempotentElem_of_mem_projections hu hv,
    mul_isIdempotentElem_of_mem_projections hu hw,
    hRsv.symm.trans hRsw, hRuv.symm.trans hRuw, hLsv.trans hLuv.symm, hLsw.trans hLuw.symm⟩,
    hp, by rw [← he.1, ← he.2, hps], by rw [← hh.1, ← hh.2, hpu]⟩

theorem IsLinkedSquareWith.isLinkedDiamondWith {e f g h p : S}
    (hsq : IsLinkedSquareWith e f g h p) :
    IsLinkedDiamondWith (e * star e) (g * star g) (star e * e) (star f * f) p := by
  rcases isLinkedSquareWith_iff.mp hsq with ⟨sq, hp, hpe, hph⟩
  have hs_eq : e * star e = f * star f := greenR_iff_mul_star_eq.mp sq.2.2.2.2.1
  have hu_eq : g * star g = h * star h := greenR_iff_mul_star_eq.mp sq.2.2.2.2.2.1
  have hv_eq : star e * e = star g * g := greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.1
  have hw_eq : star f * f = star h * h := greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.2
  refine isLinkedDiamondWith_iff.mpr
    ⟨mul_star_self_mem_projections e, mul_star_self_mem_projections g,
    star_mul_self_mem_projections e, star_mul_self_mem_projections f, hp,
    areFriendly_mul_star_star_mul_of_isIdempotentElem sq.1,
    hs_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.1,
    hv_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.2.1,
    hu_eq ▸ hw_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem sq.2.2.2.1,
    hpe, by rw [hu_eq, hw_eq, hph]⟩

theorem isLinkedSquare_iff_isLinkedDiamond {e f g h : S} :
    IsLinkedSquare e f g h ↔
      IsIdempotentSquare e f g h ∧
        IsLinkedDiamond (e * star e) (g * star g) (star e * e) (star f * f) := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨hp.1, p, hp.isLinkedDiamondWith⟩,
    fun ⟨sq, p, hp⟩ ↦ ⟨p, ?_⟩⟩
  have hs_eq : e * star e = f * star f := greenR_iff_mul_star_eq.mp sq.2.2.2.2.1
  have hu_eq : g * star g = h * star h := greenR_iff_mul_star_eq.mp sq.2.2.2.2.2.1
  have hv_eq : star e * e = star g * g := greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.1
  have hw_eq : star f * f = star h * h := greenL_iff_star_mul_eq.mp sq.2.2.2.2.2.2.2
  have h1 := hp.isLinkedSquareWith
  rw [mul_star_mul_star_mul_of_isIdempotentElem sq.1,
    hs_eq, mul_star_mul_star_mul_of_isIdempotentElem sq.2.1,
    hv_eq, mul_star_mul_star_mul_of_isIdempotentElem sq.2.2.1,
    hu_eq, hw_eq, mul_star_mul_star_mul_of_isIdempotentElem sq.2.2.2.1] at h1
  exact h1

end LinkedPredicates

end LinkedConfigs

/-! ### 2. Friendliness Graph and Linked-Diamond Presentation (`th:linkedpres`) -/

section LinkedDiamondPresentation

section FriendlinessGraph

variable {S : Type u} [RegularStarSemigroup S]

/-- The friendliness graph on $P_D$: distinct projections $p \ne q$ in $D_{p_0}$ joined by an
edge iff $p \mathrel{\mathcal{F}} q$. -/
def friendlinessGraph (p₀ : projections S) : SimpleGraph (DProjection p₀) where
  Adj p q := p ≠ q ∧ AreFriendly p.1 q.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma friendlinessGraph_adj_def (p₀ : projections S) (p q : DProjection p₀) :
    (friendlinessGraph p₀).Adj p q = (p ≠ q ∧ AreFriendly p.1 q.1) := rfl

@[simp, grind =] theorem friendlinessGraph_adj_iff (p₀ : projections S)
    {p q : DProjection p₀} :
    (friendlinessGraph p₀).Adj p q ↔ p ≠ q ∧ AreFriendly p.1 q.1 := Iff.rfl

/-- When $S$ is projection-generated, the friendliness graph on $P_D$ is connected. -/
theorem friendlinessGraph_connected
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S) :
    (friendlinessGraph p₀).Connected := by
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  have hIdemGen : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤ :=
    subsemigroupClosure_projections_eq_idempotents (S := S) ▸ hGen
  have hGH : (grahamHoughtonGraph S e₀).Connected := grahamHoughtonGraph_connected e₀ hIdemGen
  let reachProj : GHVertex e₀ → DProjection p₀
    | Sum.inl i => Quotient.liftOn i
        (fun x ↦ ⟨x.1 * star x.1, mul_star_self_mem_projections x.1,
          (greenR_mul_star_self x.1).symm.greenD.trans x.2⟩)
        (fun _ _ hab ↦ Subtype.ext (greenR_iff_mul_star_eq.mp hab))
    | Sum.inr j => Quotient.liftOn j
        (fun y ↦ ⟨star y.1 * y.1, star_mul_self_mem_projections y.1,
          (greenL_star_mul_self y.1).symm.greenD.trans y.2⟩)
        (fun _ _ hab ↦ Subtype.ext (greenL_iff_star_mul_eq.mp hab))
  have hAdj : ∀ {u v : GHVertex e₀}, (grahamHoughtonGraph S e₀).Adj u v →
      (friendlinessGraph p₀).Reachable (reachProj u) (reachProj v) := by
    intro u v hadj
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim hadj
    · refine Quotient.inductionOn₂ i j' (fun x y h ↦ ?_) hadj
      obtain ⟨e, he, hRe, hLe⟩ := (grahamHoughtonGraph_adj_inl_inr e₀ x y).mp h
      have hF : AreFriendly (reachProj (Sum.inl (Quotient.mk _ x))).1
          (reachProj (Sum.inr (Quotient.mk _ y))).1 := by
        change AreFriendly (x.1 * star x.1) (star y.1 * y.1)
        rw [greenR_iff_mul_star_eq.mp hRe.symm, greenL_iff_star_mul_eq.mp hLe.symm]
        exact areFriendly_mul_star_star_mul_of_isIdempotentElem he
      by_cases heq : reachProj (Sum.inl (Quotient.mk _ x)) =
          reachProj (Sum.inr (Quotient.mk _ y))
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, hF⟩
    · refine Quotient.inductionOn₂ j i' (fun y x h ↦ ?_) hadj
      obtain ⟨e, he, hRe, hLe⟩ := (grahamHoughtonGraph_adj_inr_inl e₀ x y).mp h
      have hF : AreFriendly (reachProj (Sum.inr (Quotient.mk _ y))).1
          (reachProj (Sum.inl (Quotient.mk _ x))).1 := by
        change AreFriendly (star y.1 * y.1) (x.1 * star x.1)
        rw [greenR_iff_mul_star_eq.mp hRe.symm, greenL_iff_star_mul_eq.mp hLe.symm]
        exact (areFriendly_mul_star_star_mul_of_isIdempotentElem he).symm
      by_cases heq : reachProj (Sum.inr (Quotient.mk _ y)) =
          reachProj (Sum.inl (Quotient.mk _ x))
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, hF⟩
    · exact False.elim hadj
  have hWalk : ∀ {u v : GHVertex e₀}, (grahamHoughtonGraph S e₀).Walk u v →
      (friendlinessGraph p₀).Reachable (reachProj u) (reachProj v) := by
    intro u v w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hAdj hadj).trans ih
  have : Nonempty (DProjection p₀) := ⟨DProjection.root p₀⟩
  refine ⟨fun p q ↦ ?_⟩
  let u : GHVertex e₀ := Sum.inl (Quotient.mk _ ⟨p.1, p.2.2⟩)
  let v : GHVertex e₀ := Sum.inl (Quotient.mk _ ⟨q.1, q.2.2⟩)
  have hu : reachProj u = p := Subtype.ext (by
    change p.1 * star p.1 = p.1; rw [p.2.1.2, p.2.1.1])
  have hv : reachProj v = q := Subtype.ext (by
    change q.1 * star q.1 = q.1; rw [q.2.1.2, q.2.1.1])
  rw [← hu, ← hv]
  obtain ⟨w⟩ := hGH u v
  exact hWalk w

/-- Existence of a spanning tree of `friendlinessGraph p₀` when $S$ is projection-generated. -/
theorem exists_spanningTree_friendlinessGraph
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S) :
    ∃ T : SimpleGraph (DProjection p₀), T ≤ friendlinessGraph p₀ ∧ T.IsTree :=
  (friendlinessGraph_connected hGen p₀).exists_isTree_le

end FriendlinessGraph

section LinkedDiamondRels

variable {S : Type u} [RegularStarSemigroup S]

/-- Defining relators for the linked-diamond presentation (`th:linkedpres`) over
`FreeGroup (FriendlyPairD p₀)` with spanning tree `T : SimpleGraph (DProjection p₀)`:
1. `a_{p, q} = 1` for edges `(p, q)` of `T`;
2. `a_{p, p} = 1` for `p : DProjection p₀`;
3. `a_{p, q} * a_{q, p} = 1` for `(p, q) ∈ ℱ_D`;
4. `a_{s, v}⁻¹ * a_{s, w} * (a_{u, v}⁻¹ * a_{u, w})⁻¹ = 1` for linked diamonds
   `(s, u; v, w)`. -/
def linkedDiamondRels (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    Set (FreeGroup (FriendlyPairD p₀)) :=
  {g | (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧ g = FreeGroup.of x) ∨
    (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
    (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
    (∃ (sv sw uv uw : FriendlyPairD p₀),
      sv.1.1 = sw.1.1 ∧ uv.1.1 = uw.1.1 ∧ sv.1.2 = uv.1.2 ∧ sw.1.2 = uw.1.2 ∧
      IsLinkedDiamond sv.1.1.1 uv.1.1.1 sv.1.2.1 sw.1.2.1 ∧
      g = (FreeGroup.of sv)⁻¹ * FreeGroup.of sw *
        ((FreeGroup.of uv)⁻¹ * FreeGroup.of uw)⁻¹)}

lemma linkedDiamondRels_def (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    linkedDiamondRels p₀ T =
      {g | (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧ g = FreeGroup.of x) ∨
        (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
        (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
        (∃ (sv sw uv uw : FriendlyPairD p₀),
          sv.1.1 = sw.1.1 ∧ uv.1.1 = uw.1.1 ∧ sv.1.2 = uv.1.2 ∧ sw.1.2 = uw.1.2 ∧
          IsLinkedDiamond sv.1.1.1 uv.1.1.1 sv.1.2.1 sw.1.2.1 ∧
          g = (FreeGroup.of sv)⁻¹ * FreeGroup.of sw *
            ((FreeGroup.of uv)⁻¹ * FreeGroup.of uw)⁻¹)} := rfl

@[grind =] theorem mem_linkedDiamondRels_iff (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) {g : FreeGroup (FriendlyPairD p₀)} :
    g ∈ linkedDiamondRels p₀ T ↔
      (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧ g = FreeGroup.of x) ∨
      (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
      (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
      (∃ (sv sw uv uw : FriendlyPairD p₀),
        sv.1.1 = sw.1.1 ∧ uv.1.1 = uw.1.1 ∧ sv.1.2 = uv.1.2 ∧ sw.1.2 = uw.1.2 ∧
        IsLinkedDiamond sv.1.1.1 uv.1.1.1 sv.1.2.1 sw.1.2.1 ∧
        g = (FreeGroup.of sv)⁻¹ * FreeGroup.of sw *
          ((FreeGroup.of uv)⁻¹ * FreeGroup.of uw)⁻¹) := Iff.rfl

end LinkedDiamondRels

end LinkedDiamondPresentation

end Semigroup

end

public section

universe u

namespace Semigroup

open RegularStarSemigroup

section LinkedDiamondPresentation

section LinkedDiamondProof

open PresentedSemigroup

variable {S : Type u} [RegularStarSemigroup S]

private abbrev pg₀ (p₀ : projections S) : PresentedSemigroup (projGenRels S) :=
  PresentedSemigroup.of (projGenRels S) p₀

private noncomputable abbrev e₀_pg (p₀ : projections S) :
    IdempotentPoset (PresentedSemigroup (projGenRels S)) :=
  ⟨pg₀ p₀, pgOf_isIdempotentElem p₀⟩

private lemma exists_pgRep (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (q : DProjection p₀) :
    ∃ a : PresentedSemigroup (projGenRels S),
      GreenR a (pg₀ p₀) ∧ GreenL a (pgOf q.toProjection) := by
  have hD : GreenD (pgOf p₀) (pgOf q.toProjection) :=
    (greenD_iff_pgProjHom_of_closure_eq_top hGen).mpr q.2.2.symm
  exact (exists_greenL_and_greenR_iff.mp hD).imp fun _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩

private noncomputable def pgRep (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (q : DProjection p₀) : PresentedSemigroup (projGenRels S) := by
  classical
  exact if q = DProjection.root p₀ then pg₀ p₀
    else Classical.choose (exists_pgRep hGen p₀ q)

private lemma pgRep_root (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) : pgRep hGen p₀ (DProjection.root p₀) = pg₀ p₀ := by
  dsimp only [pgRep]; split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma pgRep_greenR (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (q : DProjection p₀) :
    GreenR (pgRep hGen p₀ q) (pg₀ p₀) := by
  dsimp only [pgRep]; split_ifs
  exacts [GreenR.refl _, (Classical.choose_spec (exists_pgRep hGen p₀ q)).1]

private lemma pgRep_greenL (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (q : DProjection p₀) :
    GreenL (pgRep hGen p₀ q) (pgOf q.toProjection) := by
  dsimp only [pgRep]; split_ifs with h
  exacts [h ▸ GreenL.refl _, (Classical.choose_spec (exists_pgRep hGen p₀ q)).2]

private lemma pgRep_hinj (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (j k : DProjection p₀)
    (hL : GreenL (pgRep hGen p₀ j) (pgRep hGen p₀ k)) : j = k := by
  have hL' : GreenL (pgOf j.toProjection) (pgOf k.toProjection) :=
    (pgRep_greenL hGen p₀ j).symm.trans (hL.trans (pgRep_greenL hGen p₀ k))
  have hLS : GreenL j.1 k.1 := by
    simpa only [greenL_iff_pgProjHom, pgProjHom_pgOf, DProjection.coe_toProjection] using hL'
  exact Subtype.ext ((eq_star_mul_of_mem_projections_of_greenL j.2.1 hLS).trans
    (eq_star_mul_of_mem_projections_of_greenL k.2.1 (GreenL.refl k.1)).symm)

private lemma pgRep_hsurj (hGen : Subsemigroup.closure (projections S) = ⊤)
    (p₀ : projections S) (a : PresentedSemigroup (projGenRels S))
    (ha : GreenR a (pg₀ p₀)) :
    ∃ j : DProjection p₀, GreenL a (pgRep hGen p₀ j) := by
  let a' : FreeProjectionSemigroup S := a
  have haL : GreenL a' (Star.star a' * a') := greenL_star_mul_self a'
  have hmem : Star.star a' * a' ∈ projections (FreeProjectionSemigroup S) :=
    star_mul_self_mem_projections a'
  obtain ⟨q, hq⟩ : Star.star a' * a' ∈ Set.range (pgOf (S := S)) :=
    projections_freeProjectionSemigroup (S := S) ▸ hmem
  have hDq : GreenD q.1 p₀.1 := by
    have hDpg : GreenD (pgOf q) (pgOf p₀) := ⟨a', hq ▸ haL.symm, ha⟩
    simpa only [pgProjHom_pgOf] using hDpg.map pgProjHom
  let q' : DProjection p₀ := ⟨q.1, q.2, hDq⟩
  exact ⟨q', haL.trans (hq ▸ (pgRep_greenL hGen p₀ q').symm)⟩

private lemma dProjection_conj_greenD {p₀ : projections S} {t : DProjection p₀}
    {p : projections S} (hle : FriendlyLE t.1 p.1) :
    GreenD (p.1 * t.1 * p.1) p₀.1 := by
  have hF := (friendlyLE_iff_areFriendly_conj t.2.1 p.2).mp hle
  obtain ⟨hR, hL⟩ :=
    (areFriendly_iff_greenR_and_greenL t.2.1 (projOp_mem_projections p.2 t.2.1)).mp hF
  exact hL.symm.greenD.trans (hR.symm.greenD.trans t.2.2)

omit [RegularStarSemigroup S] in
private lemma takeUntil_eq_of_isTree {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v w : V} (p : T.Walk u v) (hp : p.IsPath) (hw : w ∈ p.support) :
    p.takeUntil w hw = (hT.existsUnique_path u w).choose :=
  (hT.existsUnique_path u w).unique (hp.takeUntil hw)
    (hT.existsUnique_path u w).choose_spec.1

private noncomputable def treeSchreierWord (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) (hT_tree : T.IsTree) (q : DProjection p₀) :
    FreeMonoid (projections S) := by
  classical
  exact FreeMonoid.ofList
    (((hT_tree.existsUnique_path (DProjection.root p₀) q).choose.support.tail).map
      DProjection.toProjection)

section WithPG

variable (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S)

local notation "e₀" => e₀_pg p₀
local notation "rep" => pgRep hGen p₀
local notation "hrep" => pgRep_greenR hGen p₀
local notation "hinj" => pgRep_hinj hGen p₀
local notation "hsurj" => pgRep_hsurj hGen p₀
local notation "act" => ruskucAct (pg₀ p₀) (pgRep hGen p₀) (pgRep_hsurj hGen p₀)
local notation "rwf" => ruskucRewrite (e₀_pg p₀) (pgRep hGen p₀)
  (pgRep_greenR hGen p₀) (pgRep_hinj hGen p₀) (pgRep_hsurj hGen p₀)

private lemma ruskucAct_pgOf_eq_some_iff (t k : DProjection p₀) (p : projections S) :
    act t (of (projGenRels S) p : WithOne (PresentedSemigroup (projGenRels S))) = some k ↔
      FriendlyLE t.1 p.1 ∧ k.1 = p.1 * t.1 * p.1 := by
  rw [ruskucAct_eq_some_iff hinj]; simp only [mulWithOneRight_coe, mem_greenRClass_iff]
  have hL_rep := pgRep_greenL hGen p₀ t
  have hR_rep := hrep t
  let rt : FreeProjectionSemigroup S := rep t
  let rk : FreeProjectionSemigroup S := rep k
  have hRt_iff : GreenR (rt * pgOf p) (pgOf p₀) ↔ FriendlyLE t.1 p.1 := by
    have h1 : GreenR (rt * pgOf p) (pgOf p₀) ↔ GreenR (rt * pgOf p) rt :=
      ⟨fun h ↦ h.trans hR_rep.symm, fun h ↦ h.trans hR_rep⟩
    rw [h1, greenR_iff_pgProjHom, map_mul, pgProjHom_pgOf]
    have hL_S : GreenL (pgProjHom rt) t.1 := by
      simpa only [rt, pgProjHom_pgOf, DProjection.coe_toProjection] using hL_rep.map pgProjHom
    have hR_proj : GreenR (pgProjHom rt * p.1) (pgProjHom rt) ↔ GreenR (t.1 * p.1) t.1 := by
      have hdir : ∀ {a b : S}, GreenL a b → GreenR (a * p.1) a → GreenR (b * p.1) b := by
        intro a b hab hRa; obtain ⟨u, hu⟩ := hab.2
        cases u with
        | one => rw [one_mul, WithOne.coe_inj] at hu; simpa only [← hu] using hRa
        | coe u =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
          simpa only [← mul_assoc, hu] using hRa.mul_left u
      exact ⟨hdir hL_S, hdir hL_S.symm⟩
    rw [hR_proj, ← friendlyLE_iff_greenR_mul t.2.1 p.2]
  have hLk_iff : GreenL (rt * pgOf p) rk ↔ k.1 = p.1 * t.1 * p.1 := by
    have hL1 : GreenL (rt * pgOf p) rk ↔ GreenL (pgProjHom rt * p.1) k.1 := by
      have h1 : GreenL (rt * pgOf p) rk ↔ GreenL (rt * pgOf p) (pgOf k.toProjection) :=
        ⟨fun h ↦ h.trans (pgRep_greenL hGen p₀ k),
          fun h ↦ h.trans (pgRep_greenL hGen p₀ k).symm⟩
      rw [h1, greenL_iff_pgProjHom, map_mul, pgProjHom_pgOf, pgProjHom_pgOf,
        DProjection.coe_toProjection]
    have hL2 : GreenL (pgProjHom rt * p.1) (t.1 * p.1) := by
      simpa only [rt, pgProjHom_pgOf, DProjection.coe_toProjection] using
        (hL_rep.map pgProjHom).mul_right p.1
    rw [hL1, show GreenL (pgProjHom rt * p.1) k.1 ↔ GreenL k.1 (t.1 * p.1) from
      ⟨fun h ↦ h.symm.trans hL2, fun h ↦ hL2.trans h.symm⟩]
    have hstar : Star.star (t.1 * p.1) * (t.1 * p.1) = p.1 * t.1 * p.1 := by
      rw [star_mul, p.2.2, t.2.1.2, mul_assoc p.1 t.1, ← mul_assoc t.1 t.1 p.1, t.2.1.1,
        ← mul_assoc]
    exact ⟨fun h ↦ (eq_star_mul_of_mem_projections_of_greenL k.2.1 h).trans hstar,
      fun h ↦ h ▸ hstar ▸ (greenL_star_mul_self (t.1 * p.1)).symm⟩
  exact ⟨fun ⟨hR, hL⟩ ↦ ⟨hRt_iff.mp hR, hLk_iff.mp hL⟩,
    fun ⟨htp, hk⟩ ↦ ⟨hRt_iff.mpr htp, hLk_iff.mpr hk⟩⟩

private lemma ruskucAct_pgOf_ne_none_iff (t : DProjection p₀) (p : projections S) :
    act t (of (projGenRels S) p : WithOne (PresentedSemigroup (projGenRels S))) ≠ none ↔
      FriendlyLE t.1 p.1 := by
  refine ⟨fun h ↦ ((ruskucAct_pgOf_eq_some_iff hGen p₀ t _ p).mp
      (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm).1, fun h ↦ ?_⟩
  let k : DProjection p₀ :=
    ⟨p.1 * t.1 * p.1, projOp_mem_projections p.2 t.2.1, dProjection_conj_greenD h⟩
  rw [(ruskucAct_pgOf_eq_some_iff hGen p₀ t k p).mpr ⟨h, rfl⟩]
  exact Option.some_ne_none k

private lemma isSchreierSystem_treeSchreierWord (T : SimpleGraph (DProjection p₀))
    (hT_le : T ≤ friendlinessGraph p₀) (hT_tree : T.IsTree) :
    IsSchreierSystem e₀ (DProjection.root p₀) rep hsurj (treeSchreierWord p₀ T hT_tree) := by
  classical
  have hroot_path : (hT_tree.existsUnique_path (DProjection.root p₀)
      (DProjection.root p₀)).choose = SimpleGraph.Walk.nil :=
    (hT_tree.existsUnique_path _ _).unique
      (hT_tree.existsUnique_path _ _).choose_spec.1 SimpleGraph.Walk.IsPath.nil
  refine ⟨?_, ?_, ?_⟩
  · simp only [treeSchreierWord, hroot_path, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.map_nil, FreeMonoid.ofList_nil]
  · intro j u v huv
    let p := (hT_tree.existsUnique_path (DProjection.root p₀) j).choose
    have hp : p.IsPath := (hT_tree.existsUnique_path (DProjection.root p₀) j).choose_spec.1
    have hlist : u.toList ++ v.toList = p.support.tail.map DProjection.toProjection := by
      simpa only [treeSchreierWord, FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using
        congrArg FreeMonoid.toList huv.symm
    cases h_u : u.toList with
    | nil =>
      refine ⟨DProjection.root p₀, FreeMonoid.ext ?_⟩
      rw [h_u]
      simp only [treeSchreierWord, hroot_path, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.map_nil, FreeMonoid.toList_ofList]
    | cons a as =>
      have hlen : u.toList.length ≤ p.support.tail.length := by
        have := congrArg List.length hlist
        simp only [List.length_append, List.length_map] at this; omega
      have hlt : u.toList.length < p.support.length := by
        have h1 := SimpleGraph.Walk.length_support p
        have h2 := List.length_tail (l := p.support); omega
      let k : DProjection p₀ := p.support[u.toList.length]
      have hk_mem : k ∈ p.support := List.getElem_mem hlt
      have htake := takeUntil_eq_of_isTree hT_tree p hp hk_mem
      have hidx : (p.takeUntil k hk_mem).support = p.support.take (u.toList.length + 1) := by
        obtain ⟨L, hL⟩ := p.support_takeUntil_prefix_support hk_mem
        have hk_last : (p.takeUntil k hk_mem).support.getLast
            (SimpleGraph.Walk.support_ne_nil _) = k := SimpleGraph.Walk.getLast_support _
        have hlen_pos := List.length_pos_of_ne_nil
          (SimpleGraph.Walk.support_ne_nil (p.takeUntil k hk_mem))
        have hlt_len : (p.takeUntil k hk_mem).support.length - 1 < p.support.length := by
          have := congrArg List.length hL; rw [List.length_append] at this; omega
        have hget1 : p.support[(p.takeUntil k hk_mem).support.length - 1]'hlt_len = k := by
          simp only [← hL, List.getElem_append_left (Nat.sub_lt hlen_pos Nat.one_pos)]
          exact (List.getLast_eq_getElem _).symm.trans hk_last
        have hk_idx : (p.takeUntil k hk_mem).support.length - 1 = u.toList.length :=
          (List.Nodup.getElem_inj_iff hp.support_nodup).mp hget1
        rw [← hL, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have htail_eq :
          (p.takeUntil k hk_mem).support.tail = p.support.tail.take u.toList.length := by
        rw [hidx]
        cases hs : p.support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil p hs).elim
        | cons x xs => simp only [List.take_succ_cons, List.tail_cons]
      refine ⟨k, FreeMonoid.ext ?_⟩
      change (List.map DProjection.toProjection
        ((hT_tree.existsUnique_path (DProjection.root p₀) k).choose.support.tail)) = u.toList
      rw [← htake, htail_eq, List.map_take, ← hlist, List.take_left' rfl]
  · intro j
    have hstep : ∀ {u v : DProjection p₀} (w : T.Walk u v), act u (evalWord (projGenRels S)
          (FreeMonoid.ofList (w.support.tail.map DProjection.toProjection))) = some v := by
      intro u v w; induction w with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.tail_cons, List.map_nil,
          FreeMonoid.ofList_nil, map_one]
        exact ruskucAct_one (pg₀ p₀) rep hrep hinj hsurj _
      | @cons a b c hab w' ih =>
        have hf : AreFriendly a.1 b.1 := (hT_le hab).2
        have hact1 : act a (evalWord (projGenRels S) (FreeMonoid.of b.toProjection)) = some b := by
          rw [evalWord_of, ruskucAct_pgOf_eq_some_iff]; exact ⟨hf.1, hf.2.symm⟩
        have hwalk_tail : b :: w'.support.tail = w'.support := by
          cases w' <;> simp [SimpleGraph.Walk.support_cons]
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← hwalk_tail, List.map_cons,
          show FreeMonoid.ofList (b.toProjection :: w'.support.tail.map DProjection.toProjection) =
              FreeMonoid.of b.toProjection *
                FreeMonoid.ofList (w'.support.tail.map DProjection.toProjection) from
            FreeMonoid.ext rfl, map_mul, ruskucAct_mul_eq_some hrep hinj hact1]
        exact ih
    exact hstep (hT_tree.existsUnique_path (DProjection.root p₀) j).choose

private noncomputable def actTarget (p₀ : projections S) (t : DProjection p₀)
    (p : projections S) (h : FriendlyLE t.1 p.1) : DProjection p₀ :=
  ⟨p.1 * t.1 * p.1, projOp_mem_projections p.2 t.2.1, dProjection_conj_greenD h⟩

private lemma act_ne_none_of_le (t : DProjection p₀) (p : projections S)
    (h : FriendlyLE t.1 p.1) :
    act t (of (projGenRels S) p : WithOne (PresentedSemigroup (projGenRels S))) ≠ none :=
  (ruskucAct_pgOf_ne_none_iff hGen p₀ t p).mpr h

private lemma act_eq_some_actTarget (t : DProjection p₀) (p : projections S)
    (h : FriendlyLE t.1 p.1) :
    act t (of (projGenRels S) p : WithOne (PresentedSemigroup (projGenRels S))) =
      some (actTarget p₀ t p h) :=
  (ruskucAct_pgOf_eq_some_iff hGen p₀ t (actTarget p₀ t p h) p).mpr ⟨h, rfl⟩

private lemma actTarget_areFriendly {p₀ : projections S} {t : DProjection p₀}
    {p : projections S} (h : FriendlyLE t.1 p.1) :
    AreFriendly t.1 (actTarget p₀ t p h).1 :=
  (friendlyLE_iff_areFriendly_conj t.2.1 p.2).mp h

private noncomputable def ruskucToLinkedDiamondHom :
    FreeGroup (RuskucGen e₀ rep hsurj) →* FreeGroup (FriendlyPairD p₀) :=
  FreeGroup.lift fun g ↦
    have hle : FriendlyLE g.1.1.1 g.1.2.1 :=
      (ruskucAct_pgOf_ne_none_iff hGen p₀ g.1.1 g.1.2).mp g.2
    FreeGroup.of ⟨(g.1.1, actTarget p₀ g.1.1 g.1.2 hle), actTarget_areFriendly hle⟩

private noncomputable def linkedDiamondToRuskucHom :
    FreeGroup (FriendlyPairD p₀) →* FreeGroup (RuskucGen e₀ rep hsurj) :=
  FreeGroup.lift fun x ↦ FreeGroup.of ⟨(x.1.1, x.1.2.toProjection),
    act_ne_none_of_le hGen p₀ x.1.1 x.1.2.toProjection x.2.1⟩

private lemma rw_congr {j : DProjection p₀} {w₁ w₂ : FreeMonoid (projections S)}
    (hw : w₁ = w₂)
    (h₁ : act j (evalWord (projGenRels S) w₁) ≠ none)
    (h₂ : act j (evalWord (projGenRels S) w₂) ≠ none) :
    rwf j w₁ h₁ = rwf j w₂ h₂ := by subst hw; rfl

private lemma rw_of_coe (j : DProjection p₀) (x : projections S)
    (hx : act j ↑(of (projGenRels S) x) ≠ none) :
    rwf j (FreeMonoid.of x) hx = FreeGroup.of ⟨(j, x), hx⟩ :=
  ruskucRewrite_of e₀ rep hrep hinj hsurj j x hx

private lemma rwf_pair (j k : DProjection p₀) (a b : projections S)
    (hact : act j ↑(of (projGenRels S) a) = some k)
    (ha : act j ↑(of (projGenRels S) a) ≠ none) (hb : act k ↑(of (projGenRels S) b) ≠ none)
    (hab : act j (evalWord (projGenRels S) (FreeMonoid.of a * FreeMonoid.of b)) ≠ none) :
    rwf j (FreeMonoid.of a * FreeMonoid.of b) hab =
      FreeGroup.of ⟨(j, a), ha⟩ * FreeGroup.of ⟨(k, b), hb⟩ := by
  rw [ruskucRewrite_mul e₀ rep hrep hinj hsurj j (FreeMonoid.of a) (FreeMonoid.of b) hab ha
    hact hb, rw_of_coe, rw_of_coe]

private lemma ruskuc_of_conj_self_eq_one (T : SimpleGraph (DProjection p₀)) (hT_tree : T.IsTree)
    (t k : DProjection p₀) (p : projections S)
    (hact_tk : act t ↑(of (projGenRels S) p) = some k)
    (hkp : act k ↑(of (projGenRels S) p) ≠ none) :
    PresentedGroup.of (rels := ruskucRels e₀ rep hrep hinj hsurj
      (treeSchreierWord p₀ T hT_tree)) ⟨(k, p), hkp⟩ = 1 := by
  have ht : act t ↑(of (projGenRels S) p) ≠ none := hact_tk ▸ Option.some_ne_none k
  have hp2 : of (projGenRels S) p * of (projGenRels S) p = of (projGenRels S) p :=
    (pgOf_isIdempotentElem p).eq
  have hu' : act t (evalWord (projGenRels S) (FreeMonoid.of p * FreeMonoid.of p)) ≠ none := by
    rw [map_mul, evalWord_of, ← WithOne.coe_mul, hp2]; exact ht
  have hu : act t (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
      (FreeSemigroup.of p * FreeSemigroup.of p))) ≠ none := by
    simpa only [map_mul, FreeSemigroup.toFreeMonoid_of] using hu'
  have hr_rel := PresentedGroup.one_of_mem
    (rels := ruskucRels e₀ rep hrep hinj hsurj (treeSchreierWord p₀ T hT_tree))
    (Or.inr ⟨t, _, _, mem_projGenRels_iff.mpr (Or.inl ⟨p, rfl, rfl⟩), hu, ht, rfl⟩)
  rw [rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of]) hu hu',
    rw_congr hGen p₀ (FreeSemigroup.toFreeMonoid_of p) ht ht,
    rwf_pair hGen p₀ t k p p hact_tk ht hkp hu', rw_of_coe,
    map_mul (PresentedGroup.mk _), map_inv (PresentedGroup.mk _), mul_inv_eq_one, map_mul]
    at hr_rel
  exact mul_left_cancel (by rw [mul_one]; exact hr_rel)

private lemma ruskucAct_of_eq_conj (T : SimpleGraph (DProjection p₀)) (hT_tree : T.IsTree)
    (t : DProjection p₀) (p : projections S)
    (ht : act t (of (projGenRels S) p : WithOne (PresentedSemigroup (projGenRels S))) ≠ none) :
    let hle := (ruskucAct_pgOf_ne_none_iff hGen p₀ t p).mp ht
    let k := actTarget p₀ t p hle
    let htk_ne := act_ne_none_of_le hGen p₀ t k.toProjection (actTarget_areFriendly hle).1
    let rels := ruskucRels e₀ rep hrep hinj hsurj (treeSchreierWord p₀ T hT_tree)
    PresentedGroup.of (rels := rels) ⟨(t, p), ht⟩ =
      PresentedGroup.of (rels := rels) ⟨(t, k.toProjection), htk_ne⟩ := by
  intro hle k htk_ne rels
  have hkp_le : FriendlyLE k.1 p.1 := by
    rw [friendlyLE_iff]
    calc (p.1 * t.1 * p.1) * p.1 * (p.1 * t.1 * p.1)
        = p.1 * t.1 * (p.1 * p.1) * (p.1 * t.1 * p.1) := by simp only [mul_assoc]
      _ = (p.1 * t.1 * p.1) * (p.1 * t.1 * p.1) := by rw [p.2.1]
      _ = p.1 * t.1 * p.1 := (projOp_mem_projections p.2 t.2.1).1
  have hkp := act_ne_none_of_le hGen p₀ k p hkp_le
  have hkk := act_ne_none_of_le hGen p₀ k k.toProjection (IsIdempotentElem.friendlyLE_self k.2.1.1)
  have hact_tk := act_eq_some_actTarget hGen p₀ t p hle
  have hact_kk : act k ↑(of (projGenRels S) k.toProjection) = some k :=
    (ruskucAct_pgOf_eq_some_iff hGen p₀ k k k.toProjection).mpr
      ⟨IsIdempotentElem.friendlyLE_self k.2.1.1, by simp [k.2.1.1]⟩
  have h1_rel := ruskuc_of_conj_self_eq_one hGen p₀ T hT_tree t k p hact_tk hkp
  have h2_rel := ruskuc_of_conj_self_eq_one hGen p₀ T hT_tree k k k.toProjection hact_kk hkk
  have hpkp_eq : projConj p k.toProjection = k.toProjection := Subtype.ext (by
    change p.1 * (p.1 * t.1 * p.1) * p.1 = p.1 * t.1 * p.1
    simp only [← mul_assoc, p.2.1]; simp only [mul_assoc, p.2.1])
  have hkp_ne' : act k (evalWord (projGenRels S)
      (FreeMonoid.of k.toProjection * FreeMonoid.of p)) ≠ none := by
    rw [map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_kk]; exact hkp
  have hu3' : act t (evalWord (projGenRels S)
      (FreeMonoid.of p * (FreeMonoid.of k.toProjection * FreeMonoid.of p))) ≠ none := by
    rw [map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_tk]; exact hkp_ne'
  have hu3 : act t (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
      (FreeSemigroup.of p * FreeSemigroup.of k.toProjection * FreeSemigroup.of p))) ≠ none := by
    simpa only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc] using hu3'
  have hv3 : act t (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
      (FreeSemigroup.of (projConj p k.toProjection)))) ≠ none := by rw [hpkp_eq]; exact htk_ne
  have hv3_coe : act t ↑(of (projGenRels S) (projConj p k.toProjection)) ≠ none := by
    rw [hpkp_eq]; exact htk_ne
  have hr3 := PresentedGroup.one_of_mem (rels := rels) (Or.inr ⟨t, _, _,
    mem_projGenRels_iff.mpr (Or.inr (Or.inr ⟨p, k.toProjection, rfl, rfl⟩)), hu3, hv3, rfl⟩)
  rw [rw_congr hGen p₀
      (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc]) hu3 hu3',
    rw_congr hGen p₀ (FreeSemigroup.toFreeMonoid_of _) hv3 hv3_coe,
    ruskucRewrite_of_mul e₀ rep hrep hinj hsurj t p _ hu3' ht hact_tk hkp_ne',
    rwf_pair hGen p₀ k k k.toProjection p hact_kk hkk hkp hkp_ne',
    rw_of_coe, map_mul, map_mul, map_mul, map_inv] at hr3
  change PresentedGroup.of (rels := rels) ⟨(t, p), ht⟩ *
      (PresentedGroup.of (rels := rels) ⟨(k, k.toProjection), hkk⟩ *
        PresentedGroup.of (rels := rels) ⟨(k, p), hkp⟩) *
      (PresentedGroup.of (rels := rels)
        ⟨(t, projConj p k.toProjection), hv3_coe⟩)⁻¹ = 1 at hr3
  rw [h1_rel, h2_rel, mul_one, mul_one, mul_inv_eq_one] at hr3
  exact hr3.trans (congrArg (PresentedGroup.of (rels := rels)) (Subtype.ext (Prod.ext rfl hpkp_eq)))

private lemma ruskucToLinkedDiamond_kills_rels (T : SimpleGraph (DProjection p₀))
    (hT_le : T ≤ friendlinessGraph p₀) (hT_tree : T.IsTree)
    {g : FreeGroup (RuskucGen e₀ rep hsurj)}
    (hg : g ∈ ruskucRels e₀ rep hrep hinj hsurj (treeSchreierWord p₀ T hT_tree)) :
    PresentedGroup.mk (linkedDiamondRels p₀ T) (ruskucToLinkedDiamondHom hGen p₀ g) = 1 := by
  classical
  have hMk : ∀ (t : DProjection p₀) (p : projections S)
      (ht : act t ↑(of (projGenRels S) p) ≠ none)
      (k : DProjection p₀) (hk_eq : k.1 = p.1 * t.1 * p.1) (hkF : AreFriendly t.1 k.1),
      PresentedGroup.mk (linkedDiamondRels p₀ T)
        (ruskucToLinkedDiamondHom hGen p₀ (FreeGroup.of ⟨(t, p), ht⟩)) =
        PresentedGroup.of ⟨(t, k), hkF⟩ := fun t p ht k hk_eq hkF ↦ by
    simp only [ruskucToLinkedDiamondHom, FreeGroup.lift_apply_of]
    exact congrArg (PresentedGroup.of (rels := linkedDiamondRels p₀ T))
      (Subtype.ext (Prod.ext rfl (Subtype.ext hk_eq.symm)))
  have hswap (x : FriendlyPairD p₀) :
      (PresentedGroup.of (rels := linkedDiamondRels p₀ T) x)⁻¹ = PresentedGroup.of x.swap :=
    inv_eq_of_mul_eq_one_right (PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))
  have hdiag (p : DProjection p₀) :
      PresentedGroup.of (rels := linkedDiamondRels p₀ T) (FriendlyPairD.diag p) = 1 :=
    PresentedGroup.one_of_mem (Or.inr (Or.inl ⟨p, rfl⟩))
  rcases hg with ⟨t, p, ht, k, hact, hrx, rfl⟩ | ⟨t, u, v, huv, hu, hv, rfl⟩
  · have hstep := (ruskucAct_pgOf_eq_some_iff hGen p₀ t k p).mp hact
    have hadj : T.Adj t k := by
      let pt := (hT_tree.existsUnique_path (DProjection.root p₀) t).choose
      let pk := (hT_tree.existsUnique_path (DProjection.root p₀) k).choose
      have hlist : (pt.support.tail.map DProjection.toProjection) ++ [p] =
          pk.support.tail.map DProjection.toProjection := by
        simpa only [treeSchreierWord, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
          FreeMonoid.toList_of] using congrArg FreeMonoid.toList hrx
      have hnil_tail : ∀ {u v : DProjection p₀} (w : T.Walk u v),
          w.Nil → w.support.tail = [] := fun w hw ↦ by cases hw; rfl
      have hpk_ne : ¬ pk.Nil := fun hnil ↦ by
        rw [hnil_tail pk hnil, List.map_nil] at hlist
        have hlen := congrArg List.length hlist
        simp only [List.length_append, List.length_singleton, List.length_nil] at hlen; omega
      have hadj_pen : T.Adj pk.penultimate k := pk.adj_penultimate hpk_ne
      have hsupp : pk.support.tail = pk.dropLast.support.tail ++ [k] := by
        have hs := congrArg SimpleGraph.Walk.support (pk.concat_dropLast hadj_pen)
        rw [SimpleGraph.Walk.support_concat] at hs
        cases hds : pk.dropLast.support with
        | nil => exact (SimpleGraph.Walk.support_ne_nil _ hds).elim
        | cons x xs => rw [← hs, hds, List.cons_append, List.tail_cons, List.tail_cons]
      rw [hsupp, List.map_append, List.map_singleton] at hlist
      have htail_eq : pt.support.tail = pk.dropLast.support.tail :=
        List.map_injective_iff.mpr (DProjection.toProjection_injective p₀)
          (List.append_inj' hlist (by simp)).1
      have hsupp_eq : pt.support = pk.dropLast.support := by
        rw [← List.cons_head_tail (SimpleGraph.Walk.support_ne_nil pt),
          ← List.cons_head_tail (SimpleGraph.Walk.support_ne_nil pk.dropLast),
          SimpleGraph.Walk.head_support, SimpleGraph.Walk.head_support, htail_eq]
      have ht_eq : t = pk.penultimate := by
        have h1 := pt.getLast_support; simp_rw [hsupp_eq] at h1
        exact h1.symm.trans pk.dropLast.getLast_support
      exact ht_eq ▸ hadj_pen
    have hF : AreFriendly t.1 k.1 := (hT_le hadj).2
    rw [hMk t p ht k hstep.2 hF]
    exact PresentedGroup.one_of_mem (Or.inl ⟨⟨(t, k), hF⟩, hadj, rfl⟩)
  · rcases mem_projGenRels_iff.mp huv with
      ⟨p, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩
    · have hu' :
          act t (evalWord (projGenRels S) (FreeMonoid.of p * FreeMonoid.of p)) ≠ none := by
        simpa only [map_mul, FreeSemigroup.toFreeMonoid_of] using hu
      have hv' : act t (evalWord (projGenRels S) (FreeMonoid.of p)) ≠ none := by
        simpa only [FreeSemigroup.toFreeMonoid_of] using hv
      have htp_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ t p).mp hv'
      let v := actTarget p₀ t p htp_le
      have hv_act := act_eq_some_actTarget hGen p₀ t p htp_le
      have hvp : act v ↑(of (projGenRels S) p) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hv_act]; simpa only [map_mul, evalWord_of] using hu'
      have hv_idem : v.1 = p.1 * v.1 * p.1 := by
        change p.1 * t.1 * p.1 = p.1 * (p.1 * t.1 * p.1) * p.1
        simp only [← mul_assoc, p.2.1]; simp only [mul_assoc, p.2.1]
      rw [rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of]) hu hu',
        rw_congr hGen p₀ (FreeSemigroup.toFreeMonoid_of p) hv hv',
        rwf_pair hGen p₀ t v p p hv_act hv' hvp hu', ruskucRewrite_of]
      simp only [map_mul, map_inv, mul_inv_eq_one]
      rw [hMk t p hv' v rfl (actTarget_areFriendly htp_le),
        hMk v p hvp v hv_idem (IsIdempotentElem.areFriendly_self v.2.1.1),
        show (⟨(v, v), IsIdempotentElem.areFriendly_self v.2.1.1⟩ : FriendlyPairD p₀) =
          FriendlyPairD.diag v from rfl, hdiag v, mul_one]
    · have hu' : act t (evalWord (projGenRels S) ((FreeMonoid.of p * FreeMonoid.of q) *
          (FreeMonoid.of p * FreeMonoid.of q))) ≠ none := by
        simpa only [map_mul, FreeSemigroup.toFreeMonoid_of] using hu
      have hv' : act t (evalWord (projGenRels S)
          (FreeMonoid.of p * FreeMonoid.of q)) ≠ none := by
        simpa only [map_mul, FreeSemigroup.toFreeMonoid_of] using hv
      have hp_ne := ruskucAct_mul_ne_none_left hrep hinj
        (by simpa only [map_mul, evalWord_of] using hv')
      have htp_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ t p).mp hp_ne
      have hm_act := act_eq_some_actTarget hGen p₀ t p htp_le
      have hmq_ne : act (actTarget p₀ t p htp_le) ↑(of (projGenRels S) q) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hm_act]; simpa only [map_mul, evalWord_of] using hv'
      have hmq_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ _ q).mp hmq_ne
      let k := actTarget p₀ (actTarget p₀ t p htp_le) q hmq_le
      have hk_act : act t (evalWord (projGenRels S) (FreeMonoid.of p * FreeMonoid.of q)) =
          some k := by
        rw [map_mul, evalWord_of, evalWord_of, ruskucAct_mul_eq_some hrep hinj hm_act]
        exact act_eq_some_actTarget hGen p₀ _ q hmq_le
      have hkk_ne :
          act k (evalWord (projGenRels S) (FreeMonoid.of p * FreeMonoid.of q)) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hk_act]; simpa only [map_mul, evalWord_of] using hu'
      have hkp_ne := ruskucAct_mul_ne_none_left hrep hinj
        (by simpa only [map_mul, evalWord_of] using hkk_ne)
      have hkp_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ k p).mp hkp_ne
      let m' := actTarget p₀ k p hkp_le
      have hm'_act := act_eq_some_actTarget hGen p₀ k p hkp_le
      have hm'q_ne : act m' ↑(of (projGenRels S) q) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hm'_act]
        simpa only [map_mul, evalWord_of] using hkk_ne
      have hm'q_eq : act m' ↑(of (projGenRels S) q) = some k := by
        have hpq2 : (of (projGenRels S) p * of (projGenRels S) q) *
            (of (projGenRels S) p * of (projGenRels S) q) =
            of (projGenRels S) p * of (projGenRels S) q := (pgOf_mul_isIdempotentElem p q).eq
        rw [← ruskucAct_mul_eq_some hrep hinj hm'_act, ← evalWord_of (R := projGenRels S) p,
          ← evalWord_of (R := projGenRels S) q, ← map_mul,
          ← ruskucAct_mul_eq_some hrep hinj hk_act, map_mul, evalWord_of, evalWord_of,
          ← WithOne.coe_mul, ← WithOne.coe_mul]
        change act t ↑((of (projGenRels S) p * of (projGenRels S) q) *
          (of (projGenRels S) p * of (projGenRels S) q)) = some k
        rw [hpq2]; exact hk_act
      have hmk_spec := (ruskucAct_pgOf_eq_some_iff hGen p₀ m' k q).mp hm'q_eq
      have hF_km : AreFriendly k.1 m'.1 := actTarget_areFriendly hkp_le
      rw [rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of]) hu hu',
        rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of]) hv hv',
        ruskucRewrite_mul e₀ rep hrep hinj hsurj t _ _ hu' hv' hk_act hkk_ne,
        rwf_pair hGen p₀ k m' p q hm'_act hkp_ne hm'q_ne hkk_ne]
      simp only [map_mul, map_inv, mul_inv_eq_one]
      rw [hMk k p hkp_ne m' rfl hF_km, hMk m' q hm'q_ne k hmk_spec.2 hF_km.symm,
        show (⟨(m', k), hF_km.symm⟩ : FriendlyPairD p₀) =
          FriendlyPairD.swap ⟨(k, m'), hF_km⟩ from rfl, ← hswap, mul_inv_cancel, mul_one]
    · have hu'' : act t (evalWord (projGenRels S)
          (FreeMonoid.of p * (FreeMonoid.of q * FreeMonoid.of p))) ≠ none := by
        simpa only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc] using hu
      have hv' : act t (evalWord (projGenRels S) (FreeMonoid.of (projConj p q))) ≠ none := by
        simpa only [FreeSemigroup.toFreeMonoid_of] using hv
      have hp_ne := ruskucAct_mul_ne_none_left hrep hinj
        (by simpa only [map_mul, evalWord_of] using hu'')
      have htp_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ t p).mp hp_ne
      let v := actTarget p₀ t p htp_le
      have hv_act := act_eq_some_actTarget hGen p₀ t p htp_le
      have hvqp_ne :
          act v (evalWord (projGenRels S) (FreeMonoid.of q * FreeMonoid.of p)) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hv_act, ← evalWord_of (R := projGenRels S) p,
          ← map_mul]; exact hu''
      have hvq_ne := ruskucAct_mul_ne_none_left hrep hinj
        (by simpa only [map_mul, evalWord_of] using hvqp_ne)
      have hvq_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ v q).mp hvq_ne
      let u' := actTarget p₀ v q hvq_le
      have hu'_act := act_eq_some_actTarget hGen p₀ v q hvq_le
      have hu'p_ne : act u' ↑(of (projGenRels S) p) ≠ none := by
        rw [← ruskucAct_mul_eq_some hrep hinj hu'_act]
        simpa only [map_mul, evalWord_of] using hvqp_ne
      have hu'p_le := (ruskucAct_pgOf_ne_none_iff hGen p₀ u' p).mp hu'p_ne
      let w := actTarget p₀ u' p hu'p_le
      have hpqp_eq : evalWord (projGenRels S) (FreeMonoid.of (projConj p q)) =
          ↑(of (projGenRels S) p * of (projGenRels S) q * of (projGenRels S) p) := by
        rw [evalWord_of]; exact congrArg WithOne.coe (pgOf_mul_pgOf_mul_pgOf p q).symm
      have htw_act : act t (evalWord (projGenRels S) (FreeMonoid.of (projConj p q))) = some w := by
        rw [hpqp_eq, WithOne.coe_mul, WithOne.coe_mul, mul_assoc,
          ruskucAct_mul_eq_some hrep hinj hv_act, ruskucAct_mul_eq_some hrep hinj hu'_act,
          act_eq_some_actTarget hGen p₀ u' p hu'p_le]
      have htw := (ruskucAct_pgOf_eq_some_iff hGen p₀ t w (projConj p q)).mp htw_act
      have hF_tv : AreFriendly t.1 v.1 := actTarget_areFriendly htp_le
      have hF_vu' : AreFriendly v.1 u'.1 := actTarget_areFriendly hvq_le
      have hF_u'w : AreFriendly u'.1 w.1 := actTarget_areFriendly hu'p_le
      have hF_tw : AreFriendly t.1 w.1 :=
        htw.2 ▸ (friendlyLE_iff_areFriendly_conj t.2.1 (projConj p q).2).mp htw.1
      have h_rel := PresentedGroup.one_of_mem (rels := linkedDiamondRels p₀ T)
        (Or.inr (Or.inr (Or.inr ⟨⟨(t, v), hF_tv⟩, ⟨(t, w), hF_tw⟩,
          ⟨(u', v), hF_vu'.symm⟩, ⟨(u', w), hF_u'w⟩, rfl, rfl, rfl, rfl,
          ⟨p.1, t.2.1, u'.2.1, v.2.1, w.2.1, p.2, hF_tv, hF_tw, hF_vu'.symm, hF_u'w, rfl, rfl⟩,
          rfl⟩)))
      rw [rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc])
          hu hu'',
        rw_congr hGen p₀ (FreeSemigroup.toFreeMonoid_of (projConj p q)) hv hv',
        ruskucRewrite_of_mul e₀ rep hrep hinj hsurj t p _ hu'' hp_ne hv_act hvqp_ne,
        rwf_pair hGen p₀ v u' q p hu'_act hvq_ne hu'p_ne hvqp_ne, ruskucRewrite_of]
      simp only [map_mul, map_inv, mul_inv_eq_one]
      rw [hMk t p hp_ne v rfl hF_tv, hMk v q hvq_ne u' rfl hF_vu', hMk u' p hu'p_ne w rfl hF_u'w,
        hMk t (projConj p q) hv' w htw.2 hF_tw,
        show (⟨(v, u'), hF_vu'⟩ : FriendlyPairD p₀) =
          FriendlyPairD.swap ⟨(u', v), hF_vu'.symm⟩ from rfl, ← hswap]
      simp only [map_mul, map_inv, mul_inv_eq_one] at h_rel
      change (PresentedGroup.of (rels := linkedDiamondRels p₀ T) ⟨(t, v), hF_tv⟩)⁻¹ *
          PresentedGroup.of (rels := linkedDiamondRels p₀ T) ⟨(t, w), hF_tw⟩ =
        (PresentedGroup.of (rels := linkedDiamondRels p₀ T) ⟨(u', v), hF_vu'.symm⟩)⁻¹ *
          PresentedGroup.of (rels := linkedDiamondRels p₀ T) ⟨(u', w), hF_u'w⟩ at h_rel
      rw [← h_rel, mul_inv_cancel_left]

private lemma treeSchreierWord_adj_eq (T : SimpleGraph (DProjection p₀)) (hT_tree : T.IsTree)
    {a b : DProjection p₀} (hab : T.Adj a b) :
    (treeSchreierWord p₀ T hT_tree a * FreeMonoid.of b.toProjection =
      treeSchreierWord p₀ T hT_tree b) ∨
    (treeSchreierWord p₀ T hT_tree b * FreeMonoid.of a.toProjection =
      treeSchreierWord p₀ T hT_tree a) := by
  let pa := (hT_tree.existsUnique_path (DProjection.root p₀) a).choose
  let pb := (hT_tree.existsUnique_path (DProjection.root p₀) b).choose
  have hpa := (hT_tree.existsUnique_path (DProjection.root p₀) a).choose_spec.1
  have hpb := (hT_tree.existsUnique_path (DProjection.root p₀) b).choose_spec.1
  have mk_eq : ∀ {u v : DProjection p₀} (pu : T.Walk (DProjection.root p₀) u)
      (pv : T.Walk (DProjection.root p₀) v) (hadj : T.Adj u v), pv = pu.concat hadj →
      FreeMonoid.ofList (pu.support.tail.map DProjection.toProjection) *
        FreeMonoid.of v.toProjection =
      FreeMonoid.ofList (pv.support.tail.map DProjection.toProjection) := by
    intro u v pu pv hadj hc
    have hs : pv.support.tail = pu.support.tail ++ [v] := by
      rw [hc, SimpleGraph.Walk.support_concat]
      cases h : pu.support with
      | nil => exact (SimpleGraph.Walk.support_ne_nil _ h).elim
      | cons _ _ => simp
    exact FreeMonoid.ext (by
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, hs,
        List.map_append, List.map_singleton])
  by_cases hmem : a ∈ pb.support
  · exact Or.inl (mk_eq pa pb hab (hT_tree.isAcyclic.path_concat hpa hpb hab hmem))
  · exact Or.inr (mk_eq pb pa hab.symm (hT_tree.isAcyclic.path_concat hpb hpa hab.symm
      (hT_tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpa hpb hab hmem)))

private lemma linkedDiamondToRuskuc_kills_rels (T : SimpleGraph (DProjection p₀))
    (hT_tree : T.IsTree) {g : FreeGroup (FriendlyPairD p₀)}
    (hg : g ∈ linkedDiamondRels p₀ T) :
    PresentedGroup.mk (ruskucRels e₀ rep hrep hinj hsurj (treeSchreierWord p₀ T hT_tree))
      (linkedDiamondToRuskucHom hGen p₀ g) = 1 := by
  classical
  let rels := ruskucRels e₀ rep hrep hinj hsurj (treeSchreierWord p₀ T hT_tree)
  have hGen_eq := ruskucAct_of_eq_conj hGen p₀ T hT_tree
  have hInv_pair (x : FriendlyPairD p₀) :
      PresentedGroup.mk rels (linkedDiamondToRuskucHom hGen p₀
        (FreeGroup.of x * FreeGroup.of x.swap)) = 1 := by
    simp only [linkedDiamondToRuskucHom, map_mul, FreeGroup.lift_apply_of]
    have hx_ne := act_ne_none_of_le hGen p₀ x.1.1 x.1.2.toProjection x.2.1
    have hy_ne := act_ne_none_of_le hGen p₀ x.1.2 x.1.1.toProjection x.2.2
    have hact_xy : act x.1.1 ↑(of (projGenRels S) x.1.2.toProjection) = some x.1.2 :=
      (ruskucAct_pgOf_eq_some_iff hGen p₀ x.1.1 x.1.2 x.1.2.toProjection).mpr
        ⟨x.2.1, x.2.2.symm⟩
    have hact_yx : act x.1.2 ↑(of (projGenRels S) x.1.1.toProjection) = some x.1.1 :=
      (ruskucAct_pgOf_eq_some_iff hGen p₀ x.1.2 x.1.1 x.1.1.toProjection).mpr
        ⟨x.2.2, x.2.1.symm⟩
    let w := FreeMonoid.of x.1.2.toProjection * FreeMonoid.of x.1.1.toProjection
    have h1 : act x.1.1 (evalWord (projGenRels S) w) ≠ none := by
      rw [map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_xy]; exact hy_ne
    have h1' : act x.1.1 (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
        (FreeSemigroup.of x.1.2.toProjection * FreeSemigroup.of x.1.1.toProjection))) ≠ none := by
      simpa only [w, map_mul, FreeSemigroup.toFreeMonoid_of] using h1
    have h2 : act x.1.1 (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
        ((FreeSemigroup.of x.1.2.toProjection * FreeSemigroup.of x.1.1.toProjection) *
          (FreeSemigroup.of x.1.2.toProjection * FreeSemigroup.of x.1.1.toProjection)))) ≠
        none := by
      let op := of (projGenRels S) x.1.2.toProjection
      let oq := of (projGenRels S) x.1.1.toProjection
      have hpq2 : (op * oq) * (op * oq) = op * oq :=
        (pgOf_mul_isIdempotentElem x.1.2.toProjection x.1.1.toProjection).eq
      simp only [map_mul, FreeSemigroup.toFreeMonoid_of, evalWord_of, ← WithOne.coe_mul]
      change act x.1.1 ↑((op * oq) * (op * oq)) ≠ none
      rw [hpq2, WithOne.coe_mul]; simpa only [op, oq, w, map_mul, evalWord_of] using h1
    have h2' : act x.1.1 (evalWord (projGenRels S) (w * w)) ≠ none := by
      simpa only [w, map_mul, FreeSemigroup.toFreeMonoid_of] using h2
    have hrel := PresentedGroup.one_of_mem (rels := rels) (Or.inr ⟨x.1.1, _, _,
      mem_projGenRels_iff.mpr
        (Or.inr (Or.inl ⟨x.1.2.toProjection, x.1.1.toProjection, rfl, rfl⟩)), h2, h1', rfl⟩)
    have h1_act : act x.1.1 (evalWord (projGenRels S) w) = some x.1.1 := by
      rw [map_mul, evalWord_of, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_xy, hact_yx]
    rw [rw_congr hGen p₀ (by simp only [w, map_mul, FreeSemigroup.toFreeMonoid_of]) h2 h2',
      rw_congr hGen p₀ (by simp only [w, map_mul, FreeSemigroup.toFreeMonoid_of]) h1' h1,
      ruskucRewrite_mul e₀ rep hrep hinj hsurj x.1.1 w w h2' h1 h1_act h1,
      map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one,
      rwf_pair hGen p₀ x.1.1 x.1.2 x.1.2.toProjection x.1.1.toProjection
        hact_xy hx_ne hy_ne h1, map_mul] at hrel
    exact hrel
  rcases hg with ⟨x, hadj, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ |
      ⟨sv, sw, uv, uw, hsvw, huvw, hsu_v, hsu_w, hLk, rfl⟩
  · simp only [linkedDiamondToRuskucHom, FreeGroup.lift_apply_of]
    rcases treeSchreierWord_adj_eq p₀ T hT_tree hadj with hdir | hrev
    · exact PresentedGroup.one_of_mem (Or.inl ⟨x.1.1, x.1.2.toProjection,
        act_ne_none_of_le hGen p₀ x.1.1 x.1.2.toProjection x.2.1, x.1.2,
        (ruskucAct_pgOf_eq_some_iff hGen p₀ x.1.1 x.1.2 x.1.2.toProjection).mpr
          ⟨x.2.1, x.2.2.symm⟩, hdir, rfl⟩)
    · have hswap_one := PresentedGroup.one_of_mem (rels := rels) (Or.inl ⟨x.1.2,
        x.1.1.toProjection, act_ne_none_of_le hGen p₀ x.1.2 x.1.1.toProjection x.2.2, x.1.1,
        (ruskucAct_pgOf_eq_some_iff hGen p₀ x.1.2 x.1.1 x.1.1.toProjection).mpr
          ⟨x.2.2, x.2.1.symm⟩, hrev, rfl⟩)
      have hpair := hInv_pair x
      simp only [linkedDiamondToRuskucHom, map_mul, FreeGroup.lift_apply_of] at hpair
      change PresentedGroup.mk rels (FreeGroup.of ⟨(x.1.2, x.1.1.toProjection), _⟩) = 1
        at hswap_one
      change PresentedGroup.mk rels (FreeGroup.of ⟨(x.1.1, x.1.2.toProjection), _⟩) *
        PresentedGroup.mk rels (FreeGroup.of ⟨(x.1.2, x.1.1.toProjection), _⟩) = 1 at hpair
      rwa [hswap_one, mul_one] at hpair
  · simp only [linkedDiamondToRuskucHom, FreeGroup.lift_apply_of, FriendlyPairD.diag]
    exact ruskuc_of_conj_self_eq_one hGen p₀ T hT_tree p p p.toProjection
      ((ruskucAct_pgOf_eq_some_iff hGen p₀ p p p.toProjection).mpr
        ⟨IsIdempotentElem.friendlyLE_self p.2.1.1, by simp [p.2.1.1]⟩)
      (act_ne_none_of_le hGen p₀ p p.toProjection (IsIdempotentElem.friendlyLE_self p.2.1.1))
  · exact hInv_pair x
  · obtain ⟨p, _, _, _, _, hp, hsvF, hswF, huvF, huwF, hps, hpu⟩ := hLk
    let p' : projections S := ⟨p, hp⟩
    let s := sv.1.1; let u := uv.1.1; let v := sv.1.2; let w := sw.1.2
    have hsw_eq : sw = ⟨(s, w), hswF⟩ := Subtype.ext (Prod.ext hsvw.symm rfl)
    have huv_eq : uv = ⟨(u, v), huvF⟩ := Subtype.ext (Prod.ext rfl hsu_v.symm)
    have huw_eq : uw = ⟨(u, w), huwF⟩ := Subtype.ext (Prod.ext huvw.symm hsu_w.symm)
    have hsv_eq : sv = ⟨(s, v), hsvF⟩ := Subtype.ext (Prod.ext rfl rfl)
    have hsp : FriendlyLE s.1 p'.1 :=
      (friendlyLE_iff_areFriendly_conj s.2.1 hp).mpr (hps.symm ▸ hsvF)
    have hvq : FriendlyLE v.1 u.1 := huvF.2
    have hup : FriendlyLE u.1 p'.1 :=
      (friendlyLE_iff_areFriendly_conj u.2.1 hp).mpr (hpu.symm ▸ huwF)
    have hsp_ne := act_ne_none_of_le hGen p₀ s p' hsp
    have hvq_ne := act_ne_none_of_le hGen p₀ v u.toProjection hvq
    have hup_ne := act_ne_none_of_le hGen p₀ u p' hup
    have hact_sv : act s ↑(of (projGenRels S) p') = some v :=
      (ruskucAct_pgOf_eq_some_iff hGen p₀ s v p').mpr ⟨hsp, hps.symm⟩
    have hact_vu : act v ↑(of (projGenRels S) u.toProjection) = some u :=
      (ruskucAct_pgOf_eq_some_iff hGen p₀ v u u.toProjection).mpr ⟨hvq, huvF.1.symm⟩
    have hpup_w : projConj p' u.toProjection = w.toProjection := Subtype.ext hpu
    have hsw_ne : act s ↑(of (projGenRels S) (projConj p' u.toProjection)) ≠ none := by
      rw [hpup_w]; exact act_ne_none_of_le hGen p₀ s w.toProjection hswF.1
    have hvup_ne : act v (evalWord (projGenRels S)
        (FreeMonoid.of u.toProjection * FreeMonoid.of p')) ≠ none := by
      rw [map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_vu]; exact hup_ne
    have hu3' : act s (evalWord (projGenRels S)
        (FreeMonoid.of p' * (FreeMonoid.of u.toProjection * FreeMonoid.of p'))) ≠ none := by
      rw [map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hact_sv]; exact hvup_ne
    have hu3 : act s (evalWord (projGenRels S) (FreeSemigroup.toFreeMonoid
        (FreeSemigroup.of p' * FreeSemigroup.of u.toProjection * FreeSemigroup.of p'))) ≠
        none := by
      simpa only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc] using hu3'
    have hsw_ne' : act s (evalWord (projGenRels S)
        (FreeSemigroup.toFreeMonoid (FreeSemigroup.of (projConj p' u.toProjection)))) ≠ none := by
      simpa only [FreeSemigroup.toFreeMonoid_of, evalWord_of] using hsw_ne
    have hrel := PresentedGroup.one_of_mem (rels := rels) (Or.inr ⟨s, _, _,
      mem_projGenRels_iff.mpr (Or.inr (Or.inr ⟨p', u.toProjection, rfl, rfl⟩)),
      hu3, hsw_ne', rfl⟩)
    rw [rw_congr hGen p₀ (by simp only [map_mul, FreeSemigroup.toFreeMonoid_of, mul_assoc])
        hu3 hu3',
      rw_congr hGen p₀ (FreeSemigroup.toFreeMonoid_of _) hsw_ne' hsw_ne,
      ruskucRewrite_of_mul e₀ rep hrep hinj hsurj s p' _ hu3' hsp_ne hact_sv hvup_ne,
      rwf_pair hGen p₀ v u u.toProjection p' hact_vu hvq_ne hup_ne hvup_ne,
      rw_of_coe, map_mul, map_inv, mul_inv_eq_one] at hrel
    let gen (a : DProjection p₀) (b : projections S)
        (h : act a ↑(of (projGenRels S) b) ≠ none) :=
      PresentedGroup.of (rels := rels) ⟨(a, b), h⟩
    have h_sv_prod : gen s v.toProjection
          (act_ne_none_of_le hGen p₀ s v.toProjection hsvF.1) = gen s p' hsp_ne := by
      dsimp only [gen]; rw [hGen_eq s p' hsp_ne]
      exact congrArg (PresentedGroup.of (rels := rels))
        (Subtype.ext (Prod.ext rfl (Subtype.ext hps.symm)))
    have h_uw_prod : gen u w.toProjection
          (act_ne_none_of_le hGen p₀ u w.toProjection huwF.1) = gen u p' hup_ne := by
      dsimp only [gen]; rw [hGen_eq u p' hup_ne]
      exact congrArg (PresentedGroup.of (rels := rels))
        (Subtype.ext (Prod.ext rfl (Subtype.ext hpu.symm)))
    have h_sw_prod : gen s w.toProjection
          (act_ne_none_of_le hGen p₀ s w.toProjection hswF.1) =
        gen s (projConj p' u.toProjection) hsw_ne := by
      dsimp only [gen]; rw [hGen_eq s (projConj p' u.toProjection) hsw_ne]
      exact congrArg (PresentedGroup.of (rels := rels)) (Subtype.ext (Prod.ext rfl (Subtype.ext (by
        change w.1 = (p * u.1 * p) * s.1 * (p * u.1 * p); rw [hpu]; exact hswF.2.symm))))
    have h_vu_inv : (gen u v.toProjection
          (act_ne_none_of_le hGen p₀ u v.toProjection huvF.1))⁻¹ =
        gen v u.toProjection hvq_ne := by
      have hpair := hInv_pair ⟨(u, v), huvF⟩
      simp only [linkedDiamondToRuskucHom, map_mul, FreeGroup.lift_apply_of] at hpair
      exact inv_eq_of_mul_eq_one_right hpair
    simp only [linkedDiamondToRuskucHom, map_mul, map_inv, FreeGroup.lift_apply_of,
      hsv_eq, hsw_eq, huv_eq, huw_eq]
    change (gen s v.toProjection _)⁻¹ * gen s w.toProjection _ *
      ((gen u v.toProjection _)⁻¹ * gen u w.toProjection _)⁻¹ = 1
    change gen s p' hsp_ne * (gen v u.toProjection hvq_ne * gen u p' hup_ne) =
      gen s (projConj p' u.toProjection) hsw_ne at hrel
    rw [h_sv_prod, h_sw_prod, h_uw_prod, h_vu_inv, mul_inv_rev, ← hrel]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel]

/-- **Linked-diamond presentation** (`th:linkedpres`): for a projection-generated regular
$*$-semigroup $S$, a projection $p_0 \in P(S)$, and a spanning tree $T$ of the friendliness graph
on $P_D$, the maximal subgroup $H_{x_{p_0}}$ of $\mathrm{PG}(P)$ is isomorphic to
`PresentedGroup (linkedDiamondRels p₀ T)`. -/
noncomputable def linkedDiamondPresEquiv (T : SimpleGraph (DProjection p₀))
    (hT_le : T ≤ friendlinessGraph p₀) (hT_tree : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (linkedDiamondRels p₀ T) := by
  let r := treeSchreierWord p₀ T hT_tree
  have hr := isSchreierSystem_treeSchreierWord hGen p₀ T hT_le hT_tree
  let r' := Classical.choose (exists_isSchreierInv e₀ (DProjection.root p₀) rep hinj hsurj
    (pgRep_root hGen p₀) hr.2.2)
  have hr' : IsSchreierInv e₀ rep r r' := Classical.choose_spec
    (exists_isSchreierInv e₀ (DProjection.root p₀) rep hinj hsurj (pgRep_root hGen p₀) hr.2.2)
  let eRuskuc := maximalSubgroupMulEquivRuskuc e₀ (DProjection.root p₀) rep hrep hinj hsurj
    (pgRep_root hGen p₀) r r' hr hr'
  let rrels := ruskucRels e₀ rep hrep hinj hsurj r
  let fwd : PresentedGroup rrels →* PresentedGroup (linkedDiamondRels p₀ T) :=
    PresentedGroup.toGroup fun g hg ↦ by
      have hcomp : FreeGroup.lift (fun a ↦ PresentedGroup.mk (linkedDiamondRels p₀ T)
            (ruskucToLinkedDiamondHom hGen p₀ (FreeGroup.of a))) =
          (PresentedGroup.mk (linkedDiamondRels p₀ T)).comp
            (ruskucToLinkedDiamondHom hGen p₀) := by ext a; simp
      change (FreeGroup.lift _) g = 1; rw [DFunLike.congr_fun hcomp g]
      exact ruskucToLinkedDiamond_kills_rels hGen p₀ T hT_le hT_tree hg
  let bwd : PresentedGroup (linkedDiamondRels p₀ T) →* PresentedGroup rrels :=
    PresentedGroup.toGroup fun g hg ↦ by
      have hcomp : FreeGroup.lift (fun a ↦ PresentedGroup.mk rrels
            (linkedDiamondToRuskucHom hGen p₀ (FreeGroup.of a))) =
          (PresentedGroup.mk rrels).comp (linkedDiamondToRuskucHom hGen p₀) := by ext a; simp
      change (FreeGroup.lift _) g = 1; rw [DFunLike.congr_fun hcomp g]
      exact linkedDiamondToRuskuc_kills_rels hGen p₀ T hT_tree hg
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    ext ⟨⟨t, p⟩, ht⟩
    change PresentedGroup.mk rrels (linkedDiamondToRuskucHom hGen p₀
      (ruskucToLinkedDiamondHom hGen p₀ (FreeGroup.of ⟨(t, p), ht⟩))) = _
    simp only [ruskucToLinkedDiamondHom, linkedDiamondToRuskucHom, FreeGroup.lift_apply_of]
    exact (ruskucAct_of_eq_conj hGen p₀ T hT_tree t p ht).symm
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    ext x
    change PresentedGroup.mk (linkedDiamondRels p₀ T) (ruskucToLinkedDiamondHom hGen p₀
      (linkedDiamondToRuskucHom hGen p₀ (FreeGroup.of x))) = _
    simp only [ruskucToLinkedDiamondHom, linkedDiamondToRuskucHom, FreeGroup.lift_apply_of]
    exact congrArg (PresentedGroup.of (rels := linkedDiamondRels p₀ T))
      (Subtype.ext (Prod.ext rfl (Subtype.ext x.2.2)))
  exact eRuskuc.trans (fwd.toMulEquiv bwd hleft hright)

end WithPG

end LinkedDiamondProof

end LinkedDiamondPresentation

section NontrivialWitnesses

private def fin3U01 : Fin 3 ⊕ Fin 3 → Fin 3 × Fin 3 := Sum.elim (0, ·) (1, ·)

private def fin3U12 : Fin 3 ⊕ Fin 3 → Fin 3 × Fin 3 := Sum.elim (1, ·) (2, ·)

private def fin3U02 : Fin 3 ⊕ Fin 3 → Fin 3 × Fin 3 := Sum.elim (0, ·) (2, ·)

private def fin3StepAdj (fa fb : Fin 3 ⊕ Fin 3 → Fin 6) (i j : Fin 3 × Fin 3) : Bool :=
  decide (i = j ∨ (∃ x y, fa x = fa y ∧ fin3U01 x = i ∧ fin3U01 y = j) ∨
    (∃ x y, fb x = fb y ∧ fin3U12 x = i ∧ fin3U12 y = j))

private lemma fin3_prodGraphSetoid_of_stepAdj {fa fb : Fin 3 ⊕ Fin 3 → Fin 6}
    {i j : Fin 3 × Fin 3} (h : fin3StepAdj fa fb i j = true) :
    PartitionDiagram.prodGraphSetoid ⟨Setoid.ker fa⟩ ⟨Setoid.ker fb⟩ i j := by
  rcases of_decide_eq_true h with rfl | ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
  · exact (PartitionDiagram.prodGraphSetoid ⟨Setoid.ker fa⟩ ⟨Setoid.ker fb⟩).refl' _
  · exact PartitionDiagram.le_prodUpper ⟨Setoid.ker fa⟩ ⟨Setoid.ker fb⟩ hxy
  · exact PartitionDiagram.le_prodLower ⟨Setoid.ker fa⟩ ⟨Setoid.ker fb⟩ hxy

private lemma fin3_mul_eq_of_cert (fa fb fc : Fin 3 ⊕ Fin 3 → Fin 6)
    (step : Fin 3 × Fin 3 → Fin 3 × Fin 3)
    (hcert : (∀ x y, fa x = fa y → step^[2] (fin3U01 x) = step^[2] (fin3U01 y)) ∧
      (∀ x y, fb x = fb y → step^[2] (fin3U12 x) = step^[2] (fin3U12 y)) ∧
      (∀ i, fin3StepAdj fa fb i (step i) = true) ∧
      (∀ u v, fc u = fc v ↔ step^[2] (fin3U02 u) = step^[2] (fin3U02 v))) :
    (⟨Setoid.ker fa⟩ : PartitionDiagram (Fin 3)) * ⟨Setoid.ker fb⟩ =
      (⟨Setoid.ker fc⟩ : PartitionDiagram (Fin 3)) := by
  obtain ⟨h1, h2, hstep, hfc⟩ := hcert
  let Q := PartitionDiagram.prodGraphSetoid
    (⟨Setoid.ker fa⟩ : PartitionDiagram (Fin 3)) ⟨Setoid.ker fb⟩
  have hle : Q ≤ Setoid.ker (step^[2]) := by
    dsimp only [Q]; rw [PartitionDiagram.prodGraphSetoid_def]
    exact sup_le
      ((Setoid.gc_map_comap (f := fin3U01)).le_iff_le.mpr fun _ _ h ↦ h1 _ _ h)
      ((Setoid.gc_map_comap (f := fin3U12)).le_iff_le.mpr fun _ _ h ↦ h2 _ _ h)
  have hreach : ∀ i, Q i (step^[2] i) := fun i ↦ Q.trans'
    (fin3_prodGraphSetoid_of_stepAdj (hstep i))
    (fin3_prodGraphSetoid_of_stepAdj (hstep (step i)))
  apply PartitionDiagram.ext_rel_iff.mpr; intro u v
  change Q (fin3U02 u) (fin3U02 v) ↔ fc u = fc v; rw [hfc u v]
  exact ⟨fun h ↦ hle h, fun h ↦ Q.trans' (hreach _) (Q.symm' (h ▸ hreach _))⟩

private lemma fin3_ker_mem_projections (f : Fin 3 ⊕ Fin 3 → Fin 6)
    (hproj : (∀ x y, f (.inl x) = f (.inl y) ↔ f (.inr x) = f (.inr y)) ∧
      (∀ x, (∃ y, f (.inl x) = f (.inr y)) ↔ (∃ y, f (.inl y) = f (.inr x))) ∧
      (∀ x y, f (.inl x) = f (.inr y) → f (.inl x) = f (.inr x))) :
    (⟨Setoid.ker f⟩ : PartitionDiagram (Fin 3)) ∈ projections (PartitionDiagram (Fin 3)) :=
  PartitionDiagram.mem_projections_iff.mpr
    ⟨Setoid.ext hproj.1, Set.ext hproj.2.1, fun x ⟨y, hxy⟩ ↦ hproj.2.2 x y hxy⟩

private lemma fin3_friendly_cert {fa fb fc : Fin 3 ⊕ Fin 3 → Fin 6}
    (hpa : (⟨Setoid.ker fa⟩ : PartitionDiagram (Fin 3)) ∈ projections _)
    (hpb : (⟨Setoid.ker fb⟩ : PartitionDiagram (Fin 3)) ∈ projections _)
    (step : Fin 3 × Fin 3 → Fin 3 × Fin 3)
    (hcert : ((∀ x y, fa x = fa y → step^[2] (fin3U01 x) = step^[2] (fin3U01 y)) ∧
      (∀ x y, fb x = fb y → step^[2] (fin3U12 x) = step^[2] (fin3U12 y)) ∧
      (∀ i, fin3StepAdj fa fb i (step i) = true) ∧
      (∀ u v, fc u = fc v ↔ step^[2] (fin3U02 u) = step^[2] (fin3U02 v))) ∧
      (∀ x, (∃ y, fc (.inl x) = fc (.inr y)) ↔ (∃ y, fa (.inl x) = fa (.inr y))) ∧
      (∀ x y, fc (.inl x) = fc (.inl y) ↔ fa (.inl x) = fa (.inl y)) ∧
      (∀ y, (∃ x, fc (.inl x) = fc (.inr y)) ↔ (∃ x, fb (.inl x) = fb (.inr y))) ∧
      (∀ x y, fc (.inr x) = fc (.inr y) ↔ fb (.inr x) = fb (.inr y))) :
    AreFriendly (⟨Setoid.ker fa⟩ : PartitionDiagram (Fin 3)) ⟨Setoid.ker fb⟩ := by
  have hmul := fin3_mul_eq_of_cert fa fb fc step hcert.1
  refine (areFriendly_iff_greenR_and_greenL hpa hpb).mpr ⟨?_, ?_⟩
  · rw [hmul, PartitionDiagram.greenR_iff]
    exact ⟨Set.ext fun x ↦ (hcert.2.1 x).symm, Setoid.ext fun x y ↦ (hcert.2.2.1 x y).symm⟩
  · rw [hmul, PartitionDiagram.greenL_iff]
    exact ⟨Set.ext fun y ↦ hcert.2.2.2.1 y, Setoid.ext hcert.2.2.2.2⟩

private lemma fin3_ne_of_rel {fa fb : Fin 3 ⊕ Fin 3 → Fin 6} (u v : Fin 3 ⊕ Fin 3)
    (h : fa u = fa v ∧ fb u ≠ fb v) :
    (⟨Setoid.ker fa⟩ : PartitionDiagram (Fin 3)) ≠ ⟨Setoid.ker fb⟩ :=
  fun heq ↦ h.2 ((PartitionDiagram.ext_rel_iff.mp heq u v).mp h.1)

private def fin3P : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inr 0 => 0 | .inl 1 | .inr 1 => 1 | .inl 2 => 2 | .inr 2 => 5

private def fin3S : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 2 | .inr 0 | .inr 2 => 0 | .inl 1 => 1 | .inr 1 => 4

private def fin3U : Fin 3 ⊕ Fin 3 → Fin 6 := fun _ ↦ 0

private def fin3V : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inr 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inr 1 => 4 | .inr 2 => 5

private def fin3W : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 1 | .inr 0 | .inr 1 => 0 | .inl 2 => 2 | .inr 2 => 5

private def fin3PS : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inr 0 | .inr 2 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inr 1 => 4

private def fin3PU : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 1 | .inr 0 | .inr 1 | .inr 2 => 0 | .inl 2 => 2

private def fin3SV : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 2 | .inr 0 => 0 | .inl 1 => 1 | .inr 1 => 4 | .inr 2 => 5

private def fin3SW : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 2 | .inr 0 | .inr 1 => 0 | .inl 1 => 1 | .inr 2 => 5

private def fin3UV : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 1 | .inl 2 | .inr 0 => 0 | .inr 1 => 4 | .inr 2 => 5

private def fin3UW : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 | .inl 1 | .inl 2 | .inr 0 | .inr 1 => 0 | .inr 2 => 5

/-- `[Nontrivial]` non-vacuity and separation witnesses for linked configurations and
`linkedDiamondPresEquiv`:
1. On `RectangularStarBand (Fin 2)`: projection-generation, connected friendliness graph,
   spanning tree with `linkedDiamondPresEquiv`, degenerate linked diamond/square/triangle,
   and negative `¬ IsLinkedDiamond` separation witness.
2. On `PartitionDiagram (Fin 3)`: concrete non-degenerate `IsLinkedDiamondWith`
   (`¬ IsDegenerateLinkedDiamond`), non-degenerate `IsLinkedSquare`, and non-degenerate
   `IsLinkedTriangleWith`. -/
theorem exists_nontrivial_linkedDiamond_witnesses :
    (∃ (p₀ p₁ : projections (RectangularStarBand (Fin 2))),
        Subsemigroup.closure (projections (RectangularStarBand (Fin 2))) = ⊤ ∧
        Nontrivial (RectangularStarBand (Fin 2)) ∧
        (friendlinessGraph p₀).Connected ∧
        (∃ T, T ≤ friendlinessGraph p₀ ∧ T.IsTree ∧
          Nonempty (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
            PresentedGroup (linkedDiamondRels p₀ T))) ∧
        IsLinkedDiamondWith p₀.1 p₀.1 p₁.1 p₁.1 p₁.1 ∧
        IsDegenerateLinkedDiamond p₀.1 p₀.1 p₁.1 p₁.1 ∧
        IsLinkedSquare (p₀.1 * p₁.1) (p₀.1 * p₁.1) (p₀.1 * p₁.1) (p₀.1 * p₁.1) ∧
        IsLinkedTriangleWith p₁.1 p₀.1 p₁.1 p₁.1 ∧
        ¬ IsLinkedDiamond p₀.1 p₁.1 p₀.1 p₁.1) ∧
      (∃ (S : Type) (_ : RegularStarSemigroup S) (_ : Nontrivial S) (s u v w p : S),
        IsLinkedDiamondWith s u v w p ∧ ¬ IsDegenerateLinkedDiamond s u v w ∧
        IsLinkedSquare (s * v) (s * w) (u * v) (u * w) ∧
        IsLinkedTriangleWith v u w p ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w) := by
  refine ⟨?_, ?_⟩
  · let d : Fin 2 → RectangularStarBand (Fin 2) := fun i ↦ ⟨i, i⟩
    let p₀ : projections (RectangularStarBand (Fin 2)) := ⟨d 0, ⟨rfl, rfl⟩⟩
    let p₁ : projections (RectangularStarBand (Fin 2)) := ⟨d 1, ⟨rfl, rfl⟩⟩
    have hGen : Subsemigroup.closure (projections (RectangularStarBand (Fin 2))) = ⊤ :=
      top_unique fun x _ ↦ (show d x.fst * d x.snd = x from rfl) ▸
        Subsemigroup.mul_mem _
          (Subsemigroup.subset_closure (show d x.fst ∈ projections _ from ⟨rfl, rfl⟩))
          (Subsemigroup.subset_closure (show d x.snd ∈ projections _ from ⟨rfl, rfl⟩))
    obtain ⟨T, hT_le, hT_tree⟩ := exists_spanningTree_friendlinessGraph hGen p₀
    have hF01 : AreFriendly p₀.1 p₁.1 := ⟨rfl, rfl⟩
    have hD : IsLinkedDiamondWith p₀.1 p₀.1 p₁.1 p₁.1 p₁.1 :=
      ⟨p₀.2, p₀.2, p₁.2, p₁.2, p₁.2, hF01, hF01, hF01, hF01, rfl, rfl⟩
    refine ⟨p₀, p₁, hGen, inferInstance, friendlinessGraph_connected hGen p₀,
      ⟨T, hT_le, hT_tree, ⟨linkedDiamondPresEquiv hGen p₀ T hT_le hT_tree⟩⟩,
      hD, Or.inl rfl, ⟨p₁.1, hD.isLinkedSquareWith⟩,
      ⟨p₁.2, p₀.2, p₁.2, p₁.2, p₁.2, IsIdempotentElem.areFriendly_self p₁.2.1,
        IsIdempotentElem.areFriendly_self p₁.2.1, hF01, hF01, rfl, rfl⟩,
      fun ⟨q, hq⟩ ↦
        absurd (hq.2.2.2.2.2.2.2.2.2.1.symm.trans hq.2.2.2.2.2.2.2.2.2.2) (by decide)⟩
  · let mk (f : Fin 3 ⊕ Fin 3 → Fin 6) : PartitionDiagram (Fin 3) :=
      ⟨Setoid.ker f⟩
    let P := mk fin3P; let S := mk fin3S; let U := mk fin3U
    let V := mk fin3V; let W := mk fin3W
    have hPS : P * S = mk fin3PS := fin3_mul_eq_of_cert fin3P fin3S fin3PS (fun i ↦
      if i == (1, 1) then (0, 1)
      else if i == (0, 1) || i == (0, 2) || i == (2, 1) then i else (1, 0)) (by decide)
    have hPSP : P * S * P = V := by
      rw [hPS]; exact fin3_mul_eq_of_cert fin3PS fin3P fin3V (fun i ↦
        if i == (1, 1) then (2, 1)
        else if i == (0, 1) || i == (0, 2) || i == (2, 1) || i == (2, 2) then i else (1, 0))
        (by decide)
    have hPU : P * U = mk fin3PU := fin3_mul_eq_of_cert fin3P fin3U fin3PU (fun i ↦
      if i == (0, 2) then (0, 2) else if i == (0, 1) then (1, 1) else (1, 0)) (by decide)
    have hPUP : P * U * P = W := by
      rw [hPU]; exact fin3_mul_eq_of_cert fin3PU fin3P fin3W (fun i ↦
        if i == (0, 2) || i == (2, 2) then i else if i == (2, 1) then (1, 1) else (1, 0))
        (by decide)
    have hPV : P * V = V := fin3_mul_eq_of_cert fin3P fin3V fin3V (fun i ↦
      if i == (0, 0) || i == (2, 0) then (1, 0) else if i == (1, 1) then (0, 1) else i) (by decide)
    have hPVP : P * V * P = V := by
      rw [hPV]; exact fin3_mul_eq_of_cert fin3V fin3P fin3V (fun i ↦
        if i == (0, 0) || i == (2, 0) then (1, 0) else if i == (1, 1) then (2, 1) else i)
        (by decide)
    have hP : P ∈ projections _ := fin3_ker_mem_projections fin3P (by decide)
    have hS : S ∈ projections _ := fin3_ker_mem_projections fin3S (by decide)
    have hU : U ∈ projections _ := fin3_ker_mem_projections fin3U (by decide)
    have hV : V ∈ projections _ := fin3_ker_mem_projections fin3V (by decide)
    have hW : W ∈ projections _ := fin3_ker_mem_projections fin3W (by decide)
    have hF_SV := fin3_friendly_cert (fc := fin3SV) hS hV (fun i ↦
      if i == (0, 0) || i == (0, 2) || i == (1, 0) || i == (1, 2) || i == (2, 0) then (1, 0)
      else i) (by decide)
    have hF_SW := fin3_friendly_cert (fc := fin3SW) hS hW
      (fun i ↦ if i == (0, 1) || i == (2, 2) then i else (1, 0)) (by decide)
    have hF_UV := fin3_friendly_cert (fc := fin3UV) hU hV
      (fun i ↦ if i == (2, 1) || i == (2, 2) then i else (1, 0)) (by decide)
    have hF_UW := fin3_friendly_cert (fc := fin3UW) hU hW
      (fun i ↦ if i == (2, 2) then (2, 2) else (1, 0)) (by decide)
    have hDia : IsLinkedDiamondWith S U V W P :=
      ⟨hS, hU, hV, hW, hP, hF_SV, hF_SW, hF_UV, hF_UW, hPSP, hPUP⟩
    have hSU : S ≠ U := (fin3_ne_of_rel (.inl 0) (.inl 1) (by decide)).symm
    have hVW : V ≠ W := (fin3_ne_of_rel (.inl 0) (.inl 1) (by decide)).symm
    have hVU : V ≠ U := (fin3_ne_of_rel (.inl 0) (.inl 1) (by decide)).symm
    have hUW : U ≠ W := fin3_ne_of_rel (.inl 0) (.inl 2) (by decide)
    have hSV_ne : S ≠ V := fin3_ne_of_rel (.inl 0) (.inl 2) (by decide)
    refine ⟨PartitionDiagram (Fin 3), inferInstance, PartitionDiagram.nontrivial_fin3,
      S, U, V, W, P, hDia, fun h ↦ by rcases h with h | h | ⟨h, _⟩ <;> tauto,
      ⟨P, hDia.isLinkedSquareWith⟩,
      ⟨hV, hU, hV, hW, hP, IsIdempotentElem.areFriendly_self hV.1, hDia.areFriendly_right,
        hF_UV, hF_UW, hPVP, hPUP⟩,
      hVU, hVW, hUW⟩

end NontrivialWitnesses

end Semigroup
