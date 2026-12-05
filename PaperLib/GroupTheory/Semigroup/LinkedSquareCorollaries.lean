module

public import PaperLib.GroupTheory.Semigroup.LinkedDiamondPresentation
public import PaperLib.GroupTheory.Semigroup.ProjectionQuotientPresentation
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Linked-Square Corollaries and Free Maximal Subgroups

Corollaries of the linked-diamond presentation for maximal subgroups $H_{x_{p_0}}$ of
$\mathrm{PG}(P(S))$:

1. **Linked-square and linked-triangle presentations (`co:lkdp1`)**: equivalence of
   `linkedDiamondRels`, `linkedTriangleRels`, `linkedSquareRels`, and `linkedTriangleIdemRels`
   over `FriendlyPairD p₀` and `DIdempotent ⟨p₀.1, p₀.2.1⟩`.
2. **Degenerate linked diamonds and Jackson–Volkov adjacency semigroups (`pr:free`, `co:0rb`)**:
   free-group collapse when every linked diamond in $D_{p_0}$ is degenerate (rank
   $(|E_D| - 3|P_D|)/2 + 1$), and the adjacency semigroup `Semigroup.AdjacencySemigroup P Γ` of a
   connected simple graph $\Gamma$ with free maximal subgroups of rank $k - n + 1$ in
   $\mathrm{PG}(P(\mathsf{A}(\Gamma)))$.

## Main declarations

- `Semigroup.DProjection.toDIdempotent`, `Semigroup.friendlyPairEquivDIdempotent`
- `Semigroup.presentedGroupMulEquiv`, `Semigroup.linkedTriangleRels`,
  `Semigroup.linkedTrianglePresEquiv`, `Semigroup.friendlinessTreeIdempotents`,
  `Semigroup.linkedSquareAtomRels`, `Semigroup.linkedSquareRels`,
  `Semigroup.linkedSquarePresEquiv`, `Semigroup.linkedTriangleIdemAtomRels`,
  `Semigroup.linkedTriangleIdemRels`, `Semigroup.linkedTriangleIdemPresEquiv`
- `Semigroup.degenerateLinkedDiamondFreeGroupEquiv`, `Semigroup.degenerateLinkedDiamond_rank`,
  `Semigroup.degenerateLinkedDiamond_rank_int`
- `Semigroup.AdjacencySemigroup`, `Semigroup.AdjacencySemigroup.instRegularStarSemigroup`,
  `Semigroup.AdjacencySemigroup.closure_projections_eq_top`,
  `Semigroup.isDegenerateLinkedDiamond_of_isLinkedDiamond_adjacencySemigroup`,
  `Semigroup.adjacencySemigroupMaximalSubgroupMulEquivFreeGroup`,
  `Semigroup.adjacencySemigroup_rank`
- `Semigroup.exists_nontrivial_linkedSquareCorollaries_witnesses`
-/

@[expose] public section

universe u

namespace Semigroup

open RegularStarSemigroup

/-! ### 1. Equivalence of `FriendlyPairD` and `DIdempotent` -/

section FriendlyPairIdemEquiv

variable {S : Type u} [RegularStarSemigroup S]

/-- View `p : DProjection p₀` as an idempotent in `DIdempotent ⟨p₀.1, p₀.2.1⟩`. -/
def DProjection.toDIdempotent {p₀ : projections S} (p : DProjection p₀) :
    DIdempotent ⟨p₀.1, p₀.2.1⟩ := ⟨⟨p.1, p.2.1.1⟩, p.2.2⟩

@[simp, grind =] lemma DProjection.val_toDIdempotent {p₀ : projections S} (p : DProjection p₀) :
    p.toDIdempotent.val.val = p.1 := rfl

lemma DProjection.toDIdempotent_mem_dProj {p₀ : projections S} (p : DProjection p₀) :
    p.toDIdempotent ∈ DProj ⟨p₀.1, p₀.2.1⟩ := p.2.1

lemma DProjection.toDIdempotent_injective (p₀ : projections S) :
    Function.Injective (DProjection.toDIdempotent (p₀ := p₀)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun e : DIdempotent ⟨p₀.1, p₀.2.1⟩ ↦ e.val.val) h)

/-- Canonical bijection $\mathcal{F}_D \xrightarrow{\sim} E_D$ sending $(p, q) \mapsto p q$, with
inverse $e \mapsto (e e^*, e^* e)$. -/
def friendlyPairEquivDIdempotent (p₀ : projections S) :
    FriendlyPairD p₀ ≃ DIdempotent ⟨p₀.1, p₀.2.1⟩ where
  toFun x :=
    ⟨⟨x.1.1.1 * x.1.2.1, mul_isIdempotentElem_of_mem_projections x.1.1.2.1 x.1.2.2.1⟩,
     ((areFriendly_iff_greenR_and_greenL x.1.1.2.1 x.1.2.2.1).mp x.2).1.symm.greenD.trans
       x.1.1.2.2⟩
  invFun e := ⟨(⟨e.mulStar.val.val, e.mulStar_mem_dProj, e.mulStar.greenD⟩,
      ⟨e.starMul.val.val, e.starMul_mem_dProj, e.starMul.greenD⟩), by
    simpa only [DIdempotent.coe_mulStar, DIdempotent.coe_starMul] using
      areFriendly_mul_star_star_mul_of_isIdempotentElem e.val.isIdempotent⟩
  left_inv x := by
    have h := eq_mul_star_and_star_mul_of_isIdempotentElem x.1.1.2.1 x.1.2.2.1 x.2 rfl
    exact Subtype.ext (Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm))
  right_inv e := DIdempotent.ext <| IdempotentPoset.ext <| by
    simpa only [DIdempotent.coe_mulStar, DIdempotent.coe_starMul] using
      mul_star_mul_star_mul_of_isIdempotentElem e.val.isIdempotent

@[simp, grind =] lemma friendlyPairEquivDIdempotent_apply_val {p₀ : projections S}
    (x : FriendlyPairD p₀) : (friendlyPairEquivDIdempotent p₀ x).val.val = x.1.1.1 * x.1.2.1 := rfl

@[simp, grind =] lemma friendlyPairEquivDIdempotent_symm_fst_val {p₀ : projections S}
    (e : DIdempotent ⟨p₀.1, p₀.2.1⟩) :
    ((friendlyPairEquivDIdempotent p₀).symm e).1.1.1 = e.val.val * star e.val.val := rfl

@[simp, grind =] lemma friendlyPairEquivDIdempotent_symm_snd_val {p₀ : projections S}
    (e : DIdempotent ⟨p₀.1, p₀.2.1⟩) :
    ((friendlyPairEquivDIdempotent p₀).symm e).1.2.1 = star e.val.val * e.val.val := rfl

@[simp, grind =] lemma friendlyPairEquivDIdempotent_swap {p₀ : projections S}
    (x : FriendlyPairD p₀) :
    friendlyPairEquivDIdempotent p₀ x.swap = (friendlyPairEquivDIdempotent p₀ x).starIdem :=
  DIdempotent.ext <| IdempotentPoset.ext <| by
    simp only [DIdempotent.coe_starIdem, friendlyPairEquivDIdempotent_apply_val,
      FriendlyPairD.swap_fst, FriendlyPairD.swap_snd, star_mul, x.1.1.2.1.2, x.1.2.2.1.2]

@[simp, grind =] lemma friendlyPairEquivDIdempotent_diag {p₀ : projections S}
    (p : DProjection p₀) :
    friendlyPairEquivDIdempotent p₀ (FriendlyPairD.diag p) = p.toDIdempotent :=
  DIdempotent.ext <| IdempotentPoset.ext p.2.1.1

private lemma dProjection_of_mem_dProj {p₀ : projections S}
    {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} (he : e ∈ DProj ⟨p₀.1, p₀.2.1⟩) :
    ∃ p : DProjection p₀, p.toDIdempotent = e :=
  ⟨⟨e.val.val, he, e.greenD⟩, DIdempotent.ext (IdempotentPoset.ext rfl)⟩

private lemma proj_conj_idempotent {p x y : S} (hp : IsIdempotentElem p) (h : p * x * p = y) :
    p * y * p = y := by
  calc p * y * p = (p * p) * x * (p * p) := by rw [← h]; simp only [mul_assoc]
    _ = y := by rw [hp.eq, h]

/-- Product of two friendly projections in `DProj e₀` as an element of `DIdempotent e₀`. -/
def prodDIdem {e₀ : IdempotentPoset S} {p q : DIdempotent e₀}
    (hp : p ∈ DProj e₀) (hq : q ∈ DProj e₀) (hF : AreFriendly p.val.val q.val.val) :
    DIdempotent e₀ :=
  ⟨⟨p.val.val * q.val.val, mul_isIdempotentElem_of_mem_projections hp hq⟩,
   ((areFriendly_iff_greenR_and_greenL hp hq).mp hF).1.symm.greenD.trans p.greenD⟩

@[simp, grind =] lemma coe_prodDIdem {e₀ : IdempotentPoset S} {p q : DIdempotent e₀}
    (hp : p ∈ DProj e₀) (hq : q ∈ DProj e₀) (hF : AreFriendly p.val.val q.val.val) :
    (prodDIdem hp hq hF).val.val = p.val.val * q.val.val := rfl

end FriendlyPairIdemEquiv

/-! ### 2. Linked-Square and Linked-Triangle Presentations (`co:lkdp1`) -/

section LinkedSquareAndTriangle

variable {S : Type u} [RegularStarSemigroup S]

/-- Defining relators for the linked-triangle presentation (`co:lkdp1`(2)) over
`FreeGroup (FriendlyPairD p₀)` with spanning tree `T : SimpleGraph (DProjection p₀)`. -/
def linkedTriangleRels (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    Set (FreeGroup (FriendlyPairD p₀)) :=
  {g | (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧ g = FreeGroup.of x) ∨
    (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
    (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
    (∃ (us sw uw : FriendlyPairD p₀), us.1.1 = uw.1.1 ∧ us.1.2 = sw.1.1 ∧ sw.1.2 = uw.1.2 ∧
      IsLinkedTriangle sw.1.1.1 us.1.1.1 uw.1.2.1 ∧
      g = FreeGroup.of us * FreeGroup.of sw * (FreeGroup.of uw)⁻¹)}

lemma linkedTriangleRels_def (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    linkedTriangleRels p₀ T = {g | (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧
        g = FreeGroup.of x) ∨ (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
      (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
      (∃ (us sw uw : FriendlyPairD p₀), us.1.1 = uw.1.1 ∧ us.1.2 = sw.1.1 ∧ sw.1.2 = uw.1.2 ∧
        IsLinkedTriangle sw.1.1.1 us.1.1.1 uw.1.2.1 ∧
        g = FreeGroup.of us * FreeGroup.of sw * (FreeGroup.of uw)⁻¹)} := rfl

@[grind =] theorem mem_linkedTriangleRels_iff (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) {g : FreeGroup (FriendlyPairD p₀)} :
    g ∈ linkedTriangleRels p₀ T ↔
      (∃ x : FriendlyPairD p₀, T.Adj x.1.1 x.1.2 ∧ g = FreeGroup.of x) ∨
      (∃ p : DProjection p₀, g = FreeGroup.of (FriendlyPairD.diag p)) ∨
      (∃ x : FriendlyPairD p₀, g = FreeGroup.of x * FreeGroup.of x.swap) ∨
      (∃ (us sw uw : FriendlyPairD p₀), us.1.1 = uw.1.1 ∧ us.1.2 = sw.1.1 ∧ sw.1.2 = uw.1.2 ∧
        IsLinkedTriangle sw.1.1.1 us.1.1.1 uw.1.2.1 ∧
        g = FreeGroup.of us * FreeGroup.of sw * (FreeGroup.of uw)⁻¹) := Iff.rfl

/-- Quotient isomorphism between presentations with equal normal closures. -/
def presentedGroupMulEquiv {α : Type*} {R₁ R₂ : Set (FreeGroup α)}
    (h : Subgroup.normalClosure R₁ = Subgroup.normalClosure R₂) :
    PresentedGroup R₁ ≃* PresentedGroup R₂ :=
  QuotientGroup.congr (Subgroup.normalClosure R₁) (Subgroup.normalClosure R₂)
    (MulEquiv.refl _) (by rw [← h]; exact Subgroup.map_id _)

@[simp] lemma presentedGroupMulEquiv_of {α : Type*} {R₁ R₂ : Set (FreeGroup α)}
    (h : Subgroup.normalClosure R₁ = Subgroup.normalClosure R₂) (a : α) :
    presentedGroupMulEquiv h (PresentedGroup.of a) = PresentedGroup.of a := rfl

@[simp] lemma presentedGroupMulEquiv_symm_of {α : Type*} {R₁ R₂ : Set (FreeGroup α)}
    (h : Subgroup.normalClosure R₁ = Subgroup.normalClosure R₂) (a : α) :
    (presentedGroupMulEquiv h).symm (PresentedGroup.of a) = PresentedGroup.of a := rfl

/-- Over `FreeGroup (FriendlyPairD p₀)`, `linkedDiamondRels p₀ T` and `linkedTriangleRels p₀ T`
generate the same normal subgroup. -/
theorem normalClosure_linkedDiamondRels_eq_linkedTriangleRels (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) :
    Subgroup.normalClosure (linkedDiamondRels p₀ T) =
      Subgroup.normalClosure (linkedTriangleRels p₀ T) := by
  let R := linkedTriangleRels p₀ T
  refine le_antisymm (Subgroup.normalClosure_le_normal fun g hg ↦ ?_)
      (Subgroup.normalClosure_le_normal fun g hg ↦ ?_)
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases (mem_linkedDiamondRels_iff p₀ T).mp hg with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ |
      ⟨sv, sw, uv, uw, hsv, huv, hsvu, hswu, ⟨p, hp⟩, rfl⟩
    · exact PresentedGroup.one_of_mem (Or.inl ⟨x, hx, rfl⟩)
    · exact PresentedGroup.one_of_mem (Or.inr (Or.inl ⟨p, rfl⟩))
    · exact PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
    · rcases isLinkedDiamondWith_iff.mp hp with ⟨_, _, hv, hw, hp', hFsv, _, hFuv, hFuw, hps, hpu⟩
      have hFvw := hp.areFriendly_right
      let vw : FriendlyPairD p₀ := ⟨(sv.1.2, sw.1.2), hFvw⟩
      let wv : FriendlyPairD p₀ := vw.swap
      have hsv' : sv.1.1.1 = sw.1.1.1 := congrArg Subtype.val hsv
      have hswu' : sw.1.2.1 = uw.1.2.1 := congrArg Subtype.val hswu
      have huv' : uv.1.1.1 = uw.1.1.1 := congrArg Subtype.val huv
      have hT1 : IsLinkedTriangle sw.1.2.1 sw.1.1.1 sv.1.2.1 := ⟨p, isLinkedTriangleWith_iff.mpr
        ⟨hw, sw.1.1.2.1, hv, hp', hFvw.symm, sw.2, hsv' ▸ hFsv,
          proj_conj_idempotent hp'.1 hpu, hsv' ▸ hps⟩⟩
      have hT2 : IsLinkedTriangle sv.1.2.1 uw.1.1.1 uw.1.2.1 := ⟨p, isLinkedTriangleWith_iff.mpr
        ⟨hv, uw.1.1.2.1, uw.1.2.2.1, hp', hswu' ▸ hFvw, huv' ▸ hFuv, huv' ▸ hswu' ▸ hFuw,
          proj_conj_idempotent hp'.1 hps, huv' ▸ hswu' ▸ hpu⟩⟩
      have h1 := PresentedGroup.one_of_mem (rels := R)
        (Or.inr (Or.inr (Or.inr ⟨sw, wv, sv, hsv.symm, rfl, rfl, hT1, rfl⟩)))
      have h2 := PresentedGroup.one_of_mem (rels := R)
        (Or.inr (Or.inr (Or.inr ⟨uv, vw, uw, huv, hsvu.symm, hswu, huv ▸ hT2, rfl⟩)))
      have hswp : (PresentedGroup.mk R (FreeGroup.of wv))⁻¹ =
          PresentedGroup.mk R (FreeGroup.of vw) :=
        inv_eq_of_mul_eq_one_left (by
          have hr' := PresentedGroup.one_of_mem (rels := R) (Or.inr (Or.inr (Or.inl ⟨vw, rfl⟩)))
          have hswap : vw.swap = wv := Subtype.ext rfl
          simpa only [map_mul, hswap] using hr')
      simp only [map_mul, map_inv, mul_inv_eq_one] at h1 h2 ⊢
      rw [show (PresentedGroup.mk R (FreeGroup.of sv))⁻¹ * PresentedGroup.mk R (FreeGroup.of sw) =
          PresentedGroup.mk R (FreeGroup.of vw) by
            rw [← hswp, ← h1, mul_inv_rev, inv_mul_cancel_right],
        show (PresentedGroup.mk R (FreeGroup.of uv))⁻¹ * PresentedGroup.mk R (FreeGroup.of uw) =
          PresentedGroup.mk R (FreeGroup.of vw) by rw [← h2, inv_mul_cancel_left]]
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases hg with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ | ⟨us, sw, uw, h1, h2, h3, ⟨p, hp⟩, rfl⟩
    · exact PresentedGroup.one_of_mem ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inl ⟨x, hx, rfl⟩))
    · exact PresentedGroup.one_of_mem
        ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inl ⟨p, rfl⟩)))
    · exact PresentedGroup.one_of_mem
        ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))
    · have hpD : IsLinkedDiamondWith (FriendlyPairD.diag sw.1.1).1.1.1 us.1.1.1
          (FriendlyPairD.diag sw.1.1).1.2.1 sw.1.2.1 p := by
        have hp1 : IsLinkedTriangleWith sw.1.1.1 us.1.1.1 uw.1.2.1 p := hp
        rw [← h3] at hp1; exact hp1
      have hD := PresentedGroup.one_of_mem (rels := linkedDiamondRels p₀ T)
        ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inr (Or.inr
          ⟨FriendlyPairD.diag sw.1.1, sw, us, uw, rfl, h1, h2.symm, h3, ⟨p, hpD⟩, rfl⟩))))
      have hdiag : PresentedGroup.mk (linkedDiamondRels p₀ T)
          (FreeGroup.of (FriendlyPairD.diag sw.1.1)) = 1 :=
        PresentedGroup.one_of_mem ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inl ⟨_, rfl⟩)))
      simp only [map_mul, map_inv, hdiag, inv_one, one_mul, mul_inv_eq_one] at hD ⊢
      exact (eq_mul_of_inv_mul_eq hD.symm).symm

/-- **Linked-triangle presentation over `FriendlyPairD p₀`** (`co:lkdp1`(2)). -/
noncomputable def linkedTrianglePresEquiv
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) (hT_le : T ≤ friendlinessGraph p₀)
    (hT_tree : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (linkedTriangleRels p₀ T) :=
  (linkedDiamondPresEquiv hGen p₀ T hT_le hT_tree).trans
    (presentedGroupMulEquiv (normalClosure_linkedDiamondRels_eq_linkedTriangleRels p₀ T))

/-- Idempotents `p * q` in $D_{p_0}$ arising from edges `(p, q)` of a graph `T` on
`DProjection p₀`. -/
def friendlinessTreeIdempotents (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    Set (DIdempotent ⟨p₀.1, p₀.2.1⟩) :=
  {e | ∃ (p q : DProjection p₀), T.Adj p q ∧ e.val.val = p.1 * q.1}

lemma friendlinessTreeIdempotents_def (p₀ : projections S) (T : SimpleGraph (DProjection p₀)) :
    friendlinessTreeIdempotents p₀ T = {e : DIdempotent ⟨p₀.1, p₀.2.1⟩ |
      ∃ (p q : DProjection p₀), T.Adj p q ∧ e.val.val = p.1 * q.1} := rfl

@[simp, grind =] theorem mem_friendlinessTreeIdempotents_iff (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} :
    e ∈ friendlinessTreeIdempotents p₀ T ↔
      ∃ (p q : DProjection p₀), T.Adj p q ∧ e.val.val = p.1 * q.1 := Iff.rfl

/-- Linked-square relators $(a_e^{-1} a_f)(a_g^{-1} a_h)^{-1}$ in `FreeGroup (DIdempotent e₀)`. -/
def linkedSquareAtomRels (e₀ : IdempotentPoset S) : Set (FreeGroup (DIdempotent e₀)) :=
  {r | ∃ (e f g h : DIdempotent e₀), IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
    r = (FreeGroup.of e)⁻¹ * FreeGroup.of f * ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹}

lemma linkedSquareAtomRels_def (e₀ : IdempotentPoset S) :
    linkedSquareAtomRels e₀ = {r | ∃ (e f g h : DIdempotent e₀),
      IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
      r = (FreeGroup.of e)⁻¹ * FreeGroup.of f * ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹} := rfl

@[simp, grind =] theorem mem_linkedSquareAtomRels_iff {e₀ : IdempotentPoset S}
    {r : FreeGroup (DIdempotent e₀)} : r ∈ linkedSquareAtomRels e₀ ↔
      ∃ (e f g h : DIdempotent e₀), IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
        r = (FreeGroup.of e)⁻¹ * FreeGroup.of f *
          ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹ := Iff.rfl

/-- Full linked-square relator set $\mathcal{R}_1(K) \cup \mathcal{R}_{\mathrm{inv}}(D) \cup
\mathcal{R}_{\mathrm{LkSq}}(D)$ on `DIdempotent e₀`. -/
def linkedSquareRels (e₀ : IdempotentPoset S) (K : Set (DIdempotent e₀)) :
    Set (FreeGroup (DIdempotent e₀)) := oneRels K ∪ invRels e₀ ∪ linkedSquareAtomRels e₀

lemma linkedSquareRels_def (e₀ : IdempotentPoset S) (K : Set (DIdempotent e₀)) :
    linkedSquareRels e₀ K = oneRels K ∪ invRels e₀ ∪ linkedSquareAtomRels e₀ := rfl

@[simp, grind =] theorem mem_linkedSquareRels_iff {e₀ : IdempotentPoset S}
    {K : Set (DIdempotent e₀)} {r : FreeGroup (DIdempotent e₀)} :
    r ∈ linkedSquareRels e₀ K ↔
      r ∈ oneRels K ∨ r ∈ invRels e₀ ∨ r ∈ linkedSquareAtomRels e₀ := by
  simp only [linkedSquareRels_def, Set.mem_union, or_assoc]

/-- Linked-triangle relators $a_g a_f a_h^{-1}$ for linked squares
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ with $e \in P_D$ (`co:lkdp1`(2)). -/
def linkedTriangleIdemAtomRels (e₀ : IdempotentPoset S) : Set (FreeGroup (DIdempotent e₀)) :=
  {r | ∃ (e f g h : DIdempotent e₀), IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
    e ∈ DProj e₀ ∧ r = FreeGroup.of g * FreeGroup.of f * (FreeGroup.of h)⁻¹}

lemma linkedTriangleIdemAtomRels_def (e₀ : IdempotentPoset S) :
    linkedTriangleIdemAtomRels e₀ = {r | ∃ (e f g h : DIdempotent e₀),
      IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
      e ∈ DProj e₀ ∧ r = FreeGroup.of g * FreeGroup.of f * (FreeGroup.of h)⁻¹} := rfl

@[simp, grind =] theorem mem_linkedTriangleIdemAtomRels_iff {e₀ : IdempotentPoset S}
    {r : FreeGroup (DIdempotent e₀)} : r ∈ linkedTriangleIdemAtomRels e₀ ↔
      ∃ (e f g h : DIdempotent e₀), IsLinkedSquare e.val.val f.val.val g.val.val h.val.val ∧
        e ∈ DProj e₀ ∧ r = FreeGroup.of g * FreeGroup.of f * (FreeGroup.of h)⁻¹ := Iff.rfl

/-- Full linked-triangle relator set on `DIdempotent e₀`. -/
def linkedTriangleIdemRels (e₀ : IdempotentPoset S) (K : Set (DIdempotent e₀)) :
    Set (FreeGroup (DIdempotent e₀)) := oneRels K ∪ invRels e₀ ∪ linkedTriangleIdemAtomRels e₀

lemma linkedTriangleIdemRels_def (e₀ : IdempotentPoset S) (K : Set (DIdempotent e₀)) :
    linkedTriangleIdemRels e₀ K = oneRels K ∪ invRels e₀ ∪ linkedTriangleIdemAtomRels e₀ := rfl

@[simp, grind =] theorem mem_linkedTriangleIdemRels_iff {e₀ : IdempotentPoset S}
    {K : Set (DIdempotent e₀)} {r : FreeGroup (DIdempotent e₀)} :
    r ∈ linkedTriangleIdemRels e₀ K ↔
      r ∈ oneRels K ∨ r ∈ invRels e₀ ∨ r ∈ linkedTriangleIdemAtomRels e₀ := by
  simp only [linkedTriangleIdemRels_def, Set.mem_union, or_assoc]

/-- Transporting `linkedDiamondRels p₀ T` along `friendlyPairEquivDIdempotent p₀` yields the
same normal closure as `linkedSquareRels ⟨p₀.1, p₀.2.1⟩ (friendlinessTreeIdempotents p₀ T ∪
DProj _)`. -/
theorem normalClosure_map_linkedDiamondRels_eq_linkedSquareRels (p₀ : projections S)
    {T : SimpleGraph (DProjection p₀)} (hT_le : T ≤ friendlinessGraph p₀) :
    Subgroup.normalClosure
        (FreeGroup.freeGroupCongr (friendlyPairEquivDIdempotent p₀) '' linkedDiamondRels p₀ T) =
      Subgroup.normalClosure (linkedSquareRels ⟨p₀.1, p₀.2.1⟩
        (friendlinessTreeIdempotents p₀ T ∪ DProj ⟨p₀.1, p₀.2.1⟩)) := by
  let φ := friendlyPairEquivDIdempotent p₀
  have hof : ∀ x : FriendlyPairD p₀, FreeGroup.freeGroupCongr φ (FreeGroup.of x) =
      FreeGroup.of (φ x) := fun _ ↦ rfl
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases (mem_linkedDiamondRels_iff p₀ T).mp hg with
      ⟨x, hx, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ | ⟨sv, sw, uv, uw, h1, h2, h3, h4, ⟨p, hp⟩, rfl⟩
    · rw [hof]; exact PresentedGroup.one_of_mem
        (mem_linkedSquareRels_iff.mpr (Or.inl ⟨φ x, Or.inl ⟨x.1.1, x.1.2, hx, rfl⟩, rfl⟩))
    · rw [hof, friendlyPairEquivDIdempotent_diag]; exact PresentedGroup.one_of_mem
        (mem_linkedSquareRels_iff.mpr (Or.inl ⟨p.toDIdempotent, Or.inr p.toDIdempotent_mem_dProj,
          rfl⟩))
    · simp only [map_mul]; rw [hof, hof, friendlyPairEquivDIdempotent_swap]
      exact PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨φ x, rfl⟩)))
    · have hsq : IsLinkedSquare (φ sv).val.val (φ sw).val.val (φ uv).val.val (φ uw).val.val :=
        ⟨p, by simpa only [φ, friendlyPairEquivDIdempotent_apply_val, h1, h2, h3, h4] using
          hp.isLinkedSquareWith⟩
      simp only [map_mul, map_inv]; rw [hof, hof, hof, hof]
      exact PresentedGroup.one_of_mem
        (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inr ⟨φ sv, φ sw, φ uv, φ uw, hsq, rfl⟩)))
  · intro r hr
    rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    have hmem_img : ∀ g ∈ linkedDiamondRels p₀ T,
        PresentedGroup.mk (FreeGroup.freeGroupCongr φ '' linkedDiamondRels p₀ T)
          (FreeGroup.freeGroupCongr φ g) = 1 := fun g hg ↦ PresentedGroup.one_of_mem ⟨g, hg, rfl⟩
    rcases mem_linkedSquareRels_iff.mp hr with
      ⟨e, ⟨q₁, q₂, hadj, heq⟩ | he, rfl⟩ | ⟨e, rfl⟩ | ⟨e, f, g', h, ⟨p, hp⟩, rfl⟩
    · let x : FriendlyPairD p₀ := ⟨(q₁, q₂), (hT_le hadj).2⟩
      have hxe : φ x = e := DIdempotent.ext (IdempotentPoset.ext heq.symm)
      simpa only [← hxe, hof] using
        hmem_img _ ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inl ⟨x, hadj, rfl⟩))
    · obtain ⟨p, rfl⟩ := dProjection_of_mem_dProj he
      have himg := hmem_img _ ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inl ⟨p, rfl⟩)))
      rwa [hof, friendlyPairEquivDIdempotent_diag] at himg
    · have himg := hmem_img _ ((mem_linkedDiamondRels_iff p₀ T).mpr
        (Or.inr (Or.inr (Or.inl ⟨φ.symm e, rfl⟩))))
      rwa [map_mul, hof, hof, friendlyPairEquivDIdempotent_swap, Equiv.apply_symm_apply] at himg
    · have hsq := hp.1
      have h1 : (φ.symm e).1.1 = (φ.symm f).1.1 := Subtype.ext <| by
        simpa only [φ, friendlyPairEquivDIdempotent_symm_fst_val] using
          greenR_iff_mul_star_eq.mp hsq.2.2.2.2.1
      have h2 : (φ.symm g').1.1 = (φ.symm h).1.1 := Subtype.ext <| by
        simpa only [φ, friendlyPairEquivDIdempotent_symm_fst_val] using
          greenR_iff_mul_star_eq.mp hsq.2.2.2.2.2.1
      have h3 : (φ.symm e).1.2 = (φ.symm g').1.2 := Subtype.ext <| by
        simpa only [φ, friendlyPairEquivDIdempotent_symm_snd_val] using
          greenL_iff_star_mul_eq.mp hsq.2.2.2.2.2.2.1
      have h4 : (φ.symm f).1.2 = (φ.symm h).1.2 := Subtype.ext <| by
        simpa only [φ, friendlyPairEquivDIdempotent_symm_snd_val] using
          greenL_iff_star_mul_eq.mp hsq.2.2.2.2.2.2.2
      have hrel := hmem_img _ ((mem_linkedDiamondRels_iff p₀ T).mpr (Or.inr (Or.inr (Or.inr
        ⟨φ.symm e, φ.symm f, φ.symm g', φ.symm h, h1, h2, h3, h4, ⟨p, hp.isLinkedDiamondWith⟩,
          rfl⟩))))
      simp only [map_mul, map_inv, hof, Equiv.apply_symm_apply] at hrel; exact hrel

/-- **Linked-square presentation** (`co:lkdp1`(1)) over `DIdempotent ⟨p₀.1, p₀.2.1⟩`. -/
noncomputable def linkedSquarePresEquiv
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) (hT_le : T ≤ friendlinessGraph p₀)
    (hT_tree : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (linkedSquareRels ⟨p₀.1, p₀.2.1⟩
        (friendlinessTreeIdempotents p₀ T ∪ DProj ⟨p₀.1, p₀.2.1⟩)) :=
  ((linkedDiamondPresEquiv hGen p₀ T hT_le hT_tree).trans
    (PresentedGroup.equivPresentedGroup (linkedDiamondRels p₀ T)
      (friendlyPairEquivDIdempotent p₀))).trans
    (presentedGroupMulEquiv (normalClosure_map_linkedDiamondRels_eq_linkedSquareRels p₀ hT_le))

/-- When `DProj e₀ ⊆ K`, `linkedSquareRels e₀ K` and `linkedTriangleIdemRels e₀ K` generate
the same normal subgroup of `FreeGroup (DIdempotent e₀)`. -/
theorem normalClosure_linkedSquareRels_eq_linkedTriangleIdemRels {e₀ : IdempotentPoset S}
    {K : Set (DIdempotent e₀)} (hPK : DProj e₀ ⊆ K) :
    Subgroup.normalClosure (linkedSquareRels e₀ K) =
      Subgroup.normalClosure (linkedTriangleIdemRels e₀ K) := by
  let R := linkedTriangleIdemRels e₀ K
  refine le_antisymm (Subgroup.normalClosure_le_normal fun r hr ↦ ?_)
      (Subgroup.normalClosure_le_normal fun r hr ↦ ?_)
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases mem_linkedSquareRels_iff.mp hr with
      ⟨e, he, rfl⟩ | ⟨e, rfl⟩ | ⟨e, f, g, h, ⟨p, hp⟩, rfl⟩
    · exact PresentedGroup.one_of_mem (mem_linkedTriangleIdemRels_iff.mpr (Or.inl ⟨e, he, rfl⟩))
    · exact PresentedGroup.one_of_mem
        (mem_linkedTriangleIdemRels_iff.mpr (Or.inr (Or.inl ⟨e, rfl⟩)))
    · have hvw := hp.isLinkedDiamondWith.areFriendly_right
      let s := e.mulStar; let u := g.mulStar; let v := e.starMul; let w := f.starMul
      have hs_eq : s.val.val = f.val.val * star f.val.val :=
        greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.1
      have hu_eq : u.val.val = h.val.val * star h.val.val :=
        greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.2.1
      have hw_eq : w.val.val = star h.val.val * h.val.val :=
        greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.2
      have hv_eq : v.val.val = star g.val.val * g.val.val :=
        greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.1
      let vw := prodDIdem e.starMul_mem_dProj f.starMul_mem_dProj hvw
      let wv := prodDIdem f.starMul_mem_dProj e.starMul_mem_dProj hvw.symm
      have hwv_sq : IsLinkedSquare w.val.val wv.val.val f.val.val e.val.val := ⟨p, by
        have hsq := (isLinkedDiamondWith_iff.mpr ⟨f.starMul_mem_dProj, e.mulStar_mem_dProj,
          f.starMul_mem_dProj, e.starMul_mem_dProj, hp.2.1,
          IsIdempotentElem.areFriendly_self f.starMul_mem_dProj.1,
          hvw.symm, hs_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem hp.1.2.1,
          areFriendly_mul_star_star_mul_of_isIdempotentElem hp.1.1,
          proj_conj_idempotent hp.2.1.1 (hw_eq ▸ hp.2.2.2), hp.2.2.1⟩ :
          IsLinkedDiamondWith w.val.val s.val.val w.val.val v.val.val p).isLinkedSquareWith
        rwa [f.starMul_mem_dProj.1, show s.val.val * w.val.val = f.val.val by
            rw [hs_eq]; exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.1,
          show s.val.val * v.val.val = e.val.val from
            mul_star_mul_star_mul_of_isIdempotentElem hp.1.1] at hsq⟩
      have hvw_sq : IsLinkedSquare v.val.val vw.val.val g.val.val h.val.val := ⟨p, by
        have hsq := (isLinkedDiamondWith_iff.mpr ⟨e.starMul_mem_dProj, g.mulStar_mem_dProj,
          e.starMul_mem_dProj, f.starMul_mem_dProj, hp.2.1,
          IsIdempotentElem.areFriendly_self e.starMul_mem_dProj.1,
          hvw, hv_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem hp.1.2.2.1,
          hu_eq ▸ hw_eq ▸ areFriendly_mul_star_star_mul_of_isIdempotentElem hp.1.2.2.2.1,
          proj_conj_idempotent hp.2.1.1 hp.2.2.1, by rw [hu_eq, hw_eq]; exact hp.2.2.2⟩ :
          IsLinkedDiamondWith v.val.val u.val.val v.val.val w.val.val p).isLinkedSquareWith
        rwa [e.starMul_mem_dProj.1, show u.val.val * v.val.val = g.val.val by
            rw [hv_eq]; exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.2.1,
          show u.val.val * w.val.val = h.val.val by
            rw [hu_eq, hw_eq]; exact mul_star_mul_star_mul_of_isIdempotentElem hp.1.2.2.2.1] at hsq⟩
      have h1 := PresentedGroup.one_of_mem (rels := R)
        (mem_linkedTriangleIdemRels_iff.mpr (Or.inr (Or.inr
          ⟨w, wv, f, e, hwv_sq, f.starMul_mem_dProj, rfl⟩)))
      have h2 := PresentedGroup.one_of_mem (rels := R)
        (mem_linkedTriangleIdemRels_iff.mpr (Or.inr (Or.inr
          ⟨v, vw, g, h, hvw_sq, e.starMul_mem_dProj, rfl⟩)))
      have hinv : PresentedGroup.mk R (FreeGroup.of wv) *
          PresentedGroup.mk R (FreeGroup.of vw) = 1 := by
        have hstar : wv.starIdem = vw := DIdempotent.ext <| IdempotentPoset.ext <| by
          dsimp only [DIdempotent.coe_starIdem, wv, vw, prodDIdem]
          rw [star_mul, e.starMul_mem_dProj.2, f.starMul_mem_dProj.2]
        simpa only [map_mul, hstar] using PresentedGroup.one_of_mem (rels := R)
          (mem_linkedTriangleIdemRels_iff.mpr (Or.inr (Or.inl ⟨wv, rfl⟩)))
      simp only [map_mul, map_inv, mul_inv_eq_one] at h1 h2 ⊢
      rw [show (PresentedGroup.mk R (FreeGroup.of e))⁻¹ * PresentedGroup.mk R (FreeGroup.of f) =
          (PresentedGroup.mk R (FreeGroup.of wv))⁻¹ by
            rw [← h1, mul_inv_rev, inv_mul_cancel_right],
        show (PresentedGroup.mk R (FreeGroup.of g))⁻¹ * PresentedGroup.mk R (FreeGroup.of h) =
          PresentedGroup.mk R (FreeGroup.of vw) by rw [← h2, inv_mul_cancel_left],
        eq_inv_of_mul_eq_one_right hinv]
  · rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    rcases mem_linkedTriangleIdemRels_iff.mp hr with
      ⟨e, he, rfl⟩ | ⟨e, rfl⟩ | ⟨e, f, g, h, hsq, heP, rfl⟩
    · exact PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inl ⟨e, he, rfl⟩))
    · exact PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨e, rfl⟩)))
    · have h1 : PresentedGroup.mk (linkedSquareRels e₀ K) (FreeGroup.of e) = 1 :=
        PresentedGroup.one_of_mem (mem_linkedSquareRels_iff.mpr (Or.inl ⟨e, hPK heP, rfl⟩))
      have h2 := PresentedGroup.one_of_mem (rels := linkedSquareRels e₀ K)
        (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inr ⟨e, f, g, h, hsq, rfl⟩)))
      simp only [map_mul, map_inv, h1, inv_one, one_mul, mul_inv_eq_one] at h2 ⊢
      exact (eq_mul_of_inv_mul_eq h2.symm).symm

/-- **Linked-triangle presentation over `DIdempotent`** (`co:lkdp1`(2)). -/
noncomputable def linkedTriangleIdemPresEquiv
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) (hT_le : T ≤ friendlinessGraph p₀)
    (hT_tree : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (linkedTriangleIdemRels ⟨p₀.1, p₀.2.1⟩
        (friendlinessTreeIdempotents p₀ T ∪ DProj ⟨p₀.1, p₀.2.1⟩)) :=
  (linkedSquarePresEquiv hGen p₀ T hT_le hT_tree).trans
    (presentedGroupMulEquiv
      (normalClosure_linkedSquareRels_eq_linkedTriangleIdemRels Set.subset_union_right))

end LinkedSquareAndTriangle

/-! ### 3. Degenerate Linked Diamonds and Adjacency Semigroups (`pr:free`, `co:0rb`) -/

section FreeMaximalSubgroups

section DegenerateCollapse

variable {S : Type u} [RegularStarSemigroup S]

lemma starIdem_mem_dProj_iff {e₀ : IdempotentPoset S} {e : DIdempotent e₀} :
    e.starIdem ∈ DProj e₀ ↔ e ∈ DProj e₀ := by
  simp only [mem_dProj_iff, DIdempotent.coe_starIdem, mem_projections_iff]
  exact ⟨fun ⟨_, hs⟩ ↦ ⟨e.val.isIdempotent.eq, by rw [← hs, star_star]⟩,
    fun ⟨hi, hs⟩ ↦ ⟨by rw [← star_mul, hi], by rw [star_star, hs]⟩⟩

lemma starIdem_mem_friendlinessTreeIdempotents_iff (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} :
    e.starIdem ∈ friendlinessTreeIdempotents p₀ T ↔
      e ∈ friendlinessTreeIdempotents p₀ T := by
  have hdir : ∀ a : DIdempotent ⟨p₀.1, p₀.2.1⟩, a ∈ friendlinessTreeIdempotents p₀ T →
      a.starIdem ∈ friendlinessTreeIdempotents p₀ T := fun a ⟨p, q, hadj, heq⟩ ↦
    ⟨q, p, hadj.symm, by rw [DIdempotent.coe_starIdem, heq, star_mul, p.2.1.2, q.2.1.2]⟩
  have hss : e.starIdem.starIdem = e := DIdempotent.ext (IdempotentPoset.ext (star_star e.val.val))
  exact ⟨fun h ↦ by simpa only [hss] using hdir e.starIdem h, hdir e⟩

lemma friendlinessTreeIdempotents_disjoint_dProj {p₀ : projections S}
    {T : SimpleGraph (DProjection p₀)} (hT_le : T ≤ friendlinessGraph p₀)
    {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} (heT : e ∈ friendlinessTreeIdempotents p₀ T) :
    e ∉ DProj ⟨p₀.1, p₀.2.1⟩ := by
  intro heP; rcases heT with ⟨p, q, hadj, heq⟩; have hf := (hT_le hadj).2
  have hstar : p.1 * q.1 = q.1 * p.1 := by
    have hsp := (mem_dProj_iff.mp heP).2
    rw [heq, star_mul, p.2.1.2, q.2.1.2] at hsp; exact hsp.symm
  have hpq : p.1 = q.1 := by
    calc p.1 = p.1 * q.1 * p.1 := hf.1.symm
      _ = q.1 * (p.1 * p.1) := by rw [hstar, mul_assoc]
      _ = q.1 * (q.1 * p.1) := by rw [p.2.1.1, ← mul_assoc, q.2.1.1]
      _ = q.1 := by rw [← hstar, ← mul_assoc, hf.2]
  exact (hT_le hadj).1 (Subtype.ext hpq)

/-- **Free-group collapse under degenerate linked diamonds** (`pr:free`): if every linked diamond
in $D_{p_0}$ is degenerate and $E'_D \subseteq E_D \setminus P_D$ selects one element from each
pair $\{e, e^*\}$ of non-projection idempotents in $D_{p_0}$, then $H_{x_{p_0}} \le \mathrm{PG}(P)$
is free on $E'_D \setminus T$. -/
noncomputable def degenerateLinkedDiamondFreeGroupEquiv
    (hGen : Subsemigroup.closure (projections S) = ⊤) (p₀ : projections S)
    (T : SimpleGraph (DProjection p₀)) (hT_le : T ≤ friendlinessGraph p₀)
    (hT_tree : T.IsTree) (hDegen : ∀ s u v w : DProjection p₀,
      IsLinkedDiamond s.1 u.1 v.1 w.1 → IsDegenerateLinkedDiamond s.1 u.1 v.1 w.1)
    (E' : Set (DIdempotent ⟨p₀.1, p₀.2.1⟩)) (hE'_sub : E' ⊆ (DProj ⟨p₀.1, p₀.2.1⟩)ᶜ)
    (hE'_pick : ∀ e : DIdempotent ⟨p₀.1, p₀.2.1⟩, e ∉ DProj ⟨p₀.1, p₀.2.1⟩ →
      (e ∈ E' ∨ e.starIdem ∈ E') ∧ (e ∈ E' → e.starIdem ∉ E')) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      FreeGroup {e : DIdempotent ⟨p₀.1, p₀.2.1⟩ //
        e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T} := by
  classical
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  let K := friendlinessTreeIdempotents p₀ T ∪ DProj e₀
  let G := FreeGroup {e : DIdempotent e₀ // e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T}
  let φ : DIdempotent e₀ → G := fun e ↦
    if heT : e ∈ friendlinessTreeIdempotents p₀ T then 1
    else if heE : e ∈ E' then FreeGroup.of ⟨e, heE, heT⟩
    else if hesE : e.starIdem ∈ E' then
      (FreeGroup.of ⟨e.starIdem, hesE,
        fun h ↦ heT ((starIdem_mem_friendlinessTreeIdempotents_iff p₀ T).mp h)⟩)⁻¹
    else 1
  have hφ_proj : ∀ {e : DIdempotent e₀}, e ∈ DProj e₀ → φ e = 1 := fun {e} heP ↦ by
    have heT : e ∉ friendlinessTreeIdempotents p₀ T :=
      fun h ↦ friendlinessTreeIdempotents_disjoint_dProj hT_le h heP
    have hn1 : e ∉ E' := fun h ↦ hE'_sub h heP
    have hn2 : e.starIdem ∉ E' := fun h ↦ hE'_sub h (starIdem_mem_dProj_iff.mpr heP)
    simp only [φ, heT, hn1, hn2, ↓reduceDIte]
  have hφ_inv : ∀ e : DIdempotent e₀, φ e * φ e.starIdem = 1 := fun e ↦ by
    have hss : e.starIdem.starIdem = e :=
      DIdempotent.ext (IdempotentPoset.ext (star_star e.val.val))
    by_cases heT : e ∈ friendlinessTreeIdempotents p₀ T
    · simp only [φ, heT, (starIdem_mem_friendlinessTreeIdempotents_iff p₀ T).mpr heT,
        ↓reduceDIte, mul_one]
    · have hesT : e.starIdem ∉ friendlinessTreeIdempotents p₀ T :=
        fun h ↦ heT ((starIdem_mem_friendlinessTreeIdempotents_iff p₀ T).mp h)
      by_cases heP : e ∈ DProj e₀
      · rw [hφ_proj heP, hφ_proj (starIdem_mem_dProj_iff.mpr heP), mul_one]
      · rcases hE'_pick e heP with ⟨heE | hesE, h_ex⟩
        · simp only [φ, heT, heE, hesT, h_ex heE, hss, ↓reduceDIte, mul_inv_cancel]
        · have heE : e ∉ E' := fun h ↦ h_ex h hesE
          simp only [φ, heT, heE, hesE, hesT, ↓reduceDIte, inv_mul_cancel]
  let fwd : PresentedGroup (linkedSquareRels e₀ K) →* G :=
    PresentedGroup.toGroup (f := φ) fun r hr ↦ by
      rcases mem_linkedSquareRels_iff.mp hr with
        ⟨e, heT | heP, rfl⟩ | ⟨e, rfl⟩ | ⟨e, f, g, h, ⟨p, hp⟩, rfl⟩
      · simp only [FreeGroup.lift_apply_of, φ, heT, ↓reduceDIte]
      · simpa only [FreeGroup.lift_apply_of] using hφ_proj heP
      · simpa only [map_mul, FreeGroup.lift_apply_of] using hφ_inv e
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
        rcases hDegen ⟨_, e.mulStar_mem_dProj, e.mulStar.greenD⟩
            ⟨_, g.mulStar_mem_dProj, g.mulStar.greenD⟩
            ⟨_, e.starMul_mem_dProj, e.starMul.greenD⟩
            ⟨_, f.starMul_mem_dProj, f.starMul.greenD⟩ ⟨p, hp.isLinkedDiamondWith⟩ with
          hsu | hvw | ⟨hsv, huw⟩
        · have hsu' : e.mulStar.val.val = g.mulStar.val.val := hsu
          have hef : f.mulStar.val.val = h.mulStar.val.val :=
            (greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.1).symm.trans
              (hsu'.trans (greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.2.1))
          rw [DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
              (DIdempotent.rVertex_eq_iff.mpr (greenR_iff_mul_star_eq.mpr hsu'))
              (DIdempotent.lVertex_eq_iff.mpr hp.1.2.2.2.2.2.2.1),
            DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
              (DIdempotent.rVertex_eq_iff.mpr (greenR_iff_mul_star_eq.mpr hef))
              (DIdempotent.lVertex_eq_iff.mpr hp.1.2.2.2.2.2.2.2)]
        · have hvw' : e.starMul.val.val = f.starMul.val.val := hvw
          have hgh : g.starMul.val.val = h.starMul.val.val :=
            (greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.1).symm.trans
              (hvw'.trans (greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.2))
          rw [DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
              (DIdempotent.rVertex_eq_iff.mpr hp.1.2.2.2.2.1)
              (DIdempotent.lVertex_eq_iff.mpr (greenL_iff_star_mul_eq.mpr hvw')),
            DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
              (DIdempotent.rVertex_eq_iff.mpr hp.1.2.2.2.2.2.1)
              (DIdempotent.lVertex_eq_iff.mpr (greenL_iff_star_mul_eq.mpr hgh)),
            inv_mul_cancel, inv_mul_cancel]
        · have hsv' : e.mulStar.val.val = e.starMul.val.val := hsv
          have huw' : g.mulStar.val.val = f.starMul.val.val := huw
          have heP : e ∈ DProj e₀ := mem_dProj_iff.mpr ⟨e.val.isIdempotent, by
            rw [← mul_star_mul_star_mul_of_isIdempotentElem e.val.isIdempotent, star_mul,
              (star_mul_self_mem_projections e.val.val).2,
              (mul_star_self_mem_projections e.val.val).2,
              ← DIdempotent.coe_starMul, ← DIdempotent.coe_mulStar, ← hsv']⟩
          have hhP : h ∈ DProj e₀ := mem_dProj_iff.mpr ⟨h.val.isIdempotent, by
            rw [← mul_star_mul_star_mul_of_isIdempotentElem h.val.isIdempotent, star_mul,
              (star_mul_self_mem_projections h.val.val).2,
              (mul_star_self_mem_projections h.val.val).2,
              ← greenR_iff_mul_star_eq.mp hp.1.2.2.2.2.2.1,
              ← greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.2]
            exact congrArg₂ (· * ·) huw'.symm huw'⟩
          have hf_star : f = g.starIdem := DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
            (DIdempotent.rVertex_eq_iff.mpr (hp.1.2.2.2.2.1.symm.trans (by
              rw [DIdempotent.coe_starIdem, greenR_iff_mul_star_eq, star_star]
              simpa only [DIdempotent.coe_mulStar, DIdempotent.coe_starMul] using
                hsv'.trans (greenL_iff_star_mul_eq.mp hp.1.2.2.2.2.2.2.1))))
            (DIdempotent.lVertex_eq_iff.mpr (by
              rw [DIdempotent.coe_starIdem, greenL_iff_star_mul_eq, star_star]
              simpa only [DIdempotent.coe_mulStar, DIdempotent.coe_starMul] using huw'.symm))
          rw [hφ_proj heP, hφ_proj hhP, inv_one, one_mul, mul_one, hf_star,
            ← eq_inv_of_mul_eq_one_right (hφ_inv g)]
  let bwd : G →* PresentedGroup (linkedSquareRels e₀ K) :=
    FreeGroup.lift fun e ↦ PresentedGroup.of e.1
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    ext e; change bwd (fwd (PresentedGroup.of e)) = PresentedGroup.of e
    rw [PresentedGroup.toGroup.of]; dsimp only [φ]
    split_ifs with heT heE hesE
    · rw [map_one]; exact (PresentedGroup.one_of_mem (rels := linkedSquareRels e₀ K)
        (mem_linkedSquareRels_iff.mpr (Or.inl ⟨e, Or.inl heT, rfl⟩))).symm
    · exact FreeGroup.lift_apply_of
    · rw [map_inv, FreeGroup.lift_apply_of]; dsimp only
      exact (eq_inv_of_mul_eq_one_left (PresentedGroup.one_of_mem (rels := linkedSquareRels e₀ K)
        (mem_linkedSquareRels_iff.mpr (Or.inr (Or.inl ⟨e, rfl⟩))))).symm
    · have heP : e ∈ DProj e₀ := by
        by_contra hc; rcases (hE'_pick e hc).1 with h1 | h2 <;> [exact heE h1; exact hesE h2]
      rw [map_one]; exact (PresentedGroup.one_of_mem (rels := linkedSquareRels e₀ K)
        (mem_linkedSquareRels_iff.mpr (Or.inl ⟨e, Or.inr heP, rfl⟩))).symm
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    ext ⟨e, heE, heT⟩
    change fwd (bwd (FreeGroup.of ⟨e, heE, heT⟩)) = FreeGroup.of ⟨e, heE, heT⟩
    rw [FreeGroup.lift_apply_of, PresentedGroup.toGroup.of]; simp only [φ, heT, heE, ↓reduceDIte]
  exact (linkedSquarePresEquiv hGen p₀ T hT_le hT_tree).trans (fwd.toMulEquiv bwd hleft hright)

private lemma ncard_sym2_edge_eq_two_mul_tree {p₀ : projections S}
    {T : SimpleGraph (DProjection p₀)} (hT_le : T ≤ friendlinessGraph p₀)
    (E' : Set (DIdempotent ⟨p₀.1, p₀.2.1⟩)) (hE'_sub : E' ⊆ (DProj ⟨p₀.1, p₀.2.1⟩)ᶜ)
    (hE'_pick : ∀ e : DIdempotent ⟨p₀.1, p₀.2.1⟩, e ∉ DProj ⟨p₀.1, p₀.2.1⟩ →
      (e ∈ E' ∨ e.starIdem ∈ E') ∧ (e ∈ E' → e.starIdem ∉ E')) :
    Nonempty ({e : DIdempotent ⟨p₀.1, p₀.2.1⟩ //
      e ∈ E' ∧ e ∈ friendlinessTreeIdempotents p₀ T} ≃ T.edgeSet) := by
  classical
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  have h_adj : ∀ e ∈ friendlinessTreeIdempotents p₀ T,
      T.Adj ⟨_, e.mulStar_mem_dProj, e.mulStar.greenD⟩
        ⟨_, e.starMul_mem_dProj, e.starMul.greenD⟩ := by
    rintro e ⟨p, q, hadj, heq⟩
    have hfac := eq_mul_star_and_star_mul_of_isIdempotentElem p.2.1 q.2.1 (hT_le hadj).2 heq
    rwa [show (⟨_, e.mulStar_mem_dProj, e.mulStar.greenD⟩ : DProjection p₀) = p from
        Subtype.ext (by simp only [DIdempotent.coe_mulStar, hfac.1]),
      show (⟨_, e.starMul_mem_dProj, e.starMul.greenD⟩ : DProjection p₀) = q from
        Subtype.ext (by simp only [DIdempotent.coe_starMul, hfac.2])]
  let toEdge : {e : DIdempotent e₀ // e ∈ E' ∧ e ∈ friendlinessTreeIdempotents p₀ T} →
      T.edgeSet := fun e ↦ ⟨s(⟨_, e.1.mulStar_mem_dProj, e.1.mulStar.greenD⟩,
    ⟨_, e.1.starMul_mem_dProj, e.1.starMul.greenD⟩), h_adj e.1 e.2.2⟩
  refine ⟨Equiv.ofBijective toEdge ⟨?_, ?_⟩⟩
  · intro ⟨e₁, he₁E, _⟩ ⟨e₂, he₂E, _⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Subtype.ext <| DIdempotent.ext <| IdempotentPoset.ext ?_
      rw [← mul_star_mul_star_mul_of_isIdempotentElem e₁.val.isIdempotent,
        ← mul_star_mul_star_mul_of_isIdempotentElem e₂.val.isIdempotent]
      exact congrArg₂ (· * ·) (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have hstar : e₁ = e₂.starIdem := DIdempotent.ext <| IdempotentPoset.ext <| by
        calc e₁.val.val = e₁.mulStar.val.val * e₁.starMul.val.val :=
              (mul_star_mul_star_mul_of_isIdempotentElem e₁.val.isIdempotent).symm
          _ = e₂.starMul.val.val * e₂.mulStar.val.val :=
              congrArg₂ (· * ·) (congrArg Subtype.val h1) (congrArg Subtype.val h2)
          _ = star e₂.val.val := by
              conv_rhs => rw [← mul_star_mul_star_mul_of_isIdempotentElem e₂.val.isIdempotent]
              rw [star_mul, (star_mul_self_mem_projections e₂.val.val).2,
                (mul_star_self_mem_projections e₂.val.val).2, DIdempotent.coe_starMul,
                DIdempotent.coe_mulStar]
      exact False.elim ((hE'_pick e₂ (fun hp ↦ hE'_sub he₂E hp)).2 he₂E (hstar ▸ he₁E))
  · intro ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ p q =>
      have hf := (hT_le hed).2
      let pq := prodDIdem p.toDIdempotent_mem_dProj q.toDIdempotent_mem_dProj hf
      have hpqT : pq ∈ friendlinessTreeIdempotents p₀ T := ⟨p, q, hed, rfl⟩
      have hfac := eq_mul_star_and_star_mul_of_isIdempotentElem p.2.1 q.2.1 hf rfl
      rcases (hE'_pick pq (friendlinessTreeIdempotents_disjoint_dProj hT_le hpqT)).1 with h1 | h2
      · refine ⟨⟨pq, h1, hpqT⟩, Subtype.ext ?_⟩
        simp only [toEdge, Sym2.eq_iff]
        exact Or.inl ⟨Subtype.ext hfac.1.symm, Subtype.ext hfac.2.symm⟩
      · refine ⟨⟨pq.starIdem, h2,
            (starIdem_mem_friendlinessTreeIdempotents_iff p₀ T).mpr hpqT⟩, Subtype.ext ?_⟩
        have hpq_star : pq.starIdem.val.val = q.1 * p.1 := by
          rw [DIdempotent.coe_starIdem, show pq.val.val = p.1 * q.1 from rfl,
            star_mul, p.2.1.2, q.2.1.2]
        have hm : pq.starIdem.mulStar.val.val = q.1 := by
          rw [DIdempotent.coe_mulStar, hpq_star, star_mul, p.2.1.2, q.2.1.2,
            ← mul_assoc, mul_assoc q.1 p.1 p.1, p.2.1.1]; exact hf.2
        have hs : pq.starIdem.starMul.val.val = p.1 := by
          rw [DIdempotent.coe_starMul, hpq_star, star_mul, p.2.1.2, q.2.1.2,
            ← mul_assoc, mul_assoc p.1 q.1 q.1, q.2.1.1]; exact hf.1
        change s(_, _) = s(p, q)
        rw [congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext hm) (Subtype.ext hs), Sym2.eq_swap]

/-- Finite rank formula (`pr:free`): $2 |E'_D \setminus T| + 3 |P_D| = |E_D| + 2$. -/
theorem degenerateLinkedDiamond_rank (p₀ : projections S) (T : SimpleGraph (DProjection p₀))
    (hT_le : T ≤ friendlinessGraph p₀) (hT_tree : T.IsTree)
    [Finite (DIdempotent ⟨p₀.1, p₀.2.1⟩)]
    (E' : Set (DIdempotent ⟨p₀.1, p₀.2.1⟩)) (hE'_sub : E' ⊆ (DProj ⟨p₀.1, p₀.2.1⟩)ᶜ)
    (hE'_pick : ∀ e : DIdempotent ⟨p₀.1, p₀.2.1⟩, e ∉ DProj ⟨p₀.1, p₀.2.1⟩ →
      (e ∈ E' ∨ e.starIdem ∈ E') ∧ (e ∈ E' → e.starIdem ∉ E')) :
    2 * Nat.card {e : DIdempotent ⟨p₀.1, p₀.2.1⟩ //
        e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T} +
      3 * Nat.card (DProjection p₀) = Nat.card (DIdempotent ⟨p₀.1, p₀.2.1⟩) + 2 := by
  classical
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  have hss : ∀ x : DIdempotent e₀, x.starIdem.starIdem = x :=
    fun x ↦ DIdempotent.ext (IdempotentPoset.ext (star_star x.val.val))
  have hDProj_equiv : DProjection p₀ ≃ DProj e₀ :=
    ⟨fun p ↦ ⟨p.toDIdempotent, p.toDIdempotent_mem_dProj⟩, fun e ↦ ⟨e.1.val.val, e.2, e.1.greenD⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (DIdempotent.ext (IdempotentPoset.ext rfl))⟩
  have hFinP : Finite (DProjection p₀) := Finite.of_equiv _ hDProj_equiv.symm
  have hCompl_equiv :
      {e : DIdempotent e₀ // e ∉ DProj e₀} ≃ {e : DIdempotent e₀ // e ∈ E'} × Bool :=
    { toFun := fun ⟨e, he⟩ ↦ if h : e ∈ E' then (⟨e, h⟩, false) else
        (⟨e.starIdem, (hE'_pick e he).1.resolve_left h⟩, true)
      invFun := fun ⟨e, b⟩ ↦ if b then ⟨e.1.starIdem, fun h ↦
          hE'_sub e.2 (starIdem_mem_dProj_iff.mp h)⟩ else ⟨e.1, fun h ↦ hE'_sub e.2 h⟩
      left_inv := fun ⟨e, he⟩ ↦ by by_cases h : e ∈ E' <;> simp [h, hss]
      right_inv := fun ⟨⟨e, he⟩, b⟩ ↦ by
        cases b <;> dsimp only <;> simp [he, (hE'_pick e (fun hp ↦ hE'_sub he hp)).2, hss] }
  have hSplit1 : Nat.card (DIdempotent e₀) =
      Nat.card (DProj e₀) + Nat.card {e : DIdempotent e₀ // e ∉ DProj e₀} := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.Set.sumCompl (DProj e₀)).symm
  have hSplit2 : Nat.card {e : DIdempotent e₀ // e ∉ DProj e₀} =
      2 * Nat.card {e : DIdempotent e₀ // e ∈ E'} := by
    rw [Nat.card_congr hCompl_equiv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm]
  have hSplit3 : Nat.card {e : DIdempotent e₀ // e ∈ E'} =
      Nat.card {e : DIdempotent e₀ // e ∈ E' ∧ e ∈ friendlinessTreeIdempotents p₀ T} +
      Nat.card {e : DIdempotent e₀ // e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T} := by
    rw [← Nat.card_sum]; refine Nat.card_congr
      ⟨fun ⟨e, he⟩ ↦ if hT : e ∈ friendlinessTreeIdempotents p₀ T then
          Sum.inl ⟨e, he, hT⟩ else Sum.inr ⟨e, he, hT⟩,
       Sum.elim (fun e ↦ ⟨e.1, e.2.1⟩) (fun e ↦ ⟨e.1, e.2.1⟩),
       fun ⟨e, he⟩ ↦ by dsimp only; split_ifs <;> rfl,
       fun x ↦ by rcases x with ⟨e, heE, heT⟩ | ⟨e, heE, heT⟩ <;> simp [heT]⟩
  obtain ⟨hEdgeEquiv⟩ := ncard_sym2_edge_eq_two_mul_tree hT_le E' hE'_sub hE'_pick
  have hTreeCard : Nat.card {e : DIdempotent e₀ //
      e ∈ E' ∧ e ∈ friendlinessTreeIdempotents p₀ T} + 1 = Nat.card (DProjection p₀) := by
    rw [Nat.card_congr hEdgeEquiv, Nat.card_coe_set_eq]
    exact @SimpleGraph.IsTree.ncard_edgeSet_add_one _ T hFinP hT_tree
  have hProjCard : Nat.card (DProj e₀) = Nat.card (DProjection p₀) :=
    (Nat.card_congr hDProj_equiv).symm
  dsimp only [e₀] at hSplit1 hSplit2 hSplit3 hTreeCard hProjCard; omega

/-- Integer rank formula (`pr:free`): $|E'_D \setminus T| = (|E_D| - 3|P_D|)/2 + 1$. -/
theorem degenerateLinkedDiamond_rank_int (p₀ : projections S) (T : SimpleGraph (DProjection p₀))
    (hT_le : T ≤ friendlinessGraph p₀) (hT_tree : T.IsTree)
    [Finite (DIdempotent ⟨p₀.1, p₀.2.1⟩)]
    (E' : Set (DIdempotent ⟨p₀.1, p₀.2.1⟩)) (hE'_sub : E' ⊆ (DProj ⟨p₀.1, p₀.2.1⟩)ᶜ)
    (hE'_pick : ∀ e : DIdempotent ⟨p₀.1, p₀.2.1⟩, e ∉ DProj ⟨p₀.1, p₀.2.1⟩ →
      (e ∈ E' ∨ e.starIdem ∈ E') ∧ (e ∈ E' → e.starIdem ∉ E')) :
    (Nat.card {e : DIdempotent ⟨p₀.1, p₀.2.1⟩ //
        e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T} : ℤ) =
      ((Nat.card (DIdempotent ⟨p₀.1, p₀.2.1⟩) : ℤ) -
        3 * (Nat.card (DProjection p₀) : ℤ)) / 2 + 1 := by
  have hNat := degenerateLinkedDiamond_rank p₀ T hT_le hT_tree E' hE'_sub hE'_pick; omega

end DegenerateCollapse

section AdjacencySemigroupSection

/-- The Jackson–Volkov adjacency semigroup $\mathsf{A}(\Gamma) = (P \times P) \sqcup \{0\}$
associated to a simple graph $\Gamma$ on $P$ (corresponding to the reflexive symmetric digraph
with edges $p = q \lor \Gamma.\mathrm{Adj}\; p\; q$). -/
inductive AdjacencySemigroup (P : Type u) (Γ : SimpleGraph P) : Type u
  | zero : AdjacencySemigroup P Γ
  | pair (fst snd : P) : AdjacencySemigroup P Γ
  deriving DecidableEq

namespace AdjacencySemigroup

section Instances

variable {P : Type u} {Γ : SimpleGraph P}

/-- Star involution on `AdjacencySemigroup P Γ`: `0* = 0` and `(p, q)* = (q, p)`. -/
instance instStar : Star (AdjacencySemigroup P Γ) where
  star
    | .zero => .zero
    | .pair p q => .pair q p

/-- Semigroup multiplication on `AdjacencySemigroup P Γ`. -/
noncomputable instance instSemigroup : Semigroup (AdjacencySemigroup P Γ) where
  mul a b := by
    classical
    exact match a, b with
      | .zero, _ => .zero
      | _, .zero => .zero
      | .pair p q, .pair r s => if q = r ∨ Γ.Adj q r then .pair p s else .zero
  mul_assoc a b c := by
    classical
    cases a with
    | zero => cases b <;> cases c <;> simp [HMul.hMul, Mul.mul]
    | pair a₁ a₂ => cases b with
      | zero => cases c <;> simp [HMul.hMul, Mul.mul]
      | pair b₁ b₂ => cases c with
        | zero => by_cases h1 : a₂ = b₁ ∨ Γ.Adj a₂ b₁ <;> simp [HMul.hMul, Mul.mul, h1]
        | pair c₁ c₂ =>
          by_cases h1 : a₂ = b₁ ∨ Γ.Adj a₂ b₁ <;>
            by_cases h2 : b₂ = c₁ ∨ Γ.Adj b₂ c₁ <;> simp [HMul.hMul, Mul.mul, h1, h2]

/-- Regular $*$-semigroup structure on `AdjacencySemigroup P Γ` (`co:0rb`). -/
noncomputable instance instRegularStarSemigroup :
    RegularStarSemigroup (AdjacencySemigroup P Γ) where
  star_involutive a := by cases a <;> rfl
  star_mul a b := by
    classical
    cases a with
    | zero => cases b <;> rfl
    | pair p q => cases b with
      | zero => rfl
      | pair r s =>
        have hsym : (q = r ∨ Γ.Adj q r) ↔ (r = q ∨ Γ.Adj r q) := or_congr eq_comm (Γ.adj_comm q r)
        by_cases h : q = r ∨ Γ.Adj q r
        · simp [HMul.hMul, Mul.mul, Star.star, h, hsym.mp h]
        · simp [HMul.hMul, Mul.mul, Star.star, h, mt hsym.mpr h]
  mul_star_mul_self a := by
    classical
    cases a with | zero => rfl | pair p q => simp [HMul.hMul, Mul.mul, Star.star]

lemma mul_zero (a : AdjacencySemigroup P Γ) : a * .zero = .zero := by
  cases a <;> simp [HMul.hMul, Mul.mul]

lemma zero_mul (a : AdjacencySemigroup P Γ) : .zero * a = .zero := by
  cases a <;> simp [HMul.hMul, Mul.mul]

lemma pair_mul_pair_of_adj {p q r s : P} (h : q = r ∨ Γ.Adj q r) :
    (pair p q : AdjacencySemigroup P Γ) * pair r s = pair p s := by
  classical
  simp [HMul.hMul, Mul.mul, h]

lemma pair_mul_pair_of_not_adj {p q r s : P} (h : ¬ (q = r ∨ Γ.Adj q r)) :
    (pair p q : AdjacencySemigroup P Γ) * pair r s = .zero := by
  classical
  simp [HMul.hMul, Mul.mul, h]

@[simp, grind =] lemma star_zero : star (.zero : AdjacencySemigroup P Γ) = .zero := rfl

@[simp, grind =] lemma star_pair (p q : P) :
    star (pair p q : AdjacencySemigroup P Γ) = pair q p := rfl

lemma pair_mul_pair_eq_pair_iff {p q r s a b : P} :
    (pair p q : AdjacencySemigroup P Γ) * pair r s = pair a b ↔
      (q = r ∨ Γ.Adj q r) ∧ p = a ∧ s = b := by
  by_cases h : q = r ∨ Γ.Adj q r
  · rw [pair_mul_pair_of_adj h, pair.injEq]; tauto
  · rw [pair_mul_pair_of_not_adj h]
    exact ⟨fun h' ↦ False.elim (by cases h'), fun h' ↦ False.elim (h h'.1)⟩

lemma mem_projections_iff {x : AdjacencySemigroup P Γ} :
    x ∈ projections (AdjacencySemigroup P Γ) ↔ x = .zero ∨ ∃ p : P, x = pair p p := by
  rw [RegularStarSemigroup.mem_projections_iff]
  cases x with
  | zero => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨mul_zero _, rfl⟩⟩
  | pair p q =>
    refine ⟨fun ⟨_, hs⟩ ↦ ?_, ?_⟩
    · cases hs; exact Or.inr ⟨_, rfl⟩
    · rintro (h | ⟨r, h⟩) <;> cases h
      exact ⟨pair_mul_pair_of_adj (Or.inl rfl), star_pair _ _⟩

lemma isIdempotentElem_iff {x : AdjacencySemigroup P Γ} :
    IsIdempotentElem x ↔ x = .zero ∨ ∃ p q : P, x = pair p q ∧ (p = q ∨ Γ.Adj p q) := by
  cases x with
  | zero => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ mul_zero _⟩
  | pair p q =>
    refine ⟨fun hidem ↦ ?_, ?_⟩
    · obtain ⟨h, _⟩ := pair_mul_pair_eq_pair_iff.mp hidem
      exact Or.inr ⟨p, q, rfl, h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩
    · rintro (h | ⟨a, b, h, hab⟩) <;> cases h
      exact pair_mul_pair_of_adj
        (hab.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm))

end Instances

/-- When $\Gamma$ is connected, `AdjacencySemigroup P Γ` is projection-generated (`co:0rb`). -/
theorem closure_projections_eq_top {P : Type u} {Γ : SimpleGraph P} (hConn : Γ.Connected) :
    Subsemigroup.closure (projections (AdjacencySemigroup P Γ)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  cases x with
  | zero => exact Subsemigroup.subset_closure (mem_projections_iff.mpr (Or.inl rfl))
  | pair p q =>
    obtain ⟨w⟩ := hConn p q
    induction w with
    | nil => exact Subsemigroup.subset_closure (mem_projections_iff.mpr (Or.inr ⟨_, rfl⟩))
    | @cons a b c hab _ ih =>
      rw [← pair_mul_pair_of_adj (p := a) (q := a) (r := b) (s := c) (Or.inr hab)]
      exact (Subsemigroup.closure _).mul_mem
        (Subsemigroup.subset_closure (mem_projections_iff.mpr (Or.inr ⟨a, rfl⟩))) (ih trivial)

lemma greenD_pair {P : Type u} {Γ : SimpleGraph P} (a b c d : P) :
    GreenD (pair a b : AdjacencySemigroup P Γ) (pair c d) := by
  refine ⟨pair c b, ⟨⟨((pair a c : AdjacencySemigroup P Γ) : WithOne _), ?_⟩,
    ⟨((pair c a : AdjacencySemigroup P Γ) : WithOne _), ?_⟩⟩,
    ⟨⟨((pair d b : AdjacencySemigroup P Γ) : WithOne _), ?_⟩,
    ⟨((pair b d : AdjacencySemigroup P Γ) : WithOne _), ?_⟩⟩⟩ <;>
  · rw [← WithOne.coe_mul, WithOne.coe_inj]
    exact pair_mul_pair_of_adj (Or.inl rfl)

lemma not_greenD_zero_pair {P : Type u} {Γ : SimpleGraph P} (c d : P) :
    ¬ GreenD (.zero : AdjacencySemigroup P Γ) (pair c d) := by
  rintro ⟨u, hL, hR⟩
  have hu : u = .zero := by
    obtain ⟨q, hq⟩ := hL.2
    cases q with
    | one => exact WithOne.coe_inj.mp (by simpa only [one_mul] using hq.symm)
    | coe s => simpa only [← WithOne.coe_mul, WithOne.coe_inj, mul_zero] using hq.symm
  obtain ⟨r, hr⟩ := hR.2
  cases r with
  | one => exact absurd (WithOne.coe_inj.mp (by simpa only [mul_one, hu] using hr)) (by simp)
  | coe s => simp only [← WithOne.coe_mul, hu, zero_mul] at hr; cases WithOne.coe_inj.mp hr

lemma eq_of_pair_mul_pair_mul_pair {P : Type u} {Γ : SimpleGraph P} {p q r : P}
    (h : (pair p p : AdjacencySemigroup P Γ) * pair q q * pair p p = pair r r) : r = p := by
  by_cases h1 : p = q ∨ Γ.Adj p q
  · have h2 : q = p ∨ Γ.Adj q p := h1.elim (fun e ↦ Or.inl e.symm) (fun a ↦ Or.inr a.symm)
    rw [pair_mul_pair_of_adj h1, pair_mul_pair_of_adj h2] at h; exact (pair.inj h).1.symm
  · rw [pair_mul_pair_of_not_adj h1, zero_mul] at h; cases h

lemma proj_eq_pair_of_greenD {P : Type u} {Γ : SimpleGraph P} {v₀ : P}
    {x : AdjacencySemigroup P Γ} (hx : x ∈ projections (AdjacencySemigroup P Γ))
    (hD : GreenD x (pair v₀ v₀)) : ∃ a : P, x = pair a a :=
  (mem_projections_iff.mp hx).resolve_left fun h0 ↦ not_greenD_zero_pair v₀ v₀ (h0 ▸ hD)

end AdjacencySemigroup

/-- Every linked diamond in a nonzero $\mathcal{D}$-class of `AdjacencySemigroup P Γ` is
degenerate (`co:0rb`). -/
theorem isDegenerateLinkedDiamond_of_isLinkedDiamond_adjacencySemigroup {P : Type u}
    {Γ : SimpleGraph P} {v₀ : P}
    (p₀ : projections (AdjacencySemigroup P Γ) :=
      ⟨.pair v₀ v₀, AdjacencySemigroup.mem_projections_iff.mpr (Or.inr ⟨v₀, rfl⟩)⟩)
    (hp₀ : p₀.1 = .pair v₀ v₀) {s u v w : DProjection p₀}
    (hLk : IsLinkedDiamond s.1 u.1 v.1 w.1) : IsDegenerateLinkedDiamond s.1 u.1 v.1 w.1 := by
  obtain ⟨p, hs, hu, hv, hw, hp, _, _, _, _, hps, hpu⟩ := hLk
  have hvD : GreenD v.1 (.pair v₀ v₀) := hp₀ ▸ v.2.2
  have hwD : GreenD w.1 (.pair v₀ v₀) := hp₀ ▸ w.2.2
  have hsD : GreenD s.1 (.pair v₀ v₀) := hp₀ ▸ s.2.2
  have huD : GreenD u.1 (.pair v₀ v₀) := hp₀ ▸ u.2.2
  rcases AdjacencySemigroup.mem_projections_iff.mp hp with rfl | ⟨r, rfl⟩
  · rw [AdjacencySemigroup.zero_mul, AdjacencySemigroup.zero_mul] at hps
    exact False.elim (AdjacencySemigroup.not_greenD_zero_pair v₀ v₀ (hps ▸ hvD))
  · obtain ⟨a, ha⟩ := AdjacencySemigroup.proj_eq_pair_of_greenD hv hvD
    obtain ⟨b, hb⟩ := AdjacencySemigroup.proj_eq_pair_of_greenD hw hwD
    obtain ⟨s₀, hs₀⟩ := AdjacencySemigroup.proj_eq_pair_of_greenD hs hsD
    obtain ⟨u₀, hu₀⟩ := AdjacencySemigroup.proj_eq_pair_of_greenD hu huD
    rw [hs₀, ha] at hps; rw [hu₀, hb] at hpu
    have hab : (AdjacencySemigroup.pair a a : AdjacencySemigroup P Γ) = .pair b b :=
      congrArg (fun x : P ↦ AdjacencySemigroup.pair x x)
        ((AdjacencySemigroup.eq_of_pair_mul_pair_mul_pair hps).trans
          (AdjacencySemigroup.eq_of_pair_mul_pair_mul_pair hpu).symm)
    exact Or.inr (Or.inl (ha.trans (hab.trans hb.symm)))

/-- **Jackson–Volkov adjacency semigroup presentation** (`co:0rb`): for a connected graph
$\Gamma$ on $P$ and spanning tree $T \le \Gamma$, the maximal subgroup of
$\mathrm{PG}(P(\mathsf{A}(\Gamma)))$ at $(v_0, v_0)$ is isomorphic to
`FreeGroup {e : Sym2 P // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet}`. -/
noncomputable def adjacencySemigroupMaximalSubgroupMulEquivFreeGroup {P : Type u}
    {Γ : SimpleGraph P} (hConn : Γ.Connected) (v₀ : P) (T : SimpleGraph P)
    (hTle : T ≤ Γ) (hT : T.IsTree) :
    let p₀ : projections (AdjacencySemigroup P Γ) :=
      ⟨.pair v₀ v₀, AdjacencySemigroup.mem_projections_iff.mpr (Or.inr ⟨v₀, rfl⟩)⟩
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      FreeGroup {e : Sym2 P // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet} := by
  classical
  let p₀ : projections (AdjacencySemigroup P Γ) :=
    ⟨.pair v₀ v₀, AdjacencySemigroup.mem_projections_iff.mpr (Or.inr ⟨v₀, rfl⟩)⟩
  let e₀ : IdempotentPoset (AdjacencySemigroup P Γ) := ⟨p₀.1, p₀.2.1⟩
  have hmem_pair : ∀ p : DProjection p₀, ∃ a : P, p.1 = .pair a a :=
    fun p ↦ AdjacencySemigroup.proj_eq_pair_of_greenD p.2.1 p.2.2
  let eVert : P ≃ DProjection p₀ :=
    { toFun := fun a ↦ ⟨.pair a a, AdjacencySemigroup.mem_projections_iff.mpr (Or.inr ⟨a, rfl⟩),
        AdjacencySemigroup.greenD_pair a a v₀ v₀⟩
      invFun := fun p ↦ Classical.choose (hmem_pair p)
      left_inv := fun a ↦
        (AdjacencySemigroup.pair.inj (Classical.choose_spec (hmem_pair ⟨.pair a a, _⟩))).1.symm
      right_inv := fun p ↦ Subtype.ext (Classical.choose_spec (hmem_pair p)).symm }
  let T_D : SimpleGraph (DProjection p₀) := T.map eVert.toEmbedding
  have hT_D_tree : T_D.IsTree := (SimpleGraph.Iso.isTree_iff
    { toEquiv := eVert
      map_rel_iff' := fun {a b} ↦ by
        rw [SimpleGraph.map_adj]
        exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by
          rw [← eVert.injective hx, ← eVert.injective hy]; exact hxy,
          fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }).mp hT
  have hT_D_le : T_D ≤ friendlinessGraph p₀ := by
    rintro u v huv
    rcases (SimpleGraph.map_adj eVert.toEmbedding T u v).mp huv with ⟨a, b, hab, rfl, rfl⟩
    have h1 := hTle hab
    refine ⟨eVert.injective.ne hab.ne, ?_, ?_⟩
    · change ((AdjacencySemigroup.pair a a : AdjacencySemigroup P Γ) * .pair b b) * .pair a a =
        .pair a a
      rw [AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr h1),
        AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr h1.symm)]
    · change ((AdjacencySemigroup.pair b b : AdjacencySemigroup P Γ) * .pair a a) * .pair b b =
        .pair b b
      rw [AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr h1.symm),
        AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr h1)]
  let E' : Set (DIdempotent e₀) :=
    {e | ∃ a b : P, a ≠ b ∧ (Quot.out s(a, b)).1 = a ∧ e.val.val = .pair a b}
  have hE'_sub : E' ⊆ (DProj e₀)ᶜ := by
    rintro e ⟨a, b, hab, _, heq⟩ heP
    rcases AdjacencySemigroup.mem_projections_iff.mp heP with h0 | ⟨c, hc⟩
    · cases (heq.symm.trans h0)
    · have h' := AdjacencySemigroup.pair.inj (heq.symm.trans hc); exact hab (h'.1.trans h'.2.symm)
  have hE'_pick : ∀ e : DIdempotent e₀, e ∉ DProj e₀ →
      (e ∈ E' ∨ e.starIdem ∈ E') ∧ (e ∈ E' → e.starIdem ∉ E') := by
    intro e heP
    rcases AdjacencySemigroup.isIdempotentElem_iff.mp e.val.isIdempotent with
      h0 | ⟨a, b, heq, _⟩
    · exact False.elim (AdjacencySemigroup.not_greenD_zero_pair v₀ v₀ (h0 ▸ e.greenD))
    · have hab : a ≠ b := by
        rintro rfl
        exact heP (mem_dProj_iff.mpr (heq ▸ AdjacencySemigroup.mem_projections_iff.mpr
          (Or.inr ⟨a, rfl⟩)))
      refine ⟨?_, ?_⟩
      · rcases Sym2.eq_iff.mp (Quot.out_eq s(a, b)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨a, b, hab, h1, heq⟩
        · exact Or.inr ⟨b, a, hab.symm, by rwa [Sym2.eq_swap] at h1, by
            rw [DIdempotent.coe_starIdem, heq, AdjacencySemigroup.star_pair]⟩
      · rintro ⟨a', b', _, ha', heq'⟩ ⟨c, d, hcd, hc, hseq⟩
        rcases AdjacencySemigroup.pair.inj (heq'.symm.trans heq) with ⟨rfl, rfl⟩
        rw [DIdempotent.coe_starIdem, heq, AdjacencySemigroup.star_pair] at hseq
        rcases AdjacencySemigroup.pair.inj hseq with ⟨rfl, rfl⟩
        rw [Sym2.eq_swap, ha'] at hc; exact hcd hc.symm
  let fromSym : {ed : Sym2 P // ed ∈ Γ.edgeSet ∧ ed ∉ T.edgeSet} →
      {e : DIdempotent e₀ // e ∈ E' ∧ e ∉ friendlinessTreeIdempotents p₀ T_D} :=
    fun ⟨ed, hedΓ, hedT⟩ ↦
      let p := Quot.out ed
      have hpeq : s(p.1, p.2) = ed := Quot.out_eq ed
      have hΓp : Γ.Adj p.1 p.2 := by rw [← hpeq] at hedΓ; exact hedΓ
      ⟨⟨⟨.pair p.1 p.2, AdjacencySemigroup.isIdempotentElem_iff.mpr
          (Or.inr ⟨p.1, p.2, rfl, Or.inr hΓp⟩)⟩,
        AdjacencySemigroup.greenD_pair p.1 p.2 v₀ v₀⟩,
       ⟨p.1, p.2, hΓp.ne, by rw [hpeq], rfl⟩, by
        rintro ⟨u, v, huv, heq⟩
        rcases (SimpleGraph.map_adj eVert.toEmbedding T u v).mp huv with ⟨a, b, hab, rfl, rfl⟩
        change AdjacencySemigroup.pair p.1 p.2 =
          AdjacencySemigroup.pair a a * AdjacencySemigroup.pair b b at heq
        rw [AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr (hTle hab))] at heq
        have h1 := AdjacencySemigroup.pair.inj heq
        apply hedT; rw [← hpeq, h1.1, h1.2]; exact hab⟩
  have hBij : Function.Bijective fromSym := by
    refine ⟨?_, ?_⟩
    · intro ⟨ed₁, _, _⟩ ⟨ed₂, _, _⟩ h
      have hpair := AdjacencySemigroup.pair.inj (congrArg (fun x ↦ x.1.val.val) h)
      apply Subtype.ext; dsimp only; rw [← Quot.out_eq ed₁, ← Quot.out_eq ed₂]
      exact congrArg₂ (fun x y ↦ s(x, y)) hpair.1 hpair.2
    · rintro ⟨e, ⟨a, b, hab, ha, heq⟩, heT⟩
      rcases AdjacencySemigroup.isIdempotentElem_iff.mp e.val.isIdempotent with
        h0 | ⟨a', b', heq', hΓ⟩
      · cases (heq.symm.trans h0)
      · have h1 := AdjacencySemigroup.pair.inj (heq.symm.trans heq')
        have hadj : s(a, b) ∈ Γ.edgeSet := by
          change Γ.Adj a b; rw [h1.1, h1.2]
          exact hΓ.resolve_left (fun h' ↦ hab (h1.1.trans (h'.trans h1.2.symm)))
        have hnT : s(a, b) ∉ T.edgeSet := fun hTe ↦ heT ⟨eVert a, eVert b,
          (SimpleGraph.map_adj eVert.toEmbedding T _ _).mpr ⟨a, b, hTe, rfl, rfl⟩, by
          change e.val.val = AdjacencySemigroup.pair a a * AdjacencySemigroup.pair b b
          rw [heq, AdjacencySemigroup.pair_mul_pair_of_adj (Or.inr (hTle hTe))]⟩
        refine ⟨⟨s(a, b), hadj, hnT⟩, Subtype.ext <| DIdempotent.ext <| IdempotentPoset.ext ?_⟩
        have hout : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq s(a, b)
        rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', _⟩
        · change AdjacencySemigroup.pair (Quot.out s(a, b)).1 (Quot.out s(a, b)).2 = e.val.val
          rw [h1', h2', ← heq]
        · exact False.elim (hab (ha.symm.trans h1'))
  exact (degenerateLinkedDiamondFreeGroupEquiv
      (AdjacencySemigroup.closure_projections_eq_top hConn) p₀ T_D hT_D_le hT_D_tree
      (fun s u v w hLk ↦
        isDegenerateLinkedDiamond_of_isLinkedDiamond_adjacencySemigroup p₀ rfl hLk)
      E' hE'_sub hE'_pick).trans (FreeGroup.freeGroupCongr (Equiv.ofBijective fromSym hBij).symm)

/-- Rank formula (`co:0rb`): $|E(\Gamma) \setminus E(T)| + |P| = |E(\Gamma)| + 1$ and
$|E(\Gamma) \setminus E(T)| = k - n + 1$. -/
theorem adjacencySemigroup_rank {P : Type u} {Γ T : SimpleGraph P} [Finite P]
    (hTle : T ≤ Γ) (hT : T.IsTree) :
    Nat.card {e : Sym2 P // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet} + Nat.card P =
        Nat.card Γ.edgeSet + 1 ∧
      (Nat.card {e : Sym2 P // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet} : ℤ) =
        (Nat.card Γ.edgeSet : ℤ) - (Nat.card P : ℤ) + 1 := by
  classical
  have hSplit : Nat.card Γ.edgeSet =
      Nat.card T.edgeSet + Nat.card {e : Sym2 P // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet} := by
    rw [← Nat.card_sum]; exact Nat.card_congr
      ⟨fun ⟨e, he⟩ ↦ if hT : e ∈ T.edgeSet then Sum.inl ⟨e, hT⟩ else Sum.inr ⟨e, he, hT⟩,
       Sum.elim (fun ⟨e, h⟩ ↦ ⟨e, SimpleGraph.edgeSet_mono hTle h⟩) (fun ⟨e, he, _⟩ ↦ ⟨e, he⟩),
       fun ⟨e, he⟩ ↦ by dsimp only; split_ifs <;> rfl,
       fun x ↦ by rcases x with ⟨e, heT⟩ | ⟨e, heΓ, heT⟩ <;> simp [heT]⟩
  have hTree : Nat.card T.edgeSet + 1 = Nat.card P := by
    rw [Nat.card_coe_set_eq]; exact hT.ncard_edgeSet_add_one
  omega

end AdjacencySemigroupSection

end FreeMaximalSubgroups

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witnesses for `co:lkdp1`, `pr:free`, and `co:0rb`:
1. On `AdjacencySemigroup (Fin 3) ⊤` ($K_3$): nontrivial, projection-generated, maximal subgroup
   of $\mathrm{PG}(P(\mathsf{A}(K_3)))$ is isomorphic to `Multiplicative ℤ` (free of rank
   $3 - 3 + 1 = 1$).
2. On `RectangularStarBand (Fin 3)`: active `co:lkdp1` witnesses with nontrivial
   `linkedTriangleRels`, `linkedSquareRels`, and `linkedTriangleIdemRels` presentations. -/
theorem exists_nontrivial_linkedSquareCorollaries_witnesses :
    (∃ (p₀ : projections (AdjacencySemigroup (Fin 3) ⊤)) (T : SimpleGraph (Fin 3)),
        Nontrivial (AdjacencySemigroup (Fin 3) ⊤) ∧
        Subsemigroup.closure (projections (AdjacencySemigroup (Fin 3) ⊤)) = ⊤ ∧
        T ≤ (⊤ : SimpleGraph (Fin 3)) ∧ T.IsTree ∧
        Nat.card {e : Sym2 (Fin 3) //
          e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧ e ∉ T.edgeSet} = 1 ∧
        Nonempty (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
          Multiplicative ℤ)) ∧
      (∃ (p₀ : projections (RectangularStarBand (Fin 3)))
          (T_F : SimpleGraph (DProjection p₀)),
          T_F ≤ friendlinessGraph p₀ ∧ T_F.IsTree ∧
          Nontrivial (PresentedGroup (linkedTriangleRels p₀ T_F)) ∧
          Nontrivial (PresentedGroup (linkedSquareRels ⟨p₀.1, p₀.2.1⟩
            (friendlinessTreeIdempotents p₀ T_F ∪ DProj ⟨p₀.1, p₀.2.1⟩))) ∧
          Nontrivial (PresentedGroup (linkedTriangleIdemRels ⟨p₀.1, p₀.2.1⟩
            (friendlinessTreeIdempotents p₀ T_F ∪ DProj ⟨p₀.1, p₀.2.1⟩)))) := by
  classical
  refine ⟨?_, ?_⟩
  · let Γ : SimpleGraph (Fin 3) := ⊤
    let p₀ : projections (AdjacencySemigroup (Fin 3) Γ) :=
      ⟨.pair 0 0, AdjacencySemigroup.mem_projections_iff.mpr (Or.inr ⟨0, rfl⟩)⟩
    let T : SimpleGraph (Fin 3) := SimpleGraph.starGraph (1 : Fin 3)
    have hConn : Γ.Connected :=
      ⟨fun u v ↦ if h : u = v then ⟨h ▸ .nil⟩ else ⟨.cons h .nil⟩⟩
    have hUniq : Unique {e : Sym2 (Fin 3) // e ∈ Γ.edgeSet ∧ e ∉ T.edgeSet} :=
      { default := ⟨s(0, 2), by decide, by simp [T, SimpleGraph.starGraph_adj]⟩
        uniq := by
          rintro ⟨e, he1, he2⟩; ext; induction e using Sym2.ind with
          | _ a b =>
            dsimp [Γ, T] at he1 he2
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he1
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj] at he2
            fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap] }
    exact ⟨p₀, T, ⟨⟨.zero, .pair 0 0, fun h ↦ by cases h⟩⟩,
      AdjacencySemigroup.closure_projections_eq_top hConn, le_top, SimpleGraph.isTree_starGraph 1,
      Nat.card_eq_one_iff_exists.mpr ⟨hUniq.default, hUniq.uniq⟩,
      ⟨(adjacencySemigroupMaximalSubgroupMulEquivFreeGroup
        hConn 0 T le_top (SimpleGraph.isTree_starGraph 1)).trans
        (@FreeGroup.mulEquivIntOfUnique _ hUniq)⟩⟩
  · let B₃ := RectangularStarBand (Fin 3)
    let p₀ : projections B₃ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    have hGen : Subsemigroup.closure (projections B₃) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      change ⟨x.fst, x.fst⟩ * ⟨x.snd, x.snd⟩ ∈ Subsemigroup.closure (projections B₃)
      exact (Subsemigroup.closure _).mul_mem
        (Subsemigroup.subset_closure ⟨rfl, rfl⟩) (Subsemigroup.subset_closure ⟨rfl, rfl⟩)
    obtain ⟨x, y, hxy⟩ :=
      (exists_nontrivial_pg_collapse_and_nontrivial_subgroup.2.2.1 :
        Nontrivial (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩))
    obtain ⟨T_F, hTF_le, hTF_tree⟩ := exists_spanningTree_friendlinessGraph hGen p₀
    have eq1 := linkedTrianglePresEquiv hGen p₀ T_F hTF_le hTF_tree
    have eq2 := linkedSquarePresEquiv hGen p₀ T_F hTF_le hTF_tree
    have eq3 := linkedTriangleIdemPresEquiv hGen p₀ T_F hTF_le hTF_tree
    exact ⟨p₀, T_F, hTF_le, hTF_tree,
      ⟨⟨eq1 x, eq1 y, eq1.injective.ne hxy⟩⟩,
      ⟨⟨eq2 x, eq2 y, eq2.injective.ne hxy⟩⟩,
      ⟨⟨eq3 x, eq3 y, eq3.injective.ne hxy⟩⟩⟩

end NontrivialWitnesses

end Semigroup
