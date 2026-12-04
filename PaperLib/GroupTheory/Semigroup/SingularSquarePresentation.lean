module

public import PaperLib.GroupTheory.Semigroup.FreeIdempotentSemigroup
public import PaperLib.GroupTheory.Semigroup.GrahamHoughton
public import PaperLib.GroupTheory.Semigroup.SingularSquare

/-!
# $\mathcal{D}$-Class Idempotents, Spanning Trees, and Singular-Square Group Presentations

Reusable infrastructure for $\mathcal{D}$-class idempotents, projections, spanning trees of the
Graham–Houghton graph, and singular-square group presentations:

1. **$\mathcal{D}$-class idempotents and spanning-tree edges**: `Semigroup.DIdempotent`,
   `Semigroup.DProj`, `Semigroup.treeEdges`, bijections between `DProj e₀` and the $\mathcal{R}$-
   and $\mathcal{L}$-classes in $D_{e_0}$, bijections between `treeEdges T` and `T.edgeSet`, and
   existence of spanning trees (including ones containing `DProj e₀`).
2. **Singular-square group presentations**: `Semigroup.oneRels`, `Semigroup.sqRels`,
   `Semigroup.SingularSquareGroup`, `Semigroup.pgConjRels`, `Semigroup.invRels`, universal
   property, and free-group collapse when all singular squares in $D_{e_0}$ are degenerate.

## Main declarations

- `Semigroup.DIdempotent`, `Semigroup.DIdempotent.rVertex`, `Semigroup.DIdempotent.lVertex`,
  `Semigroup.DProj`, `Semigroup.treeEdges`, `Semigroup.exists_spanningTree_grahamHoughtonGraph`,
  `Semigroup.exists_spanningTree_grahamHoughtonGraph_superset_dProj`.
- `Semigroup.oneRels`, `Semigroup.sqRels`, `Semigroup.SingularSquareGroup`,
  `Semigroup.SingularSquareGroup.ofGen`, `Semigroup.SingularSquareGroup.lift`,
  `Semigroup.SingularSquareGroup.mulEquivFreeGroupOfNoNondeg`,
  `Semigroup.pgConjRels`, `Semigroup.invRels`.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. $\mathcal{D}$-Class Idempotents, Projections, and Spanning Tree Edges -/

section DIdempotentAndTree

/-- Idempotents in the $\mathcal{D}$-class $D_{e_0}$ of an idempotent `e₀ : IdempotentPoset S`. -/
@[ext] structure DIdempotent {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) where
  /-- The underlying idempotent in `IdempotentPoset S`. -/
  val : IdempotentPoset S
  /-- Witness that `val` lies in the $\mathcal{D}$-class of `e₀`. -/
  greenD : GreenD val.val e₀.val

/-- Coercion from `DIdempotent e₀` to `IdempotentPoset S`. -/
instance DIdempotent.instCoeOut {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) :
    CoeOut (DIdempotent e₀) (IdempotentPoset S) :=
  ⟨DIdempotent.val⟩

namespace DIdempotent

section Basic

variable {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}

/-- The base idempotent `e₀` viewed as an element of `DIdempotent e₀`. -/
def self (e₀ : IdempotentPoset S) : DIdempotent e₀ := ⟨e₀, GreenD.refl e₀.val⟩

@[simp, grind =] theorem val_self (e₀ : IdempotentPoset S) : (self e₀).val = e₀ := rfl

/-- Construct a `DIdempotent e₀` from an idempotent $\mathcal{R}$-related to `e₀`. -/
def ofGreenR {e : IdempotentPoset S} (h : GreenR e.val e₀.val) : DIdempotent e₀ :=
  ⟨e, h.greenD⟩

/-- The $\mathcal{R}$-class vertex in `GHVertex e₀` of a $\mathcal{D}$-class idempotent. -/
def rVertex (e : DIdempotent e₀) : Quotient (greenRDSetoid e₀.val) :=
  Quotient.mk (greenRDSetoid e₀.val) ⟨e.val.val, e.greenD⟩

/-- The $\mathcal{L}$-class vertex in `GHVertex e₀` of a $\mathcal{D}$-class idempotent. -/
def lVertex (e : DIdempotent e₀) : Quotient (greenLDSetoid e₀.val) :=
  Quotient.mk (greenLDSetoid e₀.val) ⟨e.val.val, e.greenD⟩

@[simp, grind =] theorem rVertex_eq_iff {e f : DIdempotent e₀} :
    e.rVertex = f.rVertex ↔ GreenR e.val.val f.val.val :=
  Quotient.eq (r := greenRDSetoid e₀.val)

@[simp, grind =] theorem lVertex_eq_iff {e f : DIdempotent e₀} :
    e.lVertex = f.lVertex ↔ GreenL e.val.val f.val.val :=
  Quotient.eq (r := greenLDSetoid e₀.val)

/-- Two idempotents in $D_{e_0}$ lying in the same $\mathcal{R}$-class and the same
$\mathcal{L}$-class are equal. -/
theorem eq_of_rVertex_eq_of_lVertex_eq {e f : DIdempotent e₀}
    (hR : e.rVertex = f.rVertex) (hL : e.lVertex = f.lVertex) : e = f :=
  DIdempotent.ext <| IdempotentPoset.ext <|
    eq_of_greenR_greenL_of_isIdempotentElem e.val.isIdempotent f.val.isIdempotent
      (rVertex_eq_iff.mp hR) (lVertex_eq_iff.mp hL) (GreenR.refl _) (GreenL.refl _)

/-- Every $\mathcal{R}$-class in $D_{e_0}$ is realized by a `DIdempotent e₀`. -/
theorem rVertex_surjective : Function.Surjective (rVertex (e₀ := e₀)) := by
  intro i
  induction i using Quotient.ind with
  | _ x =>
    obtain ⟨y, hy⟩ := isVonNeumannRegularElem_of_greenD_of_isIdempotentElem e₀.isIdempotent x.2
    have hxy : IsIdempotentElem (x.1 * y) := by
      change (x.1 * y) * (x.1 * y) = x.1 * y
      rw [← mul_assoc (x.1 * y) x.1 y, hy.eq]
    have hR : GreenR (x.1 * y) x.1 :=
      ⟨⟨y, (WithOne.coe_mul x.1 y).symm⟩, ⟨x.1, by rw [← WithOne.coe_mul, hy.eq]⟩⟩
    exact ⟨⟨⟨x.1 * y, hxy⟩, hR.greenD.trans x.2⟩, Quotient.sound hR⟩

/-- Every $\mathcal{L}$-class in $D_{e_0}$ is realized by a `DIdempotent e₀`. -/
theorem lVertex_surjective : Function.Surjective (lVertex (e₀ := e₀)) := by
  intro j
  induction j using Quotient.ind with
  | _ y =>
    obtain ⟨x, hx⟩ := isVonNeumannRegularElem_of_greenD_of_isIdempotentElem e₀.isIdempotent y.2
    have hyx : IsIdempotentElem (x * y.1) := by
      change (x * y.1) * (x * y.1) = x * y.1
      rw [mul_assoc x y.1 (x * y.1), ← mul_assoc y.1 x y.1, hx.eq]
    have hL : GreenL (x * y.1) y.1 :=
      ⟨⟨x, (WithOne.coe_mul x y.1).symm⟩,
        ⟨y.1, by rw [← WithOne.coe_mul, ← mul_assoc, hx.eq]⟩⟩
    exact ⟨⟨⟨x * y.1, hyx⟩, hL.greenD.trans y.2⟩, Quotient.sound hL⟩

end Basic

section RegularStar

variable {S : Type*} [RegularStarSemigroup S] {e₀ : IdempotentPoset S}

/-- The projection $e e^* \in P(S) \cap D_{e_0}$ $\mathcal{R}$-related to `e : DIdempotent e₀`. -/
def mulStar (e : DIdempotent e₀) : DIdempotent e₀ :=
  ⟨⟨e.val.val * star e.val.val, (RegularStarSemigroup.mul_star_self_mem_projections e.val.val).1⟩,
    (RegularStarSemigroup.greenR_mul_star_self e.val.val).symm.greenD.trans e.greenD⟩

/-- The projection $e^* e \in P(S) \cap D_{e_0}$ $\mathcal{L}$-related to `e : DIdempotent e₀`. -/
def starMul (e : DIdempotent e₀) : DIdempotent e₀ :=
  ⟨⟨star e.val.val * e.val.val, (RegularStarSemigroup.star_mul_self_mem_projections e.val.val).1⟩,
    (RegularStarSemigroup.greenL_star_mul_self e.val.val).symm.greenD.trans e.greenD⟩

/-- The adjoint idempotent $e^* \in E(S) \cap D_{e_0}$ for `e : DIdempotent e₀`. -/
def starIdem (e : DIdempotent e₀) : DIdempotent e₀ :=
  ⟨⟨star e.val.val, by
      change star e.val.val * star e.val.val = star e.val.val
      rw [← star_mul, e.val.isIdempotent.eq]⟩,
    by
      have hR : GreenR (star e.val.val) (star e.val.val * e.val.val) := by
        simpa only [star_star] using RegularStarSemigroup.greenR_mul_star_self (star e.val.val)
      exact hR.greenD.trans e.starMul.greenD⟩

@[simp, grind =] theorem coe_mulStar (e : DIdempotent e₀) :
    e.mulStar.val.val = e.val.val * star e.val.val := rfl

@[simp, grind =] theorem coe_starMul (e : DIdempotent e₀) :
    e.starMul.val.val = star e.val.val * e.val.val := rfl

@[simp, grind =] theorem coe_starIdem (e : DIdempotent e₀) :
    e.starIdem.val.val = star e.val.val := rfl

@[simp] theorem rVertex_mulStar (e : DIdempotent e₀) : e.mulStar.rVertex = e.rVertex :=
  rVertex_eq_iff.mpr (RegularStarSemigroup.greenR_mul_star_self e.val.val).symm

@[simp] theorem lVertex_starMul (e : DIdempotent e₀) : e.starMul.lVertex = e.lVertex :=
  lVertex_eq_iff.mpr (RegularStarSemigroup.greenL_star_mul_self e.val.val).symm

@[simp] theorem rVertex_starIdem (e : DIdempotent e₀) : e.starIdem.rVertex = e.starMul.rVertex :=
  rVertex_eq_iff.mpr (by
    simpa only [coe_starIdem, coe_starMul, star_star] using
      RegularStarSemigroup.greenR_mul_star_self (star e.val.val))

@[simp] theorem lVertex_starIdem (e : DIdempotent e₀) : e.starIdem.lVertex = e.mulStar.lVertex :=
  lVertex_eq_iff.mpr (by
    simpa only [coe_starIdem, coe_mulStar, star_star] using
      RegularStarSemigroup.greenL_star_mul_self (star e.val.val))

end RegularStar

end DIdempotent

section ProjectionsAndTreeEdges

variable {S : Type*} [Semigroup S]

/-- The set $P_D = P(S) \cap D_{e_0}$ of projections in the $\mathcal{D}$-class of `e₀`, as a
subset of `DIdempotent e₀`. -/
def DProj {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    Set (DIdempotent e₀) :=
  {e | e.val.val ∈ RegularStarSemigroup.projections S}

lemma dProj_def {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    DProj e₀ = {e : DIdempotent e₀ | e.val.val ∈ RegularStarSemigroup.projections S} := rfl

@[simp, grind =] theorem mem_dProj_iff {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} {e : DIdempotent e₀} :
    e ∈ DProj e₀ ↔ e.val.val ∈ RegularStarSemigroup.projections S := Iff.rfl

/-- `DIdempotent.mulStar` belongs to `DProj e₀`. -/
theorem DIdempotent.mulStar_mem_dProj {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} (e : DIdempotent e₀) : e.mulStar ∈ DProj e₀ :=
  RegularStarSemigroup.mul_star_self_mem_projections e.val.val

/-- `DIdempotent.starMul` belongs to `DProj e₀`. -/
theorem DIdempotent.starMul_mem_dProj {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} (e : DIdempotent e₀) : e.starMul ∈ DProj e₀ :=
  RegularStarSemigroup.star_mul_self_mem_projections e.val.val

/-- Two projections in $D_{e_0}$ with the same $\mathcal{R}$-class vertex are equal. -/
theorem eq_of_mem_dProj_of_rVertex_eq {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} {p q : DIdempotent e₀}
    (hp : p ∈ DProj e₀) (hq : q ∈ DProj e₀) (hR : p.rVertex = q.rVertex) : p = q := by
  apply DIdempotent.ext; apply IdempotentPoset.ext
  have h1 := RegularStarSemigroup.eq_mul_star_of_mem_projections_of_greenR
    hp (DIdempotent.rVertex_eq_iff.mp hR)
  have h2 := RegularStarSemigroup.eq_mul_star_of_mem_projections_of_greenR
    hq (GreenR.refl q.val.val)
  exact h1.trans h2.symm

/-- Two projections in $D_{e_0}$ with the same $\mathcal{L}$-class vertex are equal. -/
theorem eq_of_mem_dProj_of_lVertex_eq {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} {p q : DIdempotent e₀}
    (hp : p ∈ DProj e₀) (hq : q ∈ DProj e₀) (hL : p.lVertex = q.lVertex) : p = q := by
  apply DIdempotent.ext; apply IdempotentPoset.ext
  have h1 := RegularStarSemigroup.eq_star_mul_of_mem_projections_of_greenL
    hp (DIdempotent.lVertex_eq_iff.mp hL)
  have h2 := RegularStarSemigroup.eq_star_mul_of_mem_projections_of_greenL
    hq (GreenL.refl q.val.val)
  exact h1.trans h2.symm

/-- Bijection between `DProj e₀` and the $\mathcal{R}$-classes in $D_{e_0}$. -/
noncomputable def dProjEquivRVertex {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) : DProj e₀ ≃ Quotient (greenRDSetoid e₀.val) where
  toFun p := p.1.rVertex
  invFun i := ⟨(Classical.choose (DIdempotent.rVertex_surjective i)).mulStar,
    (Classical.choose (DIdempotent.rVertex_surjective i)).mulStar_mem_dProj⟩
  left_inv p := Subtype.ext <| eq_of_mem_dProj_of_rVertex_eq
    (Classical.choose (DIdempotent.rVertex_surjective p.1.rVertex)).mulStar_mem_dProj p.2
    (by rw [DIdempotent.rVertex_mulStar]
        exact Classical.choose_spec (DIdempotent.rVertex_surjective p.1.rVertex))
  right_inv i := by
    dsimp only; rw [DIdempotent.rVertex_mulStar]
    exact Classical.choose_spec (DIdempotent.rVertex_surjective i)

@[simp] theorem dProjEquivRVertex_apply {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) (p : DProj e₀) : dProjEquivRVertex e₀ p = p.1.rVertex := rfl

/-- Bijection between `DProj e₀` and the $\mathcal{L}$-classes in $D_{e_0}$. -/
noncomputable def dProjEquivLVertex {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) : DProj e₀ ≃ Quotient (greenLDSetoid e₀.val) where
  toFun p := p.1.lVertex
  invFun j := ⟨(Classical.choose (DIdempotent.lVertex_surjective j)).starMul,
    (Classical.choose (DIdempotent.lVertex_surjective j)).starMul_mem_dProj⟩
  left_inv p := Subtype.ext <| eq_of_mem_dProj_of_lVertex_eq
    (Classical.choose (DIdempotent.lVertex_surjective p.1.lVertex)).starMul_mem_dProj p.2
    (by rw [DIdempotent.lVertex_starMul]
        exact Classical.choose_spec (DIdempotent.lVertex_surjective p.1.lVertex))
  right_inv j := by
    dsimp only; rw [DIdempotent.lVertex_starMul]
    exact Classical.choose_spec (DIdempotent.lVertex_surjective j)

@[simp] theorem dProjEquivLVertex_apply {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) (p : DProj e₀) : dProjEquivLVertex e₀ p = p.1.lVertex := rfl

/-- The set of idempotents in $D_{e_0}$ whose $\{R_e, L_e\}$ edge belongs to a graph `T` on
`GHVertex e₀`. -/
def treeEdges {e₀ : IdempotentPoset S} (T : SimpleGraph (GHVertex e₀)) :
    Set (DIdempotent e₀) :=
  {e | T.Adj (Sum.inl e.rVertex) (Sum.inr e.lVertex)}

lemma treeEdges_def {e₀ : IdempotentPoset S} (T : SimpleGraph (GHVertex e₀)) :
    treeEdges T = {e : DIdempotent e₀ | T.Adj (Sum.inl e.rVertex) (Sum.inr e.lVertex)} := rfl

@[simp, grind =] theorem mem_treeEdges_iff {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)} {e : DIdempotent e₀} :
    e ∈ treeEdges T ↔ T.Adj (Sum.inl e.rVertex) (Sum.inr e.lVertex) := Iff.rfl

/-- Every adjacent pair `(i, j)` in `grahamHoughtonGraph S e₀` corresponds to a unique idempotent
in `DIdempotent e₀`. -/
theorem existsUnique_dIdempotent_of_ghAdjRL {e₀ : IdempotentPoset S}
    {i : Quotient (greenRDSetoid e₀.val)} {j : Quotient (greenLDSetoid e₀.val)}
    (h : ghAdjRL i j) :
    ∃! e : DIdempotent e₀, e.rVertex = i ∧ e.lVertex = j := by
  induction i using Quotient.ind with
  | _ x =>
    induction j using Quotient.ind with
    | _ y =>
      obtain ⟨e, he, hRx, hLy⟩ := (ghAdjRL_mk x y).mp h
      refine ⟨⟨⟨e, he⟩, hRx.greenD.trans x.2⟩, ⟨Quotient.sound hRx, Quotient.sound hLy⟩, ?_⟩
      rintro f ⟨hfR, hfL⟩
      exact DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
        (hfR.trans (Quotient.sound hRx).symm) (hfL.trans (Quotient.sound hLy).symm)

/-- Every edge of a subgraph `T ≤ grahamHoughtonGraph S e₀` comes from an idempotent in
`treeEdges T`. -/
theorem exists_dIdempotent_of_mem_edgeSet {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀)
    {ed : Sym2 (GHVertex e₀)} (hed : ed ∈ T.edgeSet) :
    ∃ e : DIdempotent e₀,
      e ∈ treeEdges T ∧ s(Sum.inl e.rVertex, Sum.inr e.lVertex) = ed := by
  induction ed using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := hed; have hadjGH := hTle hadj
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim hadjGH
    · obtain ⟨e, ⟨heR, heL⟩, _⟩ := existsUnique_dIdempotent_of_ghAdjRL hadjGH
      exact ⟨e, by change T.Adj _ _; rwa [heR, heL], by rw [heR, heL]⟩
    · obtain ⟨e, ⟨heR, heL⟩, _⟩ := existsUnique_dIdempotent_of_ghAdjRL hadjGH
      exact ⟨e, by change T.Adj _ _; rw [heR, heL]; exact hadj.symm,
        by rw [heR, heL, Sym2.eq_swap]⟩
    · exact False.elim hadjGH

/-- For any subgraph `T ≤ grahamHoughtonGraph S e₀`, `treeEdges T` is in canonical bijection
with `T.edgeSet`. -/
noncomputable def treeEdgesEquivEdgeSet {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀) :
    treeEdges T ≃ T.edgeSet where
  toFun e := ⟨s(Sum.inl e.1.rVertex, Sum.inr e.1.lVertex), e.2⟩
  invFun ed :=
    let hex := exists_dIdempotent_of_mem_edgeSet hTle ed.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv e := Subtype.ext <| by
    have hex : ∃ f : DIdempotent e₀, f ∈ treeEdges T ∧
        s(Sum.inl f.rVertex, Sum.inr f.lVertex) =
          s(Sum.inl e.1.rVertex, Sum.inr e.1.lVertex) := ⟨e.1, e.2, rfl⟩
    rcases Sym2.eq_iff.mp (Classical.choose_spec hex).2 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact DIdempotent.eq_of_rVertex_eq_of_lVertex_eq (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  right_inv ed :=
    Subtype.ext (Classical.choose_spec (exists_dIdempotent_of_mem_edgeSet hTle ed.2)).2

@[simp] theorem treeEdgesEquivEdgeSet_apply {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀)
    (e : treeEdges T) :
    (treeEdgesEquivEdgeSet hTle e).1 = s(Sum.inl e.1.rVertex, Sum.inr e.1.lVertex) := rfl

/-- If $S$ is idempotent-generated, then `grahamHoughtonGraph S e₀` admits a spanning tree. -/
theorem exists_spanningTree_grahamHoughtonGraph
    (hGen : Subsemigroup.closure
      (Set.range (IdempotentPoset.val : IdempotentPoset S → S)) = ⊤)
    (e₀ : IdempotentPoset S) :
    ∃ T : SimpleGraph (GHVertex e₀), T ≤ grahamHoughtonGraph S e₀ ∧ T.IsTree := by
  have hGen' : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤ := by
    have hr : Set.range (IdempotentPoset.val : IdempotentPoset S → S) =
        {e : S | IsIdempotentElem e} := Set.ext fun x ↦
      ⟨fun ⟨e, he⟩ ↦ he ▸ e.isIdempotent, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rwa [hr] at hGen
  exact (grahamHoughtonGraph_connected e₀ hGen').exists_isTree_le

/-- If $S$ is a projection-generated regular $*$-semigroup, then `grahamHoughtonGraph S e₀` admits
a spanning tree `T` containing `DProj e₀`. -/
theorem exists_spanningTree_grahamHoughtonGraph_superset_dProj
    {S : Type*} [RegularStarSemigroup S]
    (hGen : Subsemigroup.closure (RegularStarSemigroup.projections S) = ⊤)
    (e₀ : IdempotentPoset S) :
    ∃ T : SimpleGraph (GHVertex e₀),
      T ≤ grahamHoughtonGraph S e₀ ∧ T.IsTree ∧ DProj e₀ ⊆ treeEdges T := by
  have hGenI : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤ := by
    rw [← subsemigroupClosure_projections_eq_idempotents, hGen]
  have hConn := grahamHoughtonGraph_connected e₀ hGenI
  let H : SimpleGraph (GHVertex e₀) :=
    SimpleGraph.fromEdgeSet
      {ed | ∃ p ∈ DProj e₀, ed = s(Sum.inl p.rVertex, Sum.inr p.lVertex)}
  have hH_le : H ≤ grahamHoughtonGraph S e₀ := by
    intro u v huv; rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv with ⟨⟨p, _, hp_eq⟩, _⟩
    have hadj : (grahamHoughtonGraph S e₀).Adj (Sum.inl p.rVertex) (Sum.inr p.lVertex) :=
      (grahamHoughtonGraph_adj_inl_inr e₀ ⟨p.val.val, p.greenD⟩ ⟨p.val.val, p.greenD⟩).mpr
        ⟨p.val.val, p.val.isIdempotent, GreenR.refl _, GreenL.refl _⟩
    rcases Sym2.eq_iff.mp hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj.symm
    · exact hadj
  have hH_deg1 : ∀ u v w : GHVertex e₀, H.Adj u v → H.Adj u w → v = w := by
    intro u v w huv huw; rw [SimpleGraph.fromEdgeSet_adj] at huv huw
    rcases huv with ⟨⟨p, hp, hp_eq⟩, _⟩; rcases huw with ⟨⟨q, hq, hq_eq⟩, _⟩
    rcases Sym2.eq_iff.mp hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hq_eq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [eq_of_mem_dProj_of_rVertex_eq hp hq (Sum.inl.inj h1)]
    · exact False.elim (Sum.inl_ne_inr h1)
    · exact False.elim (Sum.inr_ne_inl h1)
    · rw [eq_of_mem_dProj_of_lVertex_eq hp hq (Sum.inr.inj h1)]
  have hH_acyc : H.IsAcyclic := by
    intro v c hc; have hlen := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ x _ hux p =>
      cases p with
      | nil => simp at hlen
      | @cons _ z _ hxz _ =>
        have hne : v ≠ z := by
          have hed := hc.isTrail.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hed
          rintro rfl; exact hed.1 (by simp [Sym2.eq_swap])
        exact hne (hH_deg1 x v z hux.symm hxz)
  obtain ⟨T, hHT, hTle, hT⟩ := hConn.exists_isTree_le_of_le_of_isAcyclic hH_le hH_acyc
  exact ⟨T, hTle, hT, fun p hp ↦ hHT ((SimpleGraph.fromEdgeSet_adj ..).mpr
    ⟨⟨p, hp, rfl⟩, Sum.inl_ne_inr⟩)⟩

end ProjectionsAndTreeEdges

end DIdempotentAndTree

/-! ### 2. Singular-Square Group Presentations (`def:singular-square-pres`) -/

section SingularSquarePres

/-- Generator-killing group relators $\mathcal{R}_1(F) = \{a_e \mid e \in F\}$. -/
def oneRels {α : Type*} (F : Set α) : Set (FreeGroup α) := {r | ∃ e ∈ F, r = FreeGroup.of e}

lemma oneRels_def {α : Type*} (F : Set α) :
    oneRels F = {r | ∃ e ∈ F, r = FreeGroup.of e} := rfl

@[simp, grind =] theorem mem_oneRels_iff {α : Type*} {F : Set α} {r : FreeGroup α} :
    r ∈ oneRels F ↔ ∃ e ∈ F, r = FreeGroup.of e := Iff.rfl

/-- Singular-square group relators $(a_e^{-1} a_f)(a_g^{-1} a_h)^{-1}$ for all singular squares
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ in $E(S) \cap D_{e_0}$. -/
def sqRels {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) :
    Set (FreeGroup (DIdempotent e₀)) :=
  {r | ∃ e f g h : DIdempotent e₀,
    IsSingularSquare e.val.val f.val.val g.val.val h.val.val ∧
      r = (FreeGroup.of e)⁻¹ * FreeGroup.of f * ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹}

lemma sqRels_def {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) :
    sqRels e₀ = {r | ∃ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val ∧
        r = (FreeGroup.of e)⁻¹ * FreeGroup.of f *
          ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹} := rfl

@[simp, grind =] theorem mem_sqRels_iff {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
    {r : FreeGroup (DIdempotent e₀)} :
    r ∈ sqRels e₀ ↔ ∃ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val ∧
        r = (FreeGroup.of e)⁻¹ * FreeGroup.of f *
          ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹ := Iff.rfl

/-- The singular-square presentation group
$\mathcal{P}_D(F) = \langle A \mid \mathcal{R}_1(F),\; \mathcal{R}_{\mathrm{Sq}}(D) \rangle$. -/
def SingularSquareGroup (S : Type*) [Semigroup S] (e₀ : IdempotentPoset S)
    (F : Set (DIdempotent e₀)) : Type _ :=
  PresentedGroup (oneRels F ∪ sqRels e₀)

lemma singularSquareGroup_def {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S)
    (F : Set (DIdempotent e₀)) :
    SingularSquareGroup S e₀ F = PresentedGroup (oneRels F ∪ sqRels e₀) := rfl

/-- Group instance on `Semigroup.SingularSquareGroup S e₀ F`. -/
instance instGroupSingularSquareGroup {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S)
    (F : Set (DIdempotent e₀)) : Group (SingularSquareGroup S e₀ F) :=
  inferInstanceAs <| Group (PresentedGroup (oneRels F ∪ sqRels e₀))

namespace SingularSquareGroup

variable {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S} {F : Set (DIdempotent e₀)}

/-- Canonical generator $a_e$ in `SingularSquareGroup S e₀ F`. -/
def ofGen (e : DIdempotent e₀) : SingularSquareGroup S e₀ F := PresentedGroup.of e

lemma ofGen_def (e : DIdempotent e₀) :
    (ofGen e : SingularSquareGroup S e₀ F) = PresentedGroup.of e := rfl

/-- Extensionality for group homomorphisms out of `SingularSquareGroup S e₀ F`. -/
@[ext] theorem ext {G : Type*} [Group G] {φ ψ : SingularSquareGroup S e₀ F →* G}
    (h : ∀ e : DIdempotent e₀, φ (ofGen e) = ψ (ofGen e)) : φ = ψ :=
  PresentedGroup.ext h

/-- Universal property of `SingularSquareGroup S e₀ F`. -/
def lift {G : Type*} [Group G] (φ : DIdempotent e₀ → G) (h1 : ∀ e ∈ F, φ e = 1)
    (hsq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (φ e)⁻¹ * φ f = (φ g)⁻¹ * φ h) :
    SingularSquareGroup S e₀ F →* G :=
  PresentedGroup.toGroup (f := φ) fun r hr ↦ by
    rcases hr with hr1 | hrsq
    · obtain ⟨e, he, rfl⟩ := mem_oneRels_iff.mp hr1
      simpa only [FreeGroup.lift_apply_of] using h1 e he
    · obtain ⟨e, f, g, h, hsq', rfl⟩ := mem_sqRels_iff.mp hrsq
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hsq e f g h hsq'

@[simp, grind =] theorem lift_ofGen {G : Type*} [Group G] (φ : DIdempotent e₀ → G)
    (h1 : ∀ e ∈ F, φ e = 1)
    (hsq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (φ e)⁻¹ * φ f = (φ g)⁻¹ * φ h) (e : DIdempotent e₀) :
    lift φ h1 hsq (ofGen e) = φ e :=
  PresentedGroup.toGroup.of _

/-- Every generator in `F` vanishes in `SingularSquareGroup S e₀ F`. -/
@[simp] theorem ofGen_eq_one_of_mem {e : DIdempotent e₀} (he : e ∈ F) :
    (ofGen e : SingularSquareGroup S e₀ F) = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨e, he, rfl⟩)

/-- Every singular square in $D_{e_0}$ gives $a_e^{-1} a_f = a_g^{-1} a_h$ in
`SingularSquareGroup S e₀ F`. -/
theorem inv_mul_eq_of_isSingularSquare {e f g h : DIdempotent e₀}
    (hsq : IsSingularSquare e.val.val f.val.val g.val.val h.val.val) :
    (ofGen e : SingularSquareGroup S e₀ F)⁻¹ * ofGen f = (ofGen g)⁻¹ * ofGen h :=
  mul_inv_eq_one.mp <| PresentedGroup.one_of_mem (Or.inr ⟨e, f, g, h, hsq, rfl⟩)

/-- Free-group collapse: if every singular square in $D_{e_0}$ is degenerate, then
`SingularSquareGroup S e₀ F` is isomorphic to `FreeGroup {e : DIdempotent e₀ // e ∉ F}`. -/
noncomputable def mulEquivFreeGroupOfNoNondeg
    (hNoSq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (e = f ∧ g = h) ∨ (e = g ∧ f = h)) :
    SingularSquareGroup S e₀ F ≃* FreeGroup {e : DIdempotent e₀ // e ∉ F} := by
  classical
  let fwd : SingularSquareGroup S e₀ F →* FreeGroup {e : DIdempotent e₀ // e ∉ F} :=
    lift (fun e ↦ if he : e ∈ F then 1 else FreeGroup.of ⟨e, he⟩)
      (fun e he ↦ by split_ifs; rfl)
      (fun e f g h hsq ↦ by
        rcases hNoSq e f g h hsq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [inv_mul_cancel]
        · rfl)
  let bwd : FreeGroup {e : DIdempotent e₀ // e ∉ F} →* SingularSquareGroup S e₀ F :=
    FreeGroup.lift fun e ↦ ofGen e.1
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · ext e; change bwd (fwd (ofGen e)) = ofGen e; dsimp [fwd]; rw [lift_ofGen]
    split_ifs with he
    · rw [map_one, ofGen_eq_one_of_mem he]
    · exact FreeGroup.lift_apply_of
  · ext ⟨e, he⟩; change fwd (bwd (FreeGroup.of ⟨e, he⟩)) = FreeGroup.of ⟨e, he⟩
    dsimp [bwd, fwd]; rw [FreeGroup.lift_apply_of, lift_ofGen]
    split_ifs with hmem
    · exact False.elim (he hmem)
    · rfl

@[simp] theorem mulEquivFreeGroupOfNoNondeg_symm_of
    (hNoSq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (e = f ∧ g = h) ∨ (e = g ∧ f = h)) (e : {e : DIdempotent e₀ // e ∉ F}) :
    (mulEquivFreeGroupOfNoNondeg hNoSq).symm (FreeGroup.of e) = ofGen e.1 := rfl

end SingularSquareGroup

/-- Conjugation relators $a_{e e^*}^{-1} a_e (a_{e^*}^{-1} a_{e^* e})^{-1}$ for `PG(P)`. -/
def pgConjRels {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    Set (FreeGroup (DIdempotent e₀)) :=
  {r | ∃ e : DIdempotent e₀,
    r = (FreeGroup.of e.mulStar)⁻¹ * FreeGroup.of e *
      ((FreeGroup.of e.starIdem)⁻¹ * FreeGroup.of e.starMul)⁻¹}

lemma pgConjRels_def {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    pgConjRels e₀ = {r | ∃ e : DIdempotent e₀,
      r = (FreeGroup.of e.mulStar)⁻¹ * FreeGroup.of e *
        ((FreeGroup.of e.starIdem)⁻¹ * FreeGroup.of e.starMul)⁻¹} := rfl

@[simp, grind =] theorem mem_pgConjRels_iff {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} {r : FreeGroup (DIdempotent e₀)} :
    r ∈ pgConjRels e₀ ↔ ∃ e : DIdempotent e₀,
      r = (FreeGroup.of e.mulStar)⁻¹ * FreeGroup.of e *
        ((FreeGroup.of e.starIdem)⁻¹ * FreeGroup.of e.starMul)⁻¹ := Iff.rfl

/-- Inversion relators $\mathcal{R}_{\mathrm{inv}}(D) = \{a_e a_{e^*} \mid e \in E_D\}$ for
`PG(P)`. -/
def invRels {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    Set (FreeGroup (DIdempotent e₀)) :=
  {r | ∃ e : DIdempotent e₀, r = FreeGroup.of e * FreeGroup.of e.starIdem}

lemma invRels_def {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S) :
    invRels e₀ =
      {r | ∃ e : DIdempotent e₀, r = FreeGroup.of e * FreeGroup.of e.starIdem} := rfl

@[simp, grind =] theorem mem_invRels_iff {S : Type*} [RegularStarSemigroup S]
    {e₀ : IdempotentPoset S} {r : FreeGroup (DIdempotent e₀)} :
    r ∈ invRels e₀ ↔ ∃ e : DIdempotent e₀,
      r = FreeGroup.of e * FreeGroup.of e.starIdem := Iff.rfl

end SingularSquarePres

end Semigroup
