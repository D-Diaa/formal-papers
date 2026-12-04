module

public import PaperLib.CategoryTheory.RegularCategory.RelationEnvelope.TraceForm

/-!
# Goursat Decomposition and Subquotient Parametrization of Linear Relations

This module establishes Goursat's decomposition for linear relations `P : Submodule F (U × V)` over
a division ring or field, proving the rank-nullity identities relating `P`, `leftDom P`,
`leftKer P`, `rightDom P`, and `rightKer P`, composition monotonicity of `goursatRank`, the
bijection `goursatEquiv` onto subquotient pairs equipped with quotient linear equivalences, the
`GL_m(Fq)`-equivariant parametrization `rankMaxRelEquiv` of maximal-rank relations out of
`Fin m → Fq`, and (over a finite field `Fq`) the exact cardinality formula
`Nat.card (Submodule Fq (W × W)) = ∑ m : Fin (finrank Fq W + 1), |S_m(W)|^2 * |GL_m(Fq)|`.

## Main definitions

- `PaperLib.CategoryTheory.RelationEnvelope.leftDom`,
  `PaperLib.CategoryTheory.RelationEnvelope.leftKer`,
  `PaperLib.CategoryTheory.RelationEnvelope.rightDom`,
  `PaperLib.CategoryTheory.RelationEnvelope.rightKer`,
  `PaperLib.CategoryTheory.RelationEnvelope.relImage`,
  `PaperLib.CategoryTheory.RelationEnvelope.goursatRank`:
  domains, kernels, relational image, and Goursat rank of a linear relation.
- `PaperLib.CategoryTheory.RelationEnvelope.Subquotient`:
  structure of submodule pairs `(kerSub, domSub)` with `kerSub ≤ domSub` and
  `finrank F domSub - finrank F kerSub = m` (representing `m`-dimensional subquotients when `U` is
  finite-dimensional).

## Main results

- `PaperLib.CategoryTheory.RelationEnvelope.finrank_eq_leftDom_add_rightKer`,
  `PaperLib.CategoryTheory.RelationEnvelope.finrank_eq_rightDom_add_leftKer`,
  `PaperLib.CategoryTheory.RelationEnvelope.goursatRank_eq_right`,
  `PaperLib.CategoryTheory.RelationEnvelope.goursatRank_relComp_le_left`,
  `PaperLib.CategoryTheory.RelationEnvelope.goursatRank_relComp_le_right`,
  `PaperLib.CategoryTheory.RelationEnvelope.eq_graph_linearEquiv_of_ker_bot_dom_top`:
  dimension identities, Goursat rank monotonicity, and invertible graph characterization.
- `PaperLib.CategoryTheory.RelationEnvelope.goursatEquiv`,
  `PaperLib.CategoryTheory.RelationEnvelope.rankMaxRelEquiv`,
  `PaperLib.CategoryTheory.RelationEnvelope.card_submodule_prod_self_eq`:
  Goursat bijection, `GL_m(Fq)`-equivariant top-rank parametrization, and subspace cardinality sum.

## References

- F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

open scoped BigOperators

namespace PaperLib.CategoryTheory.RelationEnvelope

section BasicProjections

variable {R U V W : Type*} [Semiring R]
  [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Left domain `{u ∈ U | ∃ v ∈ V, (u, v) ∈ P}` of a linear relation `P : Submodule R (U × V)`. -/
@[expose]
def leftDom (P : Submodule R (U × V)) : Submodule R U :=
  P.map (LinearMap.fst R U V)

@[simp, grind =]
theorem mem_leftDom {P : Submodule R (U × V)} {u : U} :
    u ∈ leftDom P ↔ ∃ v : V, (u, v) ∈ P := by
  simp only [leftDom, Submodule.mem_map, LinearMap.fst_apply, Prod.exists]
  exact ⟨fun ⟨_u', v, hp, hu⟩ ↦ ⟨v, hu ▸ hp⟩, fun ⟨v, hp⟩ ↦ ⟨u, v, hp, rfl⟩⟩

/-- Left kernel `{u ∈ U | (u, 0) ∈ P}` of a linear relation `P : Submodule R (U × V)`. -/
@[expose]
def leftKer (P : Submodule R (U × V)) : Submodule R U :=
  P.comap (LinearMap.inl R U V)

@[simp, grind =]
theorem mem_leftKer {P : Submodule R (U × V)} {u : U} :
    u ∈ leftKer P ↔ (u, (0 : V)) ∈ P :=
  Iff.rfl

/-- Right domain `{v ∈ V | ∃ u ∈ U, (u, v) ∈ P}` of a linear relation `P : Submodule R (U × V)`. -/
@[expose]
def rightDom (P : Submodule R (U × V)) : Submodule R V :=
  P.map (LinearMap.snd R U V)

@[simp, grind =]
theorem mem_rightDom {P : Submodule R (U × V)} {v : V} :
    v ∈ rightDom P ↔ ∃ u : U, (u, v) ∈ P := by
  simp only [rightDom, Submodule.mem_map, LinearMap.snd_apply, Prod.exists]
  exact ⟨fun ⟨u, _v', hp, hv⟩ ↦ ⟨u, hv ▸ hp⟩, fun ⟨u, hp⟩ ↦ ⟨u, v, hp, rfl⟩⟩

/-- Right kernel `{v ∈ V | (0, v) ∈ P}` of a linear relation `P : Submodule R (U × V)`. -/
@[expose]
def rightKer (P : Submodule R (U × V)) : Submodule R V :=
  P.comap (LinearMap.inr R U V)

@[simp, grind =]
theorem mem_rightKer {P : Submodule R (U × V)} {v : V} :
    v ∈ rightKer P ↔ ((0 : U), v) ∈ P :=
  Iff.rfl

/-- Relational image `{v ∈ V | ∃ u ∈ X, (u, v) ∈ P}` of a submodule `X : Submodule R U` under
`P : Submodule R (U × V)`. -/
@[expose]
def relImage (P : Submodule R (U × V)) (X : Submodule R U) : Submodule R V :=
  (P ⊓ X.comap (LinearMap.fst R U V)).map (LinearMap.snd R U V)

@[simp, grind =]
theorem mem_relImage {P : Submodule R (U × V)} {X : Submodule R U} {v : V} :
    v ∈ relImage P X ↔ ∃ u ∈ X, (u, v) ∈ P := by
  simp only [relImage, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.exists]
  exact ⟨fun ⟨u, _v', ⟨hp, hx⟩, hv⟩ ↦ ⟨u, hx, hv ▸ hp⟩,
    fun ⟨u, hx, hp⟩ ↦ ⟨u, v, ⟨hp, hx⟩, rfl⟩⟩

@[simp]
theorem relImage_bot (P : Submodule R (U × V)) : relImage P ⊥ = rightKer P := by
  ext v
  simp

@[simp]
theorem relImage_top (P : Submodule R (U × V)) : relImage P ⊤ = rightDom P := by
  ext v
  simp

theorem relImage_mono {P : Submodule R (U × V)} {X Y : Submodule R U} (h : X ≤ Y) :
    relImage P X ≤ relImage P Y := by
  intro v hv
  rcases mem_relImage.mp hv with ⟨u, hu, hp⟩
  exact mem_relImage.mpr ⟨u, h hu, hp⟩

theorem relKernel_eq_rightKer_inf_leftKer (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    PaperLib.Submodule.relKernel P Q = rightKer P ⊓ leftKer Q :=
  rfl

/-- The left kernel of any linear relation is contained in its left domain. -/
theorem leftKer_le_leftDom (P : Submodule R (U × V)) : leftKer P ≤ leftDom P :=
  fun _ hu ↦ mem_leftDom.mpr ⟨0, hu⟩

/-- The right kernel of any linear relation is contained in its right domain. -/
theorem rightKer_le_rightDom (P : Submodule R (U × V)) : rightKer P ≤ rightDom P :=
  fun _ hv ↦ mem_rightDom.mpr ⟨0, hv⟩

theorem leftDom_relComp_le (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    leftDom (P.relComp Q) ≤ leftDom P := by
  intro u hu
  rcases mem_leftDom.mp hu with ⟨w, huw⟩
  rcases Submodule.mem_relComp.mp huw with ⟨v, hp, _⟩
  exact mem_leftDom.mpr ⟨v, hp⟩

theorem rightDom_relComp_le (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    rightDom (P.relComp Q) ≤ rightDom Q := by
  intro w hw
  rcases mem_rightDom.mp hw with ⟨u, huw⟩
  rcases Submodule.mem_relComp.mp huw with ⟨v, _, hq⟩
  exact mem_rightDom.mpr ⟨v, hq⟩

theorem leftKer_le_leftKer_relComp (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    leftKer P ≤ leftKer (P.relComp Q) :=
  fun _ hu ↦ Submodule.mem_relComp.mpr ⟨0, hu, zero_mem Q⟩

theorem rightKer_le_rightKer_relComp (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    rightKer Q ≤ rightKer (P.relComp Q) :=
  fun _ hw ↦ Submodule.mem_relComp.mpr ⟨0, zero_mem P, hw⟩

end BasicProjections

/-- A submodule pair `(kerSub, domSub)` (`kerSub ≤ domSub ≤ U`) of a module `U` over a division
ring `F` satisfying `Module.finrank F domSub - Module.finrank F kerSub = m`.
When `U` is finite-dimensional, this represents an `m`-dimensional subquotient
(see `Subquotient.finrank_quot`). -/
@[ext]
structure Subquotient (F U : Type*) [DivisionRing F] [AddCommGroup U] [Module F U] (m : ℕ) where
  /-- Lower kernel subspace `C₀ ≤ U`. -/
  kerSub : Submodule F U
  /-- Upper domain subspace `C₁ ≤ U`. -/
  domSub : Submodule F U
  /-- Inclusion `C₀ ≤ C₁`. -/
  ker_le_dom : kerSub ≤ domSub
  /-- Subquotient dimension condition `finrank F C₁ - finrank F C₀ = m`. -/
  finrank_sub : Module.finrank F domSub - Module.finrank F kerSub = m

private theorem submodule_eq_bot_of_finrank_zero {F U : Type*} [DivisionRing F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {S : Submodule F U}
    (h0 : Module.finrank F S = 0) :
    S = ⊥ := by
  rw [eq_bot_iff]
  intro x hxS
  by_cases hx : x = 0
  · exact (Submodule.mem_bot F).mpr hx
  · exfalso
    have h1 : Module.finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton hx
    have hxs : Submodule.span F {x} ≤ S := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hxS
    have hle : Module.finrank F (Submodule.span F {x}) ≤ Module.finrank F S :=
      Submodule.finrank_mono hxs
    omega

section DivisionRingRank

variable {F U V W : Type*} [DivisionRing F]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- Goursat rank `finrank F (leftDom P) - finrank F (leftKer P)` of a linear relation
`P : Submodule F (U × V)`. -/
@[expose]
noncomputable def goursatRank (P : Submodule F (U × V)) : ℕ :=
  Module.finrank F (leftDom P) - Module.finrank F (leftKer P)

/-- Rank–nullity on the first projection out of `P : Submodule F (U × V)`:
`finrank F P = finrank F (leftDom P) + finrank F (rightKer P)`. -/
theorem finrank_eq_leftDom_add_rightKer (P : Submodule F (U × V)) :
    Module.finrank F P = Module.finrank F (leftDom P) + Module.finrank F (rightKer P) := by
  let π₁ : P →ₗ[F] U := (LinearMap.fst F U V).comp P.subtype
  have hran : LinearMap.range π₁ = leftDom P := by
    ext u
    simp [π₁, mem_leftDom]
  let eKer : LinearMap.ker π₁ ≃ₗ[F] rightKer P :=
    { toFun := fun ⟨⟨⟨u, v⟩, hP⟩, hu⟩ ↦ ⟨v, by
        have hu0 : u = 0 := hu
        subst hu0
        exact hP⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨⟨(0, v), hv⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, v⟩, _⟩, hu⟩ ↦ by
        have hu0 : u = 0 := hu
        subst hu0
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := LinearMap.finrank_range_add_finrank_ker π₁
  rw [hran, eKer.finrank_eq] at h
  exact h.symm

/-- Rank–nullity on the second projection out of `P : Submodule F (U × V)`:
`finrank F P = finrank F (rightDom P) + finrank F (leftKer P)`. -/
theorem finrank_eq_rightDom_add_leftKer (P : Submodule F (U × V)) :
    Module.finrank F P = Module.finrank F (rightDom P) + Module.finrank F (leftKer P) := by
  let π₂ : P →ₗ[F] V := (LinearMap.snd F U V).comp P.subtype
  have hran : LinearMap.range π₂ = rightDom P := by
    ext v
    simp [π₂, mem_rightDom]
  let eKer : LinearMap.ker π₂ ≃ₗ[F] leftKer P :=
    { toFun := fun ⟨⟨⟨u, v⟩, hP⟩, hv⟩ ↦ ⟨u, by
        have hv0 : v = 0 := hv
        subst hv0
        exact hP⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨⟨(u, 0), hu⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, v⟩, _⟩, hv⟩ ↦ by
        have hv0 : v = 0 := hv
        subst hv0
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := LinearMap.finrank_range_add_finrank_ker π₂
  rw [hran, eKer.finrank_eq] at h
  exact h.symm

/-- Symmetry of Goursat rank between left and right projections:
`goursatRank P = finrank F (rightDom P) - finrank F (rightKer P)`. -/
theorem goursatRank_eq_right (P : Submodule F (U × V)) :
    goursatRank P = Module.finrank F (rightDom P) - Module.finrank F (rightKer P) := by
  have h₁ := finrank_eq_leftDom_add_rightKer P
  have h₂ := finrank_eq_rightDom_add_leftKer P
  have hle₁ := Submodule.finrank_mono (leftKer_le_leftDom P)
  have hle₂ := Submodule.finrank_mono (rightKer_le_rightDom P)
  rw [goursatRank]
  omega

omit [FiniteDimensional F V] in
theorem goursatRank_le_left (P : Submodule F (U × V)) :
    goursatRank P ≤ Module.finrank F U := by
  have h := Submodule.finrank_le (leftDom P)
  rw [goursatRank]
  omega

theorem goursatRank_le_right (P : Submodule F (U × V)) :
    goursatRank P ≤ Module.finrank F V := by
  have h := Submodule.finrank_le (rightDom P)
  rw [goursatRank_eq_right]
  omega

omit [FiniteDimensional F V] [FiniteDimensional F W] in
/-- Goursat rank does not increase on the left under relational composition. -/
theorem goursatRank_relComp_le_left (P : Submodule F (U × V)) (Q : Submodule F (V × W)) :
    goursatRank (P.relComp Q) ≤ goursatRank P := by
  have hD := Submodule.finrank_mono (leftDom_relComp_le P Q)
  have hK := Submodule.finrank_mono (leftKer_le_leftKer_relComp P Q)
  have hle := Submodule.finrank_mono (leftKer_le_leftDom P)
  rw [goursatRank, goursatRank]
  omega

/-- Goursat rank does not increase on the right under relational composition. -/
theorem goursatRank_relComp_le_right (P : Submodule F (U × V)) (Q : Submodule F (V × W)) :
    goursatRank (P.relComp Q) ≤ goursatRank Q := by
  have hD := Submodule.finrank_mono (rightDom_relComp_le P Q)
  have hK := Submodule.finrank_mono (rightKer_le_rightKer_relComp P Q)
  have hle := Submodule.finrank_mono (rightKer_le_rightDom Q)
  rw [goursatRank_eq_right, goursatRank_eq_right]
  omega

/-- Any relation `R : Submodule F (W × W)` on a finite-dimensional space `W` satisfying
`rightKer R = ⊥` and `rightDom R = ⊤` is uniquely the graph of a linear equivalence `W ≃ₗ[F] W`. -/
theorem eq_graph_linearEquiv_of_ker_bot_dom_top
    {R : Submodule F (W × W)} (hKer : rightKer R = ⊥) (hDom : rightDom R = ⊤) :
    ∃! g : W ≃ₗ[F] W, R = g.toLinearMap.graph := by
  have h₁ := finrank_eq_leftDom_add_rightKer R
  have h₂ := finrank_eq_rightDom_add_leftKer R
  rw [hKer, finrank_bot, add_zero] at h₁
  rw [hDom, finrank_top] at h₂
  have hle : Module.finrank F (leftDom R) ≤ Module.finrank F W := Submodule.finrank_le (leftDom R)
  have hKer₁_dim : Module.finrank F (leftKer R) = 0 := by omega
  have hDom₁_dim : Module.finrank F (leftDom R) = Module.finrank F W := by omega
  have hKer₁ : leftKer R = ⊥ := submodule_eq_bot_of_finrank_zero hKer₁_dim
  have hDom₁ : leftDom R = ⊤ := Submodule.eq_top_of_finrank_eq hDom₁_dim
  let π₁ : R →ₗ[F] W := (LinearMap.fst F W W).comp R.subtype
  let π₂ : R →ₗ[F] W := (LinearMap.snd F W W).comp R.subtype
  have hbij₁ : Function.Bijective π₁ := by
    refine ⟨fun ⟨⟨u₁, w₁⟩, h₁⟩ ⟨⟨u₂, w₂⟩, h₂⟩ heq ↦ ?_, fun u ↦ ?_⟩
    · have hu : u₁ = u₂ := heq
      subst hu
      have hdiff : (0, w₁ - w₂) ∈ R := by simpa using R.sub_mem h₁ h₂
      have hw : w₁ - w₂ ∈ rightKer R := hdiff
      rw [hKer] at hw
      have hw_eq : w₁ = w₂ := sub_eq_zero.mp ((Submodule.mem_bot F).mp hw)
      subst hw_eq
      rfl
    · have hu : u ∈ leftDom R := hDom₁ ▸ Submodule.mem_top
      rcases mem_leftDom.mp hu with ⟨w, hw⟩
      exact ⟨⟨(u, w), hw⟩, rfl⟩
  have hbij₂ : Function.Bijective π₂ := by
    refine ⟨fun ⟨⟨u₁, w₁⟩, h₁⟩ ⟨⟨u₂, w₂⟩, h₂⟩ heq ↦ ?_, fun w ↦ ?_⟩
    · have hw : w₁ = w₂ := heq
      subst hw
      have hdiff : (u₁ - u₂, 0) ∈ R := by simpa using R.sub_mem h₁ h₂
      have hu : u₁ - u₂ ∈ leftKer R := hdiff
      rw [hKer₁] at hu
      have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((Submodule.mem_bot F).mp hu)
      subst hu_eq
      rfl
    · have hw : w ∈ rightDom R := hDom ▸ Submodule.mem_top
      rcases mem_rightDom.mp hw with ⟨u, hu⟩
      exact ⟨⟨(u, w), hu⟩, rfl⟩
  let e₁ : R ≃ₗ[F] W := LinearEquiv.ofBijective π₁ hbij₁
  let e₂ : R ≃ₗ[F] W := LinearEquiv.ofBijective π₂ hbij₂
  let g : W ≃ₗ[F] W := e₁.symm.trans e₂
  refine ⟨g, ?_, fun g' hg' ↦ ?_⟩
  · ext ⟨u, w⟩
    simp only [LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hR
      have he₁ : e₁ ⟨(u, w), hR⟩ = u := rfl
      have he₂ : e₂ ⟨(u, w), hR⟩ = w := rfl
      change w = e₂ (e₁.symm u)
      rw [← he₁, e₁.symm_apply_apply, he₂]
    · rintro rfl
      let r : R := e₁.symm u
      have hr₁ : (r : W × W).1 = u := e₁.apply_symm_apply u
      have hr₂ : (r : W × W).2 = g u := rfl
      have hr_eq : (r : W × W) = (u, g u) := Prod.ext hr₁ hr₂
      exact hr_eq ▸ r.2
  · ext u
    have hmem : (u, g' u) ∈ R := by rw [hg']; simp
    have hmem' : (u, g u) ∈ R := by
      let r : R := e₁.symm u
      have hr_eq : (r : W × W) = (u, g u) := Prod.ext (e₁.apply_symm_apply u) rfl
      exact hr_eq ▸ r.2
    have hdiff : (0, g' u - g u) ∈ R := by simpa using R.sub_mem hmem hmem'
    have hw : g' u - g u ∈ rightKer R := hdiff
    rw [hKer] at hw
    exact sub_eq_zero.mp ((Submodule.mem_bot F).mp hw)

namespace Subquotient

/-- Underlying quotient `F`-module `domSub ⧸ (kerSub.comap domSub.subtype)` of a subquotient `S`. -/
abbrev quot {m : ℕ} (S : Subquotient F U m) : Type _ :=
  S.domSub ⧸ S.kerSub.comap S.domSub.subtype

@[simp]
theorem finrank_quot {m : ℕ} (S : Subquotient F U m) :
    Module.finrank F S.quot = m := by
  have h := Submodule.finrank_quotient_add_finrank (S.kerSub.comap S.domSub.subtype)
  let e : S.kerSub.comap S.domSub.subtype ≃ₗ[F] S.kerSub :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, S.ker_le_dom y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change Module.finrank F (S.domSub ⧸ S.kerSub.comap S.domSub.subtype) = m
  rw [e.finrank_eq] at h
  have hsub := S.finrank_sub
  omega

noncomputable instance instFintype [Finite F] {m : ℕ} : Fintype (Subquotient F U m) := by
  have : Finite U := Module.finite_of_finite F
  have : Finite (Submodule F U) := finite_submodule F U
  let toPair : Subquotient F U m → Submodule F U × Submodule F U :=
    fun S ↦ (S.kerSub, S.domSub)
  have hinj : Function.Injective toPair := fun S₁ S₂ h ↦ by
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    exact Subquotient.ext h₁ h₂
  have : Finite (Subquotient F U m) := Finite.of_injective toPair hinj
  exact Fintype.ofFinite (Subquotient F U m)

noncomputable instance instDecidableEq {m : ℕ} : DecidableEq (Subquotient F U m) :=
  Classical.decEq _

end Subquotient

/-- Reconstruct a linear relation `P : Submodule F (U × V)` of Goursat rank `m` from subquotients
`S₁ : Subquotient F U m`, `S₂ : Subquotient F V m`, and a linear isomorphism
`φ : S₁.quot ≃ₗ[F] S₂.quot`. -/
def ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) : Submodule F (U × V) where
  carrier := { x : U × V | ∃ (hu : x.1 ∈ S₁.domSub) (hv : x.2 ∈ S₂.domSub),
    φ (Submodule.Quotient.mk ⟨x.1, hu⟩) = Submodule.Quotient.mk ⟨x.2, hv⟩ }
  zero_mem' := ⟨zero_mem _, zero_mem _, by
    change φ (Submodule.Quotient.mk 0) = Submodule.Quotient.mk 0
    simp⟩
  add_mem' := by
    rintro a b ⟨hu₁, hv₁, h₁⟩ ⟨hu₂, hv₂, h₂⟩
    refine ⟨add_mem hu₁ hu₂, add_mem hv₁ hv₂, ?_⟩
    change φ (Submodule.Quotient.mk (⟨a.1, hu₁⟩ + ⟨b.1, hu₂⟩)) =
      Submodule.Quotient.mk (⟨a.2, hv₁⟩ + ⟨b.2, hv₂⟩)
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, map_add, h₁, h₂]
  smul_mem' := by
    rintro c a ⟨hu, hv, h⟩
    refine ⟨S₁.domSub.smul_mem c hu, S₂.domSub.smul_mem c hv, ?_⟩
    change φ (Submodule.Quotient.mk (c • ⟨a.1, hu⟩)) = Submodule.Quotient.mk (c • ⟨a.2, hv⟩)
    rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, map_smul, h]

omit [FiniteDimensional F U] [FiniteDimensional F V] in
theorem mem_ofGoursatTriple {m : ℕ} {S₁ : Subquotient F U m} {S₂ : Subquotient F V m}
    {φ : S₁.quot ≃ₗ[F] S₂.quot} {x : U × V} :
    x ∈ ofGoursatTriple S₁ S₂ φ ↔
      ∃ (hu : x.1 ∈ S₁.domSub) (hv : x.2 ∈ S₂.domSub),
        φ (Submodule.Quotient.mk ⟨x.1, hu⟩) = Submodule.Quotient.mk ⟨x.2, hv⟩ :=
  Iff.rfl

omit [FiniteDimensional F U] [FiniteDimensional F V] in
@[simp]
theorem leftDom_ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) :
    leftDom (ofGoursatTriple S₁ S₂ φ) = S₁.domSub := by
  ext u
  simp only [mem_leftDom, mem_ofGoursatTriple]
  constructor
  · rintro ⟨_, hu, _, _⟩
    exact hu
  · intro hu
    obtain ⟨⟨v, hv⟩, hvq⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk ⟨u, hu⟩))
    exact ⟨v, hu, hv, hvq.symm⟩

omit [FiniteDimensional F U] [FiniteDimensional F V] in
@[simp]
theorem leftKer_ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) :
    leftKer (ofGoursatTriple S₁ S₂ φ) = S₁.kerSub := by
  ext u
  simp only [mem_leftKer, mem_ofGoursatTriple]
  constructor
  · rintro ⟨hu, _, hφ⟩
    have hzero : (Submodule.Quotient.mk ⟨0, zero_mem S₂.domSub⟩ : S₂.quot) = 0 := rfl
    rw [hzero] at hφ
    have hmk0 : (Submodule.Quotient.mk ⟨u, hu⟩ : S₁.quot) = 0 :=
      φ.injective (hφ.trans (map_zero φ).symm)
    exact (Submodule.Quotient.mk_eq_zero (S₁.kerSub.comap S₁.domSub.subtype)).mp hmk0
  · intro hu₁
    refine ⟨S₁.ker_le_dom hu₁, zero_mem S₂.domSub, ?_⟩
    have hmk0 : (Submodule.Quotient.mk ⟨u, S₁.ker_le_dom hu₁⟩ : S₁.quot) = 0 :=
      (Submodule.Quotient.mk_eq_zero (S₁.kerSub.comap S₁.domSub.subtype)).mpr hu₁
    rw [hmk0, map_zero]
    rfl

omit [FiniteDimensional F U] [FiniteDimensional F V] in
@[simp]
theorem rightDom_ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) :
    rightDom (ofGoursatTriple S₁ S₂ φ) = S₂.domSub := by
  ext v
  simp only [mem_rightDom, mem_ofGoursatTriple]
  constructor
  · rintro ⟨_, _, hv, _⟩
    exact hv
  · intro hv
    obtain ⟨⟨u, hu⟩, huq⟩ :=
      Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk ⟨v, hv⟩))
    refine ⟨u, hu, hv, ?_⟩
    rw [huq, φ.apply_symm_apply]

omit [FiniteDimensional F U] [FiniteDimensional F V] in
@[simp]
theorem rightKer_ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) :
    rightKer (ofGoursatTriple S₁ S₂ φ) = S₂.kerSub := by
  ext v
  simp only [mem_rightKer, mem_ofGoursatTriple]
  constructor
  · rintro ⟨_, hv, hφ⟩
    have hzero : (Submodule.Quotient.mk ⟨0, zero_mem S₁.domSub⟩ : S₁.quot) = 0 := rfl
    rw [hzero, map_zero] at hφ
    exact (Submodule.Quotient.mk_eq_zero (S₂.kerSub.comap S₂.domSub.subtype)).mp hφ.symm
  · intro hv₁
    refine ⟨zero_mem S₁.domSub, S₂.ker_le_dom hv₁, ?_⟩
    have hmk0 : (Submodule.Quotient.mk ⟨v, S₂.ker_le_dom hv₁⟩ : S₂.quot) = 0 :=
      (Submodule.Quotient.mk_eq_zero (S₂.kerSub.comap S₂.domSub.subtype)).mpr hv₁
    rw [hmk0]
    exact map_zero φ

omit [FiniteDimensional F U] [FiniteDimensional F V] in
@[simp]
theorem goursatRank_ofGoursatTriple {m : ℕ} (S₁ : Subquotient F U m) (S₂ : Subquotient F V m)
    (φ : S₁.quot ≃ₗ[F] S₂.quot) :
    goursatRank (ofGoursatTriple S₁ S₂ φ) = m := by
  rw [goursatRank, leftDom_ofGoursatTriple, leftKer_ofGoursatTriple]
  exact S₁.finrank_sub

/-- Induced quotient linear equivalence `(leftDom P / leftKer P) ≃ₗ[F] (rightDom P / rightKer P)`
attached to a relation `P : Submodule F (U × V)` of Goursat rank `m`. -/
noncomputable def goursatQuotEquiv {m : ℕ} (P : Submodule F (U × V)) (hP : goursatRank P = m) :
    (⟨leftKer P, leftDom P, leftKer_le_leftDom P, hP⟩ : Subquotient F U m).quot ≃ₗ[F]
      (⟨rightKer P, rightDom P, rightKer_le_rightDom P,
        (goursatRank_eq_right P).symm.trans hP⟩ : Subquotient F V m).quot := by
  let S₁ : Subquotient F U m := ⟨leftKer P, leftDom P, leftKer_le_leftDom P, hP⟩
  let S₂ : Subquotient F V m :=
    ⟨rightKer P, rightDom P, rightKer_le_rightDom P, (goursatRank_eq_right P).symm.trans hP⟩
  let f₁ : P →ₗ[F] S₁.domSub :=
    ((LinearMap.fst F U V).comp P.subtype).codRestrict (leftDom P)
      fun x ↦ mem_leftDom.mpr ⟨x.1.2, x.2⟩
  let f₂ : P →ₗ[F] S₂.domSub :=
    ((LinearMap.snd F U V).comp P.subtype).codRestrict (rightDom P)
      fun x ↦ mem_rightDom.mpr ⟨x.1.1, x.2⟩
  let p₁ : P →ₗ[F] S₁.quot := (S₁.kerSub.comap S₁.domSub.subtype).mkQ.comp f₁
  let p₂ : P →ₗ[F] S₂.quot := (S₂.kerSub.comap S₂.domSub.subtype).mkQ.comp f₂
  have hp₁ : Function.Surjective p₁ := by
    intro q
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases mem_leftDom.mp hu with ⟨v, hPuv⟩
    exact ⟨⟨(u, v), hPuv⟩, rfl⟩
  have hp₂ : Function.Surjective p₂ := by
    intro q
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases mem_rightDom.mp hv with ⟨u, hPuv⟩
    exact ⟨⟨(u, v), hPuv⟩, rfl⟩
  have hker : LinearMap.ker p₁ = LinearMap.ker p₂ := by
    ext ⟨⟨u, v⟩, hPuv⟩
    simp only [LinearMap.mem_ker, p₁, p₂, S₁, S₂, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, f₁, f₂, LinearMap.codRestrict_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, mem_leftKer, mem_rightKer]
    constructor
    · intro hu0
      simpa using P.sub_mem hPuv hu0
    · intro hv0
      simpa using P.sub_mem hPuv hv0
  exact (p₁.quotKerEquivOfSurjective hp₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (p₂.quotKerEquivOfSurjective hp₂))

theorem goursatQuotEquiv_mk {m : ℕ} {P : Submodule F (U × V)} (hP : goursatRank P = m)
    {u : U} {v : V} (huv : (u, v) ∈ P) :
    goursatQuotEquiv P hP (Submodule.Quotient.mk ⟨u, mem_leftDom.mpr ⟨v, huv⟩⟩) =
      Submodule.Quotient.mk ⟨v, mem_rightDom.mpr ⟨u, huv⟩⟩ := by
  let S₁ : Subquotient F U m := ⟨leftKer P, leftDom P, leftKer_le_leftDom P, hP⟩
  let S₂ : Subquotient F V m :=
    ⟨rightKer P, rightDom P, rightKer_le_rightDom P, (goursatRank_eq_right P).symm.trans hP⟩
  let f₁ : P →ₗ[F] S₁.domSub :=
    ((LinearMap.fst F U V).comp P.subtype).codRestrict (leftDom P)
      fun x ↦ mem_leftDom.mpr ⟨x.1.2, x.2⟩
  let f₂ : P →ₗ[F] S₂.domSub :=
    ((LinearMap.snd F U V).comp P.subtype).codRestrict (rightDom P)
      fun x ↦ mem_rightDom.mpr ⟨x.1.1, x.2⟩
  let p₁ : P →ₗ[F] S₁.quot := (S₁.kerSub.comap S₁.domSub.subtype).mkQ.comp f₁
  let p₂ : P →ₗ[F] S₂.quot := (S₂.kerSub.comap S₂.domSub.subtype).mkQ.comp f₂
  have hp₁ : Function.Surjective p₁ := by
    intro q
    obtain ⟨⟨u', hu'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases mem_leftDom.mp hu' with ⟨v', hPuv'⟩
    exact ⟨⟨(u', v'), hPuv'⟩, rfl⟩
  have hp₂ : Function.Surjective p₂ := by
    intro q
    obtain ⟨⟨v', hv'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases mem_rightDom.mp hv' with ⟨u', hPuv'⟩
    exact ⟨⟨(u', v'), hPuv'⟩, rfl⟩
  have hker : LinearMap.ker p₁ = LinearMap.ker p₂ := by
    ext ⟨⟨u', v'⟩, hPuv'⟩
    simp only [LinearMap.mem_ker, p₁, p₂, S₁, S₂, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, f₁, f₂, LinearMap.codRestrict_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, mem_leftKer, mem_rightKer]
    exact ⟨fun hu0 ↦ by simpa using P.sub_mem hPuv' hu0,
      fun hv0 ↦ by simpa using P.sub_mem hPuv' hv0⟩
  have hval : p₁ ⟨(u, v), huv⟩ = Submodule.Quotient.mk ⟨u, mem_leftDom.mpr ⟨v, huv⟩⟩ := rfl
  have hsymm :
      (p₁.quotKerEquivOfSurjective hp₁).symm
        (Submodule.Quotient.mk ⟨u, mem_leftDom.mpr ⟨v, huv⟩⟩) =
      Submodule.Quotient.mk ⟨(u, v), huv⟩ := by
    apply (p₁.quotKerEquivOfSurjective hp₁).injective
    rw [(p₁.quotKerEquivOfSurjective hp₁).apply_symm_apply]
    exact hval.symm
  exact congrArg
    (fun z ↦ (p₂.quotKerEquivOfSurjective hp₂) ((Submodule.quotEquivOfEq _ _ hker) z)) hsymm

private theorem goursatEquiv_toFun_eq
    {m : ℕ} {P : Submodule F (U × V)} (hP : goursatRank P = m)
    {S₁ : Subquotient F U m} {S₂ : Subquotient F V m} {φ : S₁.quot ≃ₗ[F] S₂.quot}
    (hK₁ : leftKer P = S₁.kerSub) (hD₁ : leftDom P = S₁.domSub)
    (hK₂ : rightKer P = S₂.kerSub) (hD₂ : rightDom P = S₂.domSub)
    (hmem : ∀ (u : U) (v : V) (hu : u ∈ S₁.domSub) (hv : v ∈ S₂.domSub),
      φ (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨v, hv⟩ → (u, v) ∈ P) :
    (⟨⟨leftKer P, leftDom P, leftKer_le_leftDom P, hP⟩,
      ⟨rightKer P, rightDom P, rightKer_le_rightDom P, (goursatRank_eq_right P).symm.trans hP⟩,
      goursatQuotEquiv P hP⟩ :
        Σ (S₁ : Subquotient F U m) (S₂ : Subquotient F V m), (S₁.quot ≃ₗ[F] S₂.quot)) =
      ⟨S₁, S₂, φ⟩ := by
  rcases S₁ with ⟨A₀, A₁, hA₁, hA₂⟩
  rcases S₂ with ⟨B₀, B₁, hB₁, hB₂⟩
  dsimp only at hK₁ hD₁ hK₂ hD₂ hmem
  subst hK₁ hD₁ hK₂ hD₂
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  ext q
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨v, hv⟩, hvq⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk ⟨u, hu⟩))
  have huv : (u, v) ∈ P := hmem u v hu hv hvq.symm
  rw [← hvq]
  exact goursatQuotEquiv_mk hP huv

/-- **Goursat's Bijection for Linear Relations**:
rank-`m` linear relations `P : Submodule F (U × V)` correspond bijectively to triples
`(S₁, S₂, φ)` of `m`-dimensional subquotients and quotient linear equivalences. -/
noncomputable def goursatEquiv (m : ℕ) :
    { P : Submodule F (U × V) // goursatRank P = m } ≃
      Σ (S₁ : Subquotient F U m) (S₂ : Subquotient F V m), (S₁.quot ≃ₗ[F] S₂.quot) where
  toFun := fun ⟨P, hP⟩ ↦
    ⟨⟨leftKer P, leftDom P, leftKer_le_leftDom P, hP⟩,
     ⟨rightKer P, rightDom P, rightKer_le_rightDom P, (goursatRank_eq_right P).symm.trans hP⟩,
     goursatQuotEquiv P hP⟩
  invFun := fun ⟨S₁, S₂, φ⟩ ↦
    ⟨ofGoursatTriple S₁ S₂ φ, goursatRank_ofGoursatTriple S₁ S₂ φ⟩
  left_inv := fun ⟨P, hP⟩ ↦ by
    apply Subtype.ext
    ext ⟨u, v⟩
    simp only [mem_ofGoursatTriple]
    constructor
    · rintro ⟨hu, hv, hφ⟩
      rcases mem_leftDom.mp hu with ⟨v', huv'⟩
      have hφ' := goursatQuotEquiv_mk hP huv'
      let S₂' : Subquotient F V m :=
        ⟨rightKer P, rightDom P, rightKer_le_rightDom P,
          (goursatRank_eq_right P).symm.trans hP⟩
      have heq : (Submodule.Quotient.mk ⟨v', mem_rightDom.mpr ⟨u, huv'⟩⟩ : S₂'.quot) =
          Submodule.Quotient.mk ⟨v, hv⟩ := hφ'.symm.trans hφ
      have hsub_mk :
          (Submodule.Quotient.mk (⟨v', mem_rightDom.mpr ⟨u, huv'⟩⟩ - ⟨v, hv⟩) : S₂'.quot) = 0 := by
        rw [Submodule.Quotient.mk_sub]
        exact sub_eq_zero.mpr heq
      have hsub : v' - v ∈ rightKer P :=
        (Submodule.Quotient.mk_eq_zero (S₂'.kerSub.comap S₂'.domSub.subtype)).mp hsub_mk
      have hp : (u, v) = (u, v') - (0, v' - v) := by ext <;> simp
      rw [hp]
      exact P.sub_mem huv' hsub
    · intro huv
      exact ⟨mem_leftDom.mpr ⟨v, huv⟩, mem_rightDom.mpr ⟨u, huv⟩, goursatQuotEquiv_mk hP huv⟩
  right_inv := fun ⟨S₁, S₂, φ⟩ ↦
    goursatEquiv_toFun_eq
      (goursatRank_ofGoursatTriple S₁ S₂ φ)
      (leftKer_ofGoursatTriple S₁ S₂ φ)
      (leftDom_ofGoursatTriple S₁ S₂ φ)
      (rightKer_ofGoursatTriple S₁ S₂ φ)
      (rightDom_ofGoursatTriple S₁ S₂ φ)
      (fun _ _ hu hv hq ↦ ⟨hu, hv, hq⟩)

end DivisionRingRank

section FiniteFieldParametrization

variable {Fq W : Type*} [Field Fq]
  [AddCommGroup W] [Module Fq W] [FiniteDimensional Fq W]

/-- Chosen reference `Fq`-linear isomorphism `(Fin m → Fq) ≃ₗ[Fq] S.quot` for an `m`-dimensional
subquotient `S : Subquotient Fq W m`. -/
noncomputable def Subquotient.coordEquiv {m : ℕ} (S : Subquotient Fq W m) :
    (Fin m → Fq) ≃ₗ[Fq] S.quot :=
  ((Module.finBasis Fq S.quot).equivFun.trans
    (LinearEquiv.piCongrLeft Fq (fun _ ↦ Fq) (finCongr S.finrank_quot))).symm

variable (Fq) in
private def topBotSubquotient (m : ℕ) :
    Subquotient Fq (Fin m → Fq) m where
  kerSub := ⊥
  domSub := ⊤
  ker_le_dom := bot_le
  finrank_sub := by
    rw [finrank_top, Module.finrank_fin_fun, finrank_bot, Nat.sub_zero]

variable (Fq) in
private noncomputable def topBotQuotEquiv (m : ℕ) :
    (topBotSubquotient Fq m).quot ≃ₗ[Fq] (Fin m → Fq) :=
  (LinearEquiv.ofBijective
    (((topBotSubquotient Fq m).kerSub.comap
        (topBotSubquotient Fq m).domSub.subtype).mkQ.comp
      ((LinearMap.id : (Fin m → Fq) →ₗ[Fq] _).codRestrict
        (topBotSubquotient Fq m).domSub fun _ ↦ Submodule.mem_top))
    ⟨fun x₁ x₂ hx ↦ by
      have hsub :
          (Submodule.Quotient.mk ⟨x₁ - x₂, Submodule.mem_top⟩ :
            (topBotSubquotient Fq m).quot) = 0 := by
        change Submodule.Quotient.mk
          ((⟨x₁, Submodule.mem_top⟩ : (topBotSubquotient Fq m).domSub) -
            ⟨x₂, Submodule.mem_top⟩) = 0
        rw [Submodule.Quotient.mk_sub]
        exact sub_eq_zero.mpr hx
      have hmem : x₁ - x₂ ∈ (⊥ : Submodule Fq (Fin m → Fq)) :=
        (Submodule.Quotient.mk_eq_zero
          ((topBotSubquotient Fq m).kerSub.comap
            (topBotSubquotient Fq m).domSub.subtype)).mp hsub
      exact sub_eq_zero.mp ((Submodule.mem_bot Fq).mp hmem),
     fun q ↦ by
      obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨x, rfl⟩⟩).symm

/-- Construct the rank-`m` linear relation `Q(S, h) ≤ (Fin m → Fq) × W` attached to
`S : Subquotient Fq W m` and `h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)`. -/
noncomputable def rankMaxRelOf {m : ℕ} (S : Subquotient Fq W m)
    (h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) :
    { Q : Submodule Fq ((Fin m → Fq) × W) // goursatRank Q = m } :=
  ⟨ofGoursatTriple (topBotSubquotient Fq m) S
      ((topBotQuotEquiv Fq m).trans (h.symm.trans S.coordEquiv)),
    goursatRank_ofGoursatTriple _ _ _⟩

theorem mem_rankMaxRelOf {m : ℕ} {S : Subquotient Fq W m}
    {h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)} {x : (Fin m → Fq) × W} :
    x ∈ (rankMaxRelOf S h).1 ↔
      ∃ hw : x.2 ∈ S.domSub, S.coordEquiv (h.symm x.1) = Submodule.Quotient.mk ⟨x.2, hw⟩ := by
  change x ∈ ofGoursatTriple (topBotSubquotient Fq m) S _ ↔ _
  rw [mem_ofGoursatTriple]
  constructor
  · rintro ⟨hu, hw, hφ⟩
    refine ⟨hw, ?_⟩
    have he₀ : (topBotQuotEquiv Fq m) (Submodule.Quotient.mk ⟨x.1, hu⟩) = x.1 :=
      (topBotQuotEquiv Fq m).apply_symm_apply x.1
    simpa [he₀] using hφ
  · rintro ⟨hw, hx⟩
    refine ⟨Submodule.mem_top, hw, ?_⟩
    have he₀ : (topBotQuotEquiv Fq m) (Submodule.Quotient.mk ⟨x.1, Submodule.mem_top⟩) = x.1 :=
      (topBotQuotEquiv Fq m).apply_symm_apply x.1
    simpa [he₀] using hx

@[simp]
theorem rightDom_rankMaxRelOf {m : ℕ} (S : Subquotient Fq W m)
    (h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) :
    rightDom (rankMaxRelOf S h).1 = S.domSub := by
  exact rightDom_ofGoursatTriple _ _ _

@[simp]
theorem rightKer_rankMaxRelOf {m : ℕ} (S : Subquotient Fq W m)
    (h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) :
    rightKer (rankMaxRelOf S h).1 = S.kerSub := by
  exact rightKer_ofGoursatTriple _ _ _

@[simp]
theorem leftKer_rankMaxRelOf {m : ℕ} (S : Subquotient Fq W m)
    (h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) :
    leftKer (rankMaxRelOf S h).1 = ⊥ := by
  exact leftKer_ofGoursatTriple _ _ _

/-- Equivariance of `rankMaxRelOf` under left multiplication by `g : GL_m(Fq)`. -/
theorem graph_symm_relComp_rankMaxRelOf {m : ℕ}
    (g h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) (S : Subquotient Fq W m) :
    g.symm.toLinearMap.graph.relComp (rankMaxRelOf S h).1 = (rankMaxRelOf S (g * h)).1 := by
  ext ⟨x, w⟩
  simp only [Submodule.mem_relComp, LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap,
    mem_rankMaxRelOf]
  have hmul : (g * h).symm x = h.symm (g.symm x) := by
    apply (g * h).injective
    change g (h ((g * h).symm x)) = g (h (h.symm (g.symm x)))
    have lhs_eq : g (h ((g * h).symm x)) = (g * h) ((g * h).symm x) := rfl
    rw [lhs_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨y, rfl, hw, hy⟩
    refine ⟨hw, ?_⟩
    rwa [hmul]
  · rintro ⟨hw, hx⟩
    refine ⟨g.symm x, rfl, hw, ?_⟩
    rwa [← hmul]

private theorem rankMaxRelOf_bijective (m : ℕ) :
    Function.Bijective (fun p : Subquotient Fq W m × ((Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) ↦
      rankMaxRelOf p.1 p.2) := by
  refine ⟨fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ heq ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · have hQ : (rankMaxRelOf S₁ h₁).1 = (rankMaxRelOf S₂ h₂).1 := congrArg Subtype.val heq
    have hK : S₁.kerSub = S₂.kerSub := by
      rw [← rightKer_rankMaxRelOf S₁ h₁, hQ, rightKer_rankMaxRelOf S₂ h₂]
    have hD : S₁.domSub = S₂.domSub := by
      rw [← rightDom_rankMaxRelOf S₁ h₁, hQ, rightDom_rankMaxRelOf S₂ h₂]
    have hS : S₁ = S₂ := Subquotient.ext hK hD
    subst hS
    have hh_symm : h₁.symm = h₂.symm := by
      ext x i
      suffices h₁.symm x = h₂.symm x from congrFun this i
      obtain ⟨⟨w, hw⟩, hwq⟩ := Submodule.Quotient.mk_surjective _ (S₁.coordEquiv (h₁.symm x))
      have hmem₁ : (x, w) ∈ (rankMaxRelOf S₁ h₁).1 := mem_rankMaxRelOf.mpr ⟨hw, hwq.symm⟩
      rw [hQ] at hmem₁
      rcases mem_rankMaxRelOf.mp hmem₁ with ⟨_, hwq₂⟩
      exact S₁.coordEquiv.injective (hwq.symm.trans hwq₂.symm)
    have hh : h₁ = h₂ := by
      ext x i
      have hcongr := congrArg LinearEquiv.symm hh_symm
      exact congrFun (congrFun (congrArg DFunLike.coe hcongr) x) i
    exact Prod.ext rfl hh
  · obtain ⟨⟨S₀, S, φ⟩, hQ_eq⟩ :=
      (goursatEquiv (F := Fq) (U := Fin m → Fq) (V := W) m).symm.surjective ⟨Q, hQ⟩
    have hQ_val : ofGoursatTriple S₀ S φ = Q := congrArg Subtype.val hQ_eq
    have hdim : Module.finrank Fq S₀.domSub - Module.finrank Fq S₀.kerSub = m := S₀.finrank_sub
    have hle : Module.finrank Fq S₀.domSub ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le S₀.domSub
    have hleK : Module.finrank Fq S₀.kerSub ≤ Module.finrank Fq S₀.domSub :=
      Submodule.finrank_mono S₀.ker_le_dom
    have hK0 : S₀.kerSub = ⊥ := submodule_eq_bot_of_finrank_zero (by omega)
    have hDtop : S₀.domSub = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fin_fun]; omega)
    let iTop : (Fin m → Fq) →ₗ[Fq] S₀.quot :=
      (S₀.kerSub.comap S₀.domSub.subtype).mkQ.comp
        ((LinearMap.id : (Fin m → Fq) →ₗ[Fq] _).codRestrict S₀.domSub
          fun _ ↦ hDtop ▸ Submodule.mem_top)
    have hiBij : Function.Bijective iTop := by
      refine ⟨fun x₁ x₂ hx ↦ ?_, fun q ↦ ?_⟩
      · have hsub :
            (Submodule.Quotient.mk ⟨x₁ - x₂, hDtop ▸ Submodule.mem_top⟩ : S₀.quot) = 0 := by
          change Submodule.Quotient.mk
            ((⟨x₁, hDtop ▸ Submodule.mem_top⟩ : S₀.domSub) -
              ⟨x₂, hDtop ▸ Submodule.mem_top⟩) = 0
          rw [Submodule.Quotient.mk_sub]
          exact sub_eq_zero.mpr hx
        have hmem : x₁ - x₂ ∈ S₀.kerSub :=
          (Submodule.Quotient.mk_eq_zero (S₀.kerSub.comap S₀.domSub.subtype)).mp hsub
        rw [hK0] at hmem
        exact sub_eq_zero.mp ((Submodule.mem_bot Fq).mp hmem)
      · obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨x, rfl⟩
    let e₀ : (Fin m → Fq) ≃ₗ[Fq] S₀.quot := LinearEquiv.ofBijective iTop hiBij
    let h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq) := (e₀.trans (φ.trans S.coordEquiv.symm)).symm
    refine ⟨(S, h), ?_⟩
    apply Subtype.ext
    change (rankMaxRelOf S h).1 = Q
    rw [← hQ_val]
    ext ⟨x, w⟩
    simp only [mem_rankMaxRelOf, mem_ofGoursatTriple]
    constructor
    · rintro ⟨hw, hx⟩
      refine ⟨hDtop ▸ Submodule.mem_top, hw, ?_⟩
      have hsymm : S.coordEquiv (h.symm x) = φ (e₀ x) := by
        change S.coordEquiv ((e₀.trans (φ.trans S.coordEquiv.symm)) x) = φ (e₀ x)
        simp
      have he₀ : e₀ x = Submodule.Quotient.mk ⟨x, hDtop ▸ Submodule.mem_top⟩ := rfl
      rw [← hx, hsymm, he₀]
    · rintro ⟨hu, hw, hφ⟩
      refine ⟨hw, ?_⟩
      have hsymm : S.coordEquiv (h.symm x) = φ (e₀ x) := by
        change S.coordEquiv ((e₀.trans (φ.trans S.coordEquiv.symm)) x) = φ (e₀ x)
        simp
      have he₀ : e₀ x = Submodule.Quotient.mk ⟨x, hu⟩ := rfl
      rw [hsymm, he₀, hφ]

/-- **`GL_m(Fq)`-Equivariant Parametrization of Maximal-Rank Relations**:
bijection `(Subquotient Fq W m × ((Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq))) ≃
  { Q : Submodule Fq ((Fin m → Fq) × W) // goursatRank Q = m }`. -/
noncomputable def rankMaxRelEquiv (m : ℕ) :
    (Subquotient Fq W m × ((Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq))) ≃
      { Q : Submodule Fq ((Fin m → Fq) × W) // goursatRank Q = m } :=
  Equiv.ofBijective _ (rankMaxRelOf_bijective m)

@[simp]
theorem rankMaxRelEquiv_apply {m : ℕ} (S : Subquotient Fq W m)
    (h : (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)) :
    rankMaxRelEquiv m (S, h) = rankMaxRelOf S h := by
  exact Equiv.ofBijective_apply _ (rankMaxRelOf_bijective m) (S, h)

/-- **Subspace Cardinality Decomposition by Goursat Rank**:
the number of subspaces of `W × W` equals
`∑ m : Fin (finrank Fq W + 1), |Subquotient Fq W m|^2 * |GL_m(Fq)|`. -/
theorem card_submodule_prod_self_eq [Finite Fq] :
    Nat.card (Submodule Fq (W × W)) =
      ∑ m : Fin (Module.finrank Fq W + 1),
        (Nat.card (Subquotient Fq W m.1)) ^ 2 *
          Nat.card ((Fin m.1 → Fq) ≃ₗ[Fq] (Fin m.1 → Fq)) := by
  classical
  have : Finite W := Module.finite_of_finite Fq
  have : Finite (Submodule Fq (W × W)) := finite_submodule Fq (W × W)
  let _ : Fintype (Submodule Fq (W × W)) := Fintype.ofFinite _
  let rk : Submodule Fq (W × W) → Fin (Module.finrank Fq W + 1) :=
    fun P ↦ ⟨goursatRank P, Nat.lt_succ_of_le (goursatRank_le_left P)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv rk).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfib : { P : Submodule Fq (W × W) // rk P = m } ≃
      { P : Submodule Fq (W × W) // goursatRank P = m.1 } :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨P, congrArg Fin.val hP⟩
      invFun := fun ⟨P, hP⟩ ↦ ⟨P, Fin.ext hP⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hiso : (Σ (S₁ : Subquotient Fq W m.1) (S₂ : Subquotient Fq W m.1),
        (S₁.quot ≃ₗ[Fq] S₂.quot)) ≃
      (Subquotient Fq W m.1 × Subquotient Fq W m.1 ×
        ((Fin m.1 → Fq) ≃ₗ[Fq] (Fin m.1 → Fq))) :=
    { toFun := fun ⟨S₁, S₂, φ⟩ ↦ (S₁, S₂, S₁.coordEquiv.trans (φ.trans S₂.coordEquiv.symm))
      invFun := fun ⟨S₁, S₂, g⟩ ↦ ⟨S₁, S₂, S₁.coordEquiv.symm.trans (g.trans S₂.coordEquiv)⟩
      left_inv := fun ⟨S₁, S₂, φ⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
        ext x
        simp
      right_inv := fun ⟨S₁, S₂, g⟩ ↦ by
        ext1
        · rfl
        · ext1
          · rfl
          · ext x i
            simp }
  let _ : Fintype ((Fin m.1 → Fq) ≃ₗ[Fq] (Fin m.1 → Fq)) := by
    have : Finite ((Fin m.1 → Fq) ≃ₗ[Fq] (Fin m.1 → Fq)) :=
      Finite.of_injective
        (fun g : (Fin m.1 → Fq) ≃ₗ[Fq] (Fin m.1 → Fq) ↦ (g : (Fin m.1 → Fq) → (Fin m.1 → Fq)))
        DFunLike.coe_injective
    exact Fintype.ofFinite _
  rw [Fintype.card_congr (hfib.trans ((goursatEquiv m.1).trans hiso)),
    Fintype.card_prod, Fintype.card_prod, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, sq, mul_assoc]

end FiniteFieldParametrization

end PaperLib.CategoryTheory.RelationEnvelope
