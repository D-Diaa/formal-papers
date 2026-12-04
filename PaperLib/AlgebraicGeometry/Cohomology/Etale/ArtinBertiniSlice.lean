/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjectiveModel
public import PaperLib.AlgebraicGeometry.Compactification.Boundary
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
public import PaperLib.AlgebraicGeometry.Variety.AffineProper

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Joint Quadric Bertini Slicing and All-Quadric Curve Slicing

This module constructs the characteristic-free quadric Bertini slicing engine used in Artin's
elementary fibration theorem (SGA 4, Exposé XI, Proposition 3.3) in dimension `d ≥ 2`:

1. **Joint `(X, Z)` quadric Bertini slicing** (`exists_joint_quadric_bertini_sequence`):
   simultaneously slices a normal integral projective variety `X ↪ ℙᴺ` of dimension `d ≥ 2`
   centered at a smooth point `x₀ ↦ [1 : 0 : … : 0]` and a pure `(d - 1)`-dimensional reduced
   boundary `Z ↪ X` avoiding `x₀` by `d - 1` quadrics vanishing at `x₀` into a smooth curve
   `Y_curve` meeting `Z` transversely in a finite étale locus, plus a `d`-th quadric `Q_last`
   vanishing at `x₀` and cutting `Y_curve` transversely in a finite étale locus disjoint from `Z`.
2. **All-quadric transverse curve slicing** (`exists_top_quadric_transverse`): cuts a smooth
   integral projective curve `C ↪ ℙᴺ` by a quadric avoiding any prescribed finite set of points
   into a nonempty finite smooth locus of relative dimension `0`.
3. **Slicing and openness utilities** (`isAffineOpen_inf`, `etale_of_isFinite_of_smooth`,
   `exists_linearForm_avoid_finite`, `exists_iterHypersurfaceSlice`): separated intersection of
   affine opens, finite smooth morphisms are étale, linear-form avoidance of finite subschemes,
   and iterated quadric hypersurface slicing.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Joint `(X, Z)` Quadric Bertini and All-Quadric Curve Slicing -/

section JointBertiniHelpers

variable {K : Type u} [Field K]

private noncomputable def formLinComb {ι : Type} [Fintype ι] {N : ℕ}
    (mon : ι → MvPolynomial (Fin (N + 1)) K) (t : ι → K) : MvPolynomial (Fin (N + 1)) K :=
  ∑ r : ι, C (t r) * mon r

private lemma formLinComb_mem_graded {ι : Type} [Fintype ι] {N : ℕ}
    {mon : ι → MvPolynomial (Fin (N + 1)) K} (hmon : ∀ r, mon r ∈ projSpaceGraded K N 2)
    (t : ι → K) : formLinComb mon t ∈ projSpaceGraded K N 2 :=
  Submodule.sum_mem _ fun r _ ↦ by
    simpa only [zero_add] using SetLike.mul_mem_graded
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C (Fin (N + 1)) (t r)))
      (hmon r)

private lemma dehomogenize_formLinComb {ι : Type} [Fintype ι] {N : ℕ}
    (mon : ι → MvPolynomial (Fin (N + 1)) K) (l : Fin (N + 1)) (t : ι → K) :
    TauCeti.dehomogenize l (formLinComb mon t) =
      ∑ r : ι, C (t r) * TauCeti.dehomogenize l (mon r) := by
  dsimp only [formLinComb]; rw [map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

private lemma quadricMonomial_mem_graded (N : ℕ) (r : QuadricIdx N) :
    quadricMonomial K N r ∈ projSpaceGraded K N 2 :=
  (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_quadricMonomial N r)

private lemma eval_zeroPoint_quadricLinComb (N : ℕ) (t : QuadricIdx N → K) :
    MvPolynomial.eval (Pi.single 0 (1 : K)) (formLinComb (quadricMonomial K N) t) = 0 := by
  simp only [formLinComb, map_sum, map_mul, eval_zeroPoint_quadricMonomial, mul_zero,
    Finset.sum_const_zero]

private lemma dim_sub_one_of_add_one {a : WithBot ℕ∞} {d : ℕ} (hd : 1 ≤ d)
    (h : a + 1 = (d : WithBot ℕ∞)) : a = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  cases a with
  | bot => exact absurd h WithBot.bot_ne_coe
  | coe v =>
    cases v with
    | top => exact absurd (WithBot.coe_injective (by simpa using h)) (ENat.top_ne_natCast d)
    | coe n =>
      have hnat : n + 1 = d := by exact_mod_cast h
      have hn : n = d - 1 := by omega
      subst hn; rfl

private lemma dimPred_iterate_eq_bot (n : ℕ) : dimPred^[n + 1] (n : WithBot ℕ) = ⊥ := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma dimPred_iterate_sub (g k : ℕ) (hk : k ≤ g) :
    dimPred^[k] (g : WithBot ℕ) = ((g - k : ℕ) : WithBot ℕ) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [Function.iterate_succ_apply]; change dimPred^[k] (g : WithBot ℕ) = _
      rw [ih g (by omega)]; simp

private lemma isClosed_singleton_of_section_over_projSpace {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    [i_Y.IsOver (Spec (.of K))] (x_Y : Spec (.of K) ⟶ Y)
    (hx_over : x_Y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    IsClosed ({x_Y (IsLocalRing.closedPoint K)} : Set Y) := by
  have : IsSeparated (Y ↘ Spec (.of K)) := by rw [← comp_over i_Y (Spec (.of K))]; infer_instance
  have : IsClosedImmersion x_Y := isClosedImmersion_of_comp_eq_id _ x_Y hx_over
  have hr : Set.range x_Y = {x_Y (IsLocalRing.closedPoint K)} := by
    ext z; exact ⟨fun ⟨t, ht⟩ ↦ (Subsingleton.elim t _ ▸ ht).symm, fun hz ↦ ⟨_, hz.symm⟩⟩
  rw [← hr]; exact this.isClosedEmbedding.isClosed_range

private lemma isClosed_singleton_of_closedSetDimLe_zero {Y : Scheme.{u}}
    (h0 : closedSetDimLe (Set.univ : Set Y) (0 : WithBot ℕ)) (w : Y) : IsClosed ({w} : Set Y) := by
  have hcl_eq : closure ({w} : Set Y) = {w} := by
    ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ subset_closure hu⟩
    have hsp : Specializes w u := specializes_iff_mem_closure.mpr hu
    by_contra hne
    have hlt_c : (⟨closure {u}, (isIrreducible_singleton (x := u)).closure, isClosed_closure⟩ :
        IrreducibleCloseds Y) <
        ⟨closure {w}, (isIrreducible_singleton (x := w)).closure, isClosed_closure⟩ :=
      lt_of_le_of_ne (specializes_iff_closure_subset.mp hsp) fun heq ↦
        hne ((hsp.antisymm
          (specializes_iff_closure_subset.mpr (congrArg SetLike.coe heq).ge)).eq.symm)
    have hlen := (Order.LTSeries.length_le_krullDim ((RelSeries.singleton _ _).snoc _ hlt_c)).trans
      (topologicalKrullDim_le_of_closedSetDimLe_univ h0)
    exact absurd (by exact_mod_cast hlen : (1 : ℕ) ≤ 0) (by decide)
  rw [← hcl_eq]; exact isClosed_closure

private lemma isIrreducible_preimage_of_isClosedEmbedding {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} (hf : Topology.IsClosedEmbedding f)
    {C : Set Z} (hC : IsIrreducible C) (hC_sub : C ⊆ Set.range f) :
    IsIrreducible (f ⁻¹' C) := by
  obtain ⟨z, hz⟩ := hC.nonempty; obtain ⟨y, rfl⟩ := hC_sub hz
  refine ⟨⟨y, hz⟩, fun U V hU hV ⟨u, huC, huU⟩ ⟨v, hvC, hvV⟩ ↦ ?_⟩
  obtain ⟨O1, hO1, rfl⟩ := hf.isInducing.isOpen_iff.mp hU
  obtain ⟨O2, hO2, rfl⟩ := hf.isInducing.isOpen_iff.mp hV
  obtain ⟨w, hwC, hw1, hw2⟩ := hC.isPreirreducible O1 O2 hO1 hO2 ⟨f u, huC, huU⟩ ⟨f v, hvC, hvV⟩
  obtain ⟨wY, rfl⟩ := hC_sub hwC
  exact ⟨wY, hwC, hw1, hw2⟩

private lemma ideal_span_snoc {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) (a : R) :
    Ideal.span (Set.range f) ⊔ Ideal.span {a} = Ideal.span (Set.range (Fin.snoc f a)) := by
  rw [← Ideal.span_union]; congr 1; ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_succ']
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by simpa using hi⟩)
      (fun ha ↦ Or.inr (by simpa using ha.symm)),
    fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by simpa using hi⟩)
      (fun ha ↦ Or.inr (by simpa using ha.symm))⟩

private noncomputable def allQuadricMonomial (N : ℕ) (p : Fin (N + 1) × Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) K := X p.1 * X p.2

private lemma allQuadricMonomial_mem_graded (N : ℕ) (p : Fin (N + 1) × Fin (N + 1)) :
    allQuadricMonomial (K := K) N p ∈ projSpaceGraded K N 2 :=
  (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
    ((isHomogeneous_X K p.1).mul (isHomogeneous_X K p.2))

private lemma allQuadricRightInv {A : Type u} [CommRing A] [Algebra K A] {N : ℕ}
    (φ : MvPolynomial (Fin N) K →ₐ[K] A) (l : Fin (N + 1)) :
    ∃ RU : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) A,
      Matrix.of (fun a : Fin (N + 1) ↦ fun r : Fin (N + 1) × Fin (N + 1) ↦
        Fin.cases (motive := fun _ ↦ A)
          (φ (TauCeti.dehomogenize l (allQuadricMonomial (K := K) N r)))
          (fun j ↦ φ (pderiv j (TauCeti.dehomogenize l (allQuadricMonomial (K := K) N r)))) a) *
        RU = 1 := by
  let ell : Fin (N + 1) × Fin (N + 1) := (l, l)
  let el : Fin N → Fin (N + 1) × Fin (N + 1) := fun j ↦ (l.succAbove j, l)
  have hdehom_ell : TauCeti.dehomogenize (R := K) l (allQuadricMonomial (K := K) N ell) = 1 := by
    simp [allQuadricMonomial, ell, map_mul, TauCeti.dehomogenize_X]
  have hdehom_el : ∀ j : Fin N,
      TauCeti.dehomogenize (R := K) l (allQuadricMonomial (K := K) N (el j)) = X j := fun j ↦ by
    simp [allQuadricMonomial, el, map_mul, TauCeti.dehomogenize_X]
  let RU : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun r b ↦ Fin.cases (motive := fun _ ↦ A) (if r = ell then (1 : A) else 0)
      (fun j ↦ (if r = el j then (1 : A) else 0) - (if r = ell then φ (X j) else 0)) b
  refine ⟨RU, ?_⟩
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [RU, hdehom_ell, mul_ite]
  · simp [RU, hdehom_ell, hdehom_el, mul_sub, Finset.sum_sub_distrib, mul_ite,
      (Fin.succ_ne_zero j).symm]
  · simp only [RU, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdehom_ell, Derivation.map_one_eq_zero,
      map_zero, Fin.succ_ne_zero]
  · simp only [RU, Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hdehom_ell, hdehom_el, pderiv_X, Derivation.map_one_eq_zero, map_zero,
      zero_mul, sub_zero, Fin.succ_inj, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

private lemma exists_quadric_poly_avoid_closed {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [IsNoetherian Y] (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (S : Set Y) (hS_cl : IsClosed S) {m : WithBot ℕ} (hS_dim : closedSetDimLe S m)
    (havoid : ∀ W ∈ irreducibleComponents (S : Type _),
      ∀ η : Y, IsGenericPoint η ((Subtype.val : S → Y) '' W) →
        i_Y η ≠ coordPointZero K N (IsLocalRing.closedPoint K)) :
    ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
        closedSetDimLe
          (sliceProj i_Y (formLinComb (quadricMonomial K N) t)
            (formLinComb_mem_graded (quadricMonomial_mem_graded N) t) ⁻¹' S)
          (dimPred m) := by
  have hS_fin : (irreducibleComponents (S : Type _)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hpoly (W : irreducibleComponents (S : Type _)) :
      ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
        ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
          ∀ η : Y, IsGenericPoint η ((Subtype.val : S → Y) '' W.1) →
            formLinComb (quadricMonomial K N) t ∉ (i_Y η).asHomogeneousIdeal := by
    have hW_irr := W.2.1.image Subtype.val continuous_subtype_val.continuousOn
    have hW_cl := hS_cl.isClosedEmbedding_subtypeVal.isClosedMap W.1
      (isClosed_of_mem_irreducibleComponents W.1 W.2)
    obtain ⟨G, hG_ne, hG⟩ := exists_quadric_avoid_point i_Y hW_irr.genericPoint
      (havoid W.1 W.2 _ (hW_irr.closure_genericPoint hW_cl))
    exact ⟨G, hG_ne, fun t ht η hη ↦ hη.eq (hW_irr.closure_genericPoint hW_cl) ▸ hG t ht⟩
  choose G_W hGW_ne hGW using hpoly
  let F_W : Finset (irreducibleComponents (S : Type _)) := hS_fin.toFinset.attach.map
    ⟨fun x ↦ ⟨x.1, hS_fin.mem_toFinset.mp x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine ⟨∏ W ∈ F_W, G_W W, Finset.prod_ne_zero_iff.mpr fun W _ ↦ hGW_ne W, fun t ht ↦ ?_⟩
  let Q := formLinComb (quadricMonomial K N) t
  let hQ := formLinComb_mem_graded (quadricMonomial_mem_graded N) t
  let j := sliceProj i_Y Q hQ
  have hpre : j ⁻¹' S = j ⁻¹' (S ∩ Set.range j) := by
    ext x; exact ⟨fun h ↦ ⟨h, Set.mem_range_self x⟩, fun h ↦ h.1⟩
  rw [hpre]
  refine closedSetDimLe_preimage_of_isClosedEmbedding j.isClosedEmbedding
    (closedSetDimLe_inter_of_avoid_genericPoints hS_cl hS_dim fun W hW η hη hr ↦ ?_)
  rw [mem_range_sliceProj_iff i_Y Q hQ η] at hr
  have hW_mem : (⟨W, hW⟩ : irreducibleComponents (S : Type _)) ∈ F_W := by
    simp only [F_W, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨W, hS_fin.mem_toFinset.mpr hW, rfl⟩
  exact hGW ⟨W, hW⟩ t (fun h0 ↦ ht (by rw [map_prod]; exact Finset.prod_eq_zero hW_mem h0)) η hη hr

private lemma not_isGenericPoint_of_stalk_dim_pos {Y : Scheme.{u}}
    {y : Y} (hy_cl : IsClosed ({y} : Set Y)) {d : ℕ} (hd : 1 ≤ d)
    (hdim : ringKrullDim (Y.presheaf.stalk y) = (d : WithBot ℕ∞))
    (W : Set (Set.univ : Set Y)) (hW : W ∈ irreducibleComponents (Set.univ : Set Y))
    (hgen : let U_all : Set Y := Set.univ
      IsGenericPoint y ((Subtype.val : U_all → Y) '' W)) : False := by
  let U_all : Set Y := Set.univ
  have hcoht : (1 : ℕ∞) ≤ @Order.coheight Y (specializationPreorder Y) y := by
    have hco := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := Y) y
    rw [hdim] at hco; rw [(WithBot.coe_eq_coe.mp hco).symm]; exact_mod_cast hd
  obtain ⟨p, hp0, hp1⟩ := @Order.exists_series_of_le_coheight Y (specializationPreorder Y) y 1 hcoht
  let y1 : Y := p ⟨1, by omega⟩
  have hlt : @LT.lt Y (specializationPreorder Y).toLT y y1 := by
    have h0 : p ⟨0, by omega⟩ = y := hp0
    rw [← h0]; exact p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hirr1 : IsIrreducible ((Subtype.val : U_all → Y) ⁻¹' closure {y1}) := by
    refine ⟨⟨⟨y1, trivial⟩, subset_closure (Set.mem_singleton y1)⟩, fun U1 U2 hU1 hU2 h1 h2 ↦ ?_⟩
    rw [isOpen_induced_iff] at hU1 hU2
    obtain ⟨U1', hU1', rfl⟩ := hU1; obtain ⟨U2', hU2', rfl⟩ := hU2
    obtain ⟨⟨a, _⟩, ha1, ha2⟩ := h1; obtain ⟨⟨b, _⟩, hb1, hb2⟩ := h2
    obtain ⟨z, hz, hz1, hz2⟩ := (isIrreducible_singleton (x := y1)).closure.isPreirreducible
      U1' U2' hU1' hU2' ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
    exact ⟨⟨z, trivial⟩, hz, hz1, hz2⟩
  obtain ⟨W', hW'_comp, hcl_sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr1
  have hW_eq : (Subtype.val : U_all → Y) '' W = {y} := by rw [← hgen, hy_cl.closure_eq]
  have hW_sub : W ⊆ W' := by
    rintro ⟨z, _⟩ hz
    have hzy : z = y := by
      have : z ∈ (Subtype.val : U_all → Y) '' W := ⟨⟨z, trivial⟩, hz, rfl⟩
      rwa [hW_eq, Set.mem_singleton_iff] at this
    subst hzy; exact hcl_sub (specializes_iff_mem_closure.mp hlt.le)
  have hy1_img : y1 ∈ (Subtype.val : U_all → Y) '' W :=
    ⟨⟨y1, trivial⟩, (hW.eq_of_le hW'_comp.1 hW_sub).symm ▸
      hcl_sub (subset_closure (Set.mem_singleton y1)), rfl⟩
  rw [hW_eq, Set.mem_singleton_iff] at hy1_img; exact hlt.ne hy1_img.symm

end JointBertiniHelpers

section JointBertini

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Generic Bertini smoothness polynomial for a degree-2 linear system with chart right inverses. -/
private lemma exists_poly_smooth_on_subset {ι : Type} [Fintype ι] {N : ℕ} (d : ℕ) {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))]
    (mon : ι → MvPolynomial (Fin (N + 1)) K) (hmon : ∀ r, mon r ∈ projSpaceGraded K N 2)
    (U_sm : Y.Opens) (hUsm_le : U_sm ≤ (Y ↘ Spec (.of K)).smoothLocus)
    [SmoothOfRelativeDimension d (U_sm.ι ≫ (Y ↘ Spec (.of K)))]
    (S_sub : Set Y) (hS_sub : S_sub ⊆ (U_sm : Set Y))
    (hchart : ∀ y ∈ S_sub, ∃ l : Fin (N + 1),
      y ∈ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l) ∧
      ∀ (V : Y.Opens) (hV : V ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)),
        let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
        let φ := chartCoordAlgHom i_Y l V hV
        ∃ RU : Matrix ι (Fin (N + 1)) Γ(Y, V),
          Matrix.of (fun a : Fin (N + 1) ↦ fun r : ι ↦
            Fin.cases (motive := fun _ ↦ Γ(Y, V)) (φ (TauCeti.dehomogenize l (mon r)))
              (fun j ↦ φ (pderiv j (TauCeti.dehomogenize l (mon r)))) a) * RU = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 →
        let Q := formLinComb mon t; let hQ := formLinComb_mem_graded hmon t
        let j := sliceProj i_Y Q hQ
        ∀ x' : hypersurfaceSlice i_Y Q hQ, j x' ∈ S_sub →
          x' ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus ∧
            ringKrullDim ((hypersurfaceSlice i_Y Q hQ).presheaf.stalk x') + 1 =
              ringKrullDim (Y.presheaf.stalk (j x')) := by
  have hcov (y : ↥S_sub) :
      ∃ (l : Fin (N + 1)) (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)))
        (G : MvPolynomial ι K), y.1 ∈ Y.basicOpen h ∧ G ≠ 0 ∧
        ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 →
          let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
          let V := Y.basicOpen h
          have hUl_aff : IsAffineOpen U_l :=
            (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
          let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
          let φ := chartCoordAlgHom i_Y l V (Y.basicOpen_le h)
          ∀ z : V, φ (TauCeti.dehomogenize l (formLinComb mon t)) ∈
              ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal →
            algebraMap Γ(Y, V)
                (Localization.AtPrime ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal)
                (φ (TauCeti.dehomogenize l (formLinComb mon t))) ∉
              IsLocalRing.maximalIdeal
                (Localization.AtPrime ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal) ^ 2 := by
    obtain ⟨l, hyl, hRI⟩ := hchart y.1 y.2
    obtain ⟨h1, hy_h1, _, hh1_sm⟩ :=
      exists_standardSmooth_basicOpen_of_mem_open i_Y U_sm d l (hS_sub y.2) hyl
    let V := Y.basicOpen h1
    have hUl_aff : IsAffineOpen (i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :=
      (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
    let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V) := hh1_sm.toAlgebra
    obtain ⟨RU, hRU⟩ := hRI V (Y.basicOpen_le h1)
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_regular_quotient_of_span_rightInv (K := K) (d := d)
      (chartCoordAlgHom i_Y l V (Y.basicOpen_le h1))
      (span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y l h1)
      (fun r : ι ↦ TauCeti.dehomogenize l (mon r)) RU hRU
    refine ⟨l, h1, G, hy_h1, hG_ne, fun t ht z hz ↦ ?_⟩
    dsimp only at hz ⊢; rw [dehomogenize_formLinComb mon l t] at hz ⊢
    exact (hG t ht).2 ((hUl_aff.basicOpen h1).primeIdealOf z).asIdeal hz
  choose l_pt h_pt G_pt hy_pt hG_ne_pt hG_pt using hcov
  obtain ⟨S_cov, hS_cov⟩ := (TopologicalSpace.NoetherianSpace.isCompact S_sub).elim_finite_subcover
    (fun y : ↥S_sub ↦ (Y.basicOpen (h_pt y) : Set Y)) (fun y ↦ (Y.basicOpen (h_pt y)).isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy_pt ⟨y, hy⟩⟩)
  refine ⟨∏ y ∈ S_cov, G_pt y, Finset.prod_ne_zero_iff.mpr fun y _ ↦ hG_ne_pt y,
    fun t ht x' hx'S ↦ ?_⟩
  have hmem := hS_cov hx'S; simp only [Set.mem_iUnion] at hmem
  obtain ⟨y₀, hy₀, hx'V⟩ := hmem
  let l := l_pt y₀; let h := h_pt y₀; let V := Y.basicOpen h
  let Q := formLinComb mon t; let hQ := formLinComb_mem_graded hmon t; let j := sliceProj i_Y Q hQ
  have hV_aff : IsAffineOpen V :=
    ((Proj.isAffineOpen_basicOpen _ _
      (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y).basicOpen h
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
  have hf_mem : chartCoordAlgHom i_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q) ∈
      (hV_aff.primeIdealOf ⟨j x', hx'V⟩).asIdeal := by
    obtain ⟨e, he⟩ := hypersurfaceSlice_chart_iso i_Y Q hQ l V hV_aff (Y.basicOpen_le h)
    let f := chartCoordAlgHom i_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q)
    let xV : (j ⁻¹ᵁ V : Scheme.{u}) := ⟨x', hx'V⟩
    have hz : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) (e.hom xV) =
        hV_aff.primeIdealOf ⟨j x', hx'V⟩ := by
      rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]; congr 1; apply Subtype.ext
      change V.ι ((j ∣_ V) xV) = j x'; rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl
    rw [← hz]; change Ideal.Quotient.mk (Ideal.span {f}) f ∈ (e.hom xV).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact (e.hom xV).asIdeal.zero_mem
  exact slice_regular_and_dim_drop_at_point i_Y hQ l V hV_aff (Y.basicOpen_le h) x' hx'V
    (hUsm_le (hS_sub hx'S))
    (hG_pt y₀ t (fun h0 ↦ ht (by rw [map_prod]; exact Finset.prod_eq_zero hy₀ h0))
      ⟨j x', hx'V⟩ hf_mem)

private lemma exists_quadric_poly_smooth_offOrigin {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))]
    (B : Set Y) (hB_cl : IsClosed B)
    (hB_sm : (((Y ↘ Spec (.of K)).smoothLocus : Set Y)ᶜ) ⊆ B) (d : ℕ)
    (hstalk_dim : ∀ y : Y, y ∉ B → IsClosed ({y} : Set Y) →
      ringKrullDim (Y.presheaf.stalk y) = (d : WithBot ℕ∞)) :
    ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
        let Q := formLinComb (quadricMonomial K N) t
        let hQ := formLinComb_mem_graded (quadricMonomial_mem_graded N) t
        let j := sliceProj i_Y Q hQ
        ∀ x' : hypersurfaceSlice i_Y Q hQ,
          j x' ∉ B → i_Y (j x') ≠ coordPointZero K N (IsLocalRing.closedPoint K) →
          x' ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus ∧
            ringKrullDim ((hypersurfaceSlice i_Y Q hQ).presheaf.stalk x') + 1 =
              ringKrullDim (Y.presheaf.stalk (j x')) := by
  let U_sm : Y.Opens := ⟨Bᶜ, hB_cl.isOpen_compl⟩
  have hUsm_le : U_sm ≤ (Y ↘ Spec (.of K)).smoothLocus := fun y hy ↦ by
    by_contra hnot; exact hy (hB_sm hnot)
  have _ : SmoothOfRelativeDimension d (U_sm.ι ≫ (Y ↘ Spec (.of K))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus U_sm hUsm_le d hstalk_dim
  obtain ⟨G, hG_ne, hG⟩ := exists_poly_smooth_on_subset d i_Y (quadricMonomial K N)
    (quadricMonomial_mem_graded N) U_sm hUsm_le
    {y ∈ (U_sm : Set Y) | i_Y y ≠ coordPointZero K N (IsLocalRing.closedPoint K)}
    (fun _ h ↦ h.1) fun y hy ↦ by
      obtain ⟨k, hk⟩ := exists_X_succ_notMem_of_ne_coordPointZero hy.2
      exact ⟨k.succ, hk, fun V hV ↦
        let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
        quadricRightInv_chartPos (chartCoordAlgHom i_Y k.succ V hV) (Fin.succ_ne_zero k)⟩
  exact ⟨G, hG_ne, fun t ht x' hx'B hx'ne ↦ hG t ht x' ⟨hx'B, hx'ne⟩⟩

private lemma exists_quadric_poly_regular_at_origin {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))]
    (x_Y : Spec (.of K) ⟶ Y) (hx_emb : x_Y ≫ i_Y = coordPointZero K N)
    (B : Set Y) (hB_cl : IsClosed B)
    (hB_sm : (((Y ↘ Spec (.of K)).smoothLocus : Set Y)ᶜ) ⊆ B)
    (hx_notB : x_Y (IsLocalRing.closedPoint K) ∉ B) {d : ℕ} (hd : 1 ≤ d)
    (hstalk_dim : ∀ y : Y, y ∉ B → IsClosed ({y} : Set Y) →
      ringKrullDim (Y.presheaf.stalk y) = (d : WithBot ℕ∞)) :
    ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
        let Q := formLinComb (quadricMonomial K N) t
        let hQ := formLinComb_mem_graded (quadricMonomial_mem_graded N) t
        let j := sliceProj i_Y Q hQ
        ∀ x' : hypersurfaceSlice i_Y Q hQ, j x' = x_Y (IsLocalRing.closedPoint K) →
          x' ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus ∧
            ringKrullDim ((hypersurfaceSlice i_Y Q hQ).presheaf.stalk x') + 1 =
              ringKrullDim (Y.presheaf.stalk (j x')) := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let U_sm : Y.Opens := ⟨Bᶜ, hB_cl.isOpen_compl⟩
  have hUsm_le : U_sm ≤ (Y ↘ Spec (.of K)).smoothLocus := fun y hy ↦ by
    by_contra hnot; exact hy (hB_sm hnot)
  have _ : SmoothOfRelativeDimension d (U_sm.ι ≫ (Y ↘ Spec (.of K))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus U_sm hUsm_le d hstalk_dim
  have hx_U0 : x_Y pt ∈ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X 0) := by
    change i_Y (x_Y pt) ∈ Proj.basicOpen (projSpaceGraded K N) (X 0)
    rw [Proj.mem_basicOpen, ← Scheme.Hom.comp_apply, hx_emb,
      coordPointZero_apply_mem_iff N one_pos (X_mem_projSpaceGraded K N 0)]
    simp
  obtain ⟨h0, hx_h0, _, hh0_sm⟩ :=
    exists_standardSmooth_basicOpen_of_mem_open i_Y U_sm d 0 hx_notB hx_U0
  let V0 := Y.basicOpen h0
  have hV0_aff : IsAffineOpen V0 :=
    ((Proj.isAffineOpen_basicOpen _ _
      (X_mem_projSpaceGraded K N 0) one_pos).preimage i_Y).basicOpen h0
  let _ : Algebra K Γ(Y, V0) := ((Y.baseRingToStructurePresheaf K).app (op V0)).hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V0) := hh0_sm.toAlgebra
  obtain ⟨G0, hG0_ne, hG0⟩ := exists_nonzero_poly_quadric_regular_at_prime (K := K) (d := d)
    (by omega) (chartCoordAlgHom i_Y 0 V0 (Y.basicOpen_le h0))
    (span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y 0 h0)
    (hV0_aff.primeIdealOf ⟨x_Y pt, hx_h0⟩).asIdeal
  refine ⟨G0, hG0_ne, fun t ht x' hxeq ↦ ?_⟩
  let Q := formLinComb (quadricMonomial K N) t
  let hQ := formLinComb_mem_graded (quadricMonomial_mem_graded N) t
  have hx'V0 : sliceProj i_Y Q hQ x' ∈ V0 := hxeq ▸ hx_h0
  obtain ⟨D, hD⟩ := hG0 t ht
  rw [← dehomogenize_formLinComb (quadricMonomial K N) 0 t] at hD
  have hD' : D (chartCoordAlgHom i_Y 0 V0 (Y.basicOpen_le h0) (TauCeti.dehomogenize 0 Q)) ∉
      (hV0_aff.primeIdealOf ⟨sliceProj i_Y Q hQ x', hx'V0⟩).asIdeal := by
    rwa [show (⟨sliceProj i_Y Q hQ x', hx'V0⟩ : (V0 : Scheme.{u})) = ⟨x_Y pt, hx_h0⟩ from
      Subtype.ext hxeq]
  exact slice_regular_and_dim_drop_at_point i_Y hQ 0 V0 hV0_aff (Y.basicOpen_le h0) x' hx'V0
    (hUsm_le (hxeq ▸ hx_notB)) (D.algebraMap_notMem_maximalIdeal_sq hD')

/-- Bad locus of a reduced pure `(d - 1)`-dimensional finite-type `K`-scheme `Z` (`d ≥ 2`). -/
private lemma exists_pure_boundary_badLocus {Z : Scheme.{u}} {d : ℕ} (hd : 2 ≤ d)
    [Z.Over (Spec (.of K))] [IsReduced Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (hZ_pure : ∀ C ∈ irreducibleComponents Z,
      topologicalKrullDim (C : Type u) = ((d - 1 : ℕ) : WithBot ℕ∞)) :
    ∃ B_Z : Set Z, IsClosed B_Z ∧
      (((Z ↘ Spec (.of K)).smoothLocus : Set Z)ᶜ) ⊆ B_Z ∧
      closedSetDimLe B_Z ((d - 2 : ℕ) : WithBot ℕ) ∧
      closedSetDimLe (Set.univ : Set Z) ((d - 1 : ℕ) : WithBot ℕ) ∧
      (∀ z : Z, z ∉ B_Z → IsClosed ({z} : Set Z) →
        ringKrullDim (Z.presheaf.stalk z) = ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  let comps : Set (Set Z) := irreducibleComponents Z
  have hcomps_fin : comps.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hZ_dim : closedSetDimLe (Set.univ : Set Z) ((d - 1 : ℕ) : WithBot ℕ) :=
    closedSetDimLe_univ_of_topologicalKrullDim_le <| by
      rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
      exact iSup_le fun C ↦ (hZ_pure C.1 C.2).le
  let pairZ : Set Z := ⋃ A ∈ comps, ⋃ B ∈ {B ∈ comps | B ≠ A}, A ∩ B
  let B_Z : Set Z := (((Z ↘ Spec (.of K)).smoothLocus : Set Z)ᶜ) ∪ pairZ
  have hBZ_cl : IsClosed B_Z :=
    ((Z ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).union
      (hcomps_fin.isClosed_biUnion fun A hA ↦
        (hcomps_fin.subset (show {B ∈ comps | B ≠ A} ⊆ comps from fun _ h ↦ h.1)).isClosed_biUnion
          fun B hB ↦ (isClosed_of_mem_irreducibleComponents A hA).inter
            (isClosed_of_mem_irreducibleComponents B hB.1))
  have hgen_sm (A : Set Z) (hA : A ∈ comps) :
      hA.1.genericPoint ∈ (Z ↘ Spec (.of K)).smoothLocus := by
    let η := hA.1.genericPoint
    have hη_gen := hA.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents A hA)
    have hcoht0 : @Order.coheight Z (specializationPreorder Z) η = 0 := by
      by_contra hne
      obtain ⟨p, hp0, hp1⟩ := @Order.exists_series_of_le_coheight Z (specializationPreorder Z) η 1
        (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))
      let y1 : Z := p ⟨1, by omega⟩
      have hlt : @LT.lt Z (specializationPreorder Z).toLT η y1 := by
        have h0 : p ⟨0, by omega⟩ = η := hp0
        rw [← h0]; exact p.strictMono (Fin.mk_lt_mk.mpr (by omega))
      obtain ⟨A', hA'_comp, hcl_sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
        (isIrreducible_singleton (x := y1)).closure
      have hA_sub : A ⊆ A' := hη_gen ▸
        (isClosed_of_mem_irreducibleComponents A' hA'_comp).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr (hcl_sub (specializes_iff_mem_closure.mp hlt.le)))
      exact hlt.not_ge (specializes_iff_mem_closure.mpr (hη_gen.symm ▸
        ((hA.eq_of_le hA'_comp.1 hA_sub).symm ▸ hcl_sub (subset_closure (Set.mem_singleton y1)))))
    rw [mem_smoothLocus_iff_isRegularLocalRing_stalk]
    have hdim0 : ringKrullDim (Z.presheaf.stalk η) = 0 := by
      rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, hcoht0]; rfl
    have hmin :
        IsLocalRing.maximalIdeal (Z.presheaf.stalk η) ∈ minimalPrimes (Z.presheaf.stalk η) := by
      rw [← Ideal.height_eq_zero_iff]
      have hle := Ideal.height_le_ringKrullDim_of_isPrime
        (I := IsLocalRing.maximalIdeal (Z.presheaf.stalk η))
      rw [hdim0] at hle; exact le_antisymm (WithBot.coe_le_coe.mp hle) bot_le
    have hmax_bot : IsLocalRing.maximalIdeal (Z.presheaf.stalk η) = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ by
        have hmem : x ∈ nilradical (Z.presheaf.stalk η) := by
          rw [nilradical_eq_sInf]; refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
          have hPle := IsLocalRing.le_maximalIdeal hP.ne_top
          exact (le_antisymm hPle (hmin.2 ⟨hP, bot_le⟩ hPle)) ▸ hx
        rwa [nilradical_eq_zero] at hmem
    let _ : Field (Z.presheaf.stalk η) := IsField.toField
      ⟨exists_pair_ne _, mul_comm, fun {a} ha ↦ by
        by_contra hnu; exact ha ((eq_bot_iff.mp hmax_bot) ((IsLocalRing.mem_maximalIdeal a).mpr
          fun hu ↦ hnu (isUnit_iff_exists_inv.mp hu)))⟩
    exact inferInstance
  have hBZ_dim : closedSetDimLe B_Z ((d - 2 : ℕ) : WithBot ℕ) := by
    have hdp : dimPred ((d - 1 : ℕ) : WithBot ℕ) = ((d - 2 : ℕ) : WithBot ℕ) := by
      rw [show d - 1 = (d - 2) + 1 by omega]; rfl
    rw [(Set.univ_inter B_Z).symm, ← hdp]
    let U_all : Set Z := Set.univ
    refine closedSetDimLe_inter_of_avoid_genericPoints isClosed_univ hZ_dim fun W hW η hη hηB ↦ ?_
    let A : Set Z := (Subtype.val : U_all → Z) '' W
    have hA_comp : A ∈ comps := by
      refine ⟨hW.1.image Subtype.val continuous_subtype_val.continuousOn, fun B hB hAB ↦ ?_⟩
      have hB_pre := isIrreducible_preimage_of_isClosedEmbedding
        isClosed_univ.isClosedEmbedding_subtypeVal hB (by simp)
      have hW_eq := hW.eq_of_le hB_pre fun x hx ↦ hAB ⟨x, hx, rfl⟩
      intro x hxB; exact ⟨⟨x, trivial⟩, hW_eq.symm ▸ hxB, rfl⟩
    have hA_cl : closure ({η} : Set Z) = A := hη
    have hη_eq : η = hA_comp.1.genericPoint :=
      hη.eq (hA_comp.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents A hA_comp))
    rcases hηB with hnsm | hpair
    · exact hnsm (hη_eq ▸ hgen_sm A hA_comp)
    · simp only [pairZ, Set.mem_iUnion] at hpair
      obtain ⟨A₁, hA₁, A₂, hA₂, hη1, hη2⟩ := hpair
      have hA_eq (B : Set Z) (hB : B ∈ comps) (hηB : η ∈ B) : A = B :=
        hA_comp.eq_of_le hB.1
          (hA_cl ▸ (isClosed_of_mem_irreducibleComponents B hB).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr hηB))
      exact hA₂.2 ((hA_eq A₂ hA₂.1 hη2).symm.trans (hA_eq A₁ hA₁ hη1))
  have hstalk_dim : ∀ z : Z, z ∉ B_Z → IsClosed ({z} : Set Z) →
      ringKrullDim (Z.presheaf.stalk z) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    intro z hz_notB hz_cl
    obtain ⟨A, hA_comp, hzA⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible _ (isIrreducible_singleton (x := z))
    have hz_in_A : z ∈ A := hzA (Set.mem_singleton z)
    let otherA : Set (Set Z) := {A' ∈ comps | A' ≠ A}
    have hother_cl : IsClosed (⋃ A' ∈ otherA, A') :=
      (hcomps_fin.subset (show otherA ⊆ comps from fun _ h ↦ h.1)).isClosed_biUnion fun A' hA' ↦
        isClosed_of_mem_irreducibleComponents A' hA'.1
    let W : Z.Opens := ⟨(⋃ A' ∈ otherA, A')ᶜ, hother_cl.isOpen_compl⟩
    have hzW : z ∈ W := fun hmem ↦ by
      simp only [Set.mem_iUnion] at hmem; obtain ⟨A', hA', hzA'⟩ := hmem
      exact hz_notB (Or.inr (Set.mem_iUnion₂.mpr ⟨A, hA_comp,
        Set.mem_iUnion₂.mpr ⟨A', hA', hz_in_A, hzA'⟩⟩))
    have hWA : (W : Set Z) ⊆ A := fun y hy ↦ by
      obtain ⟨A', hA', hyA'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
        (isIrreducible_singleton (x := y))
      by_cases h : A' = A
      · exact h ▸ hyA' (Set.mem_singleton y)
      · exact False.elim (hy (Set.mem_iUnion₂.mpr ⟨A', ⟨hA', h⟩, hyA' (Set.mem_singleton y)⟩))
    have hAW : A ∩ (W : Set Z) = (W : Set Z) := Set.inter_eq_right.mpr hWA
    have hirrW : IsIrreducible (W : Set Z) :=
      ⟨⟨z, hzW⟩, fun U V hU hV ⟨u, huW, huU⟩ ⟨v, hvW, hvV⟩ ↦
        let ⟨w, _, hw1, hw2⟩ := hA_comp.1.2 (U ∩ W) (V ∩ W) (hU.inter W.isOpen) (hV.inter W.isOpen)
          ⟨u, hWA huW, huU, huW⟩ ⟨v, hWA hvW, hvV, hvW⟩
        ⟨w, hw1.2, hw1.1, hw2.1⟩⟩
    have _ : IrreducibleSpace (W : Scheme.{u}) := Subtype.irreducibleSpace hirrW
    have hdimW : topologicalKrullDim (W : Scheme.{u}) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
      have h1 := TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
        (Z ↘ Spec (.of K)) hA_comp.1 (isClosed_of_mem_irreducibleComponents A hA_comp)
        W.isOpen ⟨z, hz_in_A, hzW⟩
      rw [hAW] at h1; exact h1.trans (hZ_pure A hA_comp)
    have hst_iso : IsIso (W.ι.stalkMap ⟨z, hzW⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 ⟨z, hzW⟩
    have hzW_cl : IsClosed ({(⟨z, hzW⟩ : (W : Scheme.{u}))} : Set (W : Scheme.{u})) := by
      have heq : ({(⟨z, hzW⟩ : (W : Scheme.{u}))} : Set (W : Scheme.{u})) = W.ι ⁻¹' {z} := by
        ext ⟨u, hu⟩; exact ⟨fun h ↦ by cases h; rfl, fun h ↦ Subtype.ext h⟩
      rw [heq]; exact hz_cl.preimage W.ι.continuous
    change ringKrullDim (Z.presheaf.stalk (W.ι ⟨z, hzW⟩)) = _
    rw [ringKrullDim_eq_of_ringEquiv (asIso (W.ι.stalkMap ⟨z, hzW⟩)).commRingCatIsoToRingEquiv,
      (TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (W.ι ≫ (Z ↘ Spec (.of K))) hzW_cl).trans hdimW]
  exact ⟨B_Z, hBZ_cl, Set.subset_union_left, hBZ_dim, hZ_dim, hstalk_dim⟩

/-- Joint `(X, Z)` quadric Bertini slicing bundle (`d - 1` curve quadrics plus top quadric). -/
structure JointQuadricBertiniSequence {N d : ℕ} {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) (x₀ : Spec (.of K) ⟶ X) where
  /-- The `d - 1` homogeneous quadrics cutting out the curve slice. -/
  Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K
  /-- The top homogeneous quadric cutting out the finite base-point scheme. -/
  lastQuadric : MvPolynomial (Fin (N + 1)) K
  hQ : ∀ i, Q i ∈ projSpaceGraded K N 2 ∧ MvPolynomial.eval (Pi.single 0 (1 : K)) (Q i) = 0
  hQ_last :
    lastQuadric ∈ projSpaceGraded K N 2 ∧ MvPolynomial.eval (Pi.single 0 (1 : K)) lastQuadric = 0
  /-- The smooth `1`-dimensional Bertini curve slice `Y_curve ↪ X`. -/
  curve : Scheme.{u}
  /-- Structure morphism of `curve` over `Spec K`. -/
  overYc : curve.Over (Spec (.of K))
  /-- Closed immersion of `curve` into `X`. -/
  curveImm : curve ⟶ X
  /-- Rational point lift of `x₀` to `curve`. -/
  curvePoint : Spec (.of K) ⟶ curve
  hj_curve_cl : IsClosedImmersion curveImm
  hj_curve_over : curveImm.IsOver (Spec (.of K))
  hYc_sm1 : SmoothOfRelativeDimension 1 (curve ↘ Spec (.of K))
  hYc_in_Xsm : ∀ y : curve, curveImm y ∈ (X ↘ Spec (.of K)).smoothLocus
  hx_curve : curvePoint ≫ curveImm = x₀
  /-- The finite smooth `0`-dimensional intersection `ptScheme = curve ∩ V₊(lastQuadric)`. -/
  ptScheme : Scheme.{u}
  /-- Structure morphism of `ptScheme` over `Spec K`. -/
  overYp : ptScheme.Over (Spec (.of K))
  /-- Closed immersion of `ptScheme` into `X`. -/
  ptImm : ptScheme ⟶ X
  /-- Rational point lift of `x₀` to `ptScheme`. -/
  ptPoint : Spec (.of K) ⟶ ptScheme
  hj_pt_cl : IsClosedImmersion ptImm
  hj_pt_over : ptImm.IsOver (Spec (.of K))
  hYp_sm0 : SmoothOfRelativeDimension 0 (ptScheme ↘ Spec (.of K))
  hYp_fin : Finite ptScheme
  hx_pt : ptPoint ≫ ptImm = x₀
  /-- The finite smooth boundary intersection `boundarySlice = curve ∩ Z`. -/
  boundarySlice : Scheme.{u}
  /-- Structure morphism of `boundarySlice` over `Spec K`. -/
  overZc : boundarySlice.Over (Spec (.of K))
  /-- Closed immersion of `boundarySlice` into `Z`. -/
  boundarySliceImm : boundarySlice ⟶ Z
  /-- Closed immersion of `boundarySlice` into `curve`. -/
  boundarySliceToCurve : boundarySlice ⟶ curve
  hj_Zc_cl : IsClosedImmersion boundarySliceImm
  hj_Zc_over : boundarySliceImm.IsOver (Spec (.of K))
  hZc_sm0 : SmoothOfRelativeDimension 0 (boundarySlice ↘ Spec (.of K))
  hZc_fin : Finite boundarySlice
  hpb_Zc : IsPullback boundarySliceImm boundarySliceToCurve i_Z curveImm
  hZc_reg : ∀ w : boundarySlice, IsRegularLocalRing (Z.presheaf.stalk (boundarySliceImm w)) ∧
    ringKrullDim (Z.presheaf.stalk (boundarySliceImm w)) = ((d - 1 : ℕ) : WithBot ℕ∞)
  hZ_disj_pt : ∀ z : Z, i_Z z ∉ Set.range ptImm
  hker_curve : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
    (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    curveImm.ker.ideal U = Ideal.span (Set.range (fun i : Fin (d - 1) ↦
      chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (Q i))))
  hker_pt : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
    (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    ptImm.ker.ideal U = Ideal.span (Set.range (fun i : Fin (d - 1 + 1) ↦
      chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (N + 1)) K) Q lastQuadric i))))
  hrange_pt : ∀ z : X, z ∈ Set.range ptImm ↔
    (∀ i : Fin (d - 1), Q i ∈ (i_X z).asHomogeneousIdeal) ∧
      lastQuadric ∈ (i_X z).asHomogeneousIdeal

private structure JointBertiniState {N : ℕ} (X Z : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) [Scheme.Hom.IsOver i_Z (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X) (B_Z : Set Z) (d k : ℕ) where
  Q : Fin k → MvPolynomial (Fin (N + 1)) K
  hQ : ∀ i, Q i ∈ projSpaceGraded K N 2 ∧ MvPolynomial.eval (Pi.single 0 (1 : K)) (Q i) = 0
  Y : Scheme.{u}
  overY : Y.Over (Spec (.of K))
  hY_lft : LocallyOfFiniteType (Y ↘ Spec (.of K))
  jY : Y ⟶ X
  hjY_cl : IsClosedImmersion jY
  hjY_over : jY.IsOver (Spec (.of K))
  xY : Spec (.of K) ⟶ Y
  hxY_j : xY ≫ jY = x₀
  hBY_sm : (((Y ↘ Spec (.of K)).smoothLocus : Set Y)ᶜ) ⊆
    jY ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)
  hBY_dim : closedSetDimLe (jY ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ))
    (dimPred^[k] ((d - 2 : ℕ) : WithBot ℕ))
  hY_dim : closedSetDimLe (Set.univ : Set Y) (dimPred^[k] (d : WithBot ℕ))
  hY_stalk : ∀ y : Y, jY y ∈ (X ↘ Spec (.of K)).smoothLocus → IsClosed ({y} : Set Y) →
    ringKrullDim (Y.presheaf.stalk y) = ((d - k : ℕ) : WithBot ℕ∞)
  hY_ker : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
    (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    jY.ker.ideal U = Ideal.span (Set.range (fun i : Fin k ↦
      chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (Q i))))
  hY_range : ∀ z : X, z ∈ Set.range jY ↔ ∀ i : Fin k, Q i ∈ (i_X z).asHomogeneousIdeal
  W : Scheme.{u}
  overW : W.Over (Spec (.of K))
  hW_lft : LocallyOfFiniteType (W ↘ Spec (.of K))
  jW : W ⟶ Z
  jWY : W ⟶ Y
  hjW_cl : IsClosedImmersion jW
  hjW_over : jW.IsOver (Spec (.of K))
  hpbW : IsPullback jW jWY i_Z jY
  hBW_sm : (((W ↘ Spec (.of K)).smoothLocus : Set W)ᶜ) ⊆ jW ⁻¹' B_Z
  hBW_dim : closedSetDimLe (jW ⁻¹' B_Z) (dimPred^[k] ((d - 2 : ℕ) : WithBot ℕ))
  hW_dim : closedSetDimLe (Set.univ : Set W) (dimPred^[k] ((d - 1 : ℕ) : WithBot ℕ))
  hW_stalk : ∀ w : W, jW w ∉ B_Z → IsClosed ({w} : Set W) →
    ringKrullDim (W.presheaf.stalk w) = ((d - 1 - k : ℕ) : WithBot ℕ∞)

/-- **Joint `(X, Z)` quadric Bertini sequence**: simultaneously slices a normal integral projective
variety `X ↪ ℙᴺ` of dimension `d ≥ 2` centered at a regular point `x₀ ↦ [1 : 0 : … : 0]` and a
pure `(d - 1)`-dimensional reduced closed boundary `i_Z : Z ↪ X` avoiding `x₀` by `d` quadrics
vanishing at `[1 : 0 : … : 0]`. -/
theorem exists_joint_quadric_bertini_sequence {N d : ℕ} (hd : 2 ≤ d) {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))] [IsReduced Z]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) [IsClosedImmersion i_Z] [Scheme.Hom.IsOver i_Z (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X) (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hx₀_notZ : x₀ (IsLocalRing.closedPoint K) ∉ Set.range i_Z)
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞))
    (hZ_pure : ∀ C ∈ irreducibleComponents Z,
      topologicalKrullDim (C : Type u) = ((d - 1 : ℕ) : WithBot ℕ∞)) :
    Nonempty (JointQuadricBertiniSequence (d := d) i_X i_Z x₀) := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hx₀_sm : x₀ pt ∈ (X ↘ Spec (.of K)).smoothLocus :=
    (mem_smoothLocus_iff_isRegularLocalRing_stalk _).mpr (Scheme.mem_regularLocus.mp hx₀_reg)
  have _ : IsNoetherian Z := isNoetherian_of_finiteType i_Z
  have _ : LocallyOfFiniteType (Z ↘ Spec (.of K)) := by
    rw [← comp_over i_Z (Spec (.of K))]; infer_instance
  obtain ⟨B_Z, hBZ_cl, hsm_sub_B, hBZ_dim, hZ_dim, hZ_stalk⟩ :=
    exists_pure_boundary_badLocus (K := K) hd hZ_pure
  have hZ_ne0 (w : Z) : (i_Z ≫ i_X) w ≠ coordPointZero K N pt := fun heq ↦
    hx₀_notZ ⟨w, i_X.isClosedEmbedding.injective (heq.trans (by rw [← hx₀_emb]; rfl))⟩
  have hstep : ∀ {k : ℕ}, k < d - 1 →
      JointBertiniState X Z i_X i_Z x₀ B_Z d k →
      Nonempty (JointBertiniState X Z i_X i_Z x₀ B_Z d (k + 1)) := by
    intro k hk S
    let _ := S.overY; have _ := S.hY_lft; have _ := S.hjY_cl; have _ := S.hjY_over
    let _ := S.overW; have _ := S.hW_lft; have _ := S.hjW_cl; have _ := S.hjW_over
    have _ : IsNoetherian S.Y := isNoetherian_of_finiteType S.jY
    have _ : IsNoetherian S.W := isNoetherian_of_finiteType S.jW
    let i_Y : S.Y ⟶ projSpace K N := S.jY ≫ i_X
    let i_W : S.W ⟶ projSpace K N := S.jW ≫ i_Z ≫ i_X
    have hxY_over : S.xY ≫ (S.Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [← comp_over S.jY (Spec (.of K)), ← Category.assoc, S.hxY_j, hx₀_over]
    have hxY_emb : S.xY ≫ i_Y = coordPointZero K N := by rw [← Category.assoc, S.hxY_j, hx₀_emb]
    have hxY_cl := isClosed_singleton_of_section_over_projSpace i_Y S.xY hxY_over
    let BY : Set S.Y := S.jY ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)
    have hBY_cl : IsClosed BY :=
      ((X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).preimage S.jY.continuous
    have hxY_notBY : S.xY pt ∉ BY := by
      change ¬ (S.jY (S.xY pt) ∉ (X ↘ Spec (.of K)).smoothLocus)
      rw [not_not, ← Scheme.Hom.comp_apply, S.hxY_j]; exact hx₀_sm
    let BW : Set S.W := S.jW ⁻¹' B_Z
    have hBW_cl : IsClosed BW := hBZ_cl.preimage S.jW.continuous
    obtain ⟨G1, hG1_ne, hG1⟩ := exists_quadric_poly_regular_at_origin i_Y S.xY hxY_emb
      BY hBY_cl S.hBY_sm hxY_notBY (by omega : 1 ≤ d - k)
      (fun y hy hcl ↦ S.hY_stalk y (by simpa [BY] using hy) hcl)
    obtain ⟨G2, hG2_ne, hG2⟩ := exists_quadric_poly_smooth_offOrigin i_Y BY hBY_cl S.hBY_sm (d - k)
      (fun y hy hcl ↦ S.hY_stalk y (by simpa [BY] using hy) hcl)
    obtain ⟨G3, hG3_ne, hG3⟩ := exists_quadric_poly_avoid_closed i_Y BY hBY_cl S.hBY_dim
      fun W _ η hη heq ↦ hxY_notBY <|
        (i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hxY_emb]; rfl))) ▸
          (by obtain ⟨⟨y, hy⟩, _, rfl⟩ : η ∈ (Subtype.val : BY → S.Y) '' W :=
                hη ▸ subset_closure (Set.mem_singleton η)
              exact hy)
    obtain ⟨G4, hG4_ne, hG4⟩ := exists_quadric_poly_avoid_closed i_Y Set.univ isClosed_univ S.hY_dim
      fun W hW η hη heq ↦ not_isGenericPoint_of_stalk_dim_pos hxY_cl (by omega : 1 ≤ d - k)
        (S.hY_stalk (S.xY pt) (by simpa [BY] using hxY_notBY) hxY_cl) W hW
        ((i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hxY_emb]; rfl))) ▸ hη)
    obtain ⟨G5, hG5_ne, hG5⟩ := exists_quadric_poly_smooth_offOrigin i_W BW hBW_cl S.hBW_sm
      (d - 1 - k) S.hW_stalk
    obtain ⟨G6, hG6_ne, hG6⟩ := exists_quadric_poly_avoid_closed i_W BW hBW_cl S.hBW_dim
      fun _ _ η _ ↦ hZ_ne0 (S.jW η)
    obtain ⟨G7, hG7_ne, hG7⟩ := exists_quadric_poly_avoid_closed i_W Set.univ isClosed_univ
      S.hW_dim fun _ _ η _ ↦ hZ_ne0 (S.jW η)
    obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_ne_zero <|
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hG1_ne hG2_ne) hG3_ne) hG4_ne) hG5_ne) hG6_ne) hG7_ne
    have hsp : ∀ {A B : MvPolynomial (QuadricIdx N) K}, MvPolynomial.eval t (A * B) ≠ 0 →
        MvPolynomial.eval t A ≠ 0 ∧ MvPolynomial.eval t B ≠ 0 := fun h ↦ by
      rw [map_mul] at h; exact mul_ne_zero_iff.mp h
    have ht16 := (hsp ht).1; have ht7 := (hsp ht).2; have ht15 := (hsp ht16).1
    have ht6 := (hsp ht16).2; have ht14 := (hsp ht15).1; have ht5 := (hsp ht15).2
    have ht13 := (hsp ht14).1; have ht4 := (hsp ht14).2; have ht12 := (hsp ht13).1
    have ht3 := (hsp ht13).2; have ht1 := (hsp ht12).1; have ht2 := (hsp ht12).2
    let Q_n := formLinComb (quadricMonomial K N) t
    let hQ_n := formLinComb_mem_graded (quadricMonomial_mem_graded N) t
    let hQ_n0 := eval_zeroPoint_quadricLinComb N t
    let jY_s := sliceProj i_Y Q_n hQ_n; let jW_s := sliceProj i_W Q_n hQ_n
    let _ : (hypersurfaceSlice i_Y Q_n hQ_n).Over (Spec (.of K)) := ⟨jY_s ≫ (S.Y ↘ Spec (.of K))⟩
    let _ : (hypersurfaceSlice i_W Q_n hQ_n).Over (Spec (.of K)) := ⟨jW_s ≫ (S.W ↘ Spec (.of K))⟩
    obtain ⟨xY', hxY'⟩ := slice_lift_section_of_eval_zero i_Y hxY_over hxY_emb hQ_n hQ_n0
    have hY_reg (x' : hypersurfaceSlice i_Y Q_n hQ_n) (hx'B : jY_s x' ∉ BY) :
        x' ∈ (jY_s ≫ (S.Y ↘ Spec (.of K))).smoothLocus ∧
          ringKrullDim ((hypersurfaceSlice i_Y Q_n hQ_n).presheaf.stalk x') + 1 =
            ringKrullDim (S.Y.presheaf.stalk (jY_s x')) := by
      by_cases hxeq : jY_s x' = S.xY pt
      · exact hG1 t ht1 x' hxeq
      · exact hG2 t ht2 x' hx'B fun heq ↦
          hxeq (i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hxY_emb]; rfl)))
    have hW_reg (w' : hypersurfaceSlice i_W Q_n hQ_n) (hw'B : jW_s w' ∉ BW) :
        w' ∈ (jW_s ≫ (S.W ↘ Spec (.of K))).smoothLocus ∧
          ringKrullDim ((hypersurfaceSlice i_W Q_n hQ_n).presheaf.stalk w') + 1 =
            ringKrullDim (S.W.presheaf.stalk (jW_s w')) :=
      hG5 t ht5 w' hw'B (hZ_ne0 (S.jW (jW_s w')))
    have hWY_i : S.jWY ≫ i_Y = i_W := by
      dsimp only [i_Y, i_W]; rw [← Category.assoc, ← S.hpbW.w, Category.assoc]
    let jW'Y' : hypersurfaceSlice i_W Q_n hQ_n ⟶ hypersurfaceSlice i_Y Q_n hQ_n :=
      pullback.lift (jW_s ≫ S.jWY) (pullback.snd i_W _)
        (by rw [Category.assoc, hWY_i]; exact pullback.condition)
    have hpb_top : IsPullback jW_s jW'Y' S.jWY jY_s :=
      (IsPullback.of_right (by
        simpa [jW'Y', jW_s, hWY_i] using (IsPullback.of_hasPullback i_W
          (homogIdealClosedIncl (quadricHomogIdeal Q_n hQ_n))).flip)
        (by simp [jW'Y']) (IsPullback.of_hasPullback i_Y
          (homogIdealClosedIncl (quadricHomogIdeal Q_n hQ_n))).flip).flip
    refine ⟨{
      Q := Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (N + 1)) K) S.Q Q_n
      hQ := Fin.lastCases (by simpa using And.intro hQ_n hQ_n0) (fun i ↦ by simpa using S.hQ i)
      Y := hypersurfaceSlice i_Y Q_n hQ_n, overY := inferInstance
      hY_lft := inferInstanceAs (LocallyOfFiniteType (jY_s ≫ (S.Y ↘ Spec (.of K))))
      jY := jY_s ≫ S.jY, hjY_cl := inferInstance
      hjY_over := ⟨by change (jY_s ≫ S.jY) ≫ (X ↘ Spec (.of K)) = jY_s ≫ (S.Y ↘ Spec (.of K))
                      rw [Category.assoc, comp_over S.jY (Spec (.of K))]⟩
      xY := xY', hxY_j := by rw [← Category.assoc, hxY', S.hxY_j]
      hBY_sm := fun x' hx' ↦ by by_contra hnot; exact hx' (hY_reg x' hnot).1
      hBY_dim := by rw [Function.iterate_succ_apply']; exact hG3 t ht3
      hY_dim := by rw [Function.iterate_succ_apply']; exact hG4 t ht4
      hY_stalk := fun x' hx' hx'_cl ↦ by
        have hdrop := (hY_reg x' (by simpa [BY] using hx')).2
        rw [S.hY_stalk (jY_s x') hx' (by simpa using jY_s.isClosedEmbedding.isClosedMap _ hx'_cl)]
          at hdrop
        have h1 := dim_sub_one_of_add_one (by omega : 1 ≤ d - k) hdrop
        rwa [show d - k - 1 = d - (k + 1) by omega] at h1
      hY_ker := fun l U hUle ↦ by
        rw [ker_ideal_sliceProj_comp i_X S.jY hQ_n l U hUle, S.hY_ker l U hUle]
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        have hsn := ideal_span_snoc (fun i : Fin k ↦
          chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (S.Q i)))
          (chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l Q_n))
        rw [hsn]; congr 1; ext a; simp only [Set.mem_range]
        exact exists_congr fun i ↦ Fin.lastCases (by simp) (fun i0 ↦ by simp) i
      hY_range := fun z ↦ ⟨fun ⟨w, hw⟩ i ↦ Fin.lastCases
          (by subst hw; simp only [Fin.snoc_last]
              exact (mem_range_sliceProj_iff i_Y Q_n hQ_n _).mp (Set.mem_range_self w))
          (fun i0 ↦ by
            subst hw; simp only [Fin.snoc_castSucc]; exact (S.hY_range _).mp ⟨_, rfl⟩ i0) i,
        fun hall ↦ by
          obtain ⟨y, rfl⟩ := (S.hY_range z).mpr fun i0 ↦ by simpa using hall i0.castSucc
          obtain ⟨w, rfl⟩ := (mem_range_sliceProj_iff i_Y Q_n hQ_n y).mpr (by
            change Q_n ∈ (i_X (S.jY y)).asHomogeneousIdeal
            simpa using hall (Fin.last k))
          exact ⟨w, rfl⟩⟩
      W := hypersurfaceSlice i_W Q_n hQ_n, overW := inferInstance
      hW_lft := inferInstanceAs (LocallyOfFiniteType (jW_s ≫ (S.W ↘ Spec (.of K))))
      jW := jW_s ≫ S.jW, jWY := jW'Y', hjW_cl := inferInstance
      hjW_over := ⟨by change (jW_s ≫ S.jW) ≫ (Z ↘ Spec (.of K)) = jW_s ≫ (S.W ↘ Spec (.of K))
                      rw [Category.assoc, comp_over S.jW (Spec (.of K))]⟩
      hpbW := hpb_top.paste_horiz S.hpbW
      hBW_sm := fun w' hw' ↦ by by_contra hnot; exact hw' (hW_reg w' hnot).1
      hBW_dim := by rw [Function.iterate_succ_apply']; exact hG6 t ht6
      hW_dim := by rw [Function.iterate_succ_apply']; exact hG7 t ht7
      hW_stalk := fun w' hw' hw'_cl ↦ by
        have hdrop := (hW_reg w' hw').2
        rw [S.hW_stalk (jW_s w') hw' (by simpa using jW_s.isClosedEmbedding.isClosedMap _ hw'_cl)]
          at hdrop
        have h1 := dim_sub_one_of_add_one (by omega : 1 ≤ d - 1 - k) hdrop
        rwa [show d - 1 - k - 1 = d - 1 - (k + 1) by omega] at h1 }⟩
  have hS0 : Nonempty (JointBertiniState X Z i_X i_Z x₀ B_Z d 0) := ⟨{
    Q := Fin.elim0, hQ := fun i ↦ Fin.elim0 i
    Y := X, overY := inferInstance, hY_lft := inferInstance, jY := 𝟙 X, hjY_cl := inferInstance
    hjY_over := inferInstance, xY := x₀, hxY_j := Category.comp_id x₀, hBY_sm := subset_rfl
    hBY_dim := closedSetDimLe_singularLocus_of_isNormalScheme hd hdim.le
    hY_dim := closedSetDimLe_univ_of_topologicalKrullDim_le hdim.le
    hY_stalk := fun y _ hy_cl ↦ by
      rw [Nat.sub_zero, ← hdim]
      exact TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of K)) hy_cl
    hY_ker := fun _ U _ ↦ by
      dsimp only; rw [Scheme.Hom.ker_apply, Set.range_eq_empty, Ideal.span_empty]; ext a
      change (Scheme.Hom.app (𝟙 X) U.1).hom a = 0 ↔ a = 0; simp only [Scheme.Hom.id_app]; rfl
    hY_range := fun z ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨z, rfl⟩⟩
    W := Z, overW := inferInstance, hW_lft := inferInstance, jW := 𝟙 Z, jWY := i_Z
    hjW_cl := inferInstance, hjW_over := inferInstance, hpbW := IsPullback.of_horiz_isIso ⟨by simp⟩
    hBW_sm := hsm_sub_B, hBW_dim := hBZ_dim, hW_dim := hZ_dim, hW_stalk := hZ_stalk }⟩
  have hSk : ∀ k ≤ d - 1, Nonempty (JointBertiniState X Z i_X i_Z x₀ B_Z d k) := by
    intro k; induction k with
    | zero => exact fun _ ↦ hS0
    | succ k ih => intro hk; obtain ⟨S⟩ := ih (by omega); exact hstep (by omega) S
  obtain ⟨Sc⟩ := hSk (d - 1) le_rfl
  let _ := Sc.overY; have _ := Sc.hY_lft; have _ := Sc.hjY_cl; have _ := Sc.hjY_over
  let _ := Sc.overW; have _ := Sc.hW_lft; have _ := Sc.hjW_cl; have _ := Sc.hjW_over
  have _ : IsNoetherian Sc.Y := isNoetherian_of_finiteType Sc.jY
  have _ : IsNoetherian Sc.W := isNoetherian_of_finiteType Sc.jW
  have hiter_bot : dimPred^[d - 1] ((d - 2 : ℕ) : WithBot ℕ) = ⊥ := by
    rw [show d - 1 = (d - 2) + 1 by omega]; exact dimPred_iterate_eq_bot (d - 2)
  have hBY_empty : Sc.jY ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) = ∅ := by
    rw [← closedSetDimLe_bot_iff
      (((X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).preimage Sc.jY.continuous)]
    have h := Sc.hBY_dim; rwa [hiter_bot] at h
  have hjc_sm : ∀ y : Sc.Y, Sc.jY y ∈ (X ↘ Spec (.of K)).smoothLocus := fun y ↦ by
    by_contra hnot; exact (hBY_empty ▸ hnot : y ∈ (∅ : Set Sc.Y))
  have hYc_sm : Smooth (Sc.Y ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]; refine eq_top_iff.mpr fun y _ ↦ ?_
    by_contra hnot; exact (hBY_empty ▸ Sc.hBY_sm hnot : y ∈ (∅ : Set Sc.Y))
  have hYc_sm1 : SmoothOfRelativeDimension 1 (Sc.Y ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 1).mpr
      ⟨hYc_sm, fun y hcl ↦ by
        have h := Sc.hY_stalk y (hjc_sm y) hcl; rwa [show d - (d - 1) = 1 by omega] at h⟩
  have hBW_empty : Sc.jW ⁻¹' B_Z = ∅ := by
    rw [← closedSetDimLe_bot_iff (hBZ_cl.preimage Sc.jW.continuous)]
    have h := Sc.hBW_dim; rwa [hiter_bot] at h
  have hW_notB : ∀ w : Sc.W, Sc.jW w ∉ B_Z := fun w hw ↦ (hBW_empty ▸ hw : w ∈ (∅ : Set Sc.W))
  have hW_sm : Smooth (Sc.W ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]; refine eq_top_iff.mpr fun w _ ↦ ?_
    by_contra hnot; exact (hBW_empty ▸ Sc.hBW_sm hnot : w ∈ (∅ : Set Sc.W))
  have hW_sm0 : SmoothOfRelativeDimension 0 (Sc.W ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 0).mpr
      ⟨hW_sm, fun w hcl ↦ by
        have h := Sc.hW_stalk w (hW_notB w) hcl; rwa [show d - 1 - (d - 1) = 0 by omega] at h⟩
  have hW_dim0 : closedSetDimLe (Set.univ : Set Sc.W) (0 : WithBot ℕ) := by
    have h := Sc.hW_dim; rw [dimPred_iterate_sub (d - 1) (d - 1) le_rfl, Nat.sub_self] at h; exact h
  have hW_fin : Finite Sc.W := finite_of_closedSetDimLe_zero hW_dim0
  let i_Yc : Sc.Y ⟶ projSpace K N := Sc.jY ≫ i_X
  have hxYc_over : Sc.xY ≫ (Sc.Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [← comp_over Sc.jY (Spec (.of K)), ← Category.assoc, Sc.hxY_j, hx₀_over]
  have hxYc_emb : Sc.xY ≫ i_Yc = coordPointZero K N := by rw [← Category.assoc, Sc.hxY_j, hx₀_emb]
  have hxYc_cl := isClosed_singleton_of_section_over_projSpace i_Yc Sc.xY hxYc_over
  have hYc_stalk := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (Sc.Y ↘ Spec (.of K)) 1).mp hYc_sm1).2
  obtain ⟨G1, hG1_ne, hG1⟩ := exists_quadric_poly_regular_at_origin i_Yc Sc.xY hxYc_emb
    ∅ isClosed_empty (by simp [Scheme.Hom.smoothLocus_eq_top]) (Set.notMem_empty _) le_rfl
    (fun y _ hcl ↦ hYc_stalk y hcl)
  obtain ⟨G2, hG2_ne, hG2⟩ := exists_quadric_poly_smooth_offOrigin i_Yc ∅ isClosed_empty
    (by simp [Scheme.Hom.smoothLocus_eq_top]) 1 (fun y _ hcl ↦ hYc_stalk y hcl)
  obtain ⟨G3, hG3_ne, hG3⟩ := exists_quadric_poly_avoid_closed i_Yc Set.univ isClosed_univ Sc.hY_dim
    fun W hW η hη heq ↦ not_isGenericPoint_of_stalk_dim_pos hxYc_cl le_rfl
      (hYc_stalk _ hxYc_cl) W hW
      ((i_Yc.isClosedEmbedding.injective (heq.trans (by rw [← hxYc_emb]; rfl))) ▸ hη)
  let _ : Fintype Sc.W := Fintype.ofFinite Sc.W
  choose G_w hGw_ne hGw using fun w : Sc.W ↦
    exists_quadric_avoid_point (Sc.jW ≫ i_Z ≫ i_X) w (hZ_ne0 (Sc.jW w))
  obtain ⟨tL, htL⟩ := exists_eval_ne_zero_of_ne_zero <|
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG1_ne hG2_ne) hG3_ne)
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hGw_ne w)
  have hspL : ∀ {A B : MvPolynomial (QuadricIdx N) K}, MvPolynomial.eval tL (A * B) ≠ 0 →
      MvPolynomial.eval tL A ≠ 0 ∧ MvPolynomial.eval tL B ≠ 0 := fun h ↦ by
    rw [map_mul] at h; exact mul_ne_zero_iff.mp h
  have htL13 := (hspL htL).1; have htL_w := (hspL htL).2
  have htL12 := (hspL htL13).1; have htL3 := (hspL htL13).2
  have htL1 := (hspL htL12).1; have htL2 := (hspL htL12).2
  let Q_last := formLinComb (quadricMonomial K N) tL
  let hQ_last := formLinComb_mem_graded (quadricMonomial_mem_graded N) tL
  let hQ_last0 := eval_zeroPoint_quadricLinComb N tL
  let Y_pt := hypersurfaceSlice i_Yc Q_last hQ_last; let j_step := sliceProj i_Yc Q_last hQ_last
  let _ : Y_pt.Over (Spec (.of K)) := ⟨j_step ≫ (Sc.Y ↘ Spec (.of K))⟩
  have _ : LocallyOfFiniteType (Y_pt ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (j_step ≫ (Sc.Y ↘ Spec (.of K))))
  let j_pt : Y_pt ⟶ X := j_step ≫ Sc.jY
  obtain ⟨x_pt, hx_pt⟩ := slice_lift_section_of_eval_zero i_Yc hxYc_over hxYc_emb hQ_last hQ_last0
  have hYp_reg (x' : Y_pt) :
      x' ∈ (Y_pt ↘ Spec (.of K)).smoothLocus ∧
        ringKrullDim (Y_pt.presheaf.stalk x') + 1 =
          ringKrullDim (Sc.Y.presheaf.stalk (j_step x')) := by
    by_cases hxeq : j_step x' = Sc.xY pt
    · exact hG1 tL htL1 x' hxeq
    · exact hG2 tL htL2 x' (Set.notMem_empty _) fun heq ↦
        hxeq (i_Yc.isClosedEmbedding.injective (heq.trans (by rw [← hxYc_emb]; rfl)))
  have hYp_sm : Smooth (Y_pt ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]; exact eq_top_iff.mpr fun x' _ ↦ (hYp_reg x').1
  have hYp_sm0 : SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 0).mpr
      ⟨hYp_sm, fun x' hcl ↦ by
        have hdrop := (hYp_reg x').2
        rw [hYc_stalk _ (by simpa using j_step.isClosedEmbedding.isClosedMap {x'} hcl)] at hdrop
        exact dim_sub_one_of_add_one le_rfl hdrop⟩
  have _ : IsNoetherian Y_pt := isNoetherian_of_finiteType j_step
  have hYp_fin : Finite Y_pt := finite_of_closedSetDimLe_zero (by
    have h := hG3 tL htL3
    rw [← Function.iterate_succ_apply' dimPred (d - 1),
      dimPred_iterate_sub d (d - 1 + 1) (by omega), show d - (d - 1 + 1) = 0 by omega] at h
    exact h)
  have hQ_range_pt : ∀ z : X, z ∈ Set.range j_pt ↔
      (∀ i : Fin (d - 1), Sc.Q i ∈ (i_X z).asHomogeneousIdeal) ∧
        Q_last ∈ (i_X z).asHomogeneousIdeal := fun z ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨(Sc.hY_range z).mp ⟨j_step w, hw⟩,
        hw ▸ (mem_range_sliceProj_iff i_Yc Q_last hQ_last _).mp (Set.mem_range_self w)⟩,
     fun ⟨h1, h2⟩ ↦ by
       obtain ⟨y, rfl⟩ := (Sc.hY_range z).mpr h1
       obtain ⟨w, rfl⟩ := (mem_range_sliceProj_iff i_Yc Q_last hQ_last y).mpr h2
       exact ⟨w, rfl⟩⟩
  have hZ_disj_pt : ∀ z : Z, i_Z z ∉ Set.range j_pt := by
    rintro z ⟨u, hu⟩
    obtain ⟨w₀, hw₀z, _⟩ := Scheme.Pullback.exists_preimage_pullback z (j_step u) hu.symm
    let w : Sc.W := Sc.hpbW.isoPullback.inv w₀
    have hwz : Sc.jW w = z := by
      change (Sc.hpbW.isoPullback.inv ≫ Sc.jW) w₀ = z
      rw [Sc.hpbW.isoPullback_inv_fst]; exact hw₀z
    have hQl : Q_last ∈ ((Sc.jW ≫ i_Z ≫ i_X) w).asHomogeneousIdeal := by
      have h1 : (Sc.jW ≫ i_Z ≫ i_X) w = i_X (i_Z z) := by
        change i_X (i_Z (Sc.jW w)) = _; rw [hwz]
      rw [h1]; exact ((hQ_range_pt (i_Z z)).mp ⟨u, hu⟩).2
    exact hGw w tL (fun h0 ↦ htL_w (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ w) h0)) hQl
  refine ⟨{
    Q := Sc.Q, lastQuadric := Q_last, hQ := Sc.hQ, hQ_last := ⟨hQ_last, hQ_last0⟩
    curve := Sc.Y, overYc := Sc.overY, curveImm := Sc.jY, curvePoint := Sc.xY
    hj_curve_cl := Sc.hjY_cl, hj_curve_over := Sc.hjY_over, hYc_sm1 := hYc_sm1
    hYc_in_Xsm := hjc_sm, hx_curve := Sc.hxY_j
    ptScheme := Y_pt, overYp := inferInstance, ptImm := j_pt, ptPoint := x_pt
    hj_pt_cl := inferInstance
    hj_pt_over := ⟨by change (j_step ≫ Sc.jY) ≫ (X ↘ Spec (.of K)) = j_step ≫ (Sc.Y ↘ Spec (.of K))
                      rw [Category.assoc, comp_over Sc.jY (Spec (.of K))]⟩
    hYp_sm0 := hYp_sm0, hYp_fin := hYp_fin, hx_pt := by rw [← Category.assoc, hx_pt, Sc.hxY_j]
    boundarySlice := Sc.W, overZc := Sc.overW, boundarySliceImm := Sc.jW
    boundarySliceToCurve := Sc.jWY, hj_Zc_cl := Sc.hjW_cl, hj_Zc_over := Sc.hjW_over
    hZc_sm0 := hW_sm0, hZc_fin := hW_fin, hpb_Zc := Sc.hpbW
    hZc_reg := fun w ↦
      ⟨(mem_smoothLocus_iff_isRegularLocalRing_stalk _).mp
        (by by_contra hnot; exact hW_notB w (hsm_sub_B hnot)),
       hZ_stalk (Sc.jW w) (hW_notB w) (by
         simpa using Sc.jW.isClosedEmbedding.isClosedMap {w}
           (isClosed_singleton_of_closedSetDimLe_zero hW_dim0 w))⟩
    hZ_disj_pt := hZ_disj_pt, hker_curve := Sc.hY_ker
    hker_pt := fun l U hUle ↦ by
      dsimp only [j_pt]
      rw [ker_ideal_sliceProj_comp i_X Sc.jY hQ_last l U hUle, Sc.hY_ker l U hUle]
      let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      rw [ideal_span_snoc (fun i : Fin (d - 1) ↦
        chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (Sc.Q i)))
        (chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l Q_last))]
      congr 1; ext a; simp only [Set.mem_range]
      exact exists_congr fun i ↦ by refine Fin.lastCases ?_ (fun i0 ↦ ?_) i <;> simp
    hrange_pt := hQ_range_pt }⟩

/-- **All-quadric transverse curve slicing**: given a smooth integral projective curve `C ↪ ℙᴺ`
over an algebraically closed field `K` and a finite set `F_avoid` of points of `C`, there exists a
quadric `Q_top ∈ K[X₀, …, Xₙ]₂` not vanishing at any point of `F_avoid` such that
`Y_∞ := C ∩ V₊(Q_top)` is nonempty, finite, and smooth of relative dimension `0`. -/
theorem exists_top_quadric_transverse {N : ℕ} {C : Scheme.{u}}
    [C.Over (Spec (.of K))] [IsIntegral C] [IsNoetherian C]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    (i_C : C ⟶ projSpace K N) [IsClosedImmersion i_C] [i_C.IsOver (Spec (.of K))]
    (F_avoid : Finset C) :
    ∃ (Q_top : MvPolynomial (Fin (N + 1)) K) (hQ : Q_top ∈ projSpaceGraded K N 2),
      (∀ y ∈ F_avoid, Q_top ∉ (i_C y).asHomogeneousIdeal) ∧
      let Y_inf := hypersurfaceSlice i_C Q_top hQ
      let _ : Y_inf.Over (Spec (.of K)) := ⟨sliceProj i_C Q_top hQ ≫ (C ↘ Spec (.of K))⟩
      Nonempty Y_inf ∧ Finite Y_inf ∧ SmoothOfRelativeDimension 0 (Y_inf ↘ Spec (.of K)) := by
  have hC_sm : Smooth (C ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have hC_prop : IsProper (C ↘ Spec (.of K)) := by
    rw [← comp_over i_C (Spec (.of K))]; infer_instance
  have hC_stalk := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (C ↘ Spec (.of K)) 1).mp inferInstance).2
  have _ : SmoothOfRelativeDimension 1 ((⊤ : C.Opens).ι ≫ (C ↘ Spec (.of K))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus ⊤
      (by rw [Scheme.Hom.smoothLocus_eq_top]) 1 (fun y _ hcl ↦ hC_stalk y hcl)
  obtain ⟨G_sm, hGsm_ne, hGsm⟩ := exists_poly_smooth_on_subset 1 i_C (allQuadricMonomial (K := K) N)
    (allQuadricMonomial_mem_graded N) ⊤ (by rw [Scheme.Hom.smoothLocus_eq_top]) Set.univ
    (fun _ _ ↦ trivial) fun y _ ↦ by
      have hiy : i_C y ∈ ⨆ l : Fin (N + 1), Proj.basicOpen (projSpaceGraded K N) (X l) := by
        rw [iSup_basicOpen_projSpace_eq_top]; trivial
      obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hiy
      exact ⟨l, hl, fun V hV ↦
        let _ : Algebra K Γ(C, V) := ((C.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
        allQuadricRightInv (chartCoordAlgHom i_C l V hV) l⟩
  have havoid_pt (y : C) :
      ∃ G : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K, G ≠ 0 ∧
        ∀ t, MvPolynomial.eval t G ≠ 0 →
          formLinComb (allQuadricMonomial (K := K) N) t ∉ (i_C y).asHomogeneousIdeal := by
    have hcov : i_C y ∈ ⨆ l : Fin (N + 1), Proj.basicOpen (projSpaceGraded K N) (X l) := by
      rw [iSup_basicOpen_projSpace_eq_top]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    have hll : allQuadricMonomial (K := K) N (l, l) ∉ (i_C y).asHomogeneousIdeal.toIdeal :=
      fun hm ↦ ((i_C y).isPrime.mem_or_mem hm).elim hl hl
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_linear_poly_notMem_prime (K := K)
      (i_C y).asHomogeneousIdeal.toIdeal (allQuadricMonomial (K := K) N) ⟨(l, l), hll⟩
    refine ⟨G, hG_ne, fun t ht hmem ↦ hG t ht ?_⟩
    have heq : (∑ r, t r • allQuadricMonomial (K := K) N r) =
        formLinComb (allQuadricMonomial (K := K) N) t :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rwa [heq]
  choose G_av hGav_ne hGav using havoid_pt
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_ne_zero <|
    mul_ne_zero (mul_ne_zero (hGav_ne (genericPoint C))
      (Finset.prod_ne_zero_iff.mpr fun y _ ↦ hGav_ne y)) hGsm_ne
  have hsp : ∀ {A B : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K}, MvPolynomial.eval t (A * B) ≠ 0 →
      MvPolynomial.eval t A ≠ 0 ∧ MvPolynomial.eval t B ≠ 0 := fun h ↦ by
    rw [map_mul] at h; exact mul_ne_zero_iff.mp h
  have ht12 := (hsp ht).1; have ht_sm := (hsp ht).2
  have ht_gen := (hsp ht12).1; have ht_fav := (hsp ht12).2
  let Q := formLinComb (allQuadricMonomial (K := K) N) t
  let hQ := formLinComb_mem_graded (allQuadricMonomial_mem_graded N) t
  let Y_inf := hypersurfaceSlice i_C Q hQ; let j := sliceProj i_C Q hQ
  let _ : Y_inf.Over (Spec (.of K)) := ⟨j ≫ (C ↘ Spec (.of K))⟩
  have _ : LocallyOfFiniteType (Y_inf ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ (C ↘ Spec (.of K))))
  have hY_sm : Smooth (Y_inf ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    exact eq_top_iff.mpr fun x' _ ↦ (hGsm t ht_sm x' trivial).1
  have hY_sm0 : SmoothOfRelativeDimension 0 (Y_inf ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 0).mpr
      ⟨hY_sm, fun x' hcl ↦ by
        have hdrop := (hGsm t ht_sm x' trivial).2
        rw [hC_stalk _ (by simpa using j.isClosedEmbedding.isClosedMap {x'} hcl)] at hdrop
        exact dim_sub_one_of_add_one le_rfl hdrop⟩
  have hdimC : topologicalKrullDim C = 1 :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of K))
  have _ : IsNoetherian Y_inf := isNoetherian_of_finiteType j
  have hY_fin : Finite Y_inf := finite_of_closedSetDimLe_zero (by
    have hpre : (Set.univ : Set Y_inf) = j ⁻¹' ((Set.univ : Set C) ∩ Set.range j) := by ext; simp
    rw [hpre]
    let U_all : Set C := Set.univ
    have _ : IrreducibleSpace U_all :=
      Subtype.irreducibleSpace (IrreducibleSpace.isIrreducible_univ C)
    exact closedSetDimLe_preimage_of_isClosedEmbedding j.isClosedEmbedding
      (closedSetDimLe_inter_of_avoid_genericPoints isClosed_univ
        (closedSetDimLe_univ_of_topologicalKrullDim_le hdimC.le) fun W hW η hη hr ↦ by
          rw [mem_range_sliceProj_iff i_C Q hQ η] at hr
          have hW_eq : (Subtype.val : U_all → C) '' W = Set.univ := by
            rw [Set.mem_singleton_iff.mp ((irreducibleComponents_eq_singleton (X := U_all)).subset
              hW)]
            ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨x, trivial⟩, trivial, rfl⟩⟩
          rw [hW_eq] at hη
          exact hGav (genericPoint C) t ht_gen (hη.eq (genericPoint_spec C) ▸ hr)))
  have hY_ne : Nonempty Y_inf := by
    by_contra hnot; rw [not_nonempty_iff] at hnot
    have hsub_DQ : Set.range i_C ⊆ Set.range (Proj.basicOpen (projSpaceGraded K N) Q).ι := by
      rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; change Q ∉ (i_C y).asHomogeneousIdeal
      intro hmem; obtain ⟨w, _⟩ := (mem_range_sliceProj_iff i_C Q hQ y).mpr hmem
      exact IsEmpty.false w
    let i_aff := IsOpenImmersion.lift (Proj.basicOpen (projSpaceGraded K N) Q).ι i_C hsub_DQ
    have : IsClosedImmersion (i_aff ≫ (Proj.basicOpen (projSpaceGraded K N) Q).ι) := by
      rw [IsOpenImmersion.lift_fac]; infer_instance
    have : IsClosedImmersion i_aff :=
      IsClosedImmersion.of_comp i_aff (Proj.basicOpen (projSpaceGraded K N) Q).ι
    have : IsAffine (Proj.basicOpen (projSpaceGraded K N) Q : Scheme.{u}) :=
      Proj.isAffineOpen_basicOpen (projSpaceGraded K N) Q hQ two_pos
    have : IsAffine C := isAffine_of_isAffineHom i_aff
    exact Scheme.not_isAffine_of_isProper_of_topologicalKrullDim_pos (K := K) (X := C)
      (by rw [hdimC]; exact WithBot.coe_pos.mpr zero_lt_one) hC_prop inferInstance
  exact ⟨Q, hQ, fun y hy ↦ hGav y t (fun h0 ↦
    ht_fav (by rw [map_prod]; exact Finset.prod_eq_zero hy h0)), hY_ne, hY_fin, hY_sm0⟩

end JointBertini

section SlicingUtilities

variable {K : Type u} [Field K]

/-- In a separated scheme over a field, the intersection of two affine opens is affine. -/
lemma isAffineOpen_inf {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have : IsAffine (U : Scheme.{u}) := hU
  have : IsAffineHom (U.ι ≫ (X ↘ Spec (.of K))) := inferInstance
  have : IsAffineHom U.ι := IsAffineHom.of_comp U.ι (X ↘ Spec (.of K))
  have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    ext x; simp only [Scheme.Hom.coe_image, Opens.coe_inf, Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨u, huV, hux⟩ ↦ ⟨hux ▸ u.2, hux ▸ huV⟩, fun ⟨hxU, hxV⟩ ↦ ⟨⟨x, hxU⟩, hxV, rfl⟩⟩
  exact heq ▸ (hV.preimage U.ι).image_of_isOpenImmersion U.ι

/-- Every finite smooth morphism of schemes is étale. -/
lemma etale_of_isFinite_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Smooth f] :
    Etale f :=
  have : SmoothOfRelativeDimension 0 f :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mpr
      ⟨inferInstance, inferInstance⟩
  (Etale.iff_smoothOfRelativeDimension_zero f).mpr inferInstance

/-- Over an infinite field, a finite scheme mapped into `ℙᴺ` is avoided by some linear form. -/
lemma exists_linearForm_avoid_finite [Infinite K] {N : ℕ} {Y : Scheme.{u}} [Finite Y]
    (i_Y : Y ⟶ projSpace K N) :
    ∃ L : MvPolynomial (Fin (N + 1)) K, L ∈ projSpaceGraded K N 1 ∧
      ∀ y : Y, L ∉ (i_Y y).asHomogeneousIdeal := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hpt (y : Y) : ∃ G : MvPolynomial (Fin (N + 1)) K, G ≠ 0 ∧
      ∀ t : Fin (N + 1) → K, MvPolynomial.eval t G ≠ 0 →
        (∑ r : Fin (N + 1), C (t r) * MvPolynomial.X r) ∉ (i_Y y).asHomogeneousIdeal := by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show i_Y y ∈ ⨆ l : Fin (N + 1),
      Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) by
        rw [iSup_basicOpen_projSpace_eq_top]; trivial)
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_linear_poly_notMem_prime (K := K)
      (i_Y y).asHomogeneousIdeal.toIdeal
      (fun r : Fin (N + 1) ↦ (MvPolynomial.X r : MvPolynomial _ K)) ⟨l, hl⟩
    refine ⟨G, hG_ne, fun t ht hm ↦ hG t ht ?_⟩
    have hm' : (∑ r : Fin (N + 1), C (t r) * MvPolynomial.X r) ∈
      (i_Y y).asHomogeneousIdeal.toIdeal := hm
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hm'
  choose G hG_ne hG using hpt
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun y _ ↦ hG_ne y)
  refine ⟨∑ r : Fin (N + 1), C (t r) * MvPolynomial.X r, Submodule.sum_mem _ fun r _ ↦ by
    simpa only [zero_add] using SetLike.mul_mem_graded
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C (Fin (N + 1)) (t r)))
      (X_mem_projSpaceGraded K N r), fun y ↦ hG y t fun h0 ↦ ht (by
        rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ y) h0)⟩

/-- Iterated scheme-theoretic intersection of a closed subscheme `X ↪ ℙᴺ` with `k` quadric
hypersurfaces, recording its local ideal on every affine chart and its set-theoretic locus. -/
lemma exists_iterHypersurfaceSlice {N : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))] :
    ∀ {k : ℕ} (Q : Fin k → MvPolynomial (Fin (N + 1)) K), (∀ i, Q i ∈ projSpaceGraded K N 2) →
      ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (j : Y ⟶ X) (_ : IsClosedImmersion j)
        (_ : j.IsOver (Spec (.of K))),
        (∀ (l : Fin (N + 1)) (U : X.affineOpens)
          (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
          j.ker.ideal U = Ideal.span (Set.range fun i : Fin k ↦
            let _ : Algebra K Γ(X, U.1) :=
              ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
            chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (Q i)))) ∧
        (∀ z : X, z ∈ Set.range j ↔ ∀ i : Fin k, Q i ∈ (i_X z).asHomogeneousIdeal)
  | 0, _, _ =>
    ⟨X, inferInstance, 𝟙 X, inferInstance, inferInstance, fun _ U _ ↦ by
      rw [Scheme.Hom.ker_apply, Set.range_eq_empty, Ideal.span_empty]; ext a
      change (Scheme.Hom.app (𝟙 X) U.1).hom a = 0 ↔ a = 0; simp only [Scheme.Hom.id_app]; rfl,
      fun z ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨z, rfl⟩⟩⟩
  | k + 1, Q, hQ => by
    obtain ⟨Y, _, jY, _, _, hker, hrange⟩ := exists_iterHypersurfaceSlice i_X
      (fun i : Fin k ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc)
    let i_Y : Y ⟶ projSpace K N := jY ≫ i_X
    let Y' := hypersurfaceSlice i_Y (Q (Fin.last k)) (hQ (Fin.last k))
    let js := sliceProj i_Y (Q (Fin.last k)) (hQ (Fin.last k))
    let _ : Y'.Over (Spec (.of K)) := ⟨js ≫ (Y ↘ Spec (.of K))⟩
    refine ⟨Y', inferInstance, js ≫ jY, inferInstance,
      ⟨by rw [Category.assoc, comp_over jY]; rfl⟩, fun l U hU ↦ ?_, fun z ↦ ?_⟩
    · rw [ker_ideal_sliceProj_comp i_X jY (hQ (Fin.last k)) l U hU, hker l U hU, ← Ideal.span_union]
      congr 1; ext a; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun ha ↦ ⟨Fin.last k, ha.symm⟩),
        fun ⟨i, hi⟩ ↦ ?_⟩
      revert hi; refine Fin.lastCases (fun hi ↦ Or.inr hi.symm) (fun i0 hi ↦ Or.inl ⟨i0, hi⟩) i
    · constructor
      · rintro ⟨w, rfl⟩ i
        refine Fin.lastCases ?_ (fun i0 ↦ (hrange _).mp ⟨js w, rfl⟩ i0) i
        exact (mem_range_sliceProj_iff i_Y (Q (Fin.last k)) (hQ (Fin.last k)) _).mp
          (Set.mem_range_self w)
      · intro hall
        obtain ⟨y, rfl⟩ := (hrange z).mpr fun i0 ↦ hall i0.castSucc
        obtain ⟨w, rfl⟩ := (mem_range_sliceProj_iff i_Y (Q (Fin.last k)) (hQ (Fin.last k)) y).mpr
          (hall (Fin.last k))
        exact ⟨w, rfl⟩

end SlicingUtilities

end PaperLib.AlgebraicGeometry.Cohomology.Etale
