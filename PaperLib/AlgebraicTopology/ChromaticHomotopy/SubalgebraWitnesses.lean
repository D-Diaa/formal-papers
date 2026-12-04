module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.SubalgebraComparison

/-!
# Concrete Witnesses and Sharpness Counterexamples for Subalgebra Comparison Maps

Concrete `[Nontrivial]` witnesses and sharpness counterexamples for
`PaperLib.AlgebraicTopology.ChromaticHomotopy.SubalgebraComparison` built on
`CategoryTheory.PeriodicVectorCat ℚ` and `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`, proved
unconditionally under standard Lean axioms:

1. Canonical `ℚ`-algebra structure on
   `TwistedSectionRing (constUnitFunctor M (PeriodicVectorCat ℚ))` embedding scalars in degree `0`
   (`PeriodicVectorCat.instAlgebraRatTwistedSection`,
   `PeriodicVectorCat.algebraMap_rat_twistedSection_apply`).
2. Positive `[Nontrivial]` homeomorphism witnesses via `IsCohomologicallyStratified`:
   - `PeriodicVectorCat.comparisonHomeomorphIntRat`: `ℤ`-graded comparison homeomorphism on
     `PeriodicVectorCat ℚ`.
   - `PeriodicVectorCat.comparisonHomeomorphIntRatProd`: `ℤ`-graded comparison homeomorphism on the
     two-point `[Nontrivial]` product space `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.
3. Negative stratification witness:
   - `PeriodicVectorCat.not_isCohomologicallyStratified_nat_rat`: the `ℕ`-graded comparison map on
     `PeriodicVectorCat ℚ` is not cohomologically stratified.
4. Sharpness counterexamples:
   - `PeriodicVectorCat.sharpness_nat_bot_subalgebra_rat`: `ℚ ⊂ ℚ[X]` (`ℕ`-graded) is a finitely
     generated Noetherian coherent homogeneous subalgebra with bijective restricted comparison map
     while the ambient comparison map fails to be surjective.
   - `PeriodicVectorCat.sharpness_int_poly_subalgebra_rat`: `ℚ[T] ⊂ ℚ[T, T⁻¹]` (`ℤ`-graded) is a
     finitely generated Noetherian coherent homogeneous subalgebra with injective restricted
     comparison map that fails to be surjective, witnessing that local coherence of the ambient
     unit cohomology module over the localized subalgebra cannot be dropped.

## Main declarations

- `CategoryTheory.PeriodicVectorCat.instAlgebraRatTwistedSection`,
  `CategoryTheory.PeriodicVectorCat.algebraMap_rat_twistedSection_apply`.
- `CategoryTheory.PeriodicVectorCat.isCohomologicallyStratified_comparisonMap_int_rat`,
  `CategoryTheory.PeriodicVectorCat.comparisonHomeomorphIntRat`.
- `CategoryTheory.PeriodicVectorCat.comparisonMap_injective_ratProd`,
  `CategoryTheory.PeriodicVectorCat.isCohomologicallyStratified_comparisonMap_ratProd`,
  `CategoryTheory.PeriodicVectorCat.comparisonHomeomorphIntRatProd`.
- `CategoryTheory.PeriodicVectorCat.not_isCohomologicallyStratified_nat_rat`.
- `CategoryTheory.PeriodicVectorCat.natBotSubalgebraRat`,
  `CategoryTheory.PeriodicVectorCat.sharpness_nat_bot_subalgebra_rat`.
- `CategoryTheory.PeriodicVectorCat.intPolyGenRat`,
  `CategoryTheory.PeriodicVectorCat.intPolySubalgebraRat`,
  `CategoryTheory.PeriodicVectorCat.sharpness_int_poly_subalgebra_rat`.
-/

@[expose] public section

open scoped DirectSum BigOperators
open DirectSum SetLike Topology TopologicalSpace

namespace CategoryTheory.PeriodicVectorCat
open Category Limits MonoidalCategory Pretriangulated ZeroObject

private lemma constUnit_mul_periodic {M : Type*} [AddCommMonoid M]
    {C : Type*} [Category C] [MonoidalCategory C] {m₁ m₂ : M}
    (f : TwistedSectionPiece (constUnitFunctor M C) m₁)
    (g : TwistedSectionPiece (constUnitFunctor M C) m₂) :
    (GradedMonoid.GMul.mul (A := TwistedSectionPiece (constUnitFunctor M C)) f g :
        𝟙_ C ⟶ 𝟙_ C) = (f : 𝟙_ C ⟶ 𝟙_ C) ≫ g := by
  let f' : 𝟙_ C ⟶ 𝟙_ C := f
  let g' : 𝟙_ C ⟶ 𝟙_ C := g
  change (λ_ (𝟙_ C)).inv ≫ (f' ⊗ₘ g') ≫ (λ_ (𝟙_ C)).hom = f' ≫ g'
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- Canonical `ℚ`-algebra structure on
`TwistedSectionRing (constUnitFunctor M (PeriodicVectorCat ℚ))` embedding scalars in degree `0`. -/
noncomputable instance instAlgebraRatTwistedSection (M : Type*) [AddCommMonoid M] [DecidableEq M] :
    Algebra ℚ (TwistedSectionRing (constUnitFunctor M (PeriodicVectorCat ℚ))) :=
  let piece (c : ℚ) : TwistedSectionPiece (constUnitFunctor M (PeriodicVectorCat ℚ)) 0 :=
    ((unitEndEquiv ℚ).symm c).asHom
  RingHom.toAlgebra
    { toFun := fun c ↦
        DirectSum.of (TwistedSectionPiece (constUnitFunctor M (PeriodicVectorCat ℚ))) 0 (piece c)
      map_one' := by
        have h1 : piece 1 = Functor.LaxMonoidal.ε (constUnitFunctor M (PeriodicVectorCat ℚ)) := by
          change ((unitEndEquiv ℚ).symm 1).asHom = 𝟙 (𝟙_ (PeriodicVectorCat ℚ))
          rw [map_one]; rfl
        rw [h1, DirectSum.one_def, twistedSectionPiece_one]
      map_mul' := fun a b ↦ by
        symm
        rw [DirectSum.of_mul_of
          (A := TwistedSectionPiece (constUnitFunctor M (PeriodicVectorCat ℚ)))]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (add_zero 0) (heq_of_eq ?_))
        rw [constUnit_mul_periodic]
        have h := congrArg End.asHom ((unitEndEquiv ℚ).symm.map_mul b a)
        rw [mul_comm b a] at h; exact h.symm
      map_zero' := by
        have h0 : piece 0 = 0 := by change ((unitEndEquiv ℚ).symm 0).asHom = 0; rw [map_zero]; rfl
        rw [h0, map_zero]
      map_add' := fun a b ↦ by
        have ha : piece (a + b) = piece a + piece b := by
          change ((unitEndEquiv ℚ).symm (a + b)).asHom =
            ((unitEndEquiv ℚ).symm a).asHom + ((unitEndEquiv ℚ).symm b).asHom
          rw [map_add]; rfl
        rw [ha, map_add] }

/-- Evaluating the canonical `ℚ`-algebra map on
`TwistedSectionRing (constUnitFunctor M (PeriodicVectorCat ℚ))` embeds a scalar `c : ℚ` in
degree `0`. -/
@[simp] lemma algebraMap_rat_twistedSection_apply (M : Type*) [AddCommMonoid M] [DecidableEq M]
    (c : ℚ) :
    algebraMap ℚ (TwistedSectionRing (constUnitFunctor M (PeriodicVectorCat ℚ))) c =
      DirectSum.of (TwistedSectionPiece (constUnitFunctor M (PeriodicVectorCat ℚ))) 0
        (((unitEndEquiv ℚ).symm c).asHom :
          TwistedSectionPiece (constUnitFunctor M (PeriodicVectorCat ℚ)) 0) := rfl

private lemma isIso_iff_ne_zero_unitEnd_rat
    (f : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) : IsIso f ↔ f ≠ 0 := by
  refine ⟨fun hi hf0 ↦ ?_, fun hf ↦ ?_⟩
  · have h0 : (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) = 𝟙 _ := by
      calc (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ))
          = 0 ≫ inv f := Limits.zero_comp.symm
        _ = f ≫ inv f := congrArg (· ≫ inv f) hf0.symm
        _ = 𝟙 _ := hi.hom_inv_id
    have h1 : unitEndEquiv ℚ (End.of (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))) = 0 := by
      rw [← h0]; exact map_zero (unitEndEquiv ℚ)
    rw [unitEndEquiv_of_id] at h1; exact one_ne_zero h1
  · have hval : unitEndEquiv ℚ (End.of f) ≠ 0 := fun h0 ↦
      hf (congrArg End.asHom ((unitEndEquiv ℚ).injective (h0.trans (map_zero _).symm)))
    let g : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) :=
      ((unitEndEquiv ℚ).symm (unitEndEquiv ℚ (End.of f))⁻¹).asHom
    refine ⟨⟨g, ?_, ?_⟩⟩
    · exact congrArg End.asHom ((unitEndEquiv ℚ).injective <| by
        change unitEndEquiv ℚ (End.of g * End.of f) = _
        rw [map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel₀ hval, unitEndEquiv_of_id])
    · exact congrArg End.asHom ((unitEndEquiv ℚ).injective <| by
        change unitEndEquiv ℚ (End.of f * End.of g) = _
        rw [map_mul, RingEquiv.apply_symm_apply, mul_inv_cancel₀ hval, unitEndEquiv_of_id])

/-- Cohomological stratification of the `ℤ`-graded comparison map on `PeriodicVectorCat ℚ`. -/
theorem isCohomologicallyStratified_comparisonMap_int_rat :
    BalmerSpectrum.IsCohomologicallyStratified
      (BalmerSpectrum.comparisonMap (constUnitFunctor ℤ (PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ))) where
  surjective := comparisonMap_bijective_int_rat.2
  isClosed_image_balmerSupport X := by
    by_cases hX : balmerSupport X = ∅
    · rw [hX, Set.image_empty]; exact isClosed_empty
    · obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hX
      have huniv : balmerSupport X = Set.univ := Set.eq_univ_of_forall fun Q ↦
        (((uniqueBalmerSpectrum ℚ).uniq Q).trans ((uniqueBalmerSpectrum ℚ).uniq P).symm) ▸ hP
      rw [huniv, Set.image_univ, comparisonMap_bijective_int_rat.2.range_eq]
      exact isClosed_univ

/-- Positive witness (`ℤ`-graded `PeriodicVectorCat ℚ`): homeomorphism
`BalmerSpectrum (PeriodicVectorCat ℚ) ≃ₜ HomogeneousSpectrum _`. -/
noncomputable def comparisonHomeomorphIntRat :
    BalmerSpectrum (PeriodicVectorCat ℚ) ≃ₜ
      HomogeneousSpectrum (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) :=
  have := isCohomologicallyStratified_comparisonMap_int_rat
  BalmerSpectrum.homeomorphOfCohomologicallyStratified _ comparisonMap_bijective_int_rat.1

private lemma balmer_cases_ratProd
    (P : BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :
    P = fstZeroPrime ℚ ∨ P = sndZeroPrime ℚ := by
  let e₁ : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ := (𝟙_ (PeriodicVectorCat ℚ), 0)
  let e₂ : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ := (0, 𝟙_ (PeriodicVectorCat ℚ))
  have hz12 : IsZero (e₁ ⊗ e₂) := IsZero.iff_id_eq_zero _ |>.mpr <|
    Prod.hom_ext ((isZero_tensorLeft _ (isZero_zero _)).eq_of_src _ _)
      ((isZero_tensorRight (isZero_zero _) _).eq_of_src _ _)
  have hb12 : e₁ ⊞ e₂ ≅ 𝟙_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) :=
    { hom := biprod.desc (𝟙 _, 0) (0, 𝟙 _), inv := biprod.lift (𝟙 _, 0) (0, 𝟙 _)
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext
        · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
            biprod.inl_fst]
          apply Prod.hom_ext <;> simp [e₁]
        · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
            biprod.inl_snd]
          apply Prod.hom_ext <;> simp [e₁, e₂]
        · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
            biprod.inr_fst]
          apply Prod.hom_ext <;> simp [e₁, e₂]
        · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
            biprod.inr_snd]
          apply Prod.hom_ext <;> simp [e₂]
      inv_hom_id := by apply Prod.hom_ext <;> simp [e₁, e₂] }
  rcases P.isPrimeThickIdeal.mem_or_mem_of_tensor (P.carrier.prop_of_isZero hz12) with h1 | h2
  · right
    have h2n : ¬ P.carrier e₂ := fun h2 ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit P.carrier
      (P.carrier.prop_of_iso hb12 (P.carrier.prop_biprod_iff.mpr ⟨h1, h2⟩))
    ext ⟨X, Y⟩; change P.carrier (X, Y) ↔ IsZero Y
    refine ⟨fun hXY ↦ by_contra fun hY ↦ ?_, fun hY ↦ P.carrier.prop_of_iso
      { hom := ((ρ_ X).hom, 0), inv := ((ρ_ X).inv, 0)
        hom_inv_id := Prod.hom_ext (by simp) ((isZero_tensorRight (isZero_zero _) _).eq_of_src _ _)
        inv_hom_id := Prod.hom_ext (by simp) (hY.eq_of_src _ _) }
      (P.carrier.prop_tensor_left (X, 0) h1)⟩
    obtain ⟨r⟩ := retract_unit_of_not_isZero ℚ hY
    exact h2n (P.carrier.prop_of_retract
      ⟨(0, r.i), (0, r.r), Prod.hom_ext (by simp [e₂]) r.retract⟩ hXY)
  · left
    have h1n : ¬ P.carrier e₁ := fun h1 ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit P.carrier
      (P.carrier.prop_of_iso hb12 (P.carrier.prop_biprod_iff.mpr ⟨h1, h2⟩))
    ext ⟨X, Y⟩; change P.carrier (X, Y) ↔ IsZero X
    refine ⟨fun hXY ↦ by_contra fun hX ↦ ?_, fun hX ↦ P.carrier.prop_of_iso
      { hom := (0, (ρ_ Y).hom), inv := (0, (ρ_ Y).inv)
        hom_inv_id := Prod.hom_ext ((isZero_tensorRight (isZero_zero _) _).eq_of_src _ _) (by simp)
        inv_hom_id := Prod.hom_ext (hX.eq_of_src _ _) (by simp) }
      (P.carrier.prop_tensor_left (0, Y) h2)⟩
    obtain ⟨r⟩ := retract_unit_of_not_isZero ℚ hX
    exact h1n (P.carrier.prop_of_retract
      ⟨(r.i, 0), (r.r, 0), Prod.hom_ext r.retract (by simp [e₁])⟩ hXY)

private lemma spec_cases_ratProd
    (q : HomogeneousSpectrum (twistedSectionGrading
      (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)))) :
    q = BalmerSpectrum.comparisonMap _ (exists_tensor_inv_constUnitFunctor ℤ _) (fstZeroPrime ℚ) ∨
    q = BalmerSpectrum.comparisonMap _ (exists_tensor_inv_constUnitFunctor ℤ _)
      (sndZeroPrime ℚ) := by
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let p1 : TwistedSectionPiece τ 0 := prodUnitFstIdMor
  let p2 : TwistedSectionPiece τ 0 := (0, 𝟙 (𝟙_ (PeriodicVectorCat ℚ)))
  have hp1_fst : (p1 : 𝟙_ _ ⟶ 𝟙_ _).1 = 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) := rfl
  have hp1_snd : (p1 : 𝟙_ _ ⟶ 𝟙_ _).2 = 0 := rfl
  let id1 : TwistedSectionRing τ := DirectSum.of (TwistedSectionPiece τ) 0 p1
  let id2 : TwistedSectionRing τ := DirectSum.of (TwistedSectionPiece τ) 0 p2
  have hid_mul : id1 * id2 = 0 := by
    rw [show id1 * id2 = DirectSum.of _ 0 p1 * DirectSum.of _ 0 p2 from rfl, DirectSum.of_mul_of]
    have h0 : (GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) p1 p2 : 𝟙_ _ ⟶ 𝟙_ _) = 0 := by
      rw [constUnit_mul_periodic]
      refine Prod.hom_ext ?_ ?_
      · change (p1 : 𝟙_ _ ⟶ 𝟙_ _).1 ≫ (0 : 𝟙_ _ ⟶ 𝟙_ _) = 0; exact Limits.comp_zero
      · change (p1 : 𝟙_ _ ⟶ 𝟙_ _).2 ≫ 𝟙 _ = 0; rw [hp1_snd, Limits.zero_comp]
    rw [show GradedMonoid.GMul.mul (A := TwistedSectionPiece τ) p1 p2 = 0 from h0, map_zero]
  have hid_add : id1 + id2 = 1 := by
    rw [show id1 + id2 = DirectSum.of _ 0 p1 + DirectSum.of _ 0 p2 from rfl, ← map_add,
      DirectSum.one_def, twistedSectionPiece_one]
    congr 1
    refine Prod.hom_ext ?_ ?_
    · change (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) + 0 :
          𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) = 𝟙 _
      exact add_zero _
    · change (0 + 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) :
          𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) = 𝟙 _
      exact zero_add _
  have hchar : ∀ (P : BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)),
      (∀ d f, DirectSum.of (TwistedSectionPiece τ) d f ∈ q.asHomogeneousIdeal ↔
        ¬ P.carrier (coneObj f)) → q = BalmerSpectrum.comparisonMap τ hτ P := fun P hnot ↦
    HomogeneousSpectrum.ext (HomogeneousIdeal.ext' fun d y hy ↦ by
      obtain ⟨f, rfl⟩ := (mem_twistedSectionGrading_iff τ d y).mp hy
      rw [hnot d f]
      exact (BalmerSpectrum.of_mem_comparisonMap_iff τ hτ P d f).symm)
  rcases q.isPrime.mem_or_mem
      (hid_mul ▸ Ideal.zero_mem _ : id1 * id2 ∈ q.asHomogeneousIdeal.toIdeal) with h1 | h2
  · right
    have h2n : id2 ∉ q.asHomogeneousIdeal.toIdeal := fun h2 ↦ q.isPrime.ne_top
      (q.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr
        (hid_add ▸ q.asHomogeneousIdeal.toIdeal.add_mem h1 h2))
    refine hchar (sndZeroPrime ℚ) fun d f ↦ ?_
    change _ ↔ ¬ IsZero ((CategoryTheory.Prod.snd _ _).mapTriangle.obj (coneTriangle f)).obj₃
    rw [Triangle.isZero₃_iff_isIso₁ _ (coneDistTriang f).2]
    have h12 : IsIso ((CategoryTheory.Prod.snd _ _).mapTriangle.obj (coneTriangle f)).mor₁ ↔
        f.2 ≠ 0 := isIso_iff_ne_zero_unitEnd_rat f.2
    rw [h12, not_not]
    refine ⟨fun hfq ↦ by_contra fun hf2 ↦ ?_, fun hf2 ↦ ?_⟩
    · obtain ⟨⟨g, hfg, _⟩⟩ := (isIso_iff_ne_zero_unitEnd_rat f.2).mpr hf2
      have hprod : DirectSum.of (TwistedSectionPiece τ) d f *
          DirectSum.of (TwistedSectionPiece τ) (-d) ((0, g) : TwistedSectionPiece τ (-d)) =
          id2 := by
        rw [DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (add_neg_cancel d) (heq_of_eq ?_))
        rw [constUnit_mul_periodic]
        refine Prod.hom_ext ?_ ?_
        · change f.1 ≫ 0 = 0; exact Limits.comp_zero
        · change f.2 ≫ g = 𝟙 _; exact hfg
      exact h2n (hprod ▸ q.asHomogeneousIdeal.toIdeal.mul_mem_right _ hfq)
    · let f1 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.1
      let f2 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.2
      have hf2' : f2 = 0 := hf2
      have hprod : DirectSum.of (TwistedSectionPiece τ) d f * id1 =
          DirectSum.of (TwistedSectionPiece τ) d f := by
        rw [show DirectSum.of _ d f * id1 = DirectSum.of _ d f * DirectSum.of _ 0 p1 from rfl,
          DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (add_zero d) (heq_of_eq ?_))
        rw [constUnit_mul_periodic]
        refine Prod.hom_ext ?_ ?_
        · change f1 ≫ 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) = f1; exact Category.comp_id f1
        · change f2 ≫ 0 = f2; rw [Limits.comp_zero, hf2']
      exact hprod ▸ q.asHomogeneousIdeal.toIdeal.mul_mem_left _ h1
  · left
    have h1n : id1 ∉ q.asHomogeneousIdeal.toIdeal := fun h1 ↦ q.isPrime.ne_top
      (q.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr
        (hid_add ▸ q.asHomogeneousIdeal.toIdeal.add_mem h1 h2))
    refine hchar (fstZeroPrime ℚ) fun d f ↦ ?_
    change _ ↔ ¬ IsZero ((CategoryTheory.Prod.fst _ _).mapTriangle.obj (coneTriangle f)).obj₃
    rw [Triangle.isZero₃_iff_isIso₁ _ (coneDistTriang f).1]
    have h11 : IsIso ((CategoryTheory.Prod.fst _ _).mapTriangle.obj (coneTriangle f)).mor₁ ↔
        f.1 ≠ 0 := isIso_iff_ne_zero_unitEnd_rat f.1
    rw [h11, not_not]
    refine ⟨fun hfq ↦ by_contra fun hf1 ↦ ?_, fun hf1 ↦ ?_⟩
    · let f1 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.1
      let f2 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.2
      obtain ⟨⟨g, hfg, _⟩⟩ := (isIso_iff_ne_zero_unitEnd_rat f1).mpr hf1
      have hprod : DirectSum.of (TwistedSectionPiece τ) d f *
          DirectSum.of (TwistedSectionPiece τ) (-d) ((g, 0) : TwistedSectionPiece τ (-d)) =
          id1 := by
        rw [DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (add_neg_cancel d) (heq_of_eq ?_))
        rw [constUnit_mul_periodic]
        refine Prod.hom_ext ?_ ?_
        · change f1 ≫ g = 𝟙 (𝟙_ (PeriodicVectorCat ℚ)); exact hfg
        · change f2 ≫ 0 = 0; exact Limits.comp_zero
      exact h1n (hprod ▸ q.asHomogeneousIdeal.toIdeal.mul_mem_right _ hfq)
    · let f1 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.1
      let f2 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := f.2
      have hf1' : f1 = 0 := hf1
      have hprod : DirectSum.of (TwistedSectionPiece τ) d f * id2 =
          DirectSum.of (TwistedSectionPiece τ) d f := by
        rw [show DirectSum.of _ d f * id2 = DirectSum.of _ d f * DirectSum.of _ 0 p2 from rfl,
          DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (add_zero d) (heq_of_eq ?_))
        rw [constUnit_mul_periodic]
        refine Prod.hom_ext ?_ ?_
        · change f1 ≫ 0 = f1; rw [Limits.comp_zero, hf1']
        · change f2 ≫ 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) = f2; exact Category.comp_id f2
      exact hprod ▸ q.asHomogeneousIdeal.toIdeal.mul_mem_left _ h2

/-- Injectivity of the `ℤ`-graded comparison map on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
theorem comparisonMap_injective_ratProd :
    Function.Injective (BalmerSpectrum.comparisonMap
      (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))) := by
  intro P Q hPQ
  rcases balmer_cases_ratProd P with rfl | rfl <;> rcases balmer_cases_ratProd Q with rfl | rfl
  · rfl
  · exact absurd hPQ comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd
  · exact absurd hPQ.symm comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd
  · rfl

private lemma isClosed_singleton_sndZeroPrime_ratProd :
    IsClosed ({(BalmerSpectrum.comparisonMap
      (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (sndZeroPrime ℚ))} : Set _) := by
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let comp := BalmerSpectrum.comparisonMap τ hτ
  have heq : ({comp (sndZeroPrime ℚ)} : Set _) = HomogeneousSpectrum.zeroLocus
      (twistedSectionGrading τ) {DirectSum.of (TwistedSectionPiece τ) 0 prodUnitFstIdMor} := by
    ext q
    rw [Set.mem_singleton_iff, HomogeneousSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe]
    rcases spec_cases_ratProd q with rfl | rfl
    · exact ⟨fun h ↦ absurd h comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd, fun h ↦
        absurd fstZeroPrime_mem_balmerOpenCone_id_zero_ratProd
          ((BalmerSpectrum.of_mem_comparisonMap_iff _ _ _ _ _).mp h)⟩
    · exact ⟨fun _ ↦ (BalmerSpectrum.of_mem_comparisonMap_iff _ _ _ _ _).mpr
          sndZeroPrime_notMem_balmerOpenCone_id_zero_ratProd, fun _ ↦ rfl⟩
  rw [heq]; exact HomogeneousSpectrum.isClosed_zeroLocus _ _

private lemma isClosed_singleton_fstZeroPrime_ratProd :
    IsClosed ({(BalmerSpectrum.comparisonMap
      (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (fstZeroPrime ℚ))} : Set _) := by
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  let comp := BalmerSpectrum.comparisonMap τ hτ
  let p2 : TwistedSectionPiece τ 0 := (0, 𝟙 (𝟙_ (PeriodicVectorCat ℚ)))
  have heq : ({comp (fstZeroPrime ℚ)} : Set _) = HomogeneousSpectrum.zeroLocus
      (twistedSectionGrading τ) {DirectSum.of (TwistedSectionPiece τ) 0 p2} := by
    ext q
    rw [Set.mem_singleton_iff, HomogeneousSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe]
    rcases spec_cases_ratProd q with rfl | rfl
    · refine ⟨fun _ ↦ (BalmerSpectrum.of_mem_comparisonMap_iff _ _ _ _ _).mpr ?_, fun _ ↦ rfl⟩
      change ¬ IsZero ((CategoryTheory.Prod.fst _ _).mapTriangle.obj (coneTriangle p2)).obj₃
      rw [Triangle.isZero₃_iff_isIso₁ _ (coneDistTriang p2).1]
      have h1 : IsIso ((CategoryTheory.Prod.fst _ _).mapTriangle.obj (coneTriangle p2)).mor₁ ↔
          (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) ≠ 0 :=
        isIso_iff_ne_zero_unitEnd_rat 0
      rw [h1]; exact not_not.mpr rfl
    · exact ⟨fun h ↦ absurd h.symm comparisonMap_fstZeroPrime_ne_sndZeroPrime_ratProd, fun h ↦
        absurd ((Triangle.isZero₃_iff_isIso₁ _ (coneDistTriang p2).2).mpr
          (inferInstance : IsIso (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))))
          ((BalmerSpectrum.of_mem_comparisonMap_iff _ _ _ _ _).mp h)⟩
  rw [heq]; exact HomogeneousSpectrum.isClosed_zeroLocus _ _

/-- Cohomological stratification of the `ℤ`-graded comparison map on the two-point `[Nontrivial]`
space `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
theorem isCohomologicallyStratified_comparisonMap_ratProd :
    BalmerSpectrum.IsCohomologicallyStratified
      (BalmerSpectrum.comparisonMap
        (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))) :=
  { surjective := fun q ↦ (spec_cases_ratProd q).elim (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)
    isClosed_image_balmerSupport := fun X ↦ by
      let comp := BalmerSpectrum.comparisonMap
        (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
        (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      by_cases h1 : fstZeroPrime ℚ ∈ balmerSupport X <;>
        by_cases h2 : sndZeroPrime ℚ ∈ balmerSupport X
      · have huniv : comp '' balmerSupport X = Set.univ := by
          ext q; simp only [Set.mem_image, Set.mem_univ, iff_true]
          exact (spec_cases_ratProd q).elim (fun h ↦ ⟨_, h1, h.symm⟩) (fun h ↦ ⟨_, h2, h.symm⟩)
        rw [huniv]; exact isClosed_univ
      · have hfst : comp '' balmerSupport X = {comp (fstZeroPrime ℚ)} := by
          ext q; exact ⟨fun ⟨P, hP, hq⟩ ↦ (balmer_cases_ratProd P).elim (fun h ↦ h ▸ hq.symm)
            (fun h ↦ absurd (h ▸ hP) h2), fun h ↦ ⟨_, h1, h.symm⟩⟩
        rw [hfst]; exact isClosed_singleton_fstZeroPrime_ratProd
      · have hsnd : comp '' balmerSupport X = {comp (sndZeroPrime ℚ)} := by
          ext q; exact ⟨fun ⟨P, hP, hq⟩ ↦ (balmer_cases_ratProd P).elim
            (fun h ↦ absurd (h ▸ hP) h1) (fun h ↦ h ▸ hq.symm), fun h ↦ ⟨_, h2, h.symm⟩⟩
        rw [hsnd]; exact isClosed_singleton_sndZeroPrime_ratProd
      · have hemp : comp '' balmerSupport X = ∅ := by
          ext q; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro P hP _
          exact (balmer_cases_ratProd P).elim (fun h ↦ h1 (h ▸ hP)) (fun h ↦ h2 (h ▸ hP))
        rw [hemp]; exact isClosed_empty }

/-- Positive witness (two-point `[Nontrivial]` space `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`):
the `ℤ`-graded comparison map is a homeomorphism between nontrivial two-point spaces. -/
noncomputable def comparisonHomeomorphIntRatProd :
    BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) ≃ₜ
      HomogeneousSpectrum
        (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))) :=
  have := isCohomologicallyStratified_comparisonMap_ratProd
  BalmerSpectrum.homeomorphOfCohomologicallyStratified _ comparisonMap_injective_ratProd

/-- Negative stratification witness: on `PeriodicVectorCat ℚ` with `constUnitFunctor ℕ`,
`BalmerSpectrum.comparisonMap` is not cohomologically stratified. -/
theorem not_isCohomologicallyStratified_nat_rat :
    ¬ BalmerSpectrum.IsCohomologicallyStratified
        (BalmerSpectrum.comparisonMap (constUnitFunctor ℕ (PeriodicVectorCat ℚ))
          (exists_tensor_inv_constUnitFunctor ℕ (PeriodicVectorCat ℚ))) :=
  fun h ↦ not_surjective_comparisonMap_nat_rat h.surjective

/-- The bottom `ℚ`-subalgebra `ℚ ⊂ ℚ[X]` inside the `ℕ`-graded twisted section ring of
`PeriodicVectorCat ℚ`. -/
noncomputable abbrev natBotSubalgebraRat :
    Subalgebra ℚ (TwistedSectionRing (constUnitFunctor ℕ (PeriodicVectorCat ℚ))) :=
  ⊥

private lemma isHomogeneous_natBotSubalgebraRat :
    DirectSum.SetLike.IsHomogeneous
      (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ))) natBotSubalgebraRat := by
  have hR_eq : natBotSubalgebraRat = Algebra.adjoin ℚ
      (∅ : Set (TwistedSectionRing (constUnitFunctor ℕ (PeriodicVectorCat ℚ)))) := by
    simp [natBotSubalgebraRat]
  exact hR_eq ▸ GradedRing.isHomogeneous_adjoin
    (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ)))
    (fun c ↦ by
      rw [algebraMap_rat_twistedSection_apply]
      exact of_mem_twistedSectionGrading _ 0 _)
    (fun _ h ↦ h.elim)

private lemma finiteType_natBotSubalgebraRat : Algebra.FiniteType ℚ natBotSubalgebraRat := by
  have hR_eq : natBotSubalgebraRat = Algebra.adjoin ℚ
      (∅ : Set (TwistedSectionRing (constUnitFunctor ℕ (PeriodicVectorCat ℚ)))) := by
    simp [natBotSubalgebraRat]
  exact hR_eq ▸ Algebra.FiniteType.adjoin_of_finite Set.finite_empty

private lemma bijective_comparison_natBotSubalgebraRat :
    let _ := GradedRing.gradedRingSubalgebraGrading
      (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ)))
      natBotSubalgebraRat isHomogeneous_natBotSubalgebraRat
    Function.Bijective (BalmerSpectrum.comparisonMapOfHom
      (constUnitFunctor ℕ (PeriodicVectorCat ℚ))
      (exists_tensor_inv_constUnitFunctor ℕ (PeriodicVectorCat ℚ))
      (GradedRing.subalgebraGrading
        (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ))) natBotSubalgebraRat)
      natBotSubalgebraRat.val.toRingHom Function.injective_id
      (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff _ _ i x).mp hx)) := by
  let _ := GradedRing.gradedRingSubalgebraGrading
    (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ)))
    natBotSubalgebraRat isHomogeneous_natBotSubalgebraRat
  have huniq : ∀ p : HomogeneousSpectrum (GradedRing.subalgebraGrading
      (twistedSectionGrading (constUnitFunctor ℕ (PeriodicVectorCat ℚ))) natBotSubalgebraRat),
      p.asHomogeneousIdeal.toIdeal = ⊥ := fun p ↦ le_antisymm (by
    rintro ⟨x, hxR⟩ hx; rw [Ideal.mem_bot]
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hxR
    by_cases hc : c = 0
    · subst hc; exact Subtype.ext (map_zero _)
    · exfalso
      have hmul : (⟨algebraMap ℚ _ c, Subalgebra.algebraMap_mem natBotSubalgebraRat c⟩ :
            natBotSubalgebraRat) *
          ⟨algebraMap ℚ _ c⁻¹, Subalgebra.algebraMap_mem natBotSubalgebraRat c⁻¹⟩ = 1 :=
        Subtype.ext (by
          change algebraMap ℚ _ c * algebraMap ℚ _ c⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ hc, map_one])
      exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr
        (hmul ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx))) bot_le
  exact ⟨fun P Q _ ↦ ((uniqueBalmerSpectrum ℚ).uniq P).trans ((uniqueBalmerSpectrum ℚ).uniq Q).symm,
    fun q ↦ ⟨(uniqueBalmerSpectrum ℚ).default,
      HomogeneousSpectrum.ext_toIdeal ((huniq _).trans (huniq q).symm)⟩⟩

/-- Sharpness counterexample (`ℕ`-graded `ℚ ⊂ ℚ[X]`): `R = ⊥` is homogeneous, finitely generated,
Noetherian, and coherent with bijective restricted comparison map, yet the ambient comparison map
is not surjective. -/
theorem sharpness_nat_bot_subalgebra_rat :
    let τ := constUnitFunctor ℕ (PeriodicVectorCat ℚ)
    let hτ := exists_tensor_inv_constUnitFunctor ℕ (PeriodicVectorCat ℚ)
    let R : Subalgebra ℚ (TwistedSectionRing τ) := ⊥
    ∃ (hR : DirectSum.SetLike.IsHomogeneous (twistedSectionGrading τ) R),
      let _ := GradedRing.gradedRingSubalgebraGrading (twistedSectionGrading τ) R hR
      Algebra.FiniteType ℚ R ∧ IsNoetherianRing R ∧ TauCeti.IsCoherentRing R ∧
        Function.Bijective (BalmerSpectrum.comparisonMapOfHom τ hτ
          (GradedRing.subalgebraGrading (twistedSectionGrading τ) R)
          R.val.toRingHom Function.injective_id
          (fun i x hx ↦
            (GradedRing.mem_subalgebraGrading_iff (twistedSectionGrading τ) R i x).mp hx)) ∧
        ¬ Function.Surjective (BalmerSpectrum.comparisonMap τ hτ) := by
  have hft : Algebra.FiniteType ℚ natBotSubalgebraRat := finiteType_natBotSubalgebraRat
  have hnoeth : IsNoetherianRing natBotSubalgebraRat :=
    Algebra.FiniteType.isNoetherianRing ℚ natBotSubalgebraRat
  exact ⟨isHomogeneous_natBotSubalgebraRat, hft, hnoeth,
    @IsNoetherianRing.isCoherentRing _ _ hnoeth,
    bijective_comparison_natBotSubalgebraRat, not_surjective_comparisonMap_nat_rat⟩

/-- The degree-`1` generator `T₁` in the `ℤ`-graded twisted section ring of
`PeriodicVectorCat ℚ`. -/
noncomputable abbrev intPolyGenRat :
    TwistedSectionRing (constUnitFunctor ℤ (PeriodicVectorCat ℚ)) :=
  DirectSum.of (TwistedSectionPiece (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) (1 : ℤ)
    (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) :
      TwistedSectionPiece (constUnitFunctor ℤ (PeriodicVectorCat ℚ)) 1)

/-- The polynomial `ℚ`-subalgebra `ℚ[T₁] ⊂ ℚ[T₁, T₁⁻¹]` inside the `ℤ`-graded twisted section ring
of `PeriodicVectorCat ℚ`. -/
noncomputable abbrev intPolySubalgebraRat :
    Subalgebra ℚ (TwistedSectionRing (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) :=
  Algebra.adjoin ℚ {intPolyGenRat}

private lemma isHomogeneous_intPolySubalgebraRat :
    DirectSum.SetLike.IsHomogeneous
      (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) intPolySubalgebraRat :=
  GradedRing.isHomogeneous_adjoin (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ)))
    (fun c ↦ by
      rw [algebraMap_rat_twistedSection_apply]
      exact of_mem_twistedSectionGrading _ 0 _)
    (fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨1, of_mem_twistedSectionGrading _ 1 _⟩)

private lemma evalZero_intPoly_rat :
    ∃ ev0 : intPolySubalgebraRat →+* ℚ, ∀ x : intPolySubalgebraRat,
      ev0 x = unitEndEquiv ℚ
        (End.of ((x : TwistedSectionRing (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) 0 :
          𝟙_ _ ⟶ 𝟙_ _)) := by
  classical
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ)
  have hnonneg : ∀ x : TwistedSectionRing τ, x ∈ intPolySubalgebraRat →
      ∀ d : ℤ, d < 0 → x d = 0 := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      intro d hd
      rw [Set.mem_singleton_iff.mp hz]
      exact DirectSum.of_eq_of_ne (1 : ℤ) d _ (by omega)
    | algebraMap c =>
      intro d hd
      rw [algebraMap_rat_twistedSection_apply]
      exact DirectSum.of_eq_of_ne (0 : ℤ) d _ (by omega)
    | add _ _ _ _ ha hb =>
      exact fun d hd ↦ by rw [DirectSum.add_apply, ha d hd, hb d hd, add_zero]
    | mul a b _ _ ha hb =>
      intro d hd
      rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul]
      simp only [Finset.mul_sum, DirectSum.of_mul_of]
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hi0 : 0 ≤ i := by by_contra! hlt; exact DFinsupp.mem_support_iff.mp hi (ha i hlt)
      have hj0 : 0 ≤ j := by by_contra! hlt; exact DFinsupp.mem_support_iff.mp hj (hb j hlt)
      exact DirectSum.of_eq_of_ne (i + j) d _ (by omega)
  refine ⟨{
    toFun := fun x ↦ unitEndEquiv ℚ (End.of ((x : TwistedSectionRing τ) 0 : 𝟙_ _ ⟶ 𝟙_ _))
    map_one' := by
      change unitEndEquiv ℚ (End.of ((1 : TwistedSectionRing τ) 0 : 𝟙_ _ ⟶ 𝟙_ _)) = 1
      rw [DirectSum.one_def, DirectSum.of_eq_same, twistedSectionPiece_one]
      exact unitEndEquiv_of_id ℚ
    map_zero' := map_zero _
    map_add' := fun _ _ ↦ map_add (unitEndEquiv ℚ) (End.of _) (End.of _)
    map_mul' := fun a b ↦ by
      let a0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := (a : TwistedSectionRing τ) 0
      let b0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ) := (b : TwistedSectionRing τ) 0
      have hdeg0 : ((a * b : intPolySubalgebraRat) : TwistedSectionRing τ) 0 =
          (a0 ≫ b0 : TwistedSectionPiece τ 0) := by
        change ((a : TwistedSectionRing τ) * (b : TwistedSectionRing τ)) 0 = _
        conv_lhs => rw [← DirectSum.sum_support_of (a : TwistedSectionRing τ),
          ← DirectSum.sum_support_of (b : TwistedSectionRing τ), Finset.sum_mul]
        simp only [Finset.mul_sum, DirectSum.of_mul_of]
        rw [DFinsupp.finsetSum_apply]
        have hterm : ∀ i ∈ (a : TwistedSectionRing τ).support,
            (∑ j ∈ (b : TwistedSectionRing τ).support, DirectSum.of (TwistedSectionPiece τ)
              (i + j) (GradedMonoid.GMul.mul ((a : TwistedSectionRing τ) i)
                ((b : TwistedSectionRing τ) j))) 0 =
              if i = 0 then (a0 ≫ b0 : TwistedSectionPiece τ 0) else 0 := fun i hi ↦ by
          rw [DFinsupp.finsetSum_apply]
          have hi0 : 0 ≤ i := by
            by_contra! hlt; exact DFinsupp.mem_support_iff.mp hi (hnonneg a a.2 i hlt)
          by_cases hiz : i = 0
          · subst hiz; simp only [↓reduceIte]
            by_cases hj0 : (0 : ℤ) ∈ (b : TwistedSectionRing τ).support
            · rw [Finset.sum_eq_single 0
                (fun j _ hj ↦ DirectSum.of_eq_of_ne (0 + j) 0 _ (by omega))
                (fun h ↦ absurd hj0 h), zero_add, DirectSum.of_eq_same]
              exact constUnit_mul_periodic _ _
            · have hb0 : b0 = 0 := DFinsupp.notMem_support_iff.mp hj0
              have hzero : (a0 ≫ b0 : TwistedSectionPiece τ 0) = 0 := by
                change a0 ≫ b0 = 0; rw [hb0, Limits.comp_zero]
              rw [hzero]
              exact Finset.sum_eq_zero fun j hj ↦
                DirectSum.of_eq_of_ne (0 + j) 0 _ fun h ↦ by
                  have hj_eq : j = 0 := by
                    have h' : (0 : ℤ) = 0 + j := h
                    omega
                  exact hj0 (hj_eq ▸ hj)
          · simp only [hiz, ↓reduceIte]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hj0 : 0 ≤ j := by
                by_contra! hlt; exact DFinsupp.mem_support_iff.mp hj (hnonneg b b.2 j hlt)
              exact DirectSum.of_eq_of_ne (i + j) 0 _ (by omega)
        rw [Finset.sum_congr rfl hterm]
        by_cases hi0 : (0 : ℤ) ∈ (a : TwistedSectionRing τ).support
        · rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd hi0 h)]; simp
        · have ha0 : a0 = 0 := DFinsupp.notMem_support_iff.mp hi0
          have hzero : (a0 ≫ b0 : TwistedSectionPiece τ 0) = 0 := by
            change a0 ≫ b0 = 0; rw [ha0, Limits.zero_comp]
          rw [hzero]
          exact Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ 0 from fun h ↦ hi0 (h ▸ hi)]
      change unitEndEquiv ℚ
        (End.of (((a * b : intPolySubalgebraRat) : TwistedSectionRing τ) 0 : 𝟙_ _ ⟶ 𝟙_ _)) = _
      rw [hdeg0]
      have hm := (unitEndEquiv ℚ).map_mul (End.of b0) (End.of a0)
      rwa [mul_comm] at hm }, fun _ ↦ rfl⟩

private lemma not_surjective_comparison_intPolySubalgebraRat :
    let _ := GradedRing.gradedRingSubalgebraGrading
      (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ)))
      intPolySubalgebraRat isHomogeneous_intPolySubalgebraRat
    ¬ Function.Surjective (BalmerSpectrum.comparisonMapOfHom
      (constUnitFunctor ℤ (PeriodicVectorCat ℚ))
      (exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ))
      (GradedRing.subalgebraGrading
        (twistedSectionGrading (constUnitFunctor ℤ (PeriodicVectorCat ℚ))) intPolySubalgebraRat)
      intPolySubalgebraRat.val.toRingHom Function.injective_id
      (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff _ _ i x).mp hx)) := by
  let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ)
  let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ)
  intro _ hsurj
  obtain ⟨ev0, hev0⟩ := evalZero_intPoly_rat
  have hker_hom : (RingHom.ker ev0).IsHomogeneous
      (GradedRing.subalgebraGrading (twistedSectionGrading τ) intPolySubalgebraRat) := by
    intro d x hx
    rw [RingHom.mem_ker, hev0] at hx ⊢
    have hcomp := (GradedRing.coe_decompose_subalgebraGrading (twistedSectionGrading τ)
      intPolySubalgebraRat isHomogeneous_intPolySubalgebraRat x d).trans
      (coe_decompose_twistedSectionGrading τ (x : TwistedSectionRing τ) d)
    rw [hcomp]
    by_cases hd0 : d = 0
    · subst hd0; rw [DirectSum.of_eq_same]; exact hx
    · rw [DirectSum.of_eq_of_ne d 0 _ (Ne.symm hd0)]; exact map_zero _
  let q : HomogeneousSpectrum
      (GradedRing.subalgebraGrading (twistedSectionGrading τ) intPolySubalgebraRat) :=
    ⟨⟨RingHom.ker ev0, hker_hom⟩, RingHom.ker_isPrime ev0⟩
  obtain ⟨P, hP⟩ := hsurj q
  have ht1_mem : (⟨intPolyGenRat, Algebra.subset_adjoin rfl⟩ : intPolySubalgebraRat) ∈
      q.asHomogeneousIdeal := by
    change ev0 ⟨intPolyGenRat, _⟩ = 0; rw [hev0]
    rw [show intPolyGenRat 0 = 0 from DirectSum.of_eq_of_ne (1 : ℤ) 0 _ one_ne_zero.symm]
    exact map_zero _
  rw [← hP] at ht1_mem
  have hcomp := (BalmerSpectrum.of_mem_comparisonMap_iff τ hτ P 1
    (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) : TwistedSectionPiece τ 1)).mp ht1_mem
  exact hcomp (P.carrier.prop_of_isZero (isZero_coneObj_of_isIso (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))))

/-- Sharpness counterexample (`ℤ`-graded `ℚ[T] ⊂ ℚ[T, T⁻¹]`): `R = Algebra.adjoin ℚ {T₁}` is
homogeneous, finitely generated, Noetherian, and coherent with injective restricted comparison map,
yet the restricted comparison map is not surjective, demonstrating that surjectivity on a coherent
homogeneous subalgebra requires coherence of the ambient graded unit module over the localized
subalgebra. -/
theorem sharpness_int_poly_subalgebra_rat :
    let τ := constUnitFunctor ℤ (PeriodicVectorCat ℚ)
    let hτ := exists_tensor_inv_constUnitFunctor ℤ (PeriodicVectorCat ℚ)
    let t1 : TwistedSectionRing τ :=
      DirectSum.of (TwistedSectionPiece τ) (1 : ℤ)
        (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) : TwistedSectionPiece τ 1)
    let R : Subalgebra ℚ (TwistedSectionRing τ) := Algebra.adjoin ℚ {t1}
    ∃ (hR : DirectSum.SetLike.IsHomogeneous (twistedSectionGrading τ) R),
      let _ := GradedRing.gradedRingSubalgebraGrading (twistedSectionGrading τ) R hR
      Algebra.FiniteType ℚ R ∧ IsNoetherianRing R ∧ TauCeti.IsCoherentRing R ∧
        Function.Injective (BalmerSpectrum.comparisonMapOfHom τ hτ
          (GradedRing.subalgebraGrading (twistedSectionGrading τ) R)
          R.val.toRingHom Function.injective_id
          (fun i x hx ↦
            (GradedRing.mem_subalgebraGrading_iff (twistedSectionGrading τ) R i x).mp hx)) ∧
        ¬ Function.Surjective (BalmerSpectrum.comparisonMapOfHom τ hτ
          (GradedRing.subalgebraGrading (twistedSectionGrading τ) R)
          R.val.toRingHom Function.injective_id
          (fun i x hx ↦
            (GradedRing.mem_subalgebraGrading_iff (twistedSectionGrading τ) R i x).mp hx)) := by
  have hft : Algebra.FiniteType ℚ intPolySubalgebraRat :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton intPolyGenRat)
  have hnoeth : IsNoetherianRing intPolySubalgebraRat :=
    Algebra.FiniteType.isNoetherianRing ℚ intPolySubalgebraRat
  exact ⟨isHomogeneous_intPolySubalgebraRat, hft, hnoeth,
    @IsNoetherianRing.isCoherentRing _ _ hnoeth,
    fun P Q _ ↦ ((uniqueBalmerSpectrum ℚ).uniq P).trans ((uniqueBalmerSpectrum ℚ).uniq Q).symm,
    not_surjective_comparison_intPolySubalgebraRat⟩

end CategoryTheory.PeriodicVectorCat
