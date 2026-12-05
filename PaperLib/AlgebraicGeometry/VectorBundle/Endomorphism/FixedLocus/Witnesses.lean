module

public import PaperLib.AlgebraicGeometry.VectorBundle.Endomorphism.FixedLocus.Infinitesimal
public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Explicit Affine-Line Fixed-Point Witnesses

This module constructs explicit transverse scaling (`μ_c : T ↦ c T` for `c ≠ 1`) and parabolic
tangent (`τ : T ↦ T + T ^ 2`) endomorphism witnesses on the affine line `𝔸¹_k = Spec (.of k[X])`
over an arbitrary field `k`:

* For `c ≠ 1`, `Fix(μ_c) ≅ Spec (.of k)` is reduced with one-dimensional coordinate quotient and
  `ker (1 - d(μ_c)_0) = ⊥`.
* For `τ : T ↦ T + T ^ 2`, `0` is the unique `k`-rational fixed point, yet
  `Fix(τ) ≅ Spec (.of (k[X] ⧸ Ideal.span {X ^ 2}))` is a non-reduced Artinian dual-number scheme
  of global-section dimension `2` whose cotangent and tangent differentials at `0` equal `1` and
  whose Zariski tangent space at `0` has dimension `1`.

## Main declarations

* `AlgebraicGeometry.polyScaleAlgHom`, `AlgebraicGeometry.affineLineScaleEnd`,
  `AlgebraicGeometry.polyParabolicAlgHom`, `AlgebraicGeometry.affineLineParabolicEnd`,
  `AlgebraicGeometry.affineLineToSpec`, and `AlgebraicGeometry.affineLineOriginHom`: scaling and
  parabolic endomorphisms on `𝔸¹_k` fixing the origin.
* `AlgebraicGeometry.diffIdeal_polyScale`, `AlgebraicGeometry.quotientSpanXAlgEquiv`,
  `AlgebraicGeometry.affineLineScaleEndFixedLocusIsoSpec`, and
  `AlgebraicGeometry.isReduced_and_ker_tangentEnd_scaleEnd`: reduced multiplicity-one witness for
  transverse scaling `μ_c` (`c ≠ 1`).
* `AlgebraicGeometry.diffIdeal_polyParabolic`,
  `AlgebraicGeometry.unique_rationalFixedPoint_affineLineParabolicEnd`,
  `AlgebraicGeometry.affineLineParabolicEndFixedLocusIso`,
  `AlgebraicGeometry.finrank_quotient_span_X_sq`,
  `AlgebraicGeometry.not_isReduced_fixedLocus_affineLineParabolicEnd`,
  `AlgebraicGeometry.isArtinianScheme_fixedLocus_affineLineParabolicEnd`,
  `AlgebraicGeometry.fixedLocusParabolicGlobalSectionsAlgEquiv`,
  `AlgebraicGeometry.finrank_zariskiTangentSpace_fixedLocus_affineLineParabolicEnd`,
  `AlgebraicGeometry.cotangentEnd_affineLineParabolicEnd`, and
  `AlgebraicGeometry.tangentEnd_affineLineParabolicEnd`: non-reduced dual-number witness for
  parabolic `τ`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Polynomial
universe u

/-! ### Explicit transverse scaling vs. parabolic tangent witnesses on `𝔸¹_k` -/

namespace AlgebraicGeometry
section AffineLineWitnesses
variable (k : Type u) [Field k]
/-- The `k`-algebra endomorphism `T ↦ C c * T` of `k[X]` inducing scaling `μ_c` on `𝔸¹_k`. -/
def polyScaleAlgHom (c : k) : k[X] →ₐ[k] k[X] := aeval (C c * X)

/-- Definitional equation unfolding `polyScaleAlgHom k c` as `aeval (C c * X)`. -/
theorem polyScaleAlgHom_def (c : k) : polyScaleAlgHom k c = aeval (C c * X) := by rfl

/-- The scaling endomorphism `μ_c : Spec (.of k[X]) ⟶ Spec (.of k[X])` (`T ↦ c T`) on `𝔸¹_k`. -/
def affineLineScaleEnd (c : k) : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (polyScaleAlgHom k c).toRingHom)

/-- Definitional equation unfolding `affineLineScaleEnd k c` via `Spec.map`. -/
theorem affineLineScaleEnd_def (c : k) :
    affineLineScaleEnd k c = Spec.map (CommRingCat.ofHom (polyScaleAlgHom k c).toRingHom) := by rfl

/-- The `k`-algebra endomorphism `T ↦ T + T ^ 2` of `k[X]` inducing `τ` on `𝔸¹_k`. -/
def polyParabolicAlgHom : k[X] →ₐ[k] k[X] := aeval (X + X ^ 2)

/-- Definitional equation unfolding `polyParabolicAlgHom k` as `aeval (X + X ^ 2)`. -/
theorem polyParabolicAlgHom_def : polyParabolicAlgHom k = aeval (X + X ^ 2) := by rfl

/-- The parabolic endomorphism `τ : Spec (.of k[X]) ⟶ Spec (.of k[X])` (`T ↦ T + T ^ 2`). -/
def affineLineParabolicEnd : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (polyParabolicAlgHom k).toRingHom)

/-- Definitional equation unfolding `affineLineParabolicEnd k` via `Spec.map`. -/
theorem affineLineParabolicEnd_def : affineLineParabolicEnd k =
    Spec.map (CommRingCat.ofHom (polyParabolicAlgHom k).toRingHom) := by rfl

/-- Structure morphism `𝔸¹_k = Spec (.of k[X]) ⟶ Spec (.of k)`. -/
def affineLineToSpec : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

/-- Definitional equation unfolding `affineLineToSpec k` via `Spec.map`. -/
theorem affineLineToSpec_def :
    affineLineToSpec k = Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by rfl

/-- The origin `0 : Spec (.of k) ⟶ Spec (.of k[X])` on `𝔸¹_k` induced by evaluation at `0`. -/
def affineLineOriginHom : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom)

/-- Definitional equation unfolding `affineLineOriginHom k` via `Spec.map`. -/
theorem affineLineOriginHom_def :
    affineLineOriginHom k =
      Spec.map (CommRingCat.ofHom (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom) := by rfl

/-- The origin `affineLineOriginHom k` is a `k`-rational section of `affineLineToSpec k`. -/
@[reassoc (attr := simp)] theorem affineLineOrigin_comp_toSpec :
    affineLineOriginHom k ≫ affineLineToSpec k = 𝟙 (Spec (.of k)) := by
  rw [affineLineOriginHom_def, affineLineToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom.comp (algebraMap k k[X]) = RingHom.id k :=
    (AlgHom.comp_algebraMap (aeval (0 : k) : k[X] →ₐ[k] k)).trans Algebra.algebraMap_self
  rw [h]; exact Spec.map_id (CommRingCat.of k)

/-- The scaling endomorphism `affineLineScaleEnd k c` commutes with `affineLineToSpec k`. -/
@[reassoc (attr := simp)] theorem affineLineScaleEnd_comp_toSpec (c : k) :
    affineLineScaleEnd k c ≫ affineLineToSpec k = affineLineToSpec k := by
  rw [affineLineScaleEnd_def, affineLineToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom) (AlgHom.comp_algebraMap (polyScaleAlgHom k c))

/-- The scaling endomorphism `affineLineScaleEnd k c` fixes the origin `affineLineOriginHom k`. -/
@[reassoc (attr := simp)] theorem affineLineOrigin_comp_scaleEnd (c : k) :
    affineLineOriginHom k ≫ affineLineScaleEnd k c = affineLineOriginHom k := by
  rw [affineLineOriginHom_def, affineLineScaleEnd_def, polyScaleAlgHom_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom ∘ AlgHom.toRingHom)
    (algHom_ext (by simp) : (aeval (0 : k)).comp (aeval (C c * X)) = aeval (0 : k))

/-- The parabolic endomorphism `affineLineParabolicEnd k` commutes with `affineLineToSpec k`. -/
@[reassoc (attr := simp)] theorem affineLineParabolicEnd_comp_toSpec :
    affineLineParabolicEnd k ≫ affineLineToSpec k = affineLineToSpec k := by
  rw [affineLineParabolicEnd_def, affineLineToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom) (AlgHom.comp_algebraMap (polyParabolicAlgHom k))

/-- The parabolic endomorphism `affineLineParabolicEnd k` fixes `affineLineOriginHom k`. -/
@[reassoc (attr := simp)] theorem affineLineOrigin_comp_parabolicEnd :
    affineLineOriginHom k ≫ affineLineParabolicEnd k = affineLineOriginHom k := by
  rw [affineLineOriginHom_def, affineLineParabolicEnd_def, polyParabolicAlgHom_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom ∘ AlgHom.toRingHom)
    (algHom_ext (by simp :
      ((aeval (0 : k) : k[X] →ₐ[k] k).comp (aeval (X + X ^ 2))) X = aeval (0 : k) X))

private lemma locallyOfFiniteType_affineLineToSpec : LocallyOfFiniteType (affineLineToSpec k) := by
  rw [affineLineToSpec_def, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]; infer_instance

/-- For `c ≠ 1`, the difference ideal of `T ↦ C c * T` in `k[X]` is `Ideal.span {Polynomial.X}`. -/
theorem diffIdeal_polyScale {c : k} (hc : c ≠ 1) :
    (polyScaleAlgHom k c).toRingHom.diffIdeal = Ideal.span {(X : k[X])} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [RingHom.diffIdeal_def]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨P, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub,
      polyScaleAlgHom_def]
    change eval 0 (aeval (C c * X) P) - eval 0 P = 0
    have hcomp : (aeval (0 : k)).comp (aeval (C c * X)) = (aeval (0 : k) : k[X] →ₐ[k] k) := by
      apply algHom_ext; simp
    rw [← coe_aeval_eq_eval, ← AlgHom.comp_apply, DFunLike.congr_fun hcomp P,
      coe_aeval_eq_eval, sub_self]
  · rintro _ rfl
    have hmem := ((polyScaleAlgHom k c).toRingHom).sub_mem_diffIdeal X
    have heq : (polyScaleAlgHom k c).toRingHom X - X = C (c - 1) * X := by
      rw [polyScaleAlgHom_def]; change aeval (C c * X) X - X = C (c - 1) * X; simp [sub_mul]
    rw [heq] at hmem
    have hX : (X : k[X]) = C (c - 1)⁻¹ * (C (c - 1) * X) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), C_1, one_mul]
    rw [SetLike.mem_coe, hX]; exact Ideal.mul_mem_left _ _ hmem

/-- Canonical `k`-algebra isomorphism `k[X] ⧸ Ideal.span {X} ≃ₐ[k] k`. -/
def quotientSpanXAlgEquiv : (k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (by
    ext P; rw [Ideal.mem_span_singleton, RingHom.mem_ker]; change X ∣ P ↔ aeval (0 : k) P = 0
    rw [coe_aeval_eq_eval, X_dvd_iff, coeff_zero_eq_eval_zero])).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := (aeval (0 : k) : k[X] →ₐ[k] k))
      (g := Algebra.ofId k k[X]) fun r ↦ by simp)

/-- For `c ≠ 1`, `(affineLineScaleEnd k c).fixedLocus` is isomorphic to `Spec (.of k)`. -/
def affineLineScaleEndFixedLocusIsoSpec {c : k} (hc : c ≠ 1) :
    (affineLineScaleEnd k c).fixedLocus ≅ Spec (.of k) :=
  eqToIso (by rw [affineLineScaleEnd_def]) ≪≫
    (Spec.fixedLocusIso (polyScaleAlgHom k c).toRingHom).symm ≪≫
    Scheme.Spec.mapIso
      ((((Ideal.quotEquivOfEq (diffIdeal_polyScale k hc)).trans
        (quotientSpanXAlgEquiv k).toRingEquiv).symm).toCommRingCatIso).op

/-- For `c ≠ 1`, `(affineLineScaleEnd k c).fixedLocus` is reduced, its coordinate quotient has
`Module.finrank k = 1`, and `ker (1 - tangentEnd) = ⊥` at the origin. -/
theorem isReduced_and_ker_tangentEnd_scaleEnd {c : k} (hc : c ≠ 1) :
    IsReduced (affineLineScaleEnd k c).fixedLocus ∧
      Module.finrank k (k[X] ⧸ (polyScaleAlgHom k c).toRingHom.diffIdeal) = 1 ∧
      LinearMap.ker (1 -
        (affineLineScaleEnd k c).tangentEnd (affineLineOrigin_comp_toSpec k)
          (affineLineOrigin_comp_scaleEnd k c) : Module.End _ _) = ⊥ := by
  let eIso := affineLineScaleEndFixedLocusIsoSpec k hc
  have : LocallyOfFiniteType (affineLineToSpec k) := locallyOfFiniteType_affineLineToSpec k
  refine ⟨isReduced_of_isOpenImmersion eIso.hom, ?_, ?_⟩
  · exact (((Ideal.quotientEquivAlgOfEq k (diffIdeal_polyScale k hc)).trans
      (quotientSpanXAlgEquiv k)).toLinearEquiv.finrank_eq).trans (Module.finrank_self k)
  · rw [(affineLineScaleEnd k c).ker_one_sub_tangentEnd_eq_bot_iff_maximalIdeal_eq_bot
      (affineLineScaleEnd_comp_toSpec k c) (affineLineOrigin_comp_toSpec k)
      (affineLineOrigin_comp_scaleEnd k c)]
    let z := (affineLineScaleEnd k c).fixedLocusLift (affineLineOriginHom k)
      (affineLineOrigin_comp_scaleEnd k c) (IsLocalRing.closedPoint k)
    let pt : Spec (.of k) := IsLocalRing.closedPoint k
    have hpt : eIso.hom z = pt := Subsingleton.elim _ _
    let eStalk := ((asIso (eIso.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm.trans
      (((Spec (.of k)).presheaf.stalkCongr (.of_eq hpt)).commRingCatIsoToRingEquiv)).trans
      (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv
    exact IsLocalRing.isField_iff_maximalIdeal_eq.mp
      (MulEquiv.isField (Field.toIsField k) eStalk.toMulEquiv)

private lemma poly_parabolic_pow_sub_mem :
    ∀ n : ℕ, (X + (X : k[X]) ^ 2) ^ n - X ^ n ∈ Ideal.span {((X : k[X]) ^ 2)}
  | 0 => by simp
  | n + 1 => by
    have hstep : (X + (X : k[X]) ^ 2) ^ (n + 1) - X ^ (n + 1) =
        ((X + X ^ 2) ^ n - X ^ n) * (X + X ^ 2) + X ^ n * X ^ 2 := by rw [pow_succ, pow_succ]; ring
    rw [hstep]
    exact add_mem (Ideal.mul_mem_right _ _ (poly_parabolic_pow_sub_mem n))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- The difference ideal of `T ↦ T + T ^ 2` in `k[X]` is `Ideal.span {Polynomial.X ^ 2}`. -/
theorem diffIdeal_polyParabolic :
    (polyParabolicAlgHom k).toRingHom.diffIdeal = Ideal.span {(X ^ 2 : k[X])} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [RingHom.diffIdeal_def]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨P, rfl⟩; rw [SetLike.mem_coe, polyParabolicAlgHom_def]
    refine Polynomial.induction_on' P
      (fun p q hp hq ↦ by
        change aeval (X + X ^ 2) (p + q) - (p + q) ∈ _
        rw [map_add, add_sub_add_comm]; exact add_mem hp hq)
      (fun n a ↦ by
        change aeval (X + X ^ 2) (monomial n a) - monomial n a ∈ _
        rw [aeval_monomial, algebraMap_eq, ← C_mul_X_pow_eq_monomial, ← mul_sub]
        exact Ideal.mul_mem_left _ _ (poly_parabolic_pow_sub_mem k n))
  · rintro _ rfl; have hmem := ((polyParabolicAlgHom k).toRingHom).sub_mem_diffIdeal X
    have heq : (polyParabolicAlgHom k).toRingHom X - X = X ^ 2 := by
      rw [polyParabolicAlgHom_def]
      change (aeval (X + X ^ 2) : k[X] →ₐ[k] k[X]) X - X = X ^ 2; simp
    rwa [SetLike.mem_coe, ← heq]

/-- `affineLineParabolicEnd k` has a unique `k`-rational fixed point (`affineLineOriginHom k`). -/
theorem unique_rationalFixedPoint_affineLineParabolicEnd
    (p : Spec (.of k) ⟶ Spec (.of k[X]))
    (hp : p ≫ affineLineToSpec k = 𝟙 (Spec (.of k)))
    (hfp : p ≫ affineLineParabolicEnd k = p) :
    p = affineLineOriginHom k := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) :=
    Spec.map_id (CommRingCat.of k)
  have hp' : p ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by rw [← affineLineToSpec_def, hp, hid]
  have h0' : affineLineOriginHom k ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [← affineLineToSpec_def, affineLineOrigin_comp_toSpec k, hid]
  let x : (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).RationalPoint k := ⟨p, hp'⟩
  let x₀ : (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).RationalPoint k :=
    ⟨affineLineOriginHom k, h0'⟩
  suffices hx : x = x₀ from congrArg Scheme.Hom.RationalPoint.hom hx
  apply Scheme.Hom.rationalPointSpecEquivAlgHom.injective
  let ψ := Scheme.Hom.rationalPointSpecEquivAlgHom x
  have hspec : Spec.map (CommRingCat.ofHom ((ψ : k[X] →+* k).comp
      (polyParabolicAlgHom k).toRingHom)) = Spec.map (CommRingCat.ofHom (ψ : k[X] →+* k)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp,
      Scheme.Hom.specMap_rationalPointSpecEquivAlgHom x, ← affineLineParabolicEnd_def]; exact hfp
  have hX : ((ψ : k[X] →+* k).comp (polyParabolicAlgHom k).toRingHom) X = ψ X :=
    RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective hspec)) X
  rw [RingHom.comp_apply, AlgHom.coe_toRingHom, polyParabolicAlgHom_def] at hX
  change ψ (aeval (X + X ^ 2) X) = ψ X at hX
  rw [aeval_X, map_add, add_eq_left, map_pow, sq_eq_zero_iff] at hX
  have hψ0 : ψ = aeval (0 : k) := algHom_ext (hX.trans (aeval_X (0 : k)).symm)
  have hx₀ : Scheme.Hom.rationalPointSpecEquivAlgHom x₀ = aeval (0 : k) := by
    apply Scheme.Hom.rationalPointSpecEquivAlgHom.symm.injective
    rw [Equiv.symm_apply_apply]; apply Scheme.Hom.RationalPoint.ext
    rw [Scheme.Hom.rationalPointSpecEquivAlgHom_symm_apply_hom]; exact affineLineOriginHom_def k
  exact hψ0.trans hx₀.symm

private lemma eqToIso_fixedLocus_inv_ι {Y : Scheme.{u}} {f₁ f₂ : Y ⟶ Y} (hf : f₁ = f₂) :
    (eqToIso (congrArg Scheme.Hom.fixedLocus hf)).inv ≫ f₁.fixedLocusι = f₂.fixedLocusι := by
  cases hf; exact Category.id_comp _

/-- Canonical isomorphism
`(affineLineParabolicEnd k).fixedLocus ≅ Spec (.of (k[X] ⧸ Ideal.span {X ^ 2}))`. -/
def affineLineParabolicEndFixedLocusIso :
    (affineLineParabolicEnd k).fixedLocus ≅ Spec (.of (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])})) :=
  eqToIso (congrArg Scheme.Hom.fixedLocus (affineLineParabolicEnd_def k)) ≪≫
    (Spec.fixedLocusIso (polyParabolicAlgHom k).toRingHom).symm ≪≫
    Scheme.Spec.mapIso
      (((Ideal.quotEquivOfEq (diffIdeal_polyParabolic k)).symm).toCommRingCatIso).op

private lemma affineLineParabolicEndFixedLocusIso_inv_ι :
    (affineLineParabolicEndFixedLocusIso k).inv ≫ (affineLineParabolicEnd k).fixedLocusι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}))) := by
  rw [affineLineParabolicEndFixedLocusIso, Iso.trans_inv, Iso.trans_inv, Category.assoc,
    Category.assoc, eqToIso_fixedLocus_inv_ι (affineLineParabolicEnd_def k), Iso.symm_inv,
    Spec.fixedLocusIso_hom_ι, Functor.mapIso_inv]
  change Spec.map ((Ideal.quotEquivOfEq (diffIdeal_polyParabolic k)).toCommRingCatIso.hom) ≫
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (polyParabolicAlgHom k).toRingHom.diffIdeal)) = _
  rw [← Spec.map_comp]; rfl

/-- The dual-number coordinate algebra `k[X] ⧸ Ideal.span {X ^ 2}` of `Fix(τ)` has `finrank = 2`. -/
theorem finrank_quotient_span_X_sq :
    Module.finrank k (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) = 2 := by
  have hne : (X ^ 2 : k[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  change Module.finrank k (AdjoinRoot (X ^ 2 : k[X])) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis hne), AdjoinRoot.powerBasis_dim, natDegree_X_pow]

/-- The fixed-point scheme `(affineLineParabolicEnd k).fixedLocus` is not reduced. -/
theorem not_isReduced_fixedLocus_affineLineParabolicEnd :
    ¬ IsReduced (affineLineParabolicEnd k).fixedLocus := by
  intro _
  have hred : IsReduced (Spec (.of (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}))) :=
    isReduced_of_isOpenImmersion (affineLineParabolicEndFixedLocusIso k).inv
  rw [affine_isReduced_iff] at hred
  have h0 : Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X = 0 :=
    _root_.IsReduced.eq_zero _ ⟨2, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hdeg := Polynomial.natDegree_le_of_dvd h0 X_ne_zero; simp at hdeg

/-- The fixed-point scheme `(affineLineParabolicEnd k).fixedLocus` is an Artinian scheme. -/
theorem isArtinianScheme_fixedLocus_affineLineParabolicEnd :
    IsArtinianScheme (affineLineParabolicEnd k).fixedLocus := by
  have : FiniteDimensional k (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) :=
    .of_finrank_pos (by rw [finrank_quotient_span_X_sq]; omega)
  have : IsArtinianRing (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := isArtinian_of_tower k inferInstance
  have : IsArtinianScheme (Spec (.of (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}))) :=
    Scheme.isArtinianScheme_Spec.mpr inferInstance
  have : IsLocallyArtinian (affineLineParabolicEnd k).fixedLocus :=
    IsLocallyArtinian.of_isImmersion (affineLineParabolicEndFixedLocusIso k).hom
  have : CompactSpace (affineLineParabolicEnd k).fixedLocus :=
    (affineLineParabolicEndFixedLocusIso k).hom.homeomorph.symm.compactSpace
  exact ⟨⟩

private def globalSectionsAlgEquivOfIsoSpec {R : Type u} [CommRing R] [Algebra k R]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (e : Z ≅ Spec (.of R))
    (he : e.inv ≫ (Z ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    Γ(Z, ⊤) ≃ₐ[k] R := by
  let eRing : Γ(Z, ⊤) ≃+* R :=
    ((Scheme.Γ.mapIso e.symm.op) ≪≫ Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ ?_
  rw [Scheme.algebraMap_globalSections_eq, Scheme.Modules.baseRingToGlobalSections_apply]
  change (Scheme.ΓSpecIso (.of R)).hom (e.inv.appTop
    ((Z ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = algebraMap k R c
  have happ : (Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appTop ≫
      (e.inv.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) = CommRingCat.ofHom (algebraMap k R) := by
    rw [← Scheme.Hom.comp_appTop_assoc, he, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom happ c

/-- `k`-algebra isomorphism `Γ(Fix(τ), ⊤) ≃ₐ[k] k[X] ⧸ Ideal.span {X ^ 2}`. -/
def fixedLocusParabolicGlobalSectionsAlgEquiv :
    Γ((affineLineParabolicEnd k).fixedLocus, ⊤) ≃ₐ[k] k[X] ⧸ Ideal.span {(X ^ 2 : k[X])} :=
  globalSectionsAlgEquivOfIsoSpec k (affineLineParabolicEndFixedLocusIso k) <| by
    change (affineLineParabolicEndFixedLocusIso k).inv ≫
      (affineLineParabolicEnd k).fixedLocusι ≫ (Spec (.of k[X]) ↘ Spec (.of k)) = _
    rw [reassoc_of% (affineLineParabolicEndFixedLocusIso_inv_ι k), specOverSpec_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma isUnit_mk_quotient_span_X_sq_of_coeff_zero_ne {P : k[X]} (hp0 : P.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) P) := by
  set c := P.coeff 0; obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr (by simp [c] : (P - C c).coeff 0 = 0)
  let q := Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])})
  have hn2 : (q (P - C c)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hQ]
    exact ⟨Q ^ 2, by ring⟩
  have hcc : q (C c) * q (C c⁻¹) = 1 := by
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hp0, C_1, map_one]
  have hP : q P = q (C c) + q (P - C c) := by rw [← map_add, add_sub_cancel]
  rw [hP]; refine isUnit_iff_exists_inv.mpr ⟨q (C c⁻¹) * (1 - q (C c⁻¹) * q (P - C c)), ?_⟩
  linear_combination (1 - q (C c⁻¹) * q (P - C c)) * hcc - q (C c⁻¹) ^ 2 * hn2

private lemma isLocalRing_quotient_span_X_sq :
    IsLocalRing (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := by
  let R := k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}
  have hε : (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X : R) ≠ 0 := fun h0 ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hdeg := Polynomial.natDegree_le_of_dvd h0 X_ne_zero; simp at hdeg
  have : Nontrivial R := ⟨⟨_, 0, hε⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r ↦ ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  by_cases hp0 : P.coeff 0 = 0
  · obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hp0
    have hsq : (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) P) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hQ]
      exact ⟨Q ^ 2, by ring⟩
    exact Or.inr (isUnit_iff_exists_inv.mpr ⟨1 + Ideal.Quotient.mk _ P, by linear_combination -hsq⟩)
  · exact Or.inl (isUnit_mk_quotient_span_X_sq_of_coeff_zero_ne k hp0)

private lemma maximalIdeal_quotient_span_X_sq :
    let _ := isLocalRing_quotient_span_X_sq k
    IsLocalRing.maximalIdeal (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X} := by
  let _ := isLocalRing_quotient_span_X_sq k
  refine le_antisymm (fun r hr ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hp0 : P.coeff 0 = 0 := by
      by_contra hne; exact hr (isUnit_mk_quotient_span_X_sq_of_coeff_zero_ne k hne)
    obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hp0
    rw [hQ, map_mul]; exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ Q, rfl⟩
  · rintro _ rfl; rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    have hsq0 : (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    exact (hu.pow 2).ne_zero hsq0

private lemma finrank_cotangentSpace_quotient_span_X_sq :
    let _ := isLocalRing_quotient_span_X_sq k
    Module.finrank (IsLocalRing.ResidueField (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}))
      (IsLocalRing.CotangentSpace (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])})) = 1 := by
  let _ := isLocalRing_quotient_span_X_sq k; let R := k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}
  have : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing _
  have hmax := maximalIdeal_quotient_span_X_sq k
  refine le_antisymm (IsLocalRing.finrank_cotangentSpace_le_one_iff.mpr ⟨⟨_, hmax⟩⟩)
    (Nat.pos_of_ne_zero ?_)
  rw [Ne, IsLocalRing.finrank_cotangentSpace_eq_zero_iff, IsLocalRing.isField_iff_maximalIdeal_eq]
  intro hbot
  have hmem : Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X ∈ (⊥ : Ideal R) := by
    rw [← hbot, hmax]; exact Ideal.subset_span rfl
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem
  have hdeg := Polynomial.natDegree_le_of_dvd hmem X_ne_zero; simp at hdeg

private lemma finrank_cotangentSpace_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    Module.finrank (IsLocalRing.ResidueField R₁) (IsLocalRing.CotangentSpace R₁) =
      Module.finrank (IsLocalRing.ResidueField R₂) (IsLocalRing.CotangentSpace R₂) := by
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
  let toAddHom : IsLocalRing.CotangentSpace R₁ →+ IsLocalRing.CotangentSpace R₂ :=
    (Ideal.mapCotangent (IsLocalRing.maximalIdeal R₁) (IsLocalRing.maximalIdeal R₂)
      e.toRingHom.toIntAlgHom fun x hx ↦ map_nonunit e.toRingHom x hx).toAddMonoidHom
  let invAddHom : IsLocalRing.CotangentSpace R₂ →+ IsLocalRing.CotangentSpace R₁ :=
    (Ideal.mapCotangent (IsLocalRing.maximalIdeal R₂) (IsLocalRing.maximalIdeal R₁)
      e.symm.toRingHom.toIntAlgHom fun x hx ↦ map_nonunit e.symm.toRingHom x hx).toAddMonoidHom
  let eAdd : IsLocalRing.CotangentSpace R₁ ≃+ IsLocalRing.CotangentSpace R₂ :=
    { toFun := toAddHom, invFun := invAddHom
      left_inv := fun ω ↦ by
        obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal R₁).toCotangent_surjective ω
        exact congrArg (IsLocalRing.maximalIdeal R₁).toCotangent
          (Subtype.ext (e.symm_apply_apply m.1))
      right_inv := fun ω ↦ by
        obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal R₂).toCotangent_surjective ω
        exact congrArg (IsLocalRing.maximalIdeal R₂).toCotangent
          (Subtype.ext (e.apply_symm_apply m.1))
      map_add' := map_add _ }
  have hsmul : ∀ (c : IsLocalRing.ResidueField R₁) (ω : IsLocalRing.CotangentSpace R₁),
      eAdd (c • ω) = IsLocalRing.ResidueField.mapEquiv e c • eAdd ω := fun c ω ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal R₁).toCotangent_surjective ω
    change toAddHom (IsLocalRing.residue R₁ r • (IsLocalRing.maximalIdeal R₁).toCotangent m) =
      IsLocalRing.ResidueField.mapEquiv e (IsLocalRing.residue R₁ r) •
        (IsLocalRing.maximalIdeal R₂).toCotangent ⟨e m.1, _⟩
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue,
      ← IsLocalRing.ResidueField.algebraMap_eq, ← IsLocalRing.ResidueField.algebraMap_eq,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, ← map_smul, ← map_smul]
    exact congrArg (IsLocalRing.maximalIdeal R₂).toCotangent (Subtype.ext (map_mul e r m.1))
  have hrk := lift_rank_eq_of_equiv_equiv (IsLocalRing.ResidueField.mapEquiv e) eAdd
    (IsLocalRing.ResidueField.mapEquiv e).bijective hsmul
  rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, hrk, Cardinal.toNat_lift]

/-- `ZariskiTangentSpace` of `(affineLineParabolicEnd k).fixedLocus` at `0` has `finrank = 1`. -/
theorem finrank_zariskiTangentSpace_fixedLocus_affineLineParabolicEnd :
    Module.finrank
      (IsLocalRing.ResidueField ((affineLineParabolicEnd k).fixedLocus.presheaf.stalk
        ((affineLineParabolicEnd k).fixedLocusLift (affineLineOriginHom k)
          (affineLineOrigin_comp_parabolicEnd k) (IsLocalRing.closedPoint k))))
      (ZariskiTangentSpace (affineLineParabolicEnd k).fixedLocus
        ((affineLineParabolicEnd k).fixedLocusLift (affineLineOriginHom k)
          (affineLineOrigin_comp_parabolicEnd k) (IsLocalRing.closedPoint k))) = 1 := by
  let z := (affineLineParabolicEnd k).fixedLocusLift (affineLineOriginHom k)
    (affineLineOrigin_comp_parabolicEnd k) (IsLocalRing.closedPoint k)
  let _ := isLocalRing_quotient_span_X_sq k
  let eIso := affineLineParabolicEndFixedLocusIso k
  let qpt : PrimeSpectrum (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := eIso.hom z
  have hz : eIso.hom z = IsLocalRing.closedPoint (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := by
    change qpt = IsLocalRing.closedPoint _; apply PrimeSpectrum.ext
    refine le_antisymm (IsLocalRing.le_maximalIdeal qpt.isPrime.ne_top) ?_
    change IsLocalRing.maximalIdeal _ ≤ qpt.asIdeal; rw [maximalIdeal_quotient_span_X_sq k,
      Ideal.span_le]; rintro _ rfl
    have hsq0 : (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) X) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    exact qpt.isPrime.mem_of_pow_mem 2 (hsq0.symm ▸ qpt.asIdeal.zero_mem)
  let eStalk := ((asIso (eIso.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm.trans
    (((Spec (.of (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}))).presheaf.stalkCongr
      (.of_eq hz)).commRingCatIsoToRingEquiv)).trans
    (stalkClosedPointIso (.of (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}))).commRingCatIsoToRingEquiv
  have : LocallyOfFiniteType (affineLineToSpec k) := locallyOfFiniteType_affineLineToSpec k
  have : IsLocallyNoetherian (affineLineParabolicEnd k).fixedLocus :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((affineLineParabolicEnd k).fixedLocusι ≫ affineLineToSpec k)
  rw [Subspace.dual_finrank_eq, finrank_cotangentSpace_of_ringEquiv eStalk]
  exact finrank_cotangentSpace_quotient_span_X_sq k

private lemma finrank_zariskiCotangentSpace_affineLineOrigin_le_one :
    Module.finrank
      (IsLocalRing.ResidueField
        ((Spec (.of k[X])).presheaf.stalk (affineLineOriginHom k (IsLocalRing.closedPoint k))))
      (ZariskiCotangentSpace (Spec (.of k[X]))
        (affineLineOriginHom k (IsLocalRing.closedPoint k))) ≤ 1 := by
  let x : PrimeSpectrum k[X] := affineLineOriginHom k (IsLocalRing.closedPoint k)
  have : LocallyOfFiniteType (affineLineToSpec k) := locallyOfFiniteType_affineLineToSpec k
  have : IsLocallyNoetherian (Spec (.of k[X])) :=
    LocallyOfFiniteType.isLocallyNoetherian (affineLineToSpec k)
  let R := (Spec (.of k[X])).presheaf.stalk (affineLineOriginHom k (IsLocalRing.closedPoint k))
  let _ : Algebra k[X] R := StructureSheaf.stalkAlgebra k[X] x
  have : IsLocalization.AtPrime R x.asIdeal := by
    change @IsLocalization k[X] _ x.asIdeal.primeCompl
      ((Spec.structureSheaf k[X]).presheaf.stalk x) _ (StructureSheaf.stalkAlgebra k[X] x)
    exact StructureSheaf.IsLocalization.to_stalk k[X] x
  have hx : x.asIdeal = Ideal.span {(X : k[X])} := by
    have hpt : (x : Spec (.of k[X])) =
        (Spec.map (CommRingCat.ofHom (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom))
          (IsLocalRing.closedPoint k) := by rw [← affineLineOriginHom_def]
    rw [congrArg PrimeSpectrum.asIdeal hpt]
    change Ideal.comap (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom (IsLocalRing.maximalIdeal k) = _
    rw [IsLocalRing.maximalIdeal_eq_bot]; ext P; rw [Ideal.mem_comap, Ideal.mem_bot,
      Ideal.mem_span_singleton]; change aeval (0 : k) P = 0 ↔ X ∣ P
    rw [coe_aeval_eq_eval, X_dvd_iff, coeff_zero_eq_eval_zero]
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap k[X] R X} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal R, hx, Ideal.map_span,
      Set.image_singleton]
  exact IsLocalRing.finrank_cotangentSpace_le_one_iff.mpr ⟨⟨algebraMap k[X] R X, hmax⟩⟩

/-- At the origin of `𝔸¹_k`, `τ : T ↦ T + T ^ 2` induces the identity cotangent differential. -/
@[simp] theorem cotangentEnd_affineLineParabolicEnd :
    (affineLineParabolicEnd k).cotangentEnd (affineLineOrigin_comp_toSpec k)
      (affineLineOrigin_comp_parabolicEnd k) = 1 := by
  have hover_spec : (Spec (.of k[X]) ↘ Spec (.of k)) = affineLineToSpec k := specOverSpec_over
  have : (affineLineParabolicEnd k).IsOver (Spec (.of k)) :=
    ⟨hover_spec ▸ affineLineParabolicEnd_comp_toSpec k⟩
  have : LocallyOfFiniteType (affineLineToSpec k) := locallyOfFiniteType_affineLineToSpec k
  have : IsLocallyNoetherian (Spec (.of k[X])) :=
    LocallyOfFiniteType.isLocallyNoetherian (affineLineToSpec k)
  have hp_over : affineLineOriginHom k ≫ (Spec (.of k[X]) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) :=
    hover_spec ▸ affineLineOrigin_comp_toSpec k
  let L := (affineLineParabolicEnd k).cotangentEnd hp_over (affineLineOrigin_comp_parabolicEnd k)
  let W := LinearMap.range ((1 : Module.End _ _) - L)
  have hadd := Submodule.finrank_quotient_add_finrank W
  have hle := finrank_zariskiCotangentSpace_affineLineOrigin_le_one k
  have hq_pos : 0 < Module.finrank
      (IsLocalRing.ResidueField
        ((Spec (.of k[X])).presheaf.stalk (affineLineOriginHom k (IsLocalRing.closedPoint k))))
      (ZariskiCotangentSpace (Spec (.of k[X]))
        (affineLineOriginHom k (IsLocalRing.closedPoint k)) ⧸ W) := by
    by_contra h0; rw [Nat.not_lt, Nat.le_zero, Module.finrank_zero_iff] at h0
    have hsub : Subsingleton (ZariskiCotangentSpace (affineLineParabolicEnd k).fixedLocus
        ((affineLineParabolicEnd k).fixedLocusLift (affineLineOriginHom k)
          (affineLineOrigin_comp_parabolicEnd k) (IsLocalRing.closedPoint k))) :=
      ((affineLineParabolicEnd k).fixedLocusCotangentLinearEquiv hp_over
        (affineLineOrigin_comp_parabolicEnd k)).subsingleton_congr.mpr h0
    have htan := finrank_zariskiTangentSpace_fixedLocus_affineLineParabolicEnd k
    have : IsLocallyNoetherian (affineLineParabolicEnd k).fixedLocus :=
      LocallyOfFiniteType.isLocallyNoetherian
        ((affineLineParabolicEnd k).fixedLocusι ≫ affineLineToSpec k)
    rw [Subspace.dual_finrank_eq, Module.finrank_zero_of_subsingleton] at htan
    exact zero_ne_one htan
  have hr0 : Module.finrank
      (IsLocalRing.ResidueField
        ((Spec (.of k[X])).presheaf.stalk (affineLineOriginHom k (IsLocalRing.closedPoint k))))
      W = 0 := by omega
  exact (sub_eq_zero.mp (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0))).symm

/-- At the origin of `𝔸¹_k`, `τ : T ↦ T + T ^ 2` induces the identity tangent differential. -/
@[simp] theorem tangentEnd_affineLineParabolicEnd :
    (affineLineParabolicEnd k).tangentEnd (affineLineOrigin_comp_toSpec k)
      (affineLineOrigin_comp_parabolicEnd k) = 1 := by ext v ω; simp
end AffineLineWitnesses
end AlgebraicGeometry
