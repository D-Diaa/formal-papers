module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRing

import PaperLib.AlgebraicGeometry.MinimalModelProgram.Singularities
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Section Ring Invariance Under Linear Equivalence, Pullbacks, and Minimal Models

Under standard Lean axioms, invariance of $H^0(X, \mathcal{O}_X(D))$ and $R(X, D)$ on normal
integral Noetherian
$k$-schemes: principal-shift, linear-equivalence, and $k$-isomorphism invariance; codimension-one
lifts along modifications, effectivity of dominant $\mathbb{R}$-Cartier pullback, and Hartogs
exceptional invariance; invariance for weak nonpositivity on common resolutions, log minimal
models, log canonical models, and common roofs; and witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.divisorGlobalSectionsAddPrincipalLinearEquiv`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingAddPrincipalAlgEquiv`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingOfLinearlyEquivalentAlgEquiv`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingCongrIso`: principal-shift, linear-equivalence, and
  $k$-isomorphism invariance.
- `TauCeti.AlgebraicGeometry.IsModification.exists_codimOnePoint_lift`,
  `TauCeti.AlgebraicGeometry.divisorGlobalSectionsPullbackAddExceptionalLinearEquiv`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingPullbackAddExceptionalAlgEquiv`: pullback plus
  effective exceptional invariance.
- `TauCeti.AlgebraicGeometry.divisorSectionRingAlgEquivOfNonposCommonRoof`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingAlgEquivOfLogMinimalModel`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingAlgEquivOfLogCanonicalModel`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingAlgEquivOfCommonRoof`: invariance on minimal models,
  canonical models, and common roofs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order Polynomial TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open SchemeRealWeilDivisor (IsRCartier pullbackRCartier birationalPushforward)
open RealWeilDivisor (floor)
open WeilDivisor (toRealWeilDivisor)
open WeilDivisor.OrderSystem (ofScheme)

noncomputable section

private lemma finiteType_iff_of_algEquiv {k A B : Type*} [CommSemiring k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) : Algebra.FiniteType k A ↔ Algebra.FiniteType k B :=
  ⟨(Algebra.FiniteType.equiv · e), (Algebra.FiniteType.equiv · e.symm)⟩
private lemma isIso_stalkSpecializes_of_eq {X : Scheme.{u}} {x y : X} (h : x = y) :
    IsIso (X.presheaf.stalkSpecializes (specializes_of_eq h)) :=
  ⟨⟨X.presheaf.stalkSpecializes (specializes_of_eq h.symm),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..)⟩⟩
private lemma toRealWeilDivisor_principalDivisor_apply {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] (u : Z.functionFieldˣ) (z : CodimensionOnePoint Z) :
    toRealWeilDivisor ((ofScheme Z).principalDivisor (Additive.ofMul u)) z =
      (Z.ord (u : Z.functionField) z.1 : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_apply]; change (WeilDivisor.coeff _ z : ℝ) = _
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]; rfl
private lemma functionFieldRingEquiv_comp_eq {W X Y : Scheme.{u}} [IsIntegral W] [IsIntegral X]
    [IsIntegral Y] (p : W ⟶ X) [IsBirational p] (q : W ⟶ Y) [IsBirational q]
    (φ : X ⤏ Y) [φ.IsBirational] (hcomp : p.toRationalMap.comp φ = q.toRationalMap)
    (a : Y.functionField) :
    IsBirational.functionFieldRingEquiv p (Scheme.RationalMap.functionFieldRingEquiv φ a) =
      IsBirational.functionFieldRingEquiv q a := by
  let e := φ.partialIso; have : Nonempty e.source := e.dense_source.nonempty.to_subtype
  have : Nonempty e.target := e.dense_target.nonempty.to_subtype
  have hce : (p.toPartialMap.comp e.toPartialMap).toRationalMap = q.toPartialMap.toRationalMap := by
    rw [← Scheme.RationalMap.toRationalMap_comp]
    exact (Scheme.RationalMap.comp_congr rfl φ.toRationalMap_partialIso).trans hcomp
  obtain ⟨U, hU, hU₁, _, hcomm⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hce
  have : Nonempty U := hU.nonempty.to_subtype; let V : W.Opens := p ⁻¹ᵁ e.source
  have hUV : U ≤ V := fun _ hw ↦ by rcases hU₁ hw with ⟨⟨_, _⟩, hw', rfl⟩; exact hw'
  have : IsDominant (W.homOfLE hUV) :=
    ⟨(W.homOfLE hUV).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant U.ι := Opens.isDominant_ι hU
  have : IsDominant (p ∣_ e.source) := by
    have : IsDominant V.ι :=
      Opens.isDominant_ι (IsBirational.dense_preimage inferInstance e.dense_source)
    have hVp : IsDominant ((p ∣_ e.source) ≫ e.source.ι) := by
      rw [morphismRestrict_ι]; infer_instance
    refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_of_forall fun _ ↦ ?_)⟩
    rw [e.source.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]; exact hVp.denseRange.closure_eq ▸ trivial
  have hU_to_X : (W.homOfLE hUV ≫ (p ∣_ e.source)) ≫ e.source.ι = U.ι ≫ p := by
    rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  have hU_to_Y : W.homOfLE hUV ≫ (p ∣_ e.source) ≫ e.iso.hom ≫ e.target.ι = U.ι ≫ q := by
    refine Eq.trans ?_ (hcomm.trans (by
      change W.homOfLE (le_top : U ≤ ⊤) ≫ W.topIso.hom ≫ q = U.ι ≫ q
      rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]))
    dsimp only [Scheme.PartialMap.restrict, Scheme.PartialMap.comp, Scheme.Hom.toPartialMap,
      Scheme.PartialIso.toPartialMap]
    simp only [← Category.assoc]; congr 1; congr 1; rw [← cancel_mono e.source.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.topIso_hom]
    rw [Scheme.homOfLE_ι_assoc, Scheme.Hom.isoImage_inv_ι_assoc]
    exact (Scheme.homOfLE_ι_assoc W (show U ≤ _ from hU₁) p).symm
  have hff : ∀ {Z : Scheme.{u}} [IsIntegral Z] {g₁ g₂ : U.toScheme ⟶ Z} [IsDominant g₁]
      [IsDominant g₂] (b : Z.functionField),
      g₁ = g₂ → g₁.functionFieldMap b = g₂.functionFieldMap b := by rintro _ _ _ _ _ _ _ rfl; rfl
  apply (IsBirational.functionFieldRingEquiv U.ι).injective
  change U.ι.functionFieldMap (p.functionFieldMap ((IsBirational.functionFieldRingEquiv
    e.source.ι).symm (e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a)))) =
    U.ι.functionFieldMap (q.functionFieldMap a)
  rw [show U.ι.functionFieldMap (q.functionFieldMap a) = (U.ι ≫ q).functionFieldMap a by
        rw [Scheme.Hom.functionFieldMap_comp]; rfl,
    show U.ι.functionFieldMap (p.functionFieldMap _) = (U.ι ≫ p).functionFieldMap _ by
        rw [Scheme.Hom.functionFieldMap_comp]; rfl,
    ← hff _ hU_to_X, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
    IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply e.source.ι,
    show (W.homOfLE hUV ≫ (p ∣_ e.source)).functionFieldMap
        (e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a)) =
      (W.homOfLE hUV ≫ (p ∣_ e.source) ≫ e.iso.hom ≫ e.target.ι).functionFieldMap a by
        simp only [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]]
  exact hff a hU_to_Y

/-! ### Part 1: Principal-Shift, Linear-Equivalence, and Isomorphism Invariance -/

section PrincipalShift
variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsIntegral X]
  [IsNormalScheme X] [IsNoetherian X]

/-- Scaling by $u \in K(X)^\times$ gives
$H^0(X, \mathcal{O}_X(D + \mathrm{div}(u))) \simeq_k H^0(X, \mathcal{O}_X(D))$. -/
def divisorGlobalSectionsAddPrincipalLinearEquiv (D : SchemeWeilDivisor X)
    (g : Additive X.functionFieldˣ) :
    divisorGlobalSections k (D + (ofScheme X).principalDivisor g) ≃ₗ[k]
      divisorGlobalSections k D := by
  let u : X.functionFieldˣ := Additive.toMul g
  have hmem : ∀ f : X.functionField,
      f ∈ divisorGlobalSections k (D + (ofScheme X).principalDivisor g) ↔
        f * (u : X.functionField) ∈ divisorGlobalSections k D := fun f ↦ by
    rcases eq_or_ne f 0 with rfl | hf; · simp
    rw [mem_divisorGlobalSections_iff_of_ne_zero k hf,
      mem_divisorGlobalSections_iff_of_ne_zero k (mul_ne_zero hf u.ne_zero)]
    refine forall_congr' fun x ↦ ?_
    rw [show (D + (ofScheme X).principalDivisor g) x = D x + X.ord (u : X.functionField) x from by
      change WeilDivisor.coeff (D + (ofScheme X).principalDivisor g) x = _
      rw [WeilDivisor.coeff_add, WeilDivisor.OrderSystem.coeff_principalDivisor,
        WeilDivisor.OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply]; rfl,
      X.ord_mul hf u.ne_zero]; omega
  exact { toFun := fun f ↦ ⟨f.1 * (u : X.functionField), (hmem f.1).mp f.2⟩
          invFun := fun f ↦ ⟨f.1 * (u⁻¹ : X.functionFieldˣ), (hmem _).mpr (by simp [f.2])⟩
          left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
          map_add' := fun _ _ ↦ Subtype.ext (add_mul _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _) }
/-- Applying `divisorGlobalSectionsAddPrincipalLinearEquiv` multiplies a section by the unit $u$.
-/
@[simp] lemma coe_divisorGlobalSectionsAddPrincipalLinearEquiv_apply
    (D : SchemeWeilDivisor X) (g : Additive X.functionFieldˣ)
    (f : divisorGlobalSections k (D + (ofScheme X).principalDivisor g)) :
    (divisorGlobalSectionsAddPrincipalLinearEquiv k D g f : X.functionField) =
      f.1 * ((Additive.toMul g : X.functionFieldˣ) : X.functionField) := rfl

/-- Applying the inverse of `divisorGlobalSectionsAddPrincipalLinearEquiv` multiplies by $u^{-1}$.
-/
@[simp] lemma coe_divisorGlobalSectionsAddPrincipalLinearEquiv_symm_apply
    (D : SchemeWeilDivisor X) (g : Additive X.functionFieldˣ) (f : divisorGlobalSections k D) :
    ((divisorGlobalSectionsAddPrincipalLinearEquiv k D g).symm f : X.functionField) =
      f.1 * (((Additive.toMul g : X.functionFieldˣ)⁻¹ : X.functionFieldˣ) : X.functionField) := rfl

/-- Shifting $D$ by $\mathrm{div}(g)$ gives $R(X, D + \mathrm{div}(g)) \simeq_k R(X, D)$. -/
def divisorSectionRingAddPrincipalAlgEquiv (D : SchemeRealWeilDivisor X)
    (g : Additive X.functionFieldˣ) :
    divisorSectionRing k (D + toRealWeilDivisor ((ofScheme X).principalDivisor g)) ≃ₐ[k]
      divisorSectionRing k D := by
  let u : X.functionFieldˣ := Additive.toMul g
  let φ (v : X.functionFieldˣ) : Polynomial X.functionField →ₐ[k] Polynomial X.functionField :=
    (Polynomial.aeval (Polynomial.C (v : X.functionField) * Polynomial.X)).restrictScalars k
  have hcomp : ∀ v w : X.functionFieldˣ, (φ v).comp (φ w) = φ (w * v) := fun v w ↦ by
    apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext'
    · ext a; simp [φ]
    · simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, φ, AlgHom.coe_restrictScalars',
        Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq, Units.val_mul]
      rw [← mul_assoc, ← map_mul, mul_comm (w : X.functionField)]
  have h1 : φ 1 = AlgHom.id k _ :=
    AlgHom.toRingHom_injective (by apply Polynomial.ringHom_ext' <;> simp [φ])
  let e := AlgEquiv.ofAlgHom (φ u) (φ u⁻¹) (by rw [hcomp, inv_mul_cancel, h1])
    (by rw [hcomp, mul_inv_cancel, h1])
  have hcoeff : ∀ (P : Polynomial X.functionField) (m : ℕ),
      (e P).coeff m = P.coeff m * (u : X.functionField) ^ m := fun P m ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, add_mul]
    | monomial n a =>
      rw [show e (Polynomial.monomial n a) = Polynomial.monomial n (a * (u : _) ^ n) from by
        change Polynomial.aeval (Polynomial.C (u : X.functionField) * Polynomial.X) _ = _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, mul_pow, ← map_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
          Polynomial.C_mul_X_pow_eq_monomial], coeff_monomial_apply, coeff_monomial_apply]
      split_ifs with h <;> simp [h]
  have hmem : ∀ P : Polynomial X.functionField,
      P ∈ divisorSectionRing k (D + toRealWeilDivisor ((ofScheme X).principalDivisor g)) ↔
        e P ∈ divisorSectionRing k D := fun P ↦ by
    simp only [mem_divisorSectionRing_iff, hcoeff]; refine forall_congr' fun m ↦ ?_
    rw [smul_add, show (m : ℝ) • toRealWeilDivisor ((ofScheme X).principalDivisor g) =
        toRealWeilDivisor ((ofScheme X).principalDivisor (m • g)) from by
      rw [← (ofScheme X).principalHom_apply (m • g), map_nsmul, (ofScheme X).principalHom_apply]
      ext x; simp [Finsupp.coe_smul, Pi.smul_apply, WeilDivisor.toRealWeilDivisor_apply],
      RealWeilDivisor.floor_add_toRealWeilDivisor]
    have hpow : ((Additive.toMul (m • g) : X.functionFieldˣ) : X.functionField) =
        (u : X.functionField) ^ m := by simp [u, toMul_nsmul]
    let eL := divisorGlobalSectionsAddPrincipalLinearEquiv k (floor ((m : ℝ) • D)) (m • g)
    refine ⟨fun h ↦ by simpa [eL, hpow] using (eL ⟨P.coeff m, h⟩).2, fun h ↦ ?_⟩
    have h' := (eL.symm ⟨P.coeff m * (u : X.functionField) ^ m, h⟩).2
    rwa [show (eL.symm ⟨P.coeff m * (u : X.functionField) ^ m, h⟩ : X.functionField) = P.coeff m
      from by dsimp only [eL]; rw [
        coe_divisorGlobalSectionsAddPrincipalLinearEquiv_symm_apply,
        Units.val_inv_eq_inv_val, hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m u.ne_zero),
        mul_one]] at h'
  exact (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by ext Q; exact
    ⟨fun ⟨P, hP, h⟩ ↦ h ▸ (hmem P).mp hP,
      fun hQ ↦ ⟨e.symm Q, (hmem _).mpr (by simpa using hQ), e.apply_symm_apply Q⟩⟩))
/-- Finite generation of $R(X, D)$ is invariant under adding a principal Weil divisor. -/
theorem finiteType_divisorSectionRing_add_principalDivisor_iff (D : SchemeRealWeilDivisor X)
    (g : Additive X.functionFieldˣ) :
    Algebra.FiniteType k (divisorSectionRing k
        (D + toRealWeilDivisor ((ofScheme X).principalDivisor g))) ↔
      Algebra.FiniteType k (divisorSectionRing k D) :=
  finiteType_iff_of_algEquiv (divisorSectionRingAddPrincipalAlgEquiv k D g)

/-- Linearly equivalent $D_1 \sim D_2$ give $R(X, D_1 + \Delta) \simeq_k R(X, D_2 + \Delta)$. -/
def divisorSectionRingOfLinearlyEquivalentAlgEquiv {D₁ D₂ : SchemeWeilDivisor X}
    (hlin : (ofScheme X).LinearlyEquivalent D₁ D₂) (Δ : SchemeRealWeilDivisor X) :
    divisorSectionRing k (toRealWeilDivisor D₁ + Δ) ≃ₐ[k]
      divisorSectionRing k (toRealWeilDivisor D₂ + Δ) := by
  have hg := (ofScheme X).linearlyEquivalent_iff_exists_principalDivisor.mp hlin
  let g := hg.choose
  have hD₁ : D₁ = D₂ + (ofScheme X).principalDivisor g := eq_add_of_sub_eq' hg.choose_spec.symm
  exact (Subalgebra.equivOfEq _ _ (congrArg (divisorSectionRing k)
    (by rw [hD₁, map_add, add_right_comm]))).trans
    (divisorSectionRingAddPrincipalAlgEquiv k (toRealWeilDivisor D₂ + Δ) g)
/-- Finite generation of $R(X, D + \Delta)$ depends only on the linear equivalence class of $D$. -/
theorem finiteType_divisorSectionRing_iff_of_linearlyEquivalent {D₁ D₂ : SchemeWeilDivisor X}
    (hlin : (ofScheme X).LinearlyEquivalent D₁ D₂) (Δ : SchemeRealWeilDivisor X) :
    Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor D₁ + Δ)) ↔
      Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor D₂ + Δ)) :=
  finiteType_iff_of_algEquiv (divisorSectionRingOfLinearlyEquivalentAlgEquiv k hlin Δ)
end PrincipalShift

section IsoInvariance
variable {X Y : Scheme.{u}}
private lemma functionFieldRingEquiv_of_isBirational_toRationalMap [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsBirational f] :
    Scheme.RationalMap.functionFieldRingEquiv f.toRationalMap =
      IsBirational.functionFieldRingEquiv f :=
  RingEquiv.ext fun a ↦ by
    simpa only [IsBirational.functionFieldRingEquiv_apply, Scheme.Hom.functionFieldMap_id,
      CommRingCat.hom_id, RingHom.id_apply] using functionFieldRingEquiv_comp_eq (𝟙 X) f
        f.toRationalMap (by rw [← Scheme.Hom.toRationalMap_comp, Category.id_comp]) a
private lemma valuationSubring_comap_of_isIso_stalkMap [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsBirational f] (x : CodimensionOnePoint X) (y : CodimensionOnePoint Y)
    (hxy : f x.1 = y.1) [IsIso (f.stalkMap x.1)] :
    x.valuationSubring.comap (IsBirational.functionFieldRingEquiv f).toRingHom =
      y.valuationSubring := by
  ext z; change (∃ s : X.presheaf.stalk x.1,
      algebraMap (X.presheaf.stalk x.1) X.functionField s = f.functionFieldMap z) ↔
    ∃ t : Y.presheaf.stalk y.1, algebraMap (Y.presheaf.stalk y.1) Y.functionField t = z
  let σ := Y.presheaf.stalkSpecializes (specializes_of_eq hxy)
  have : IsIso σ := isIso_stalkSpecializes_of_eq hxy
  let eS : Y.presheaf.stalk y.1 ≅ X.presheaf.stalk x.1 := asIso σ ≪≫ asIso (f.stalkMap x.1)
  have hcomm : ∀ t : Y.presheaf.stalk y.1,
      algebraMap (X.presheaf.stalk x.1) X.functionField (eS.hom t) =
        f.functionFieldMap (algebraMap (Y.presheaf.stalk y.1) Y.functionField t) := fun t ↦ by
    change algebraMap (X.presheaf.stalk x.1) X.functionField (f.stalkMap x.1 (σ t)) = _
    rw [← f.functionFieldMap_algebraMap_stalk x.1 (σ t)]
    have hc := TopCat.Presheaf.stalkSpecializes_comp Y.presheaf
      ((genericPoint_spec Y).specializes (Set.mem_univ (f x.1))) (specializes_of_eq hxy)
    exact congrArg f.functionFieldMap.hom (congr($hc t))
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨eS.inv s, (IsBirational.functionFieldRingEquiv f).injective ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨eS.hom t, (hcomm t).trans (congrArg f.functionFieldMap.hom ht)⟩⟩
  change f.functionFieldMap (algebraMap (Y.presheaf.stalk y.1) Y.functionField (eS.inv s)) =
    f.functionFieldMap z; rw [← hcomm, Iso.inv_hom_id_apply, hs]

/-- Every isomorphism $e : X \cong Y$ induces a birational contraction $X \dashrightarrow Y$. -/
theorem Scheme.RationalMap.isBirationalContraction_of_isIso [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (e : X ≅ Y) : Scheme.RationalMap.IsBirationalContraction e.hom.toRationalMap := fun y ↦ by
  have hcoht : Order.coheight (e.inv y.1) = 1 := (coheight_eq_of_isOpenImmersion e.inv).trans y.2
  refine ⟨⟨e.inv y.1, hcoht⟩, ?_⟩; rw [functionFieldRingEquiv_of_isBirational_toRationalMap]
  exact valuationSubring_comap_of_isIso_stalkMap e.hom ⟨e.inv y.1, hcoht⟩ y
    (by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl)
/-- The codimension-one map of an isomorphism $e : X \cong Y$ sends $y$ to $e^{-1}(y)$. -/
@[simp] theorem Scheme.RationalMap.IsBirationalContraction.codimOneMap_of_isIso [IsIntegral X]
    [IsNormalScheme X] [IsLocallyNoetherian X] [X.IsSeparated] [IsIntegral Y] [IsNormalScheme Y]
    [IsLocallyNoetherian Y] (e : X ≅ Y) (y : CodimensionOnePoint Y) :
    ((Scheme.RationalMap.isBirationalContraction_of_isIso e).codimOneMap y : X) = e.inv y.1 := by
  let x : CodimensionOnePoint X := ⟨e.inv y.1, (coheight_eq_of_isOpenImmersion e.inv).trans y.2⟩
  have hspec := (Scheme.RationalMap.isBirationalContraction_of_isIso e).codimOneMap_spec y
  rw [functionFieldRingEquiv_of_isBirational_toRationalMap] at hspec
  have hspec' := valuationSubring_comap_of_isIso_stalkMap e.hom x y
    (by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl)
  have hval : ((Scheme.RationalMap.isBirationalContraction_of_isIso e).codimOneMap
      y).valuationSubring = x.valuationSubring := by
    ext z; have hz := congrArg (fun V : ValuationSubring Y.functionField ↦
      (IsBirational.functionFieldRingEquiv e.hom).symm z ∈ V) (hspec.trans hspec'.symm)
    simpa only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] using hz.to_iff
  exact congrArg Subtype.val (CodimensionOnePoint.valuationSubring_injective hval)

section IsoSectionRing
variable (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [X.IsSeparated]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] [Y.IsSeparated]

/-- A $k$-isomorphism $e : X \cong Y$ induces $R(X, D) \simeq_k R(Y, e_* D)$. -/
def divisorSectionRingCongrIso (e : X ≅ Y) [he : e.hom.IsOver (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) :
    divisorSectionRing k D ≃ₐ[k] divisorSectionRing k (birationalPushforward e.hom.toRationalMap
      (Scheme.RationalMap.isBirationalContraction_of_isIso e) D) := by
  have : e.inv.IsOver (Spec (.of k)) :=
    ⟨by rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, he.comp_over]⟩
  let eK : X.functionField ≃ₐ[k] Y.functionField :=
    AlgEquiv.ofBijective (e.inv.functionFieldAlgHom k) (by
      simpa only [Function.Bijective, Function.Injective, Function.Surjective,
        Scheme.Hom.functionFieldAlgHom_apply] using
          ConcreteCategory.bijective_of_isIso e.inv.functionFieldMap)
  let eP := Polynomial.mapAlgEquiv eK
  have hmem : ∀ P : Polynomial X.functionField,
      P ∈ divisorSectionRing k D ↔ eP P ∈ divisorSectionRing k (birationalPushforward
        e.hom.toRationalMap (Scheme.RationalMap.isBirationalContraction_of_isIso e) D) := fun P ↦ by
    simp only [mem_divisorSectionRing_iff]; refine forall_congr' fun m ↦ ?_
    rw [show (eP P).coeff m = eK (P.coeff m) from Polynomial.coeff_map _ _]
    rcases eq_or_ne (P.coeff m) 0 with h0 | hne; · simp [h0]
    rw [mem_divisorGlobalSections_iff_of_ne_zero k hne,
      mem_divisorGlobalSections_iff_of_ne_zero k ((map_ne_zero_iff eK eK.injective).mpr hne)]
    let fY : CodimensionOnePoint Y → CodimensionOnePoint X :=
      fun y ↦ ⟨e.inv y.1, (coheight_eq_of_isOpenImmersion e.inv).trans y.2⟩
    have hcond : ∀ y : CodimensionOnePoint Y,
        -(floor ((m : ℝ) • birationalPushforward e.hom.toRationalMap
            (Scheme.RationalMap.isBirationalContraction_of_isIso e) D) y) ≤
              Y.ord (eK (P.coeff m)) y.1 ↔
          -(floor ((m : ℝ) • D) (fY y)) ≤ X.ord (P.coeff m) (fY y).1 := fun y ↦ by
      have hmap : (Scheme.RationalMap.isBirationalContraction_of_isIso e).codimOneMap y = fY y :=
        Subtype.ext (Scheme.RationalMap.IsBirationalContraction.codimOneMap_of_isIso e y)
      simp [eK, Scheme.Hom.functionFieldAlgHom_apply, Scheme.ord_functionFieldMap e.inv _ y.1,
        RealWeilDivisor.floor_apply, smul_eq_mul, SchemeRealWeilDivisor.birationalPushforward_apply,
        hmap, fY]
    refine ⟨fun h y ↦ (hcond y).mpr (h (fY y)), fun h x ↦ ?_⟩
    let y : CodimensionOnePoint Y := ⟨e.hom x.1, (coheight_eq_of_isOpenImmersion e.hom).trans x.2⟩
    exact (Subtype.ext (by change (e.hom ≫ e.inv) x.1 = x.1; rw [e.hom_inv_id]; rfl) : fY y = x) ▸
      (hcond y).mp (h y)
  exact (eP.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by ext Q; exact
    ⟨fun ⟨P, hP, h⟩ ↦ h ▸ (hmem P).mp hP,
      fun hQ ↦ ⟨eP.symm Q, (hmem _).mpr (by simpa using hQ), eP.apply_symm_apply Q⟩⟩))
/-- Finite generation of graded section rings is invariant under $k$-isomorphisms. -/
theorem finiteType_divisorSectionRing_iff_of_iso (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) :
    Algebra.FiniteType k (divisorSectionRing k (birationalPushforward e.hom.toRationalMap
        (Scheme.RationalMap.isBirationalContraction_of_isIso e) D)) ↔
      Algebra.FiniteType k (divisorSectionRing k D) :=
  (finiteType_iff_of_algEquiv (divisorSectionRingCongrIso k e D)).symm
end IsoSectionRing
end IsoInvariance

/-! ### Part 2: Codimension-One Lifts, Pullbacks, and Hartogs Exceptional Invariance -/

section ModificationLifts
variable {X Y : Scheme.{u}}

/-- The $k$-algebra isomorphism $K(X) \simeq_k K(Y)$ induced by a $k$-modification $f : Y \to X$. -/
def IsModification.functionFieldAlgEquiv (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsModification f] : X.functionField ≃ₐ[k] Y.functionField :=
  AlgEquiv.ofBijective (f.functionFieldAlgHom k) (by
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Scheme.Hom.functionFieldAlgHom_apply] using
        ConcreteCategory.bijective_of_isIso f.functionFieldMap)
/-- Underlying map of `IsModification.functionFieldAlgEquiv` is `f.functionFieldMap`. -/
@[simp] lemma IsModification.functionFieldAlgEquiv_apply (k : Type u) [Field k]
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsModification f] (a : X.functionField) :
    IsModification.functionFieldAlgEquiv k f a = f.functionFieldMap a :=
  f.functionFieldAlgHom_apply k a

private lemma ord_functionFieldMap_of_isIso_stalkMap [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsDominant f] {y : Y}
    (hy : Order.coheight y = 1) (hfy : Order.coheight (f y) = 1) [IsIso (f.stalkMap y)]
    (g : X.functionField) : Y.ord (f.functionFieldMap g) y = X.ord g (f y) := by
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy, Scheme.ord_eq_ordHom_of_coheight_eq_one hfy]
  congr 2; have := krullDimLE_of_coheight_le hy.le; have := krullDimLE_of_coheight_le hfy.le
  exact TauCeti.Ring.ordFrac_map_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
    f.functionFieldMap.hom (f.functionFieldMap_algebraMap_stalk y) g
private lemma isIso_stalkMap_of_notMem_exceptionalLocus (f : Y ⟶ X) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : IsIso (f.stalkMap y) := by
  have hyU : y ∈ f ⁻¹ᵁ f.maxIsoOpen := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f f.maxIsoOpen ⟨y, hyU⟩)).mp
    ((MorphismProperty.isomorphisms.iff _).mpr
      (((isIso_iff_isIso_stalkMap (f ∣_ f.maxIsoOpen)).mp inferInstance).2 ⟨y, hyU⟩))
private lemma coheight_apply_of_notMem_exceptionalLocus (f : Y ⟶ X) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : Order.coheight (f y) = Order.coheight y := by
  let yU : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := ⟨y, not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)⟩
  rw [show f y = f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) yU) from by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl,
    coheight_eq_of_isOpenImmersion f.maxIsoOpen.ι, coheight_eq_of_isOpenImmersion (f ∣_ _),
    ← coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι (x := yU)]; rfl
private lemma isIso_stalkMap_at_codimOnePoint [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsIntegral Y] (f : Y ⟶ X) [IsBirational f]
    {x : CodimensionOnePoint X} {y : Y} (hy : f y = x.1) : IsIso (f.stalkMap y) := by
  have : IsDiscreteValuationRing (X.presheaf.stalk (f y)) :=
    hy.symm ▸ CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
  let R := X.presheaf.stalk (f y); let S := Y.presheaf.stalk y
  let _ : Algebra R S := (f.stalkMap y).hom.toAlgebra
  let _ : Algebra X.functionField Y.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := by rw [RingHom.algebraMap_toAlgebra]; infer_instance
  refine (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mpr ⟨fun a b hab ↦
    IsFractionRing.injective R X.functionField ((ConcreteCategory.bijective_of_isIso
      f.functionFieldMap).1 ((f.functionFieldMap_algebraMap_stalk y a).trans
        (hab ▸ (f.functionFieldMap_algebraMap_stalk y b).symm))), fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
    (IsFractionRing.injective S Y.functionField)
    (RingHom.ext fun a ↦ (f.functionFieldMap_algebraMap_stalk y a).symm)
    ⟨b, (IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _).symm⟩
  exact ⟨a, IsFractionRing.injective S Y.functionField <| by
    rw [← f.functionFieldMap_algebraMap_stalk y a, ha]
    exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _⟩
private lemma eq_of_map_eq_of_isIso_stalkMap [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    [IsBirational f] [IsSeparated f] {y₁ y₂ : Y} (hy : f y₁ = f y₂)
    [IsIso (f.stalkMap y₁)] [IsIso (f.stalkMap y₂)] : y₁ = y₂ := by
  let P := X.presheaf; let Q := Y.presheaf; let σ' := P.stalkSpecializes (specializes_of_eq hy)
  have : IsIso σ' := isIso_stalkSpecializes_of_eq hy
  let e : Q.stalk y₂ ⟶ Q.stalk y₁ := inv (f.stalkMap y₂) ≫ σ' ≫ f.stalkMap y₁
  have : IsLocalHom e.hom := isLocalHom_of_isIso e
  have hl_over : Y.fromSpecStalk y₁ ≫ f = (Spec.map e ≫ Y.fromSpecStalk y₂) ≫ f := by
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
      show f.stalkMap y₂ ≫ e = σ' ≫ f.stalkMap y₁ from by dsimp [e]; rw [IsIso.hom_inv_id_assoc],
      Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  let g₁ := Q.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₁))
  have : IsDominant (Spec.map g₁) := ⟨RingHom.denseRange_comap_of_injective _
    (IsFractionRing.injective (Q.stalk y₁) Y.functionField)⟩
  have hl_gen : Spec.map g₁ ≫ Y.fromSpecStalk y₁ =
      Spec.map g₁ ≫ (Spec.map e ≫ Y.fromSpecStalk y₂) := by
    rw [Y.SpecMap_stalkSpecializes_fromSpecStalk, ← Category.assoc, ← Spec.map_comp,
      show e ≫ g₁ = Q.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₂)) from by
        dsimp only [e]; rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]; ext a
        change (σ' ≫ f.stalkMap y₁ ≫ g₁) a = _
        have hc := TopCat.Presheaf.stalkSpecializes_comp P
          ((genericPoint_spec X).specializes (Set.mem_univ (f y₁))) (specializes_of_eq hy)
        exact (f.functionFieldMap_algebraMap_stalk y₁ (σ' a)).symm.trans
          ((congrArg f.functionFieldMap.hom congr($hc a)).trans
            (f.functionFieldMap_algebraMap_stalk y₂ a)),
      Y.SpecMap_stalkSpecializes_fromSpecStalk]
  have : IsReduced (Spec (Q.stalk y₁)) := by
    have : _root_.IsReduced (Q.stalk y₁) := inferInstance; infer_instance
  exact Scheme.eq_of_fromSpecStalk_eq_specMap_comp (CommRingCat.Hom.hom e)
    (ext_of_isDominant_of_isSeparated f hl_over (Spec.map g₁) hl_gen)

/-- **Codimension-one lift along modifications.** Every $x \in X^{(1)}$ lifts uniquely along any
modification $f : Y \to X$ to a non-exceptional $y \in Y^{(1)}$ with $f(y) = x$ and
$\mathrm{ord}_y(f^* g) = \mathrm{ord}_x(g)$. -/
theorem IsModification.exists_codimOnePoint_lift [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsModification f]
    (x : CodimensionOnePoint X) :
    ∃ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus ∧ f (y : Y) = (x : X) ∧
      ∀ g : X.functionField, Y.ord (f.functionFieldMap g) y.1 = X.ord g x.1 := by
  obtain ⟨y0, hy0⟩ := (AlgebraicGeometry.Surjective.of_isProper_of_isDominant f).surj x.1
  have hstalk0 : IsIso (f.stalkMap y0) := isIso_stalkMap_at_codimOnePoint f hy0
  have hcoht0 : Order.coheight y0 = 1 := by
    have : IsDiscreteValuationRing (X.presheaf.stalk (f y0)) :=
      hy0.symm ▸ CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
    have : IsDiscreteValuationRing (Y.presheaf.stalk y0) :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (asIso (f.stalkMap y0)).commRingCatIsoToRingEquiv
    exact WithBot.coe_injective (by
      rw [← ringKrullDim_stalk_eq_coheight,
        IsDiscreteValuationRing.ringKrullDim_eq_one (Y.presheaf.stalk y0)]; rfl)
  have huniq : ∀ y' : Y, f y' = x.1 → y' = y0 := fun y' hy' ↦ by
    have := isIso_stalkMap_at_codimOnePoint f hy'
    exact eq_of_map_eq_of_isIso_stalkMap f (hy'.trans hy0.symm)
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV₀, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x.1) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV₀⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y0 ∈ f ⁻¹ᵁ V₀ from by change f y0 ∈ V₀; rwa [hy0]) (f ⁻¹ᵁ V₀).isOpen
  let U₀ : X.Opens :=
    V₀ ⊓ ⟨(f '' (W : Set Y)ᶜ)ᶜ, (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  obtain ⟨s, hsU₀, hxs⟩ := hV₀.exists_basicOpen_le (V := U₀)
    ⟨x.1, ⟨hxV₀, fun ⟨y', hy'W, hy'f⟩ ↦ hy'W (huniq y' hy'f ▸ hyW)⟩⟩ hxV₀
  let U : X.Opens := X.basicOpen s
  have hpreU_eq : f ⁻¹ᵁ U = Y.basicOpen (f.appLE V₀ W hWV₀ s) := by
    rw [Scheme.basicOpen_appLE f W V₀ hWV₀ s,
      inf_eq_right.mpr fun y' hy' ↦ by_contra fun hy'W ↦ (hsU₀ hy').2 ⟨y', hy'W, rfl⟩]
  have hiso_U : IsIso (f ∣_ U) := by
    have : IsAffine U.toScheme := hV₀.basicOpen s
    have : IsAffine (f ⁻¹ᵁ U).toScheme := hpreU_eq ▸ hW.basicOpen (f.appLE V₀ W hWV₀ s)
    have : IsIso (f ∣_ U).appTop := by
      rw [morphismRestrict_appTop]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (IsModification.isIso_app f _)
        (Functor.map_isIso Y.presheaf (eqToIso (image_morphismRestrict_preimage f U ⊤)).op.hom)
    have : IsIso ((f ∣_ U) ≫ U.toScheme.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]; infer_instance
    exact IsIso.of_isIso_comp_right (f ∣_ U) U.toScheme.toSpecΓ
  refine ⟨⟨y0, hcoht0⟩, ?_, hy0, fun g ↦ by
    rw [ord_functionFieldMap_of_isIso_stalkMap f hcoht0 (hy0.symm ▸ x.2) g, hy0]⟩
  rw [Scheme.Hom.mem_exceptionalLocus_iff, not_not]
  exact (f.le_maxIsoOpen_iff.mpr hiso_U) (by change f y0 ∈ U; rwa [hy0])

end ModificationLifts

section ExceptionalInvariance
variable {X Y : Scheme.{u}}

/-- An $\mathbb{R}$-Weil divisor $E$ on $Y$ is **$f$-exceptional** if $E(y) = 0$ at every
codimension-one point $y \in Y^{(1)}$ outside `f.exceptionalLocus`. -/
def SchemeRealWeilDivisor.IsExceptionalFor (f : Y ⟶ X) (E : SchemeRealWeilDivisor Y) : Prop :=
  ∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus → E y = 0
/-- Definitional unfolding of `SchemeRealWeilDivisor.IsExceptionalFor`. -/
theorem SchemeRealWeilDivisor.isExceptionalFor_def (f : Y ⟶ X) (E : SchemeRealWeilDivisor Y) :
    SchemeRealWeilDivisor.IsExceptionalFor f E =
      (∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus → E y = 0) := rfl

/-- Characterization of an $f$-exceptional $\mathbb{R}$-Weil divisor. -/
@[grind =] theorem SchemeRealWeilDivisor.isExceptionalFor_iff (f : Y ⟶ X)
    {E : SchemeRealWeilDivisor Y} :
    SchemeRealWeilDivisor.IsExceptionalFor f E ↔
      ∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus → E y = 0 := Iff.rfl

/-- The zero $\mathbb{R}$-Weil divisor is $f$-exceptional for every morphism $f$. -/
@[simp] theorem SchemeRealWeilDivisor.isExceptionalFor_zero (f : Y ⟶ X) :
    SchemeRealWeilDivisor.IsExceptionalFor f 0 := fun _ _ ↦ rfl

private lemma pullbackRCartier_principalDivisor [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [IsIntegral Y] [IsNoetherian Y] (f : Y ⟶ X) [IsDominant f] (u : X.functionFieldˣ)
    (hP : IsRCartier (toRealWeilDivisor ((ofScheme X).principalDivisor (Additive.ofMul u)))) :
    pullbackRCartier f _ hP = toRealWeilDivisor
      ((ofScheme Y).principalDivisor
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom u))) := by
  have hC : Scheme.RealCartierDivisor.toSchemeRealWeilDivisor
      ((1 : ℝ) ⊗ₜ[ℤ] Scheme.principalCartierDivisor X u) =
      toRealWeilDivisor ((ofScheme X).principalDivisor (Additive.ofMul u)) := by
    rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
    exact congrArg toRealWeilDivisor
      (Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul u))
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hP hC,
    Scheme.RealCartierDivisor.pullback_tmul,
    Scheme.CartierDivisor.pullback_principalCartierDivisor,
    Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
  exact congrArg toRealWeilDivisor (Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor
    (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom u)))

section PullbackExceptional
variable (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [IsIntegral Y] [IsNormalScheme Y]
  [IsNoetherian Y] (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsModification f]
  (D : SchemeRealWeilDivisor X) (hD : IsRCartier D) (E : SchemeRealWeilDivisor Y)
  (hE : 0 ≤ E) (hExc : SchemeRealWeilDivisor.IsExceptionalFor f E)

/-- **Hartogs extension for global sections under pullback + effective exceptional divisor:**
$H^0(X, \mathcal{O}_X(\lfloor m D \rfloor)) \simeq_k
H^0(Y, \mathcal{O}_Y(\lfloor m(f^* D + E) \rfloor))$. -/
def divisorGlobalSectionsPullbackAddExceptionalLinearEquiv (m : ℕ) :
    divisorGlobalSections k (floor ((m : ℝ) • D)) ≃ₗ[k]
      divisorGlobalSections k (floor ((m : ℝ) • (pullbackRCartier f D hD + E))) := by
  let eK := IsModification.functionFieldAlgEquiv k f
  have hmem : ∀ g : X.functionField, g ∈ divisorGlobalSections k (floor ((m : ℝ) • D)) ↔
      eK g ∈ divisorGlobalSections k (floor ((m : ℝ) • (pullbackRCartier f D hD + E))) := fun g ↦ by
    rcases eq_or_ne g 0 with rfl | hg0; · simp
    rw [mem_divisorGlobalSections_iff_of_ne_zero k hg0,
      mem_divisorGlobalSections_iff_of_ne_zero k ((map_ne_zero_iff eK eK.injective).mpr hg0)]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · let u : X.functionFieldˣ := Units.mk0 g hg0
      let P : SchemeRealWeilDivisor X :=
        toRealWeilDivisor ((ofScheme X).principalDivisor (Additive.ofMul u))
      have hP : IsRCartier P := by
        dsimp only [P]
        rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul u)]
        exact SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor _
      have hpb := SchemeRealWeilDivisor.pullbackRCartier_nonneg f (hP.add (hD.smul (m : ℝ)))
        (fun x ↦ by
          have hx := h x
          rw [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
          have hfl : ((-X.ord g x.1 : ℤ) : ℝ) ≤ (m : ℝ) * D x :=
            (Int.cast_le.mpr (by omega : -X.ord g x.1 ≤ ⌊(m : ℝ) * D x⌋)).trans (Int.floor_le _)
          change (0 : ℝ) ≤ P x + (m : ℝ) * D x
          rw [toRealWeilDivisor_principalDivisor_apply u x]; simp only [u, Units.val_mk0]
          simp only [Int.cast_neg] at hfl; linarith) y
      rw [SchemeRealWeilDivisor.pullbackRCartier_add f hP (hD.smul (m : ℝ)),
        SchemeRealWeilDivisor.pullbackRCartier_smul f (m : ℝ) hD,
        pullbackRCartier_principalDivisor f u hP] at hpb
      change (0 : ℝ) ≤ _ + (m : ℝ) * pullbackRCartier f D hD y at hpb
      rw [toRealWeilDivisor_principalDivisor_apply] at hpb
      change (0 : ℝ) ≤ (Y.ord (f.functionFieldMap g) y.1 : ℝ) +
        (m : ℝ) * pullbackRCartier f D hD y at hpb
      have hEy : 0 ≤ (m : ℝ) * E y := mul_nonneg (Nat.cast_nonneg m) (hE y)
      have hleZ : -Y.ord (f.functionFieldMap g) y.1 ≤ ⌊(m : ℝ) * (pullbackRCartier f D hD + E) y⌋ :=
        Int.le_floor.mpr (by
          simp only [Int.cast_neg, Finsupp.coe_add, Pi.add_apply, mul_add]; linarith)
      rw [IsModification.functionFieldAlgEquiv_apply, RealWeilDivisor.floor_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; omega
    · obtain ⟨y, hy_notExc, hfy, hord⟩ := IsModification.exists_codimOnePoint_lift f x
      have hy := h y
      rw [IsModification.functionFieldAlgEquiv_apply, RealWeilDivisor.floor_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.coe_add, Pi.add_apply,
        SchemeRealWeilDivisor.pullbackRCartier_apply_of_notMem_exceptionalLocus f hD hy_notExc
          hfy, hExc y hy_notExc, add_zero] at hy
      rwa [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hord g]
  exact { toFun := fun g ↦ ⟨eK g.1, (hmem g.1).mp g.2⟩
          invFun := fun g ↦ ⟨eK.symm g.1, (hmem _).mpr (by simpa using g.2)⟩
          left_inv := fun g ↦ Subtype.ext (eK.symm_apply_apply g.1)
          right_inv := fun g ↦ Subtype.ext (eK.apply_symm_apply g.1)
          map_add' := fun _ _ ↦ Subtype.ext (map_add eK _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul eK _ _) }
/-- Underlying map of `divisorGlobalSectionsPullbackAddExceptionalLinearEquiv` is pullback of
rational functions along `f`. -/
@[simp] lemma coe_divisorGlobalSectionsPullbackAddExceptionalLinearEquiv_apply (m : ℕ)
    (g : divisorGlobalSections k (floor ((m : ℝ) • D))) :
    (divisorGlobalSectionsPullbackAddExceptionalLinearEquiv k f D hD E hE hExc m g :
      Y.functionField) = f.functionFieldMap g.1 :=
  IsModification.functionFieldAlgEquiv_apply k f g.1

/-- **Section ring invariance under pullback + effective exceptional divisor:**
$R(X, D) \simeq_k R(Y, f^* D + E)$. -/
def divisorSectionRingPullbackAddExceptionalAlgEquiv :
    divisorSectionRing k D ≃ₐ[k] divisorSectionRing k (pullbackRCartier f D hD + E) := by
  let eK := IsModification.functionFieldAlgEquiv k f; let eP := Polynomial.mapAlgEquiv eK
  have hmem : ∀ P : Polynomial X.functionField,
      P ∈ divisorSectionRing k D ↔ eP P ∈ divisorSectionRing k (pullbackRCartier f D hD + E) :=
    fun P ↦ by
      simp only [mem_divisorSectionRing_iff]; refine forall_congr' fun m ↦ ?_
      rw [show (eP P).coeff m = eK (P.coeff m) from Polynomial.coeff_map _ _]
      let eL := divisorGlobalSectionsPullbackAddExceptionalLinearEquiv k f D hD E hE hExc m
      refine ⟨fun hm ↦ (eL ⟨P.coeff m, hm⟩).2, fun hm ↦ ?_⟩
      have h' := (eL.symm ⟨eK (P.coeff m), hm⟩).2
      rwa [show (eL.symm ⟨eK (P.coeff m), hm⟩ : X.functionField) = P.coeff m from
        eK.symm_apply_apply (P.coeff m)] at h'
  exact (eP.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by ext Q; exact
    ⟨fun ⟨P, hP, h⟩ ↦ h ▸ (hmem P).mp hP,
      fun hQ ↦ ⟨eP.symm Q, (hmem _).mpr (by simpa using hQ), eP.apply_symm_apply Q⟩⟩))
include hE hExc in
/-- Finite generation of $R(Y, f^* D + E)$ is equivalent to finite generation of $R(X, D)$. -/
theorem finiteType_divisorSectionRing_pullback_add_exceptional_iff :
    Algebra.FiniteType k (divisorSectionRing k (pullbackRCartier f D hD + E)) ↔
      Algebra.FiniteType k (divisorSectionRing k D) :=
  (finiteType_iff_of_algEquiv
    (divisorSectionRingPullbackAddExceptionalAlgEquiv k f D hD E hE hExc)).symm
end PullbackExceptional
end ExceptionalInvariance

/-! ### Part 3: Log Minimal Model, Log Canonical Model, and Common-Roof Invariance -/

section ModelInvariance
variable (k : Type u) [Field k]

section NonpositivityInvariance
variable {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [IsIntegral Y] [IsNormalScheme Y]
  [IsNoetherian Y] [Y.IsSeparated] {K_X : SchemeWeilDivisor X} {Δ : SchemeRealWeilDivisor X}
  {φ : X ⤏ Y} [φ.IsBirational] {K_Y : SchemeWeilDivisor Y}

/-- **Section ring invariance from weak nonpositivity on common resolutions:**
$R(X, K_X + \Delta) \simeq_k R(Y, K_Y + \varphi_*\Delta)$. -/
def divisorSectionRingAlgEquivOfNonposCommonRoof
    {hφ : Scheme.RationalMap.IsBirationalContraction φ}
    (hK : ∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y))
    (hnonpos : SchemeWeilDivisor.IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y) :
    divisorSectionRing k (toRealWeilDivisor K_X + Δ) ≃ₐ[k]
      divisorSectionRing k (toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) := by
  let D_X := toRealWeilDivisor K_X + Δ
  let D_Y := toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
  let hRC_X := hnonpos.choose; let hRC_Y := hnonpos.choose_spec.choose
  let hspec := hnonpos.choose_spec.choose_spec; let W := hspec.1.choose
  let hW1 := hspec.1.choose_spec; let _ := hW1.choose; let hW2 := hW1.choose_spec
  let _ := hW2.choose; let hW3 := hW2.choose_spec; let _ := hW3.choose; let hW4 := hW3.choose_spec
  let _ := hW4.choose; let hW5 := hW4.choose_spec; let _ := hW5.choose
  let p := hW5.choose_spec.choose; let hp1 := hW5.choose_spec.choose_spec
  let _ := hp1.choose; let _ := hp1.choose_spec.choose
  let q := hp1.choose_spec.choose_spec.choose; let hq1 := hp1.choose_spec.choose_spec.choose_spec
  let _ := hq1.choose; let _ := hq1.choose_spec.choose
  let hcomp : p.toRationalMap.comp φ = q.toRationalMap := hq1.choose_spec.choose_spec
  have : W.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from q]
    exact IsSeparated.comp_iff.mpr inferInstance
  let E : SchemeRealWeilDivisor W := pullbackRCartier p D_X hRC_X - pullbackRCartier q D_Y hRC_Y
  have hE_exc : SchemeRealWeilDivisor.IsExceptionalFor q E := fun w hw ↦ by
    let y : CodimensionOnePoint Y :=
      ⟨q w.1, (coheight_apply_of_notMem_exceptionalLocus q hw).trans w.2⟩
    let x : CodimensionOnePoint X := hφ.codimOneMap y
    obtain ⟨w', hw'_notExc, hpw', -⟩ := IsModification.exists_codimOnePoint_lift p x
    have : IsIso (q.stalkMap w.1) := isIso_stalkMap_of_notMem_exceptionalLocus q hw
    have : IsIso (p.stalkMap w'.1) := isIso_stalkMap_of_notMem_exceptionalLocus p hw'_notExc
    have hww' : w' = w := CodimensionOnePoint.valuationSubring_injective (by
      ext z; let zY := (IsBirational.functionFieldRingEquiv q).symm z
      rw [← (IsBirational.functionFieldRingEquiv q).apply_symm_apply z]
      exact (show _ ∈ w'.valuationSubring ↔ zY ∈ y.valuationSubring by
          rw [← functionFieldRingEquiv_comp_eq p q φ hcomp zY, ← hφ.codimOneMap_spec y,
            ← valuationSubring_comap_of_isIso_stalkMap p w' x hpw']; rfl).trans
        (show _ ∈ w.valuationSubring ↔ zY ∈ y.valuationSubring by
          rw [← valuationSubring_comap_of_isIso_stalkMap q w y rfl]; rfl).symm)
    change pullbackRCartier p D_X hRC_X w - pullbackRCartier q D_Y hRC_Y w = 0
    rw [SchemeRealWeilDivisor.pullbackRCartier_apply_of_notMem_exceptionalLocus p hRC_X
          (hww' ▸ hw'_notExc) (hww' ▸ hpw'),
      SchemeRealWeilDivisor.pullbackRCartier_apply_of_notMem_exceptionalLocus q hRC_Y
          hw (x := y) rfl]
    simp only [Finsupp.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply,
      SchemeRealWeilDivisor.birationalPushforward_apply, x, hK y, sub_self]
  exact (divisorSectionRingPullbackAddExceptionalAlgEquiv k p D_X hRC_X 0 le_rfl
    (SchemeRealWeilDivisor.isExceptionalFor_zero p)).trans <|
    (Subalgebra.equivOfEq _ _ (congrArg (divisorSectionRing k) (by simp [E]))).trans
      (divisorSectionRingPullbackAddExceptionalAlgEquiv k q D_Y hRC_Y E
        (sub_nonneg.mpr (hspec.2 W p q hcomp)) hE_exc).symm
/-- Finite generation invariance from weak nonpositivity on common resolutions. -/
theorem finiteType_divisorSectionRing_iff_of_isNonpositivityOnCommonResolutions
    {hφ : Scheme.RationalMap.IsBirationalContraction φ}
    (hK : ∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y))
    (hnonpos : SchemeWeilDivisor.IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y) :
    Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_Y +
        birationalPushforward φ hφ Δ)) ↔
      Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_X + Δ)) :=
  (finiteType_iff_of_algEquiv
    (divisorSectionRingAlgEquivOfNonposCommonRoof k hK hnonpos)).symm

section MinimalAndCanonicalModels
variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Log minimal model section ring invariance:**
$R(X, K_X + \Delta) \simeq_k R(Y, K_Y + \varphi_*\Delta)$. -/
def divisorSectionRingAlgEquivOfLogMinimalModel
    (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    (hm : SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y) :
    divisorSectionRing k (toRealWeilDivisor K_X + Δ) ≃ₐ[k]
      divisorSectionRing k (toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) :=
  divisorSectionRingAlgEquivOfNonposCommonRoof k
    (by obtain ⟨_, _, _, _, _, _, hK, _, _⟩ := hm; exact hK)
    (by obtain ⟨_, _, _, _, _, _, _, _, hneg⟩ := hm; exact hneg.isNonpositivity k)
/-- Finite generation of log canonical section rings is preserved by log minimal models. -/
theorem finiteType_divisorSectionRing_iff_of_isLogMinimalModel
    (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    (hm : SchemeWeilDivisor.IsLogMinimalModel k K_X Δ φ K_Y) :
    Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_Y +
        birationalPushforward φ hφ Δ)) ↔
      Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_X + Δ)) :=
  (finiteType_iff_of_algEquiv (divisorSectionRingAlgEquivOfLogMinimalModel k hφ hm)).symm

/-- **Log canonical model section ring invariance:**
$R(X, K_X + \Delta) \simeq_k R(Y, K_Y + \varphi_*\Delta)$. -/
def divisorSectionRingAlgEquivOfLogCanonicalModel
    (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    (hlcm : SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ φ K_Y) :
    divisorSectionRing k (toRealWeilDivisor K_X + Δ) ≃ₐ[k]
      divisorSectionRing k (toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) :=
  divisorSectionRingAlgEquivOfNonposCommonRoof k
    (by obtain ⟨_, _, _, _, _, hK, _, _⟩ := hlcm; exact hK)
    (by obtain ⟨_, _, _, _, _, _, _, hnonpos⟩ := hlcm; exact hnonpos)
/-- Finite generation of log canonical section rings is preserved by log canonical models. -/
theorem finiteType_divisorSectionRing_iff_of_isLogCanonicalModel
    (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    (hlcm : SchemeWeilDivisor.IsLogCanonicalModel k K_X Δ φ K_Y) :
    Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_Y +
        birationalPushforward φ hφ Δ)) ↔
      Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K_X + Δ)) :=
  (finiteType_iff_of_algEquiv (divisorSectionRingAlgEquivOfLogCanonicalModel k hφ hlcm)).symm
end MinimalAndCanonicalModels
end NonpositivityInvariance

section CommonRoof
variable {W X₁ X₂ : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over X₁ (Spec (.of k))]
  [Scheme.Over X₂ (Spec (.of k))] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
  [IsIntegral X₁] [IsNormalScheme X₁] [IsNoetherian X₁] [IsIntegral X₂] [IsNormalScheme X₂]
  [IsNoetherian X₂] (p₁ : W ⟶ X₁) [p₁.IsOver (Spec (.of k))] [IsModification p₁] (p₂ : W ⟶ X₂)
  [p₂.IsOver (Spec (.of k))] [IsModification p₂] (K_W : SchemeWeilDivisor W)
  (K₁ : SchemeWeilDivisor X₁) (K₂ : SchemeWeilDivisor X₂)
  (hRC₁ : IsRCartier (toRealWeilDivisor K₁)) (hRC₂ : IsRCartier (toRealWeilDivisor K₂))
  (hge₁ : 0 ≤ toRealWeilDivisor K_W - pullbackRCartier p₁ (toRealWeilDivisor K₁) hRC₁)
  (hex₁ : SchemeRealWeilDivisor.IsExceptionalFor p₁
    (toRealWeilDivisor K_W - pullbackRCartier p₁ (toRealWeilDivisor K₁) hRC₁))
  (hge₂ : 0 ≤ toRealWeilDivisor K_W - pullbackRCartier p₂ (toRealWeilDivisor K₂) hRC₂)
  (hex₂ : SchemeRealWeilDivisor.IsExceptionalFor p₂
    (toRealWeilDivisor K_W - pullbackRCartier p₂ (toRealWeilDivisor K₂) hRC₂))
include p₁ p₂ K_W hRC₁ hRC₂ hge₁ hex₁ hge₂ hex₂

/-- **Common-roof section ring invariance:** $R(X_1, K_1) \simeq_k R(X_2, K_2)$. -/
def divisorSectionRingAlgEquivOfCommonRoof :
    divisorSectionRing k (toRealWeilDivisor K₁) ≃ₐ[k]
      divisorSectionRing k (toRealWeilDivisor K₂) :=
  (divisorSectionRingPullbackAddExceptionalAlgEquiv k p₁ _ hRC₁ _ hge₁ hex₁).trans <|
    (Subalgebra.equivOfEq _ _ (congrArg (divisorSectionRing k) (by simp))).trans
      (divisorSectionRingPullbackAddExceptionalAlgEquiv k p₂ _ hRC₂ _ hge₂ hex₂).symm
/-- Finite generation transfers across common-roof modifications. -/
theorem finiteType_divisorSectionRing_iff_of_common_roof_effective_exceptional :
    Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K₁)) ↔
      Algebra.FiniteType k (divisorSectionRing k (toRealWeilDivisor K₂)) :=
  finiteType_iff_of_algEquiv
    (divisorSectionRingAlgEquivOfCommonRoof k p₁ p₂ K_W K₁ K₂
      hRC₁ hRC₂ hge₁ hex₁ hge₂ hex₂)
end CommonRoof
end ModelInvariance

/-! ### Part 4: standard Lean axioms Concrete Witnesses on $\mathbb{P}^1_{\mathbb{Q}}$ -/

section ConcreteWitnesses
/-- The nonconstant rational coordinate $X \in K(\mathbb{P}^1_k)^\times$. -/
def projectiveLineCoordUnit (k : Type u) [Field k] : Additive (projectiveLine k).functionFieldˣ :=
  Additive.ofMul (Units.mk0 ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)
    ((map_ne_zero_iff (projectiveLine.functionFieldEquiv k).symm
      (projectiveLine.functionFieldEquiv k).symm.injective).mpr RatFunc.X_ne_zero))

/-- $\mathrm{div}(X) \ne 0$ on $\mathbb{P}^1_k$ (simple pole at $\infty$). -/
theorem principalDivisor_projectiveLineCoordUnit_ne_zero (k : Type u) [Field k] :
    (ofScheme (projectiveLine k)).principalDivisor (projectiveLineCoordUnit k) ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun D : SchemeWeilDivisor (projectiveLine k) ↦
    WeilDivisor.coeff D (projectiveLineInfinityCodimOne k)) h0
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply] at hval
  have hord : (projectiveLine k).ord ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)
      (projectiveLineInfinityCodimOne k : projectiveLine k) = -1 := by
    rw [← projectiveLineCodimOneEquivPlace_ord k (projectiveLineInfinityCodimOne k),
      projectiveLineCodimOneEquivPlace_infinity,
      (projectiveLine.functionFieldEquiv k).apply_symm_apply, Place.ord_infty, RatFunc.intDegree_X]
  change (projectiveLine k).ord ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)
    (projectiveLineInfinityCodimOne k : projectiveLine k) = 0 at hval; omega

/-- Concrete principal-shift equivalence
$R(\mathbb{P}^1_{\mathbb{Q}}, [\infty] + \mathrm{div}(X)) \simeq_{\mathbb{Q}}
R(\mathbb{P}^1_{\mathbb{Q}}, [\infty])$. -/
def divisorSectionRingProjectiveLineRatPrincipalShiftAlgEquiv :
    divisorSectionRing ℚ (Finsupp.single (projectiveLineInfinityCodimOne ℚ) (1 : ℝ) +
        toRealWeilDivisor ((ofScheme (projectiveLine ℚ)).principalDivisor
          (projectiveLineCoordUnit ℚ))) ≃ₐ[ℚ]
      divisorSectionRing ℚ (Finsupp.single (projectiveLineInfinityCodimOne ℚ) (1 : ℝ)) :=
  divisorSectionRingAddPrincipalAlgEquiv ℚ _ (projectiveLineCoordUnit ℚ)
/-- $R(\mathbb{P}^1_{\mathbb{Q}}, [\infty] + \mathrm{div}(X))$ is of finite type
over $\mathbb{Q}$. -/
theorem finiteType_divisorSectionRing_projectiveLine_rat_principalShift :
    Algebra.FiniteType ℚ (divisorSectionRing ℚ
      (Finsupp.single (projectiveLineInfinityCodimOne ℚ) (1 : ℝ) +
        toRealWeilDivisor ((ofScheme (projectiveLine ℚ)).principalDivisor
          (projectiveLineCoordUnit ℚ)))) := by
  rw [finiteType_divisorSectionRing_add_principalDivisor_iff,
    show (1 : ℝ) = ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) by norm_num]
  exact finiteType_divisorSectionRing_rat_projectiveLine ℚ 1 1 Nat.one_pos
/-- $R(\mathbb{P}^1_{\mathbb{Q}}, \sqrt{2}[\infty] + \mathrm{div}(X))$ fails to be of finite type
over $\mathbb{Q}$. -/
theorem not_finiteType_divisorSectionRing_projectiveLine_rat_sqrtTwo_principalShift :
    ¬ Algebra.FiniteType ℚ (divisorSectionRing ℚ
      (Finsupp.single (projectiveLineInfinityCodimOne ℚ) (Real.sqrt 2) +
        toRealWeilDivisor ((ofScheme (projectiveLine ℚ)).principalDivisor
          (projectiveLineCoordUnit ℚ)))) := by
  rw [finiteType_divisorSectionRing_add_principalDivisor_iff]
  exact not_finiteType_divisorSectionRing_sqrtTwo_projectiveLine_rat
end ConcreteWitnesses

end

end TauCeti.AlgebraicGeometry
