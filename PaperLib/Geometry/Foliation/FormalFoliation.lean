module

public import PaperLib.Geometry.Foliation.FormalNeighborhood

/-!
# Formal Singular Foliations Along a Leaf, Formal Connections, and Product Witnesses

This module develops formal singular foliations along a smooth manifold `L` of codimension `d`,
including canonical horizontal and vertical lifts on the trivial formal neighborhood, fiber
evaluation in local trivializations, isomorphisms and isomorphism classes of formal singular
foliations, transverse singular foliations, formal Ehresmann and foliation connections, curvature
and flatness, and the canonical trivial product foliation together with positive and negative
witnesses on `L = ℝ`.

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace FormalFoliation

/-! ### Section 1: Canonical Horizontal and Vertical Lifts and Fiber Evaluation -/

section LiftsAndFiberEvaluation

universe uA uL

private def coeffDerivAddHom {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (δ : Derivation R A A) : MvPowerSeries σ A →+ MvPowerSeries σ A where
  toFun f α := δ (MvPowerSeries.coeff α f)
  map_zero' := MvPowerSeries.ext fun α ↦ by
    change δ (MvPowerSeries.coeff α 0) = 0; rw [map_zero, map_zero]
  map_add' f g := MvPowerSeries.ext fun α ↦ by
    change δ (MvPowerSeries.coeff α (f + g)) = _
    rw [map_add, map_add]; rfl

/-- Coefficientwise lift of an `R`-derivation `δ` of `A` to `MvPowerSeries σ A`. -/
def coeffDeriv {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (δ : Derivation R A A) : Derivation R (MvPowerSeries σ A) (MvPowerSeries σ A) where
  toAddHom := coeffDerivAddHom (σ := σ) δ
  map_smul' r f := MvPowerSeries.ext fun α ↦ by
    change δ (MvPowerSeries.coeff α (r • f)) = _
    rw [LinearMap.map_smul_of_tower, δ.map_smul]; rfl
  map_one_eq_zero' := MvPowerSeries.ext fun α ↦ by
    classical
    change δ (MvPowerSeries.coeff α 1) = 0
    rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  leibniz' f g := by
    classical
    refine MvPowerSeries.ext fun α ↦ ?_
    change δ (MvPowerSeries.coeff α (f * g)) =
      MvPowerSeries.coeff α (f • coeffDerivAddHom (σ := σ) δ g +
        g • coeffDerivAddHom (σ := σ) δ f)
    rw [map_add, smul_eq_mul, smul_eq_mul, MvPowerSeries.coeff_mul, map_sum,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
    have hleib :
        ∑ uv ∈ Finset.antidiagonal α, δ (MvPowerSeries.coeff uv.1 f * MvPowerSeries.coeff uv.2 g) =
          ∑ uv ∈ Finset.antidiagonal α,
            (MvPowerSeries.coeff uv.1 f * δ (MvPowerSeries.coeff uv.2 g) +
              MvPowerSeries.coeff uv.2 g * δ (MvPowerSeries.coeff uv.1 f)) :=
      Finset.sum_congr rfl fun uv _ ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hleib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_equiv (Equiv.prodComm _ _)
      (fun uv ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)

/-- Coefficient formula for `coeffDeriv`. -/
@[simp] theorem coeff_coeffDeriv {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (δ : Derivation R A A) (α : σ →₀ ℕ) (f : MvPowerSeries σ A) :
    MvPowerSeries.coeff α (coeffDeriv δ f) = δ (MvPowerSeries.coeff α f) := by rfl

/-- Coefficientwise derivations commute with formal partial derivatives. -/
theorem coeffDeriv_pderiv {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (i : σ) (f : MvPowerSeries σ A) :
    coeffDeriv δ (MvPowerSeries.pderiv i f) = MvPowerSeries.pderiv i (coeffDeriv δ f) := by
  classical
  ext α
  rw [coeff_coeffDeriv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, coeff_coeffDeriv,
    show ((α i : A) + 1) = ((α i + 1 : ℕ) : A) by push_cast; rfl,
    mul_comm _ ((α i + 1 : ℕ) : A), mul_comm _ ((α i + 1 : ℕ) : A),
    ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] {d : ℕ}

private def conjDeriv {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (D : Derivation ℝ A A) : Derivation ℝ B B :=
  Derivation.mk'
    { toFun := fun g ↦ e (D (e.symm g))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (fun g₁ g₂ ↦ by
      change e (D (e.symm (g₁ * g₂))) = _
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; rfl)

private lemma conjDeriv_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (D : Derivation ℝ A A) (g : B) : conjDeriv e D g = e (D (e.symm g)) := rfl

private lemma vectorFieldDerivation_restrict_apply [IsManifold I ∞ L] {U V W : Opens L}
    (hWV : W ≤ V) (hVU : V ≤ U) (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯)
    (g : C^∞⟮I, V; ℝ⟯) (x : W) :
    TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hVU Y) g ⟨x.1, hWV x.2⟩ =
      TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L (hWV.trans hVU) Y)
        (smoothRestrict I L hWV g) x := by
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, smoothVectorFieldRestrict_apply,
    smoothVectorFieldRestrict_apply]
  have hfun : ⇑(smoothRestrict I L hWV g) = ⇑g ∘ Opens.inclusion hWV :=
    funext fun y ↦ smoothRestrict_apply I L hWV g y
  have hcomp : mvfderiv I (smoothRestrict I L hWV g) x =
      (mvfderiv I g (Opens.inclusion hWV x)).comp (mfderiv I I (Opens.inclusion hWV) x) := by
    rw [hfun]
    exact mvfderiv_comp x ((g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
      (((contMDiff_inclusion (I := I) (n := ∞) hWV).mdifferentiable (by simp)).mdifferentiableAt)
  rw [hcomp, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.mfderiv_inclusion_apply (I := I) hWV x]
  congr 1
  exact (tangentSpaceInclusionEquiv_symm_apply I L hVU ⟨x.1, hWV x.2⟩ _).trans
    (tangentSpaceInclusionEquiv_symm_apply I L (hWV.trans hVU) x _).symm

/-- Canonical horizontal lift of a smooth vector field `Y` on `U` to
`trivialFormalNeighborhood I L d`. -/
def trivialHorizontalLift [IsManifold I ∞ L] {U : Opens L}
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    FormalVectorFieldOn (trivialFormalNeighborhood I L d) U where
  deriv hV := conjDeriv (trivialSectionEquiv I L d _).symm
    (coeffDeriv (TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hV Y)))
  natural {V W} hWV hVU f := by
    apply (trivialSectionEquiv I L d W).injective; apply MvPowerSeries.ext; intro α
    simp only [trivialSectionEquiv_res, coeff_mvPowerSeriesRestrict, conjDeriv_apply,
      AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm, coeff_coeffDeriv]
    ext x
    rw [smoothRestrict_apply]
    exact vectorFieldDerivation_restrict_apply hWV hVU Y
      (MvPowerSeries.coeff α (trivialSectionEquiv I L d V f)) x

/-- Coefficient formula for the canonical horizontal lift. -/
theorem coeff_trivialHorizontalLift [IsManifold I ∞ L] {U V : Opens L} (hV : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯)
    (f : (trivialFormalNeighborhood I L d).Section V) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α
        (trivialSectionEquiv I L d V ((trivialHorizontalLift (d := d) Y).deriv hV f)) =
      TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hV Y)
        (MvPowerSeries.coeff α (trivialSectionEquiv I L d V f)) := by
  change MvPowerSeries.coeff α (trivialSectionEquiv I L d V (conjDeriv
    (trivialSectionEquiv I L d V).symm _ f)) = _
  rw [conjDeriv_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm, coeff_coeffDeriv]

/-- Every canonical horizontal lift is tangent to the leaf `L`. -/
theorem trivialHorizontalLift_isTangent [IsManifold I ∞ L] {U : Opens L}
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    (trivialHorizontalLift (d := d) Y).IsTangent :=
  FormalVectorFieldOn.isTangent_iff.mpr fun V hV f hf ↦ by
    rw [FormalNeighborhood.mem_fil_one_iff, trivialSectionEquiv_aug,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_trivialHorizontalLift,
      MvPowerSeries.coeff_zero_eq_constantCoeff]
    rw [FormalNeighborhood.mem_fil_one_iff, trivialSectionEquiv_aug] at hf; rw [hf, map_zero]

/-- The base derivation of a canonical horizontal lift is the restricted leaf vector field. -/
@[simp] theorem baseDeriv_trivialHorizontalLift [IsManifold I ∞ L] {U V : Opens L} (hV : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    (trivialHorizontalLift (d := d) Y).baseDeriv (trivialHorizontalLift_isTangent Y) hV =
      TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hV Y) := by
  apply Derivation.ext; intro g
  have h := (trivialHorizontalLift (d := d) Y).baseDeriv_aug
    (trivialHorizontalLift_isTangent Y) hV ((trivialSectionEquiv I L d V).symm (MvPowerSeries.C g))
  simpa only [trivialSectionEquiv_aug, AlgEquiv.apply_symm_apply, MvPowerSeries.constantCoeff_C,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_trivialHorizontalLift,
    MvPowerSeries.coeff_zero_C] using h

/-- Every canonical horizontal lift is `π`-compatible with `trivialTubular`. -/
theorem trivialHorizontalLift_isPiCompatible [IsManifold I ∞ L] {U : Opens L}
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    (trivialHorizontalLift (d := d) Y).IsPiCompatible (trivialTubular I L d) := by
  rw [FormalVectorFieldOn.isPiCompatible_iff_baseDeriv (trivialHorizontalLift_isTangent Y)]
  intro V hV f; apply (trivialSectionEquiv I L d V).injective; ext α
  rw [coeff_trivialHorizontalLift, trivialSectionEquiv_trivialTubular_pullback,
    trivialSectionEquiv_trivialTubular_pullback, baseDeriv_trivialHorizontalLift,
    MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

/-- Canonical horizontal lifting preserves addition of smooth vector fields. -/
theorem trivialHorizontalLift_add [IsManifold I ∞ L] {U : Opens L}
    (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    trivialHorizontalLift (d := d) (Y₁ + Y₂) =
      trivialHorizontalLift (d := d) Y₁ + trivialHorizontalLift (d := d) Y₂ := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective; ext α x
  rw [FormalVectorFieldOn.add_deriv, add_apply, map_add, map_add, coeff_trivialHorizontalLift,
    coeff_trivialHorizontalLift, coeff_trivialHorizontalLift, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, smoothVectorFieldRestrict_apply,
    smoothVectorFieldRestrict_apply, smoothVectorFieldRestrict_apply, ContMDiffSection.coe_add,
    Pi.add_apply, map_add, map_add]

/-- Canonical horizontal lifting intertwines multiplication by smooth base functions along the
tubular pullback. -/
theorem trivialHorizontalLift_smul [IsManifold I ∞ L] {U : Opens L}
    (g : C^∞⟮I, U; ℝ⟯) (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    trivialHorizontalLift (d := d) (g • Y) =
      (trivialTubular I L d).pullback U g • trivialHorizontalLift (d := d) Y := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective; ext α x
  rw [coeff_trivialHorizontalLift, FormalVectorFieldOn.smul_section_deriv, smul_apply, smul_eq_mul,
    map_mul, (trivialTubular I L d).natural hV g, trivialSectionEquiv_trivialTubular_pullback,
    MvPowerSeries.coeff_C_mul, coeff_trivialHorizontalLift, ContMDiffMap.coe_mul, Pi.mul_apply,
    smoothRestrict_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, smoothVectorFieldRestrict_apply,
    smoothVectorFieldRestrict_apply, ContMDiffSection.smul_apply, map_smul, map_smul,
    smul_eq_mul]

/-- Canonical horizontal lifting commutes with restriction to open subsets. -/
theorem trivialHorizontalLift_restrict [IsManifold I ∞ L] {U V : Opens L} (hVU : V ≤ U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    (trivialHorizontalLift (d := d) Y).restrict hVU =
      trivialHorizontalLift (d := d) (smoothVectorFieldRestrict I L hVU Y) := by
  ext W hW f; apply (trivialSectionEquiv I L d W).injective; ext α x
  rw [FormalVectorFieldOn.restrict_deriv, coeff_trivialHorizontalLift, coeff_trivialHorizontalLift,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, smoothVectorFieldRestrict_apply,
    smoothVectorFieldRestrict_apply, smoothVectorFieldRestrict_apply]
  congr 1
  exact (tangentSpaceInclusionEquiv_symm_apply I L (hW.trans hVU) x _).trans
    ((tangentSpaceInclusionEquiv_symm_apply I L hVU (Opens.inclusion hW x) _).symm.trans
      (tangentSpaceInclusionEquiv_symm_apply I L hW x _).symm)

/-- The Lie bracket of two canonical horizontal lifts is the horizontal lift of their Lie
bracket. -/
theorem lie_trivialHorizontalLift [CompleteSpace E] [IsManifold I ∞ L] {U : Opens L}
    (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    ⁅trivialHorizontalLift (d := d) Y₁, trivialHorizontalLift (d := d) Y₂⁆ =
      trivialHorizontalLift (d := d) (smoothLieBracket I U Y₁ Y₂) := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective; ext α
  simp only [FormalVectorFieldOn.bracket_deriv, Derivation.commutator_apply, map_sub,
    coeff_trivialHorizontalLift, smoothVectorFieldRestrict_smoothLieBracket,
    vectorFieldDerivation_smoothLieBracket]

/-- Canonical vertical lift of `Z ∈ 𝔛(ℝ^d)` to `trivialFormalNeighborhood I L d`. -/
def trivialVerticalLift (U : Opens L) (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    FormalVectorFieldOn (trivialFormalNeighborhood I L d) U where
  deriv {V} _ := conjDeriv (trivialSectionEquiv I L d V).symm <|
    Derivation.restrictScalars ℝ <|
      MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d)
        (fun i ↦ mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i)))
  natural {V W} hWV _ f := by
    apply (trivialSectionEquiv I L d W).injective
    simp only [trivialSectionEquiv_res, conjDeriv_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.symm_symm]
    change mvPowerSeriesRestrict I L d hWV
      (MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d)
        (fun i ↦ mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i)))
        (trivialSectionEquiv I L d V f)) =
      MvPowerSeries.mkDerivation C^∞⟮I, W; ℝ⟯ (Fin d)
        (fun i ↦ mvPowerSeriesConst I L d W (Z (MvPowerSeries.X i)))
        (mvPowerSeriesRestrict I L d hWV (trivialSectionEquiv I L d V f))
    rw [MvPowerSeries.mkDerivation_apply, MvPowerSeries.mkDerivation_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, mvPowerSeriesRestrict_const]
    congr 1
    classical
    ext α
    rw [coeff_mvPowerSeriesRestrict, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      coeff_mvPowerSeriesRestrict]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRestrict_apply, mul_eq_mul_left_iff]
    left
    induction α i with
    | zero => rfl
    | succ n ih =>
      simp only [Nat.cast_succ, ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply,
        Pi.one_apply] at ih ⊢
      rw [ih]

/-- Explicit expansion of `trivialVerticalLift` in terms of coordinate partial derivatives. -/
theorem trivialVerticalLift_deriv_apply {U V : Opens L} (hV : V ≤ U)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ)
    (f : (trivialFormalNeighborhood I L d).Section V) :
    trivialSectionEquiv I L d V ((trivialVerticalLift (I := I) (L := L) U Z).deriv hV f) =
      ∑ i : Fin d, MvPowerSeries.pderiv i (trivialSectionEquiv I L d V f) *
        mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i)) := by
  change trivialSectionEquiv I L d V (conjDeriv (trivialSectionEquiv I L d V).symm _ f) = _
  rw [conjDeriv_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm]
  change MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d) _ _ = _
  rw [MvPowerSeries.mkDerivation_apply]; simp [smul_eq_mul]

/-- Every canonical vertical lift is vertical with respect to `trivialTubular`. -/
theorem trivialVerticalLift_isVertical (U : Opens L)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    (trivialVerticalLift (I := I) (L := L) U Z).IsVertical (trivialTubular I L d) :=
  FormalVectorFieldOn.isVertical_iff.mpr fun V hV f ↦ by
    apply (trivialSectionEquiv I L d V).injective
    rw [trivialVerticalLift_deriv_apply, trivialSectionEquiv_trivialTubular_pullback, map_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [MvPowerSeries.pderiv_C, zero_mul]

/-- The canonical vertical lift of a formal vector field vanishing along the origin is tangent to
`L`. -/
theorem trivialVerticalLift_isTangent_of_vanishing (U : Opens L)
    {Z : MvPowerSeries.FormalVectorField (Fin d) ℝ}
    (hZ : Z ∈ MvPowerSeries.FormalVectorField.vanishingSubmodule (Fin d) ℝ 1) :
    (trivialVerticalLift (I := I) (L := L) U Z).IsTangent :=
  FormalVectorFieldOn.isTangent_iff.mpr fun V hV f _ ↦ by
    rw [FormalNeighborhood.mem_fil_one_iff, trivialSectionEquiv_aug,
      trivialVerticalLift_deriv_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 :
        MvPowerSeries.constantCoeff (mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i))) = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_mvPowerSeriesConst,
        MvPowerSeries.coeff_zero_eq_constantCoeff,
        (MvPowerSeries.FormalVectorField.mem_vanishingSubmodule_one_iff.mp hZ) i, map_zero]
    rw [map_mul, h0, mul_zero]

/-- Canonical vertical lifting commutes with restriction to open subsets. -/
theorem trivialVerticalLift_restrict {U V : Opens L} (hVU : V ≤ U)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    (trivialVerticalLift (I := I) (L := L) U Z).restrict hVU =
      trivialVerticalLift (I := I) (L := L) V Z := by
  ext W hW f; apply (trivialSectionEquiv I L d W).injective
  rw [FormalVectorFieldOn.restrict_deriv, trivialVerticalLift_deriv_apply,
    trivialVerticalLift_deriv_apply]

/-- Canonical vertical lifting preserves addition. -/
theorem trivialVerticalLift_add (U : Opens L)
    (Z₁ Z₂ : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    trivialVerticalLift (I := I) (L := L) U (Z₁ + Z₂) =
      trivialVerticalLift (I := I) (L := L) U Z₁ + trivialVerticalLift (I := I) (L := L) U Z₂ := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective
  rw [trivialVerticalLift_deriv_apply, FormalVectorFieldOn.add_deriv, add_apply, map_add,
    trivialVerticalLift_deriv_apply, trivialVerticalLift_deriv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [add_apply, map_add, mul_add]

/-- Canonical vertical lifting intertwines scalar multiplication by formal power series. -/
theorem trivialVerticalLift_smul (U : Opens L) (c : MvPowerSeries (Fin d) ℝ)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    trivialVerticalLift (I := I) (L := L) U (c • Z) =
      (trivialSectionEquiv I L d U).symm (mvPowerSeriesConst I L d U c) •
        trivialVerticalLift (I := I) (L := L) U Z := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective
  rw [trivialVerticalLift_deriv_apply, FormalVectorFieldOn.smul_section_deriv, smul_apply,
    smul_eq_mul, map_mul, trivialSectionEquiv_res, AlgEquiv.apply_symm_apply,
    mvPowerSeriesRestrict_const, trivialVerticalLift_deriv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul, map_mul]; ring

/-- Canonical horizontal and vertical lifts commute under the Lie bracket. -/
theorem lie_trivialHorizontalLift_trivialVerticalLift [IsManifold I ∞ L] {U : Opens L}
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    ⁅trivialHorizontalLift (d := d) Y, trivialVerticalLift (I := I) (L := L) U Z⁆ = 0 := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective; apply MvPowerSeries.ext; intro α
  simp only [FormalVectorFieldOn.bracket_deriv, Derivation.commutator_apply,
    FormalVectorFieldOn.zero_deriv, zero_apply, map_sub, map_zero]
  rw [coeff_trivialHorizontalLift, trivialVerticalLift_deriv_apply, trivialVerticalLift_deriv_apply]
  have hconst : ∀ i : Fin d,
      coeffDeriv (TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hV Y))
        (mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i))) = 0 := fun i ↦ by
    ext β; rw [coeff_coeffDeriv, coeff_mvPowerSeriesConst, Derivation.map_algebraMap]; rfl
  have hcomm :
      coeffDeriv (TauCeti.vectorFieldDerivation (smoothVectorFieldRestrict I L hV Y))
        (∑ i : Fin d, MvPowerSeries.pderiv i (trivialSectionEquiv I L d V f) *
          mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i))) =
      ∑ i : Fin d, MvPowerSeries.pderiv i
        (trivialSectionEquiv I L d V ((trivialHorizontalLift (d := d) Y).deriv hV f)) *
        mvPowerSeriesConst I L d V (Z (MvPowerSeries.X i)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, hconst i, smul_zero, zero_add, smul_eq_mul, coeffDeriv_pderiv, mul_comm]
    congr 2
    ext β; rw [coeff_coeffDeriv, coeff_trivialHorizontalLift]
  have hsub := congr_arg (MvPowerSeries.coeff α) hcomm
  rw [coeff_coeffDeriv] at hsub; exact sub_eq_zero.mpr hsub

private lemma mvPowerSeriesConst_pderiv (U : Opens L) (i : Fin d) (g : MvPowerSeries (Fin d) ℝ) :
    MvPowerSeries.pderiv i (mvPowerSeriesConst I L d U g) =
      mvPowerSeriesConst I L d U (MvPowerSeries.pderiv i g) := by
  classical
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_mvPowerSeriesConst, coeff_mvPowerSeriesConst,
    MvPowerSeries.coeff_pderiv, map_mul, map_add, map_natCast, map_one]

/-- Canonical vertical lifting preserves Lie brackets. -/
theorem lie_trivialVerticalLift (U : Opens L)
    (Z₁ Z₂ : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    ⁅trivialVerticalLift (I := I) (L := L) U Z₁, trivialVerticalLift (I := I) (L := L) U Z₂⁆ =
      trivialVerticalLift (I := I) (L := L) U ⁅Z₁, Z₂⁆ := by
  ext V hV f; apply (trivialSectionEquiv I L d V).injective
  have hcomm :
      ⁅MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d)
          (fun i ↦ mvPowerSeriesConst I L d V (Z₁ (MvPowerSeries.X i))),
       MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d)
          (fun i ↦ mvPowerSeriesConst I L d V (Z₂ (MvPowerSeries.X i)))⁆ =
      MvPowerSeries.mkDerivation C^∞⟮I, V; ℝ⟯ (Fin d)
        (fun i ↦ mvPowerSeriesConst I L d V (⁅Z₁, Z₂⁆ (MvPowerSeries.X i))) := by
    apply MvPowerSeries.derivation_ext; intro i
    rw [Derivation.commutator_apply, MvPowerSeries.mkDerivation_X, MvPowerSeries.mkDerivation_X,
      MvPowerSeries.mkDerivation_X, MvPowerSeries.mkDerivation_apply,
      MvPowerSeries.mkDerivation_apply, Derivation.commutator_apply, map_sub,
      MvPowerSeries.derivation_apply_eq_sum_pderiv_smul Z₁ (Z₂ (MvPowerSeries.X i)),
      MvPowerSeries.derivation_apply_eq_sum_pderiv_smul Z₂ (Z₁ (MvPowerSeries.X i)),
      map_sum, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
      rw [smul_eq_mul, smul_eq_mul, map_mul, mvPowerSeriesConst_pderiv, mul_comm]
  simpa only [FormalVectorFieldOn.bracket_deriv, Derivation.commutator_apply,
    trivialVerticalLift_deriv_apply, MvPowerSeries.mkDerivation_apply, smul_eq_mul, map_sub]
    using congr_arg (fun D ↦ D (trivialSectionEquiv I L d V f)) hcomm

section FiberDeriv

variable {N : FormalNeighborhood.{uA} I L d} {U : Opens L}

/-- Compatibility of a local trivialization `τ` over `U` with a formal tubular neighborhood `T`. -/
def LocalTriv.IsCompatibleWith (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U)
    (T : FormalTubularNeighborhood N) : Prop :=
  ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯),
    τ.equiv hV (T.pullback V f) = MvPowerSeries.C f

/-- Unfolding characterization of `LocalTriv.IsCompatibleWith`. -/
@[simp] theorem LocalTriv.isCompatibleWith_iff
    (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (T : FormalTubularNeighborhood N) :
    τ.IsCompatibleWith T ↔
      ∀ ⦃V : Opens L⦄ (hV : V ≤ U) (f : C^∞⟮I, V; ℝ⟯),
        τ.equiv hV (T.pullback V f) = MvPowerSeries.C f := by rfl

/-- The canonical global trivialization is compatible with the canonical formal tubular
neighborhood. -/
theorem trivialLocalTriv_isCompatibleWith_trivialTubular :
    (trivialLocalTriv I L d).IsCompatibleWith (trivialTubular I L d) :=
  (LocalTriv.isCompatibleWith_iff _ _).mpr fun V hV f ↦ by
    rw [trivialLocalTriv_equiv, trivialSectionEquiv_trivialTubular_pullback]

/-- Fiber derivation on `MvPowerSeries (Fin d) ℝ` at `x : U` induced by `X` in `τ`. -/
def LocalTriv.fiberDeriv (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (x : U)
    (X : FormalVectorFieldOn N U) : MvPowerSeries.FormalVectorField (Fin d) ℝ :=
  MvPowerSeries.mkDerivation ℝ (Fin d) fun i ↦
    mvPowerSeriesEvalAt I L d x (τ.equiv le_rfl (X.deriv le_rfl ((τ.equiv le_rfl).symm
      (MvPowerSeries.X i))))

/-- Evaluation of `LocalTriv.fiberDeriv` on a coordinate indeterminate `MvPowerSeries.X i`. -/
@[simp] theorem LocalTriv.fiberDeriv_X (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (x : U)
    (X : FormalVectorFieldOn N U) (i : Fin d) :
    τ.fiberDeriv x X (MvPowerSeries.X i) =
      mvPowerSeriesEvalAt I L d x (τ.equiv le_rfl (X.deriv le_rfl ((τ.equiv le_rfl).symm
        (MvPowerSeries.X i)))) := MvPowerSeries.mkDerivation_X _ i

/-- Fiber derivation of the zero formal vector field vanishes. -/
@[simp] theorem LocalTriv.fiberDeriv_zero (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U)
    (x : U) : τ.fiberDeriv x (0 : FormalVectorFieldOn N U) = 0 := by
  apply MvPowerSeries.derivation_ext; intro i; simp

/-- Fiber derivation preserves addition of formal vector fields. -/
@[simp] theorem LocalTriv.fiberDeriv_add (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (x : U)
    (X Y : FormalVectorFieldOn N U) :
    τ.fiberDeriv x (X + Y) = τ.fiberDeriv x X + τ.fiberDeriv x Y :=
  MvPowerSeries.derivation_ext fun i ↦ by simp [add_apply]

/-- Fiber derivation intertwines section scalar multiplication with evaluation at `x`. -/
@[simp] theorem LocalTriv.fiberDeriv_smul (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (x : U)
    (a : N.Section U) (X : FormalVectorFieldOn N U) :
    τ.fiberDeriv x (a • X) = mvPowerSeriesEvalAt I L d x (τ.equiv le_rfl a) • τ.fiberDeriv x X :=
  MvPowerSeries.derivation_ext fun i ↦ by simp [smul_apply, smul_eq_mul]

/-- Fiber derivation commutes with restriction to smaller open subsets. -/
theorem LocalTriv.fiberDeriv_restrict {V : Opens L}
    (τ : LocalTriv N.toAugmentedFilteredAlgSheaf d U) (hVU : V ≤ U) (x : V)
    (X : FormalVectorFieldOn N U) :
    (τ.restrict hVU).fiberDeriv x (X.restrict hVU) = τ.fiberDeriv ⟨x.1, hVU x.2⟩ X := by
  apply MvPowerSeries.derivation_ext; intro i; rw [LocalTriv.fiberDeriv_X, LocalTriv.fiberDeriv_X]
  have hXi : ((τ.restrict hVU).equiv le_rfl).symm (MvPowerSeries.X i) =
      N.res hVU ((τ.equiv le_rfl).symm (MvPowerSeries.X i)) := by
    apply (τ.equiv hVU).injective
    rw [← LocalTriv.restrict_equiv τ hVU le_rfl, AlgEquiv.apply_symm_apply,
      LocalTriv.restrict_equiv, τ.natural hVU le_rfl, AlgEquiv.apply_symm_apply,
      mvPowerSeriesRestrict_X]
  rw [hXi, FormalVectorFieldOn.restrict_deriv, ← X.natural hVU le_rfl, LocalTriv.restrict_equiv,
    τ.natural hVU le_rfl, mvPowerSeriesEvalAt_restrict]

/-- Fiber evaluation of a canonical vertical lift recovers the original formal vector field `Z`. -/
@[simp] theorem fiberDeriv_trivialVerticalLift (hU : U ≤ ⊤) (x : U)
    (Z : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    ((trivialLocalTriv I L d).restrict hU).fiberDeriv x
      (trivialVerticalLift (I := I) (L := L) U Z) = Z := by
  apply MvPowerSeries.derivation_ext; intro i
  rw [LocalTriv.fiberDeriv_X, LocalTriv.restrict_equiv, trivialLocalTriv_equiv,
    trivialVerticalLift_deriv_apply, AlgEquiv.apply_symm_apply, map_sum, Finset.sum_eq_single i]
  · classical
    rw [map_mul, MvPowerSeries.pderiv_X, Pi.single_eq_same, map_one, one_mul,
      mvPowerSeriesEvalAt_const]
  · intro j _ hji; classical
    rw [map_mul, MvPowerSeries.pderiv_X, Pi.single_eq_of_ne (Ne.symm hji), map_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fiber evaluation of any canonical horizontal lift vanishes identically. -/
@[simp] theorem fiberDeriv_trivialHorizontalLift [IsManifold I ∞ L] (hU : U ≤ ⊤) (x : U)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯) :
    ((trivialLocalTriv I L d).restrict hU).fiberDeriv x (trivialHorizontalLift (d := d) Y) = 0 := by
  apply MvPowerSeries.derivation_ext; intro i
  rw [LocalTriv.fiberDeriv_X, zero_apply]; apply MvPowerSeries.ext; intro α
  rw [coeff_mvPowerSeriesEvalAt, map_zero, LocalTriv.restrict_equiv, trivialLocalTriv_equiv,
    coeff_trivialHorizontalLift, AlgEquiv.apply_symm_apply, MvPowerSeries.coeff_X]
  split_ifs <;> simp

end FiberDeriv

end LiftsAndFiberEvaluation

/-! ### Section 2: Formal Singular Foliations Along a Leaf -/

section FormalSingularFoliations

universe uA uL

/-- A formal singular foliation of codimension `d` along a leaf `L`. -/
structure FormalSingularFoliationAlongLeaf.{v, uE, uH, u} {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (L : Type u) [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] (d : ℕ) where
  /-- Underlying formal neighborhood of `L` of codimension `d`. -/
  nbhd : FormalNeighborhood.{v} I L d
  /-- Submodule of formal vector fields belonging to the foliation over each open `U`. -/
  carrier : ∀ U : Opens L, Submodule (nbhd.Section U) (FormalVectorFieldOn nbhd U)
  restrict_mem : ∀ {U V : Opens L} (hVU : V ≤ U) {X : FormalVectorFieldOn nbhd U},
    X ∈ carrier U → X.restrict hVU ∈ carrier V
  gluing : ∀ {W : Opens L} (S : Set (Opens L)) (hSW : ∀ U ∈ S, U ≤ W), W ≤ sSup S →
    ∀ X : FormalVectorFieldOn nbhd W,
      (∀ U (hU : U ∈ S), X.restrict (hSW U hU) ∈ carrier U) → X ∈ carrier W
  lie_mem : ∀ {U : Opens L} {X Y : FormalVectorFieldOn nbhd U},
    X ∈ carrier U → Y ∈ carrier U → ⁅X, Y⁆ ∈ carrier U
  locallyFG : ∀ x : L, ∃ (U : Opens L) (_ : x ∈ U) (s : Finset (FormalVectorFieldOn nbhd U)),
    (∀ X ∈ s, X ∈ carrier U) ∧
      ∀ (V : Opens L) (hV : V ≤ U) (Y : FormalVectorFieldOn nbhd V), Y ∈ carrier V →
        ∀ y ∈ V, ∃ (W : Opens L) (hWV : W ≤ V), y ∈ W ∧
          Y.restrict hWV ∈ Submodule.span (nbhd.Section W)
            ((fun X : FormalVectorFieldOn nbhd U ↦ X.restrict (hWV.trans hV)) '' (s : Set _))
  allTangent : ∀ {U : Opens L} {X : FormalVectorFieldOn nbhd U}, X ∈ carrier U → X.IsTangent
  leafSurjective : ∀ (x : L) (v : TangentSpace I x),
    ∃ (U : Opens L) (hx : x ∈ U) (X : FormalVectorFieldOn nbhd U),
      X ∈ carrier U ∧ X.HasLeafValueAt ⟨x, hx⟩ v

namespace FormalSingularFoliationAlongLeaf

section IsoAndTransverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] {d : ℕ}

/-- An isomorphism between two formal singular foliations along `L`. -/
structure Iso (F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d) where
  /-- Underlying isomorphism between the formal neighborhoods `F₁.nbhd` and `F₂.nbhd`. -/
  nbhdIso : FormalNeighborhood.Iso F₁.nbhd F₂.nbhd
  map_carrier : ∀ (U : Opens L) (X : FormalVectorFieldOn F₁.nbhd U),
    X ∈ F₁.carrier U ↔ nbhdIso.pushforwardVF X ∈ F₂.carrier U

namespace Iso

/-- Identity isomorphism of a formal singular foliation along `L`. -/
def refl (F : FormalSingularFoliationAlongLeaf.{uA} I L d) : Iso F F :=
  ⟨FormalNeighborhood.Iso.refl F.nbhd, fun _ _ ↦ by simp⟩

/-- Underlying neighborhood isomorphism of `Iso.refl`. -/
@[simp] theorem refl_nbhdIso (F : FormalSingularFoliationAlongLeaf.{uA} I L d) :
    (refl F).nbhdIso = FormalNeighborhood.Iso.refl F.nbhd := by rfl

/-- Inverse isomorphism of a formal singular foliation isomorphism. -/
def symm {F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d} (φ : Iso F₁ F₂) : Iso F₂ F₁ :=
  ⟨φ.nbhdIso.symm, fun U X ↦ by
    simpa using (φ.map_carrier U (φ.nbhdIso.symm.pushforwardVF X)).symm⟩

/-- Underlying neighborhood isomorphism of `Iso.symm`. -/
@[simp] theorem symm_nbhdIso {F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d}
    (φ : Iso F₁ F₂) : φ.symm.nbhdIso = φ.nbhdIso.symm := by rfl

/-- Composition of two formal singular foliation isomorphisms. -/
def trans {F₁ F₂ F₃ : FormalSingularFoliationAlongLeaf.{uA} I L d}
    (φ : Iso F₁ F₂) (ψ : Iso F₂ F₃) : Iso F₁ F₃ :=
  ⟨φ.nbhdIso.trans ψ.nbhdIso, fun U X ↦ by
    rw [FormalNeighborhood.Iso.pushforwardVF_trans]
    exact (φ.map_carrier U X).trans (ψ.map_carrier U _)⟩

/-- Underlying neighborhood isomorphism of `Iso.trans`. -/
@[simp] theorem trans_nbhdIso {F₁ F₂ F₃ : FormalSingularFoliationAlongLeaf.{uA} I L d}
    (φ : Iso F₁ F₂) (ψ : Iso F₂ F₃) :
    (φ.trans ψ).nbhdIso = φ.nbhdIso.trans ψ.nbhdIso := by rfl

end Iso

/-- Two formal singular foliations along `L` are isomorphic if there exists an `Iso`. -/
def IsIsomorphic (F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d) : Prop :=
  Nonempty (Iso F₁ F₂)

/-- Defining formula for `IsIsomorphic`. -/
theorem isIsomorphic_def (F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d) :
    IsIsomorphic F₁ F₂ ↔ Nonempty (Iso F₁ F₂) := Iff.rfl

/-- Unfolding characterization of `IsIsomorphic`. -/
@[simp] theorem isIsomorphic_iff {F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d} :
    IsIsomorphic F₁ F₂ ↔ Nonempty (Iso F₁ F₂) := Iff.rfl

/-- Isomorphism of formal singular foliations along `L` is reflexive. -/
theorem isIsomorphic_refl (F : FormalSingularFoliationAlongLeaf.{uA} I L d) : IsIsomorphic F F :=
  ⟨Iso.refl F⟩

/-- Isomorphism of formal singular foliations along `L` is symmetric. -/
theorem isIsomorphic_symm {F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d}
    (h : IsIsomorphic F₁ F₂) : IsIsomorphic F₂ F₁ := h.map Iso.symm

/-- Isomorphism of formal singular foliations along `L` is transitive. -/
theorem isIsomorphic_trans {F₁ F₂ F₃ : FormalSingularFoliationAlongLeaf.{uA} I L d}
    (h₁₂ : IsIsomorphic F₁ F₂) (h₂₃ : IsIsomorphic F₂ F₃) : IsIsomorphic F₁ F₃ :=
  ⟨h₁₂.some.trans h₂₃.some⟩

/-- The transverse singular foliation `F ∩ Vert_π` associated to `T`. -/
def transverseFoliation (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) (U : Opens L) :
    Submodule (F.nbhd.Section U) (FormalVectorFieldOn F.nbhd U) where
  carrier := { X | X ∈ F.carrier U ∧ X.IsVertical T }
  zero_mem' := ⟨(F.carrier U).zero_mem, FormalVectorFieldOn.isVertical_zero T⟩
  add_mem' hX hY := ⟨(F.carrier U).add_mem hX.1 hY.1, hX.2.add hY.2⟩
  smul_mem' a _ hX := ⟨(F.carrier U).smul_mem a hX.1, hX.2.smul a⟩

/-- Membership characterization for `transverseFoliation`. -/
@[simp] theorem mem_transverseFoliation_iff (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) {U : Opens L} {X : FormalVectorFieldOn F.nbhd U} :
    X ∈ F.transverseFoliation T U ↔ X ∈ F.carrier U ∧ X.IsVertical T := by rfl

/-- The transverse singular foliation is closed under the Lie bracket. -/
theorem transverseFoliation_lie_mem (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) {U : Opens L} {X Y : FormalVectorFieldOn F.nbhd U}
    (hX : X ∈ F.transverseFoliation T U) (hY : Y ∈ F.transverseFoliation T U) :
    ⁅X, Y⁆ ∈ F.transverseFoliation T U := ⟨F.lie_mem hX.1 hY.1, hX.2.lie hY.2⟩

/-- Image of `F.transverseFoliation T U` in `MvPowerSeries.FormalVectorField (Fin d) ℝ` at `x : U`
under a local trivialization `τ`. -/
def fiberTransverseSet (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) {U : Opens L}
    (τ : LocalTriv F.nbhd.toAugmentedFilteredAlgSheaf d U) (x : U) :
    Set (MvPowerSeries.FormalVectorField (Fin d) ℝ) :=
  (τ.fiberDeriv x) '' (F.transverseFoliation T U : Set (FormalVectorFieldOn F.nbhd U))

/-- Defining formula for `fiberTransverseSet`. -/
theorem fiberTransverseSet_def (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) {U : Opens L}
    (τ : LocalTriv F.nbhd.toAugmentedFilteredAlgSheaf d U) (x : U) :
    F.fiberTransverseSet T τ x =
      (τ.fiberDeriv x) '' (F.transverseFoliation T U : Set (FormalVectorFieldOn F.nbhd U)) := by
  rfl

/-- Membership characterization for `fiberTransverseSet`. -/
@[simp] theorem mem_fiberTransverseSet_iff (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) {U : Opens L}
    (τ : LocalTriv F.nbhd.toAugmentedFilteredAlgSheaf d U) (x : U)
    {Z : MvPowerSeries.FormalVectorField (Fin d) ℝ} :
    Z ∈ F.fiberTransverseSet T τ x ↔
      ∃ X ∈ F.transverseFoliation T U, τ.fiberDeriv x X = Z :=
  Iff.rfl

/-- Predicate asserting that `F` has transverse model `T₀`: in a formal tubular neighborhood `T`,
every fiber `F ∩ Vert_π` at `x ∈ L` is isomorphic to `T₀` in a `T`-compatible local trivialization.
-/
def HasTransverseModel (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) : Prop :=
  ∃ T : FormalTubularNeighborhood F.nbhd, ∀ x : L,
    ∃ (U : Opens L) (hx : x ∈ U) (τ : LocalTriv F.nbhd.toAugmentedFilteredAlgSheaf d U),
      τ.IsCompatibleWith T ∧ ∃ φ : MvPowerSeries.CoordAuto (Fin d) ℝ,
        F.fiberTransverseSet T τ ⟨x, hx⟩ = (φ.pushforwardDeriv '' (T₀.carrier : Set _))

/-- Unfolding characterization of `HasTransverseModel`. -/
@[simp] theorem hasTransverseModel_iff {F : FormalSingularFoliationAlongLeaf.{uA} I L d}
    {T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ} :
    F.HasTransverseModel T₀ ↔
      ∃ T : FormalTubularNeighborhood F.nbhd, ∀ x : L,
        ∃ (U : Opens L) (hx : x ∈ U) (τ : LocalTriv F.nbhd.toAugmentedFilteredAlgSheaf d U),
          τ.IsCompatibleWith T ∧ ∃ φ : MvPowerSeries.CoordAuto (Fin d) ℝ,
            F.fiberTransverseSet T τ ⟨x, hx⟩ = (φ.pushforwardDeriv '' (T₀.carrier : Set _)) := by
  rfl

end IsoAndTransverse

section IsoQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Setoid of isomorphism of formal singular foliations along `L`. -/
def isoSetoid (I : ModelWithCorners ℝ E H) (L : Type uL) [TopologicalSpace L] [ChartedSpace H L]
    [IsManifold I ∞ L] (d : ℕ) : Setoid (FormalSingularFoliationAlongLeaf.{uA} I L d) :=
  ⟨IsIsomorphic, ⟨isIsomorphic_refl, isIsomorphic_symm, isIsomorphic_trans⟩⟩

/-- Equivalence relation characterization for `isoSetoid`. -/
@[simp] theorem isoSetoid_r_iff (I : ModelWithCorners ℝ E H) (L : Type uL)
    [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] (d : ℕ)
    (F₁ F₂ : FormalSingularFoliationAlongLeaf.{uA} I L d) :
    (isoSetoid.{uA} I L d).r F₁ F₂ ↔ IsIsomorphic F₁ F₂ :=
  Iff.rfl

/-- Isomorphism classes of formal singular foliations of codimension `d` along `L`. -/
abbrev IsoClass (I : ModelWithCorners ℝ E H) (L : Type uL) [TopologicalSpace L] [ChartedSpace H L]
    [IsManifold I ∞ L] (d : ℕ) := Quotient (isoSetoid.{uA} I L d)

end IsoQuotient

end FormalSingularFoliationAlongLeaf

end FormalSingularFoliations

/-! ### Section 3: Formal Ehresmann Connections and Formal `F`-Connections -/

section FormalConnections

universe uA uL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] {d : ℕ}

/-- A formal Ehresmann connection on `(N, T)`: a `C^∞(L)`-linear splitting
`𝔛(L) → 𝔛_π^{formal}(N)` of the base derivation projection. -/
structure FormalEhresmannConnection (N : FormalNeighborhood.{uA} I L d)
    (T : FormalTubularNeighborhood N) where
  /-- Horizontal lift of a global smooth vector field on `L` to a formal vector field on `N`. -/
  lift : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯ → FormalVectorFieldOn N ⊤
  lift_add : ∀ X Y, lift (X + Y) = lift X + lift Y
  lift_smul : ∀ (f : C^∞⟮I, L; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯),
    lift (f • X) = T.pullback ⊤ (smoothTopEquiv I L f) • lift X
  isTangent : ∀ X, (lift X).IsTangent
  isPiCompatible : ∀ X, (lift X).IsPiCompatible T
  baseDeriv_lift : ∀ (X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) {V : Opens L} (hV : V ≤ ⊤),
    (lift X).baseDeriv (isTangent X) hV =
      TauCeti.vectorFieldDerivation
        (smoothVectorFieldRestrict I L hV (smoothVectorFieldToTop I L X))

namespace FormalEhresmannConnection

variable {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}

/-- Curvature `R(X, Y) = [ℍ(X), ℍ(Y)] - ℍ([X, Y])` of a formal Ehresmann connection. -/
def curvature [CompleteSpace E] (conn : FormalEhresmannConnection N T)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) : FormalVectorFieldOn N ⊤ :=
  ⁅conn.lift X, conn.lift Y⁆ - conn.lift (smoothLieBracket I L X Y)

/-- Defining formula for `FormalEhresmannConnection.curvature`. -/
theorem curvature_apply [CompleteSpace E] (conn : FormalEhresmannConnection N T)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    conn.curvature X Y = ⁅conn.lift X, conn.lift Y⁆ - conn.lift (smoothLieBracket I L X Y) := by
  rfl

/-- The curvature of any formal Ehresmann connection is tangent to `L`. -/
theorem curvature_isTangent [CompleteSpace E] (conn : FormalEhresmannConnection N T)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) : (conn.curvature X Y).IsTangent :=
  ((conn.isTangent X).lie (conn.isTangent Y)).sub (conn.isTangent _)

/-- The curvature of any formal Ehresmann connection is always vertical. -/
theorem curvature_isVertical [CompleteSpace E] (conn : FormalEhresmannConnection N T)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) : (conn.curvature X Y).IsVertical T :=
  FormalVectorFieldOn.isVertical_iff.mpr fun V hV f ↦ by
    have hpiX := (FormalVectorFieldOn.isPiCompatible_iff_baseDeriv (conn.isTangent X)).mp
      (conn.isPiCompatible X) hV
    have hpiY := (FormalVectorFieldOn.isPiCompatible_iff_baseDeriv (conn.isTangent Y)).mp
      (conn.isPiCompatible Y) hV
    have hpiXY := (FormalVectorFieldOn.isPiCompatible_iff_baseDeriv
      (conn.isTangent (smoothLieBracket I L X Y))).mp
      (conn.isPiCompatible (smoothLieBracket I L X Y)) hV
    simp only [curvature, FormalVectorFieldOn.sub_deriv, FormalVectorFieldOn.bracket_deriv,
      sub_apply, Derivation.commutator_apply, hpiY, hpiX, hpiXY]
    rw [conn.baseDeriv_lift X hV, conn.baseDeriv_lift Y hV,
      conn.baseDeriv_lift (smoothLieBracket I L X Y) hV, smoothVectorFieldToTop_smoothLieBracket,
      smoothVectorFieldRestrict_smoothLieBracket, vectorFieldDerivation_smoothLieBracket]
    simp [Derivation.commutator_apply]

/-- Flatness of a formal Ehresmann connection: its curvature vanishes identically. -/
def IsFlat [CompleteSpace E] (conn : FormalEhresmannConnection N T) : Prop :=
  ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯, conn.curvature X Y = 0

/-- Unfolding characterization of `IsFlat`. -/
@[simp] theorem isFlat_iff [CompleteSpace E] {conn : FormalEhresmannConnection N T} :
    conn.IsFlat ↔
      ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯, conn.curvature X Y = 0 := by rfl

end FormalEhresmannConnection

/-- A formal `F`-connection on a formal singular foliation `F` along `L`: a formal Ehresmann
connection taking values in `F`. -/
structure FormalFConnection (F : FormalSingularFoliationAlongLeaf.{uA} I L d)
    (T : FormalTubularNeighborhood F.nbhd) extends FormalEhresmannConnection F.nbhd T where
  lift_mem : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯, lift X ∈ F.carrier ⊤

end FormalConnections

/-! ### Section 4: Canonical Trivial Product Foliation and Zero-Axiom Witnesses -/

section TrivialProductFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (L : Type*) [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] {d : ℕ}

/-- Pre-sheafified submodule generated by canonical horizontal lifts and `T₀`-vertical lifts
over an open subset `U`. -/
@[expose]
def productRawSpan (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) (U : Opens L) :
    Submodule ((trivialFormalNeighborhood I L d).Section U)
      (FormalVectorFieldOn (trivialFormalNeighborhood I L d) U) :=
  Submodule.span ((trivialFormalNeighborhood I L d).Section U)
    (Set.range (fun Y : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯ ↦
        trivialHorizontalLift (I := I) (L := L) (d := d) Y) ∪
     (fun Z : MvPowerSeries.FormalVectorField (Fin d) ℝ ↦
        trivialVerticalLift (I := I) (L := L) U Z) '' (T₀.carrier : Set _))

private lemma restrict_mem_productRawSpan (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ)
    {U V : Opens L} (hVU : V ≤ U)
    {X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U}
    (hX : X ∈ productRawSpan I L T₀ U) : X.restrict hVU ∈ productRawSpan I L T₀ V := by
  induction hX using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨Y, rfl⟩ | ⟨Z, hZ, rfl⟩
    · rw [trivialHorizontalLift_restrict]; exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
    · rw [trivialVerticalLift_restrict]; exact Submodule.subset_span (Or.inr ⟨Z, hZ, rfl⟩)
  | zero => rw [FormalVectorFieldOn.restrict_zero]; exact (productRawSpan I L T₀ V).zero_mem
  | add _ _ _ _ hx hy =>
    rw [FormalVectorFieldOn.restrict_add]; exact (productRawSpan I L T₀ V).add_mem hx hy
  | smul _ _ _ hx =>
    rw [FormalVectorFieldOn.restrict_smul]; exact (productRawSpan I L T₀ V).smul_mem _ hx

private lemma isTangent_of_mem_productRawSpan (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ)
    {U : Opens L} {X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U}
    (hX : X ∈ productRawSpan I L T₀ U) : X.IsTangent := by
  induction hX using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨Y, rfl⟩ | ⟨Z, hZ, rfl⟩
    · exact trivialHorizontalLift_isTangent Y
    · exact trivialVerticalLift_isTangent_of_vanishing U (T₀.mem_vanishing_one hZ)
  | zero => exact FormalVectorFieldOn.isTangent_zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul a _ _ hx => exact hx.smul a

private def localTrivSection (x₀ : L) (v : E) :
    Cₛ^∞⟮I; E, (TangentSpace I :
      (⟨(trivializationAt E (TangentSpace I : L → Type _) x₀).baseSet,
        (trivializationAt E (TangentSpace I : L → Type _) x₀).open_baseSet⟩ : Opens L) → Type _)⟯ :=
  let e := trivializationAt E (TangentSpace I : L → Type _) x₀
  ⟨fun y ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (e.symm y.1 v),
    contMDiff_openSection I L (fun z ↦ e.symm z v)
      (TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞) v)⟩

/-- Carrier sheaf of sections of the trivial product foliation on `trivialFormalNeighborhood`. -/
def trivialProductCarrier (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) (U : Opens L) :
    Submodule ((trivialFormalNeighborhood I L d).Section U)
      (FormalVectorFieldOn (trivialFormalNeighborhood I L d) U) where
  carrier := { X | ∀ x ∈ U, ∃ (V : Opens L) (hVU : V ≤ U), x ∈ V ∧
    X.restrict hVU ∈ productRawSpan I L T₀ V }
  zero_mem' x hx := ⟨U, le_rfl, hx, by
    rw [FormalVectorFieldOn.restrict_refl]; exact (productRawSpan I L T₀ U).zero_mem⟩
  add_mem' {X Y} hX hY x hx := by
    rcases hX x hx with ⟨V₁, hV₁, hx₁, hX₁⟩; rcases hY x hx with ⟨V₂, hV₂, hx₂, hY₂⟩
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, ⟨hx₁, hx₂⟩, ?_⟩
    rw [FormalVectorFieldOn.restrict_add]
    exact (productRawSpan I L T₀ _).add_mem
      (by simpa [FormalVectorFieldOn.restrict_comp] using
        restrict_mem_productRawSpan I L T₀ (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hX₁)
      (by simpa [FormalVectorFieldOn.restrict_comp] using
        restrict_mem_productRawSpan I L T₀ (inf_le_right : V₁ ⊓ V₂ ≤ V₂) hY₂)
  smul_mem' a {X} hX x hx := by
    rcases hX x hx with ⟨V, hV, hxV, hXV⟩
    exact ⟨V, hV, hxV, by
      rw [FormalVectorFieldOn.restrict_smul]; exact (productRawSpan I L T₀ V).smul_mem _ hXV⟩

/-- Membership characterization for `trivialProductCarrier`. -/
theorem mem_trivialProductCarrier_iff (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ)
    {U : Opens L} {X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U} :
    X ∈ trivialProductCarrier I L T₀ U ↔
      ∀ x ∈ U, ∃ (V : Opens L) (hVU : V ≤ U), x ∈ V ∧
        X.restrict hVU ∈ productRawSpan I L T₀ V :=
  Iff.rfl

variable [FiniteDimensional ℝ E]

private lemma lie_mem_productRawSpan (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ)
    {U : Opens L} {X Y : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U}
    (hX : X ∈ productRawSpan I L T₀ U) (hY : Y ∈ productRawSpan I L T₀ U) :
    ⁅X, Y⁆ ∈ productRawSpan I L T₀ U := by
  have hgen : ∀ {X₁ X₂},
      X₁ ∈ Set.range (fun W : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯ ↦
          trivialHorizontalLift (I := I) (L := L) (d := d) W) ∪
        (fun Z : MvPowerSeries.FormalVectorField (Fin d) ℝ ↦
          trivialVerticalLift (I := I) (L := L) U Z) '' (T₀.carrier : Set _) →
      X₂ ∈ Set.range (fun W : Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯ ↦
          trivialHorizontalLift (I := I) (L := L) (d := d) W) ∪
        (fun Z : MvPowerSeries.FormalVectorField (Fin d) ℝ ↦
          trivialVerticalLift (I := I) (L := L) U Z) '' (T₀.carrier : Set _) →
      ⁅X₁, X₂⁆ ∈ productRawSpan I L T₀ U := by
    rintro _ _ (⟨_, rfl⟩ | ⟨Z₁, hZ₁, rfl⟩) (⟨_, rfl⟩ | ⟨Z₂, hZ₂, rfl⟩)
    · rw [lie_trivialHorizontalLift]; exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
    · rw [lie_trivialHorizontalLift_trivialVerticalLift]; exact (productRawSpan I L T₀ U).zero_mem
    · rw [← lie_skew, lie_trivialHorizontalLift_trivialVerticalLift, neg_zero]
      exact (productRawSpan I L T₀ U).zero_mem
    · rw [lie_trivialVerticalLift]
      exact Submodule.subset_span (Or.inr ⟨⁅Z₁, Z₂⁆, T₀.lie_mem hZ₁ hZ₂, rfl⟩)
  induction hX using Submodule.span_induction with
  | mem _ hx =>
    induction hY using Submodule.span_induction with
    | mem _ hy => exact hgen hx hy
    | zero => rw [lie_zero]; exact (productRawSpan I L T₀ U).zero_mem
    | add _ _ _ _ hy₁ hy₂ => rw [lie_add]; exact (productRawSpan I L T₀ U).add_mem hy₁ hy₂
    | smul b _ hy hxy =>
      rw [FormalVectorFieldOn.lie_smul_right]
      exact (productRawSpan I L T₀ U).add_mem ((productRawSpan I L T₀ U).smul_mem b hxy)
        ((productRawSpan I L T₀ U).smul_mem _ hy)
  | zero => rw [zero_lie]; exact (productRawSpan I L T₀ U).zero_mem
  | add _ _ _ _ hx₁ hx₂ => rw [add_lie]; exact (productRawSpan I L T₀ U).add_mem hx₁ hx₂
  | smul a _ hx hxy =>
    rw [FormalVectorFieldOn.lie_smul_left]
    exact (productRawSpan I L T₀ U).sub_mem ((productRawSpan I L T₀ U).smul_mem a hxy)
      ((productRawSpan I L T₀ U).smul_mem _ hx)

private lemma smooth_coordFun (x₀ : L) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    {W : Opens L}
    (hWU : W ≤ ⟨(trivializationAt E (TangentSpace I : L → Type _) x₀).baseSet,
      (trivializationAt E (TangentSpace I : L → Type _) x₀).open_baseSet⟩)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : W → Type _)⟯) (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z : W ↦
      b.repr ((trivializationAt E (TangentSpace I : L → Type _) x₀).continuousLinearMapAt ℝ z.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z (Y z))) i := fun w ↦ by
  let e := trivializationAt E (TangentSpace I : L → Type _) x₀
  let ew := trivializationAt E (TangentSpace I : L → Type _) w.1
  let vfun : W → E := fun z ↦ (trivializationAt E (TangentSpace I : W → Type _) w ⟨z, Y z⟩).2
  have hv : ContMDiffAt I 𝓘(ℝ, E) ∞ vfun w := (contMDiffAt_section_iff (s :=
    Y) w).mp (Y.contMDiff w)
  have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun z : W ↦ (ew.coordChangeL ℝ e z.1 : E →L[ℝ] E)) w :=
    ((contMDiffOn_coordChangeL (IB := I) (n := ∞) ew e).contMDiffAt
      ((ew.open_baseSet.inter e.open_baseSet).mem_nhds
        ⟨mem_baseSet_trivializationAt E (TangentSpace I : L → Type _) w.1, hWU w.2⟩)).comp
      w contMDiff_subtype_val.contMDiffAt
  refine ((b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp w
    (hcc.clm_apply hv)).congr_of_eventuallyEq ?_
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) w,
    (trivializationAt E (TangentSpace I : W → Type _) w).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : W → Type _) w),
    continuousAt_subtype_val.eventually (ew.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : L → Type _) w.1))] with z hz1 hzW hzL
  have hYz : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z (Y z) = ew.symm z.1 (vfun z) := by
    have hsymm := (trivializationAt E (TangentSpace I : W → Type _) w).symm_apply_apply_mk hzW (Y z)
    rw [← hsymm, ← Trivialization.symmL_apply (R := ℝ) _ hzW, hz1 (vfun z),
      Trivialization.symmL_apply (R := ℝ) _ hzL]
  rw [hYz]
  change b.repr (e.continuousLinearMapAt ℝ z.1 (ew.symm z.1 (vfun z))) i =
    b.coord i ((ew.coordChangeL ℝ e z.1).toContinuousLinearMap (vfun z))
  have hz : z.1 ∈ e.baseSet := hWU z.2
  classical
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply ew e ⟨hzL, hz⟩ (vfun z),
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hz h]; rfl

private lemma horizontal_mem_frameSpan (x₀ : L)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {W : Opens L}
    (hWU : W ≤ ⟨(trivializationAt E (TangentSpace I : L → Type _) x₀).baseSet,
      (trivializationAt E (TangentSpace I : L → Type _) x₀).open_baseSet⟩)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : W → Type _)⟯) :
    trivialHorizontalLift (d := d) Y ∈
      Submodule.span ((trivialFormalNeighborhood I L d).Section W)
        (Set.range fun i : Fin (Module.finrank ℝ E) ↦
          (trivialHorizontalLift (d := d) (localTrivSection I L x₀ (b i))).restrict hWU) := by
  let e := trivializationAt E (TangentSpace I : L → Type _) x₀
  let f : Fin (Module.finrank ℝ E) → C^∞⟮I, W; ℝ⟯ := fun i ↦
    ⟨fun z : W ↦ b.repr (e.continuousLinearMapAt ℝ z.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z (Y z))) i,
      smooth_coordFun I L x₀ b hWU Y i⟩
  have hcoeSum : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
      (g : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : W → Type _)⟯) (z : W),
      (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := fun s g z ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ContMDiffSection.coe_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, ContMDiffSection.coe_add, ih]
  have hYeq : Y = ∑ i : Fin (Module.finrank ℝ E),
      f i • smoothVectorFieldRestrict I L hWU (localTrivSection I L x₀ (b i)) := by
    ext z
    have hsum := congr_arg (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
      (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) (hWU z.2)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z (Y z)))
    rw [ContinuousLinearEquiv.symm_apply_apply, map_sum] at hsum
    rw [hsum, hcoeSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change f i z • (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
        (e.localFrame b i z.1) =
      (f i • smoothVectorFieldRestrict I L hWU (localTrivSection I L x₀ (b i))) z
    rw [ContMDiffSection.smul_apply]
    congr 1; apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).injective
    have h1 : (localTrivSection I L x₀ (b i)) (Opens.inclusion hWU z) =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion hWU z)).symm
          (e.symm z.1 (b i)) := rfl
    have h2 : (tangentSpaceInclusionEquiv I L hWU z).symm
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion hWU z)).symm
          (e.symm z.1 (b i))) =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm (e.symm z.1 (b i)) := by
      rw [tangentSpaceInclusionEquiv_symm_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
    rw [smoothVectorFieldRestrict_apply, h1, h2, ContinuousLinearEquiv.apply_symm_apply]
    classical
    dsimp only [Trivialization.localFrame, Trivialization.basisAt]
    split_ifs with hx
    · rw [Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    · exact absurd (hWU z.2) hx
  rw [hYeq]
  have hsumLift : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      trivialHorizontalLift (d := d)
        (∑ i ∈ s, f i • smoothVectorFieldRestrict I L hWU (localTrivSection I L x₀ (b i))) =
      ∑ i ∈ s, (trivialTubular I L d).pullback W (f i) •
        (trivialHorizontalLift (d := d) (localTrivSection I L x₀ (b i))).restrict hWU := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext V hV g; apply (trivialSectionEquiv I L d V).injective; ext α x
      rw [coeff_trivialHorizontalLift, FormalVectorFieldOn.zero_deriv, zero_apply, map_zero,
        map_zero, ContMDiffSection.vectorFieldDerivation_apply_apply]; simp [map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, trivialHorizontalLift_add, ih,
        trivialHorizontalLift_smul, trivialHorizontalLift_restrict]
  rw [hsumLift Finset.univ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The canonical trivial product formal singular foliation `(L, 𝔛(L)) × (ℝ^d, T₀)` on
`trivialFormalNeighborhood I L d`. -/
@[expose]
def trivialProductFoliation (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) :
    FormalSingularFoliationAlongLeaf I L d where
  nbhd := trivialFormalNeighborhood I L d
  carrier := trivialProductCarrier I L T₀
  restrict_mem := by
    intro U V hVU X hX
    refine (mem_trivialProductCarrier_iff I L T₀).mpr fun x hx ↦ ?_
    rcases (mem_trivialProductCarrier_iff I L T₀).mp hX x (hVU hx) with ⟨W, hWU, hxW, hXW⟩
    exact ⟨V ⊓ W, inf_le_left, ⟨hx, hxW⟩, by
      simpa [FormalVectorFieldOn.restrict_comp] using
        restrict_mem_productRawSpan I L T₀ (inf_le_right : V ⊓ W ≤ W) hXW⟩
  gluing := by
    intro W S hSW hcov X hX
    refine (mem_trivialProductCarrier_iff I L T₀).mpr fun x hx ↦ ?_
    rcases Opens.mem_sSup.mp (hcov hx) with ⟨U, hUS, hxU⟩
    rcases (mem_trivialProductCarrier_iff I L T₀).mp (hX U hUS) x hxU with ⟨V, hVU, hxV, hXV⟩
    exact ⟨V, hVU.trans (hSW U hUS), hxV, by simpa [FormalVectorFieldOn.restrict_comp] using hXV⟩
  lie_mem := by
    intro U X Y hX hY
    refine (mem_trivialProductCarrier_iff I L T₀).mpr fun x hx ↦ ?_
    rcases (mem_trivialProductCarrier_iff I L T₀).mp hX x hx with ⟨V₁, hV₁, hx₁, hX₁⟩
    rcases (mem_trivialProductCarrier_iff I L T₀).mp hY x hx with ⟨V₂, hV₂, hx₂, hY₂⟩
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, ⟨hx₁, hx₂⟩, ?_⟩
    rw [FormalVectorFieldOn.restrict_lie]
    exact lie_mem_productRawSpan I L T₀
      (by simpa [FormalVectorFieldOn.restrict_comp] using
        restrict_mem_productRawSpan I L T₀ (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hX₁)
      (by simpa [FormalVectorFieldOn.restrict_comp] using
        restrict_mem_productRawSpan I L T₀ (inf_le_right : V₁ ⊓ V₂ ≤ V₂) hY₂)
  locallyFG := fun x₀ ↦ by
    classical
    let e := trivializationAt E (TangentSpace I : L → Type _) x₀
    let U : Opens L := ⟨e.baseSet, e.open_baseSet⟩
    have hx₀ : x₀ ∈ U := mem_baseSet_trivializationAt E (TangentSpace I : L → Type _) x₀
    let b := Module.finBasis ℝ E
    rcases T₀.fg with ⟨sT, hsT⟩
    let sH : Finset (FormalVectorFieldOn (trivialFormalNeighborhood I L d) U) :=
      Finset.univ.image fun i ↦ trivialHorizontalLift (d := d) (localTrivSection I L x₀ (b i))
    let sV : Finset (FormalVectorFieldOn (trivialFormalNeighborhood I L d) U) :=
      sT.image fun Z ↦ trivialVerticalLift (I := I) (L := L) U Z
    refine ⟨U, hx₀, sH ∪ sV, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_union.mp hX with hH | hV
      · rcases Finset.mem_image.mp hH with ⟨i, _, rfl⟩
        exact (mem_trivialProductCarrier_iff I L T₀).mpr fun y hy ↦ ⟨U, le_rfl, hy, by
          rw [FormalVectorFieldOn.restrict_refl]; exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩
      · rcases Finset.mem_image.mp hV with ⟨Z, hZT, rfl⟩
        exact (mem_trivialProductCarrier_iff I L T₀).mpr fun y hy ↦ ⟨U, le_rfl, hy, by
          rw [FormalVectorFieldOn.restrict_refl]
          exact Submodule.subset_span (Or.inr ⟨Z, hsT ▸ Submodule.subset_span hZT, rfl⟩)⟩
    · intro V hVU Y hY y hy
      rcases (mem_trivialProductCarrier_iff I L T₀).mp hY y hy with ⟨W, hWV, hyW, hYW⟩
      refine ⟨W, hWV, hyW, ?_⟩
      have hspan : ∀ Z ∈ productRawSpan I L T₀ W,
          Z ∈ Submodule.span ((trivialFormalNeighborhood I L d).Section W)
            ((fun X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U ↦
              X.restrict (hWV.trans hVU)) '' ((sH ∪ sV : Finset _) : Set _)) := fun Z hZ ↦ by
        induction hZ using Submodule.span_induction with
        | mem _ hX =>
          rcases hX with ⟨Zhor, rfl⟩ | ⟨Z, hZ, rfl⟩
          · refine Submodule.span_mono ?_ (horizontal_mem_frameSpan I L (d := d) x₀ b
              (hWV.trans hVU) Zhor)
            rintro _ ⟨i, rfl⟩
            exact ⟨trivialHorizontalLift (d := d) (localTrivSection I L x₀ (b i)),
              Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _
                (Finset.mem_univ i))), rfl⟩
          · rw [← hsT] at hZ
            induction hZ using Submodule.span_induction with
            | mem Z₀ hZ₀ =>
              exact Submodule.subset_span ⟨trivialVerticalLift (I := I) (L := L) U Z₀,
                Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hZ₀)),
                trivialVerticalLift_restrict (hWV.trans hVU) Z₀⟩
            | zero =>
              dsimp only
              have h0 : trivialVerticalLift (I := I) (L := L) W
                  (0 : MvPowerSeries.FormalVectorField (Fin d) ℝ) = 0 := by
                ext Q hQ g; apply (trivialSectionEquiv I L d Q).injective
                rw [trivialVerticalLift_deriv_apply, FormalVectorFieldOn.zero_deriv, zero_apply,
                  map_zero]
                simp only [zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
              rw [h0]; exact Submodule.zero_mem _
            | add _ _ _ _ h₁ h₂ =>
              dsimp only; rw [trivialVerticalLift_add]; exact Submodule.add_mem _ h₁ h₂
            | smul _ _ _ h₁ =>
              dsimp only; rw [trivialVerticalLift_smul]; exact Submodule.smul_mem _ _ h₁
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
        | smul a _ _ h₁ => exact Submodule.smul_mem _ a h₁
      exact hspan _ hYW
  allTangent := fun hX ↦ FormalVectorFieldOn.isTangent_of_local fun x hx ↦ by
    rcases (mem_trivialProductCarrier_iff I L T₀).mp hX x hx with ⟨V, hVU, hxV, hXV⟩
    exact ⟨V, hVU, hxV, isTangent_of_mem_productRawSpan I L T₀ hXV⟩
  leafSurjective := fun x₀ v ↦ by
    let e := trivializationAt E (TangentSpace I : L → Type _) x₀
    let U : Opens L := ⟨e.baseSet, e.open_baseSet⟩
    have hx₀ : x₀ ∈ U := mem_baseSet_trivializationAt E (TangentSpace I : L → Type _) x₀
    let Y := localTrivSection I L x₀ (e ⟨x₀, v⟩).2
    refine ⟨U, hx₀, trivialHorizontalLift (d := d) Y,
      (mem_trivialProductCarrier_iff I L T₀).mpr fun y hy ↦ ⟨U, le_rfl, hy, by
        rw [FormalVectorFieldOn.restrict_refl]; exact Submodule.subset_span (Or.inl ⟨Y, rfl⟩)⟩,
      FormalVectorFieldOn.hasLeafValueAt_iff.mpr ⟨trivialHorizontalLift_isTangent Y, fun f ↦ ?_⟩⟩
    rw [baseDeriv_trivialHorizontalLift, ContMDiffSection.vectorFieldDerivation_apply_apply,
      smoothVectorFieldRestrict_apply]
    congr 1
    change (tangentSpaceInclusionEquiv I L le_rfl ⟨x₀, hx₀⟩).symm
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩).symm
        (e.symm x₀ (e ⟨x₀, v⟩).2)) = _
    rw [e.symm_apply_apply_mk hx₀ v, tangentSpaceInclusionEquiv_symm_apply]

/-- The underlying formal neighborhood of `trivialProductFoliation I L T₀` is
`trivialFormalNeighborhood I L d`. -/
@[simp] theorem trivialProductFoliation_nbhd
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) :
    (trivialProductFoliation I L T₀).nbhd = trivialFormalNeighborhood I L d := rfl

/-- Membership characterization for the carrier of `trivialProductFoliation`. -/
theorem mem_trivialProductFoliation_iff
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) {U : Opens L}
    {X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U} :
    X ∈ (trivialProductFoliation I L T₀).carrier U ↔
      X ∈ trivialProductCarrier I L T₀ U :=
  Iff.rfl

/-- Canonical flat formal `F`-connection on `trivialProductFoliation I L T₀`. -/
def trivialProductFoliationConnection (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) :
    FormalFConnection (trivialProductFoliation I L T₀) (trivialTubular I L d) where
  lift X := trivialHorizontalLift (d := d) (smoothVectorFieldToTop I L X)
  lift_add X Y := by rw [smoothVectorFieldToTop_add, trivialHorizontalLift_add]; rfl
  lift_smul f X := by rw [smoothVectorFieldToTop_smul, trivialHorizontalLift_smul]; rfl
  isTangent X := trivialHorizontalLift_isTangent (smoothVectorFieldToTop I L X)
  isPiCompatible X := trivialHorizontalLift_isPiCompatible (smoothVectorFieldToTop I L X)
  baseDeriv_lift := fun X {_} hV ↦ baseDeriv_trivialHorizontalLift hV (smoothVectorFieldToTop I L X)
  lift_mem X := (mem_trivialProductFoliation_iff I L T₀).mpr
    ((mem_trivialProductCarrier_iff I L T₀).mpr fun x hx ↦ ⟨⊤, le_rfl, hx, by
      rw [FormalVectorFieldOn.restrict_refl]; exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩)

/-- Horizontal lift formula for `trivialProductFoliationConnection`. -/
@[simp] theorem trivialProductFoliationConnection_lift
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    (trivialProductFoliationConnection I L T₀).lift X =
      trivialHorizontalLift (d := d) (smoothVectorFieldToTop I L X) := by rfl

/-- The canonical trivial product foliation admits a flat formal `F`-connection. -/
theorem trivialProductFoliation_hasFlatConnection
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) :
    ∃ conn : FormalFConnection (trivialProductFoliation I L T₀) (trivialTubular I L d),
      conn.toFormalEhresmannConnection.IsFlat :=
  ⟨trivialProductFoliationConnection I L T₀, fun X Y ↦ by
    change ⁅trivialHorizontalLift (d := d) (smoothVectorFieldToTop I L X),
        trivialHorizontalLift (d := d) (smoothVectorFieldToTop I L Y)⁆ -
      trivialHorizontalLift (d := d) (smoothVectorFieldToTop I L (smoothLieBracket I L X Y)) = 0
    rw [lie_trivialHorizontalLift, smoothVectorFieldToTop_smoothLieBracket, sub_self]⟩

omit [IsManifold I ∞ L] [FiniteDimensional ℝ E] in
private lemma fiberDeriv_trivialLocalTriv_trivialVerticalLift (x : L)
    (D : MvPowerSeries.FormalVectorField (Fin d) ℝ) :
    (trivialLocalTriv I L d).fiberDeriv ⟨x, trivial⟩
      (trivialVerticalLift (I := I) (L := L) ⊤ D) = D := by
  apply MvPowerSeries.derivation_ext; intro i
  have h1 := congr_arg (fun Z ↦ Z (MvPowerSeries.X i))
    (fiberDeriv_trivialVerticalLift (I := I) (L := L) (hU := le_rfl) ⟨x, trivial⟩ D)
  simp only [LocalTriv.fiberDeriv_X, LocalTriv.restrict_equiv] at h1
  rw [LocalTriv.fiberDeriv_X]; exact h1

/-- The canonical trivial product foliation has transverse model `T₀`. -/
theorem trivialProductFoliation_hasTransverseModel
    (T₀ : MvPowerSeries.FormalSingularFoliation (Fin d) ℝ) :
    (trivialProductFoliation I L T₀).HasTransverseModel T₀ := by
  refine ⟨trivialTubular I L d, fun x ↦ ⟨⊤, trivial, trivialLocalTriv I L d,
    trivialLocalTriv_isCompatibleWith_trivialTubular, 1, ?_⟩⟩
  ext D
  simp only [FormalSingularFoliationAlongLeaf.fiberTransverseSet, Set.mem_image, SetLike.mem_coe,
    MvPowerSeries.CoordAuto.pushforwardDeriv_one, LieEquiv.refl_apply, exists_eq_right,
    MvPowerSeries.FormalSingularFoliation.mem_carrier]
  constructor
  · rintro ⟨X, ⟨hX, _⟩, rfl⟩
    let X₀ : FormalVectorFieldOn (trivialFormalNeighborhood I L d) ⊤ := X
    have hX' : X₀ ∈ trivialProductCarrier I L T₀ ⊤ :=
      (mem_trivialProductFoliation_iff I L T₀).mp hX
    rcases (mem_trivialProductCarrier_iff I L T₀).mp hX' x trivial with ⟨V, hV, hxV, hXV⟩
    have hmem : ∀ Z ∈ productRawSpan I L T₀ V,
        ((trivialLocalTriv I L d).restrict hV).fiberDeriv ⟨x, hxV⟩ Z ∈ T₀ := fun Z hZ ↦ by
      induction hZ using Submodule.span_induction with
      | mem _ hW =>
        rcases hW with ⟨_, rfl⟩ | ⟨_, hZ', rfl⟩
        · rw [fiberDeriv_trivialHorizontalLift]; exact T₀.zero_mem
        · rw [fiberDeriv_trivialVerticalLift]; exact hZ'
      | zero => rw [LocalTriv.fiberDeriv_zero]; exact T₀.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [LocalTriv.fiberDeriv_add]; exact T₀.add_mem h₁ h₂
      | smul _ _ _ hW => rw [LocalTriv.fiberDeriv_smul]; exact T₀.smul_mem _ hW
    have hres := (trivialLocalTriv I L d).fiberDeriv_restrict hV ⟨x, hxV⟩ X₀
    exact hres ▸ hmem _ hXV
  · intro hD
    refine ⟨trivialVerticalLift (I := I) (L := L) ⊤ D,
      ⟨(mem_trivialProductFoliation_iff I L T₀).mpr
        ((mem_trivialProductCarrier_iff I L T₀).mpr fun y hy ↦ ⟨⊤, le_rfl, hy, by
          rw [FormalVectorFieldOn.restrict_refl]
          exact Submodule.subset_span (Or.inr ⟨D, hD, rfl⟩)⟩),
        trivialVerticalLift_isVertical ⊤ D⟩,
      fiberDeriv_trivialLocalTriv_trivialVerticalLift I L x D⟩

omit [IsManifold I ∞ L] [FiniteDimensional ℝ E] in
private lemma deriv_eq_zero_of_isVertical_of_deriv_X_eq_zero
    {U V W : Opens L} (hVU : V ≤ U) (hWV : W ≤ V)
    {X : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U}
    (hXv : X.IsVertical (trivialTubular I L d))
    (hXzero : ∀ i : Fin d,
      trivialSectionEquiv I L d W ((X.restrict hVU).deriv hWV
        ((trivialSectionEquiv I L d W).symm (MvPowerSeries.X i))) = 0)
    (f : (trivialFormalNeighborhood I L d).Section W) :
    (X.restrict hVU).deriv hWV f = 0 := by
  rw [FormalVectorFieldOn.restrict_deriv]
  apply (trivialSectionEquiv I L d W).injective
  rw [map_zero]
  have hc0 : ∀ c : C^∞⟮I, W; ℝ⟯,
      X.deriv (hWV.trans hVU) ((trivialSectionEquiv I L d W).symm (MvPowerSeries.C c)) = 0 := by
    intro c
    have hvert := FormalVectorFieldOn.isVertical_iff.mp hXv (hWV.trans hVU) c
    simpa [trivialSectionEquiv_trivialTubular_pullback] using hvert
  let D : Derivation C^∞⟮I, W; ℝ⟯ (MvPowerSeries (Fin d) C^∞⟮I, W; ℝ⟯)
      (MvPowerSeries (Fin d) C^∞⟮I, W; ℝ⟯) :=
    Derivation.mk'
      { toFun := fun g ↦ trivialSectionEquiv I L d W
          (X.deriv (hWV.trans hVU) ((trivialSectionEquiv I L d W).symm g))
        map_add' := fun g₁ g₂ ↦ by
          change trivialSectionEquiv I L d W (X.deriv (hWV.trans hVU)
            ((trivialSectionEquiv I L d W).symm (g₁ + g₂))) = _
          rw [map_add, map_add, map_add]
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply]
          have hC : ∀ h : MvPowerSeries (Fin d) C^∞⟮I, W; ℝ⟯,
              c • h = MvPowerSeries.C c * h := fun h ↦ by
            ext α; rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_C_mul]
          have hmul : X.deriv (hWV.trans hVU)
              ((trivialSectionEquiv I L d W).symm (MvPowerSeries.C c) *
                (trivialSectionEquiv I L d W).symm g) =
              (trivialSectionEquiv I L d W).symm (MvPowerSeries.C c) *
                X.deriv (hWV.trans hVU) ((trivialSectionEquiv I L d W).symm g) := by
            rw [Derivation.leibniz, hc0 c, smul_zero, add_zero, smul_eq_mul]
          change trivialSectionEquiv I L d W (X.deriv (hWV.trans hVU)
            ((trivialSectionEquiv I L d W).symm (c • g))) =
            c • trivialSectionEquiv I L d W (X.deriv (hWV.trans hVU)
              ((trivialSectionEquiv I L d W).symm g))
          rw [hC g, map_mul, hmul, map_mul, AlgEquiv.apply_symm_apply, ← hC] }
      (fun g₁ g₂ ↦ by
        change trivialSectionEquiv I L d W
          (X.deriv (hWV.trans hVU) ((trivialSectionEquiv I L d W).symm (g₁ * g₂))) = _
        rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; rfl)
  have hD0 : D = 0 := MvPowerSeries.derivation_ext fun i ↦ by
    have hi := hXzero i
    rw [FormalVectorFieldOn.restrict_deriv] at hi
    exact hi
  have hDf : D (trivialSectionEquiv I L d W f) = 0 :=
    congr_arg (fun E ↦ E (trivialSectionEquiv I L d W f)) hD0
  exact (AlgEquiv.symm_apply_apply (trivialSectionEquiv I L d W) f) ▸ hDf

/-- For the zero transverse model `bot (Fin d) ℝ`, the transverse foliation of the trivial product
foliation vanishes identically on every open subset `U`. -/
theorem transverseFoliation_trivialProductFoliation_bot (U : Opens L) :
    (trivialProductFoliation I L
      (MvPowerSeries.FormalSingularFoliation.bot (Fin d) ℝ)).transverseFoliation
        (trivialTubular I L d) U = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
  rcases (FormalSingularFoliationAlongLeaf.mem_transverseFoliation_iff _ _).mp hX with
    ⟨hXmem, hXv⟩
  let X₀ : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U := X
  have hXcarrier : X₀ ∈ trivialProductCarrier I L
      (MvPowerSeries.FormalSingularFoliation.bot (Fin d) ℝ) U :=
    (mem_trivialProductFoliation_iff I L _).mp hXmem
  have hXv₀ : X₀.IsVertical (trivialTubular I L d) := hXv
  suffices h0 : X₀ = 0 from h0
  let S : Set (Opens L) := { V : Opens L | ∃ (hVU : V ≤ U), X₀.restrict hVU ∈
    productRawSpan I L (MvPowerSeries.FormalSingularFoliation.bot (Fin d) ℝ) V }
  refine FormalVectorFieldOn.locality S (fun _ hV ↦ hV.1) (fun x hx ↦ ?_) fun V hV ↦ ?_
  · rcases (mem_trivialProductCarrier_iff I L _).mp hXcarrier x hx with ⟨V, hVU, hxV, hXV⟩
    exact Opens.mem_sSup.mpr ⟨V, ⟨hVU, hXV⟩, hxV⟩
  · have hXzero : ∀ {W : Opens L} (hW : W ≤ V) (i : Fin d),
        trivialSectionEquiv I L d W ((X₀.restrict hV.1).deriv hW
          ((trivialSectionEquiv I L d W).symm (MvPowerSeries.X i))) = 0 := fun {W} hW i ↦ by
      have hvan : ∀ Z ∈ productRawSpan I L (MvPowerSeries.FormalSingularFoliation.bot (Fin d) ℝ) V,
          trivialSectionEquiv I L d W
            (Z.deriv hW ((trivialSectionEquiv I L d W).symm (MvPowerSeries.X i))) = 0 := by
        intro Z hZ; induction hZ using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨Y, rfl⟩ | ⟨Z, hZ', rfl⟩
          · ext α
            rw [coeff_trivialHorizontalLift, AlgEquiv.apply_symm_apply, MvPowerSeries.coeff_X]
            split_ifs <;> simp
          · have hZ0 : Z = 0 := (MvPowerSeries.FormalSingularFoliation.mem_bot_iff (Fin d) ℝ).mp hZ'
            subst hZ0; rw [trivialVerticalLift_deriv_apply]; simp
        | zero => simp only [FormalVectorFieldOn.zero_deriv, zero_apply, map_zero]
        | add _ _ _ _ h₁ h₂ =>
          simp only [FormalVectorFieldOn.add_deriv, add_apply, map_add, h₁, h₂, add_zero]
        | smul a _ _ h₁ =>
          simp only [FormalVectorFieldOn.smul_section_deriv, smul_apply, smul_eq_mul, map_mul,
            h₁, mul_zero]
      exact hvan _ hV.2
    ext W hW f
    have hzero_rhs :
        ((0 : FormalVectorFieldOn (trivialFormalNeighborhood I L d) U).restrict hV.1).deriv hW
          f = 0 := by simp
    rw [hzero_rhs]
    exact deriv_eq_zero_of_isVertical_of_deriv_X_eq_zero I L hV.1 hW hXv₀ (hXzero hW) f

/-! #### Zero-Axiom Positive and Negative Witnesses on `L = ℝ` -/

/-- Positive witness: the trivial product foliation on `L = ℝ` with transverse model
`concentricCircles ℝ` has nontrivial transverse foliation on `⊤`. -/
theorem concentricCirclesProductFoliation_transverse_ne_bot :
    (trivialProductFoliation 𝓘(ℝ, ℝ) ℝ
        (MvPowerSeries.FormalSingularFoliation.concentricCircles ℝ)).transverseFoliation
      (trivialTubular 𝓘(ℝ, ℝ) ℝ 2) ⊤ ≠ ⊥ := by
  intro hbot
  let Z := MvPowerSeries.FormalSingularFoliation.concentricCirclesGen ℝ
  let X := trivialVerticalLift (I := 𝓘(ℝ, ℝ)) (L := ℝ) ⊤ Z
  have hZmem : Z ∈ MvPowerSeries.FormalSingularFoliation.concentricCircles ℝ := by
    rw [MvPowerSeries.FormalSingularFoliation.concentricCircles_def,
      MvPowerSeries.FormalSingularFoliation.mem_ofPrincipal_iff]
    exact ⟨1, one_smul _ _⟩
  have hXmem : X ∈ (trivialProductFoliation 𝓘(ℝ, ℝ) ℝ
      (MvPowerSeries.FormalSingularFoliation.concentricCircles ℝ)).transverseFoliation
      (trivialTubular 𝓘(ℝ, ℝ) ℝ 2) ⊤ :=
    ⟨(mem_trivialProductFoliation_iff 𝓘(ℝ, ℝ) ℝ _).mpr
      ((mem_trivialProductCarrier_iff 𝓘(ℝ, ℝ) ℝ _).mpr fun y hy ↦ ⟨⊤, le_rfl, hy, by
        rw [FormalVectorFieldOn.restrict_refl]
        exact Submodule.subset_span (Or.inr ⟨Z, hZmem, rfl⟩)⟩),
     trivialVerticalLift_isVertical ⊤ Z⟩
  have hXmem' : X ∈ (⊥ : Submodule ((trivialFormalNeighborhood 𝓘(ℝ, ℝ) ℝ 2).Section ⊤)
      (FormalVectorFieldOn (trivialFormalNeighborhood 𝓘(ℝ, ℝ) ℝ 2) ⊤)) := hbot ▸ hXmem
  rw [Submodule.mem_bot] at hXmem'
  have hfib := congr_arg
    (fun W ↦ ((trivialLocalTriv 𝓘(ℝ, ℝ) ℝ 2).restrict le_rfl).fiberDeriv ⟨(0 : ℝ), trivial⟩ W)
    hXmem'
  rw [fiberDeriv_trivialVerticalLift, LocalTriv.fiberDeriv_zero] at hfib
  have h0 : Z (MvPowerSeries.X 0) = 0 := congr_arg (fun D ↦ D (MvPowerSeries.X 0)) hfib
  have h1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (Z (MvPowerSeries.X 0)) = -1 := by
    simp [Z, MvPowerSeries.coeff_X]
  rw [h0, map_zero] at h1; norm_num at h1

/-- Negative witness: the regular trivial product foliation on `L = ℝ` with `bot (Fin 1) ℝ` has
trivial transverse foliation `⊥`. -/
theorem regularProductFoliation_transverse_eq_bot :
    (trivialProductFoliation 𝓘(ℝ, ℝ) ℝ
        (MvPowerSeries.FormalSingularFoliation.bot (Fin 1) ℝ)).transverseFoliation
      (trivialTubular 𝓘(ℝ, ℝ) ℝ 1) ⊤ = ⊥ :=
  transverseFoliation_trivialProductFoliation_bot 𝓘(ℝ, ℝ) ℝ ⊤

end TrivialProductFoliation

end FormalFoliation

end
