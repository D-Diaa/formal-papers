module

public import PaperLib.LinearAlgebra.HodgeStructure.MonodromyWeight
public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism
public import TauCeti.Geometry.Hodge.Mixed.Prod

/-!
# Scalar Extension of Monodromy Weight Filtrations and Limiting Mixed Hodge Structures

This module bridges Deligne's ring-general monodromy weight filtration
(`PaperLib.LinearAlgebra.HodgeStructure.MonodromyWeight`) with mixed Hodge structures and typed
pure Hodge morphisms (`PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism`):
1. **Rational-to-complex scalar extension**: complexifying a nilpotent rational endomorphism
   `Nℚ : Vℚ →ₗ[ℚ] Vℚ` along abstract `IsBaseChange` models produces a nilpotent complex endomorphism
   `Nℂ`, and complexifying `LinearMap.monodromyWeightFiltration Nℚ hNℚ w` via
   `TauCeti.Hodge.rationalToComplexSubmodule` yields `LinearMap.monodromyWeightFiltration Nℂ hNℂ w`.
2. **Griffiths horizontality and limiting mixed Hodge structures**: when `mhs` has weight
   filtration `monodromyWeightFiltration Nℚ hNℚ w` and `Nℂ` shifts `mhs.F p` into `mhs.F (p - 1)`,
   the single-step graded maps have bidegree `(-1, -1)`, the `r`-th iterate reflection maps induce
   bidegree-`(-r, -r)` Hodge equivalences and limiting Hodge-number symmetry, and the
   monodromy-primitive kernels carry canonical sub-Hodge structures.
3. **Rank-`2` Tate degeneration and non-admissible witness**: explicit mixed Hodge structure
   $\mathbb{Z}(0) \oplus \mathbb{Z}(-1)$ on $\mathbb{Z}^2$ / $\mathbb{Q}^2$ / $\mathbb{C}^2$ with
   $N(x, y) = (y, 0)$ at center $w = 1$, alongside the negative witness $M(N_{\mathbb{Q}}, 0)$
   failing admissibility at center $w = 1$.

## Main declarations

* `TauCeti.Hodge.rationalMapToComplex_pow`, `TauCeti.Hodge.isNilpotent_rationalMapToComplex`,
  `TauCeti.Hodge.gradedComplexEquiv_baseChange_monodromyGradedMap`,
  `TauCeti.Hodge.isMonodromyWeightFiltration_rationalToComplexSubmodule`,
  `TauCeti.Hodge.rationalToComplexSubmodule_monodromyWeightFiltration`.
* `TauCeti.Hodge.MixedHodgeStructure.isTypedMorphism_baseChange_filtrationGradedStepMap`,
  `TauCeti.Hodge.MixedHodgeStructure.isTypedMorphism_baseChange_monodromyGradedMap`,
  `TauCeti.Hodge.MixedHodgeStructure.isTypedMorphism_baseChange_monodromyPrimitiveMap`,
  `TauCeti.Hodge.MixedHodgeStructure.isSubstructure_ker_baseChange_monodromyPrimitiveMap`,
  `TauCeti.Hodge.MixedHodgeStructure.monodromyGradedComplexEquiv`,
  `TauCeti.Hodge.MixedHodgeStructure.monodromyPieceLinearEquiv`,
  `TauCeti.Hodge.MixedHodgeStructure.gradedHodgeStructure_hodgeNumber_eq`.
* `TauCeti.Hodge.tateDegenerationNℚ`, `TauCeti.Hodge.tateDegenerationMHS`,
  `TauCeti.Hodge.not_isMonodromyWeightFiltration_tateDegeneration_zero_at_one`,
  `TauCeti.Hodge.exists_not_isMonodromyWeightFiltration_ratProd`.
-/

public section

open scoped TensorProduct
universe u v w

namespace TauCeti.Hodge

/-! ### 3c–4c. Scalar extension (`ℚ → ℂ`), Griffiths horizontality, and limiting MHS -/

section BaseChangeAndGriffiths
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

private theorem baseChange_equiv_toLinearMap {U U' : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup U'] [Module ℚ U'] (e : U ≃ₗ[ℚ] U') :
    (LinearEquiv.baseChange ℚ ℂ U U' e).toLinearMap = e.toLinearMap.baseChange ℂ :=
  LinearMap.ext fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ ha hb => simp only [map_add, ha, hb]

section BaseChange
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)

/-- Complexifying a power of a rational endomorphism equals the power of its complexification. -/
@[simp] theorem rationalMapToComplex_pow (f : Vℚ →ₗ[ℚ] Vℚ) :
    ∀ r : ℕ, rationalMapToComplex hℚ hℂ hℚ hℂ (f ^ r) = (rationalMapToComplex hℚ hℂ hℚ hℂ f) ^ r
  | 0 => rationalMapToComplex_id hℚ hℂ
  | r + 1 => by
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ (f ^ r) f, rationalMapToComplex_pow f r]

/-- Complexifying a nilpotent rational endomorphism produces a nilpotent complex endomorphism. -/
theorem isNilpotent_rationalMapToComplex {Nℚ : Vℚ →ₗ[ℚ] Vℚ} (hNℚ : IsNilpotent Nℚ) :
    IsNilpotent (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) :=
  let ⟨d, hd⟩ := hNℚ
  ⟨d, by rw [← rationalMapToComplex_pow hℚ hℂ Nℚ d, hd, rationalMapToComplex_zero]⟩

/-- Scalar extension preserves `(-2)`-filteredness of a rational endomorphism. -/
theorem map_mem_rationalToComplexSubmodule {WQ : ℤ → Submodule ℚ Vℚ} {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ WQ k, Nℚ x ∈ WQ (k - 2)) (k : ℤ) {x : Vℂ}
    (hx : x ∈ rationalToComplexSubmodule hℚ hℂ (WQ k)) :
    rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ rationalToComplexSubmodule hℚ hℂ (WQ (k - 2)) :=
  map_rationalToComplexSubmodule_le hℚ hℂ hℚ hℂ Nℚ
    (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hN k u hu) ⟨x, hx, rfl⟩

private theorem pow_mem_rationalToComplexSubmodule {WQ : ℤ → Submodule ℚ Vℚ} {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ WQ k, Nℚ x ∈ WQ (k - 2)) (s : ℕ) {j j' : ℤ} (hj' : j' = j - 2 * (s : ℤ))
    {u : Vℂ} (hu : u ∈ rationalToComplexSubmodule hℚ hℂ (WQ j)) :
    ((rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) ^ s) u ∈ rationalToComplexSubmodule hℚ hℂ (WQ j') := by
  rw [← rationalMapToComplex_pow hℚ hℂ Nℚ s]
  exact map_rationalToComplexSubmodule_le hℚ hℂ hℚ hℂ (Nℚ ^ s)
    (Submodule.map_le_iff_le_comap.mpr fun v hv ↦
      hj' ▸ LinearMap.pow_apply_mem_filtration hN s j hv) ⟨u, hu, rfl⟩

private noncomputable def complexFiltrationPowMap (WQ : ℤ → Submodule ℚ Vℚ) (Nℚ : Vℚ →ₗ[ℚ] Vℚ)
    (hN : ∀ k : ℤ, ∀ x ∈ WQ k, Nℚ x ∈ WQ (k - 2)) (s : ℕ) {k k' : ℤ} (hk' : k' = k - 2 * (s : ℤ)) :
    weightGradedComplex (fun j ↦ rationalToComplexSubmodule hℚ hℂ (WQ j)) k →ₗ[ℂ]
      weightGradedComplex (fun j ↦ rationalToComplexSubmodule hℚ hℂ (WQ j)) k' :=
  Submodule.mapQ _ _ (((rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) ^ s).restrict
    fun u hu ↦ pow_mem_rationalToComplexSubmodule hℚ hℂ hN s hk' (u := u) hu)
    fun u hu ↦ pow_mem_rationalToComplexSubmodule hℚ hℂ hN s (j := k - 1) (j' := k' - 1)
      (by omega) (u := u.1) hu

private theorem gradedComplexEquiv_baseChange_pow_aux (WQ : ℤ → Submodule ℚ Vℚ) (hWQ : Monotone WQ)
    (Nℚ : Vℚ →ₗ[ℚ] Vℚ) (hN : ∀ k : ℤ, ∀ x ∈ WQ k, Nℚ x ∈ WQ (k - 2)) (s : ℕ) {k k' : ℤ}
    (hk' : k' = k - 2 * (s : ℤ)) (g : weightGradedRat WQ k →ₗ[ℚ] weightGradedRat WQ k')
    (hg : ∀ x : WQ k, g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(Nℚ ^ s) x.1, hk' ▸ LinearMap.pow_apply_mem_filtration hN s k x.2⟩)
    (t : ℂ ⊗[ℚ] weightGradedRat WQ k) :
    gradedComplexEquiv hℚ hℂ WQ hWQ k' (g.baseChange ℂ t) =
      complexFiltrationPowMap hℚ hℂ WQ Nℚ hN s hk' (gradedComplexEquiv hℚ hℂ WQ hWQ k t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z q =>
    induction q using Submodule.Quotient.induction_on with | _ x =>
      rw [LinearMap.baseChange_tmul, hg x, gradedComplexEquiv_tmul_mk, gradedComplexEquiv_tmul_mk]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      simp only [coe_rationalToComplexSubmoduleEquiv, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, ← rationalMapToComplex_pow hℚ hℂ Nℚ s,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul, LinearMap.restrict_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Naturality of `gradedComplexEquiv` for `LinearMap.monodromyGradedMap`. -/
theorem gradedComplexEquiv_baseChange_monodromyGradedMap (WQ : ℤ → Submodule ℚ Vℚ)
    (hWQ : Monotone WQ) (Nℚ : Vℚ →ₗ[ℚ] Vℚ) (hN : ∀ k : ℤ, ∀ x ∈ WQ k, Nℚ x ∈ WQ (k - 2))
    (w : ℤ) (r : ℕ) (t : ℂ ⊗[ℚ] weightGradedRat WQ (w + (r : ℤ))) :
    gradedComplexEquiv hℚ hℂ WQ hWQ (w - (r : ℤ))
        ((LinearMap.monodromyGradedMap WQ Nℚ hN w r).baseChange ℂ t) =
      LinearMap.monodromyGradedMap (fun j ↦ rationalToComplexSubmodule hℚ hℂ (WQ j))
          (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ)
          (fun j _ hx ↦ map_mem_rationalToComplexSubmodule hℚ hℂ hN j hx) w r
        (gradedComplexEquiv hℚ hℂ WQ hWQ (w + (r : ℤ)) t) := by
  rw [gradedComplexEquiv_baseChange_pow_aux hℚ hℂ WQ hWQ Nℚ hN r (by omega) _
    (LinearMap.monodromyGradedMap_mk WQ Nℚ hN w r) t]
  refine DFunLike.congr_fun (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_) _
  rw [LinearMap.monodromyGradedMap_mk]; rfl

/-- Complexifying a rational monodromy weight filtration yields a complex one for `Nℂ`. -/
theorem isMonodromyWeightFiltration_rationalToComplexSubmodule {Nℚ : Vℚ →ₗ[ℚ] Vℚ} {w : ℤ}
    {WQ : ℤ → Submodule ℚ Vℚ} (hW : LinearMap.IsMonodromyWeightFiltration Nℚ w WQ) :
    LinearMap.IsMonodromyWeightFiltration (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) w
      (fun k ↦ rationalToComplexSubmodule hℚ hℂ (WQ k)) := by
  refine ⟨fun _ _ hjk ↦ rationalToComplexSubmodule_mono hℚ hℂ (hW.monotone hjk),
    let ⟨b, hb⟩ := hW.exists_top; ⟨b, by rw [hb, rationalToComplexSubmodule_top]⟩,
    let ⟨a, ha⟩ := hW.exists_bot; ⟨a, by rw [ha, rationalToComplexSubmodule_bot]⟩,
    fun k _ hx ↦ map_mem_rationalToComplexSubmodule hℚ hℂ hW.map_mem k hx, fun r ↦ ?_⟩
  let e₁ := gradedComplexEquiv hℚ hℂ WQ hW.monotone (w + (r : ℤ))
  let e₂ := gradedComplexEquiv hℚ hℂ WQ hW.monotone (w - (r : ℤ))
  let eC := LinearEquiv.baseChange ℚ ℂ (weightGradedRat WQ (w + (r : ℤ)))
    (weightGradedRat WQ (w - (r : ℤ))) (hW.monodromyGradedEquiv r)
  have hfn : ⇑(LinearMap.monodromyGradedMap (fun j ↦ rationalToComplexSubmodule hℚ hℂ (WQ j))
      (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ)
      (fun j _ hx ↦ map_mem_rationalToComplexSubmodule hℚ hℂ hW.map_mem j hx) w r) =
      ⇑(e₁.symm.trans (eC.trans e₂)) := funext fun y ↦ by
    have heC : eC (e₁.symm y) =
        (LinearMap.monodromyGradedMap WQ Nℚ hW.map_mem w r).baseChange ℂ (e₁.symm y) := by
      have h1 := DFunLike.congr_fun (baseChange_equiv_toLinearMap (hW.monodromyGradedEquiv r))
        (e₁.symm y)
      rwa [LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv_toLinearMap] at h1
    have hy := gradedComplexEquiv_baseChange_monodromyGradedMap hℚ hℂ WQ hW.monotone Nℚ
      hW.map_mem w r (e₁.symm y)
    rw [e₁.apply_symm_apply] at hy; simp only [LinearEquiv.trans_apply, heC, e₂, hy]
  rw [hfn]; exact (e₁.symm.trans (eC.trans e₂)).bijective

/-- **Rational-to-complex scalar extension of Deligne's monodromy weight filtration**. -/
theorem rationalToComplexSubmodule_monodromyWeightFiltration {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hNℚ : IsNilpotent Nℚ) (hNℂ : IsNilpotent (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ)) (w k : ℤ) :
    rationalToComplexSubmodule hℚ hℂ (LinearMap.monodromyWeightFiltration Nℚ hNℚ w k) =
      LinearMap.monodromyWeightFiltration (rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) hNℂ w k :=
  congrFun ((isMonodromyWeightFiltration_rationalToComplexSubmodule hℚ hℂ
    (LinearMap.isMonodromyWeightFiltration_monodromyWeightFiltration Nℚ hNℚ
      w)).eq_monodromyWeightFiltration hNℂ) k
end BaseChange

private theorem pow_apply_mem_F_of_griffiths {F : ℤ → Submodule ℂ Vℂ} {Nℂ : Vℂ →ₗ[ℂ] Vℂ}
    (hGriff : ∀ p : ℤ, ∀ x ∈ F p, Nℂ x ∈ F (p - 1)) :
    ∀ (s : ℕ) (p : ℤ) {x : Vℂ}, x ∈ F p → (Nℂ ^ s) x ∈ F (p - (s : ℤ))
  | 0, _, _, hx => by simpa using hx
  | s + 1, p, _, hx => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      show p - ((s + 1 : ℕ) : ℤ) = p - (s : ℤ) - 1 by push_cast; ring]
    exact hGriff (p - (s : ℤ)) _ (pow_apply_mem_F_of_griffiths hGriff s p hx)

private theorem isTypedMorphism_baseChange_pow_aux {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} (mhs : MixedHodgeStructure hℚ hℂ) {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ mhs.WQ k, Nℚ x ∈ mhs.WQ (k - 2))
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (s : ℕ) {k k' : ℤ} (hk' : k' = k - 2 * (s : ℤ))
    (g : weightGradedRat mhs.WQ k →ₗ[ℚ] weightGradedRat mhs.WQ k')
    (hg : ∀ x : mhs.WQ k, g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(Nℚ ^ s) x.1, hk' ▸ LinearMap.pow_apply_mem_filtration hN s k x.2⟩) :
    HodgeStructureOn.IsTypedMorphism (-(s : ℤ)) (mhs.gradedHodgeStructure k)
      (mhs.gradedHodgeStructure k') (g.baseChange ℂ) where
  weight_eq := by omega
  commutes_conj t := by
    induction t using TensorProduct.inductionOn with
    | tmul z q =>
      simp only [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
        LinearMap.baseChange_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  map_F_le p := by
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, MixedHodgeStructure.gradedHodgeStructure_F, mem_gradedF_iff] at ht
    rw [MixedHodgeStructure.gradedHodgeStructure_F, mem_gradedF_iff]; obtain ⟨y, hyF, hyt⟩ := ht
    exact ⟨⟨((rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ) ^ s) y.1,
        pow_mem_rationalToComplexSubmodule hℚ hℂ hN s hk' y.2⟩,
      pow_apply_mem_F_of_griffiths hGriff s p hyF, by
        rw [gradedComplexEquiv_baseChange_pow_aux hℚ hℂ mhs.WQ mhs.WQ_monotone Nℚ hN s hk' g hg t,
          ← hyt]; rfl⟩

namespace MixedHodgeStructure
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} (mhs : MixedHodgeStructure hℚ hℂ)

/-- **Griffiths horizontality (single step)**: bidegree `(-1, -1)` on weight-graded pieces. -/
theorem isTypedMorphism_baseChange_filtrationGradedStepMap {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ mhs.WQ k, Nℚ x ∈ mhs.WQ (k - 2))
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (k : ℤ) :
    HodgeStructureOn.IsTypedMorphism (-1) (mhs.gradedHodgeStructure k)
      (mhs.gradedHodgeStructure (k - 2))
      ((LinearMap.filtrationGradedStepMap mhs.WQ Nℚ hN k).baseChange ℂ) :=
  isTypedMorphism_baseChange_pow_aux mhs hN hGriff 1 (by omega) _ fun x ↦ by
    rw [LinearMap.filtrationGradedStepMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- **Griffiths horizontality (`r`-th iterate)**: bidegree `(-r, -r)` on weight-graded pieces. -/
theorem isTypedMorphism_baseChange_monodromyGradedMap {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ mhs.WQ k, Nℚ x ∈ mhs.WQ (k - 2))
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (w : ℤ) (r : ℕ) :
    HodgeStructureOn.IsTypedMorphism (-(r : ℤ)) (mhs.gradedHodgeStructure (w + (r : ℤ)))
      (mhs.gradedHodgeStructure (w - (r : ℤ)))
      ((LinearMap.monodromyGradedMap mhs.WQ Nℚ hN w r).baseChange ℂ) :=
  isTypedMorphism_baseChange_pow_aux mhs hN hGriff r (by omega) _
    (LinearMap.monodromyGradedMap_mk mhs.WQ Nℚ hN w r)

/-- **Griffiths horizontality (primitive map)**: bidegree `(-(r + 1), -(r + 1))` on `gr^W`. -/
theorem isTypedMorphism_baseChange_monodromyPrimitiveMap {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ mhs.WQ k, Nℚ x ∈ mhs.WQ (k - 2))
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (w : ℤ) (r : ℕ) :
    HodgeStructureOn.IsTypedMorphism (-((r + 1 : ℕ) : ℤ))
      (mhs.gradedHodgeStructure (w + (r : ℤ))) (mhs.gradedHodgeStructure (w - (r : ℤ) - 2))
      ((LinearMap.monodromyPrimitiveMap mhs.WQ Nℚ hN w r).baseChange ℂ) :=
  isTypedMorphism_baseChange_pow_aux mhs hN hGriff (r + 1) (by push_cast; ring) _
    fun x ↦ LinearMap.monodromyPrimitiveMap_mk mhs.WQ Nℚ hN w r x

/-- **Monodromy-primitive sub-Hodge structure** on the kernel of `monodromyPrimitiveMap`. -/
theorem isSubstructure_ker_baseChange_monodromyPrimitiveMap {Nℚ : Vℚ →ₗ[ℚ] Vℚ}
    (hN : ∀ k : ℤ, ∀ x ∈ mhs.WQ k, Nℚ x ∈ mhs.WQ (k - 2))
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (w : ℤ) (r : ℕ) :
    (mhs.gradedHodgeStructure (w + (r : ℤ))).IsSubstructure
      (LinearMap.ker ((LinearMap.monodromyPrimitiveMap mhs.WQ Nℚ hN w r).baseChange ℂ)) :=
  (mhs.isTypedMorphism_baseChange_monodromyPrimitiveMap hN hGriff w r).isSubstructure_ker

section MonodromyEquiv
variable {Nℚ : Vℚ →ₗ[ℚ] Vℚ} {w : ℤ} (hW : LinearMap.IsMonodromyWeightFiltration Nℚ w mhs.WQ)

/-- Complexified `r`-th iterate `ℂ`-linear equivalence on weight-graded pieces. -/
noncomputable def monodromyGradedComplexEquiv (r : ℕ) :
    (ℂ ⊗[ℚ] weightGradedRat mhs.WQ (w + (r : ℤ))) ≃ₗ[ℂ]
      (ℂ ⊗[ℚ] weightGradedRat mhs.WQ (w - (r : ℤ))) :=
  LinearEquiv.baseChange ℚ ℂ (weightGradedRat mhs.WQ (w + (r : ℤ)))
    (weightGradedRat mhs.WQ (w - (r : ℤ))) (hW.monodromyGradedEquiv r)

theorem monodromyGradedComplexEquiv_def (r : ℕ) :
    mhs.monodromyGradedComplexEquiv hW r =
      LinearEquiv.baseChange ℚ ℂ (weightGradedRat mhs.WQ (w + (r : ℤ)))
        (weightGradedRat mhs.WQ (w - (r : ℤ))) (hW.monodromyGradedEquiv r) := (rfl)

@[simp, grind =] theorem monodromyGradedComplexEquiv_toLinearMap (r : ℕ) :
    (mhs.monodromyGradedComplexEquiv hW r).toLinearMap =
      (LinearMap.monodromyGradedMap mhs.WQ Nℚ hW.map_mem w r).baseChange ℂ := by
  rw [monodromyGradedComplexEquiv_def, baseChange_equiv_toLinearMap,
    LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv_toLinearMap]

@[simp, grind =] theorem monodromyGradedComplexEquiv_tmul (r : ℕ) (z : ℂ)
    (q : weightGradedRat mhs.WQ (w + (r : ℤ))) :
    mhs.monodromyGradedComplexEquiv hW r (z ⊗ₜ[ℚ] q) =
      z ⊗ₜ[ℚ] LinearMap.monodromyGradedMap mhs.WQ Nℚ hW.map_mem w r q := by
  rw [← LinearEquiv.coe_toLinearMap, monodromyGradedComplexEquiv_toLinearMap,
    LinearMap.baseChange_tmul]

/-- **Limiting graded Hodge equivalence**: `monodromyGradedComplexEquiv` has bidegree `(-r, -r)`. -/
theorem isTypedMorphism_monodromyGradedComplexEquiv
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (r : ℕ) :
    HodgeStructureOn.IsTypedMorphism (-(r : ℤ)) (mhs.gradedHodgeStructure (w + (r : ℤ)))
      (mhs.gradedHodgeStructure (w - (r : ℤ)))
      (mhs.monodromyGradedComplexEquiv hW r).toLinearMap := by
  rw [monodromyGradedComplexEquiv_toLinearMap]
  exact mhs.isTypedMorphism_baseChange_monodromyGradedMap hW.map_mem hGriff w r

/-- **Limiting Hodge-component equivalence** between `piece p` and `piece (p - r)`. -/
noncomputable def monodromyPieceLinearEquiv
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (r : ℕ) (p : ℤ) :
    (mhs.gradedHodgeStructure (w + (r : ℤ))).piece p ≃ₗ[ℂ]
      (mhs.gradedHodgeStructure (w - (r : ℤ))).piece (p - (r : ℤ)) :=
  (mhs.isTypedMorphism_monodromyGradedComplexEquiv hW hGriff r).pieceLinearEquiv p

theorem monodromyPieceLinearEquiv_def
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (r : ℕ) (p : ℤ) :
    mhs.monodromyPieceLinearEquiv hW hGriff r p =
      (mhs.isTypedMorphism_monodromyGradedComplexEquiv hW hGriff r).pieceLinearEquiv p := (rfl)

@[simp, grind =] theorem coe_monodromyPieceLinearEquiv_apply
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (r : ℕ) (p : ℤ) (x : (mhs.gradedHodgeStructure (w + (r : ℤ))).piece p) :
    (mhs.monodromyPieceLinearEquiv hW hGriff r p x :
      ℂ ⊗[ℚ] weightGradedRat mhs.WQ (w - (r : ℤ))) = mhs.monodromyGradedComplexEquiv hW r x := by
  rw [monodromyPieceLinearEquiv_def, HodgeStructureOn.IsTypedMorphism.coe_pieceLinearEquiv_apply]
end MonodromyEquiv

/-- **Limiting Hodge-number symmetry** across weight reflection `w + r ↔ w - r`. -/
theorem gradedHodgeStructure_hodgeNumber_eq {Nℚ : Vℚ →ₗ[ℚ] Vℚ} (hNℚ : IsNilpotent Nℚ) {w : ℤ}
    (hWQ : mhs.WQ = LinearMap.monodromyWeightFiltration Nℚ hNℚ w)
    (hGriff : ∀ p : ℤ, ∀ x ∈ mhs.F p, rationalMapToComplex hℚ hℂ hℚ hℂ Nℚ x ∈ mhs.F (p - 1))
    (r : ℕ) (p : ℤ) :
    (mhs.gradedHodgeStructure (w + (r : ℤ))).hodgeNumber p =
      (mhs.gradedHodgeStructure (w - (r : ℤ))).hodgeNumber (p - (r : ℤ)) :=
  (mhs.isTypedMorphism_monodromyGradedComplexEquiv
    (hWQ ▸ LinearMap.isMonodromyWeightFiltration_monodromyWeightFiltration Nℚ hNℚ w)
    hGriff r).hodgeNumber_eq p
end MixedHodgeStructure
end BaseChangeAndGriffiths

/-! ### 4d. Concrete nontrivial rank-`2` Tate degeneration and negative witnesses -/

section Witnesses

/-- Canonical `ℚ`-base-change witness on the rank-`2` lattice `ℤ × ℤ → ℚ × ℚ`. -/
abbrev tatePairRatBaseChange :
    IsBaseChange ℚ ((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)) :=
  IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
    (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ)

/-- Canonical `ℂ`-base-change witness on the rank-`2` lattice `ℤ × ℤ → ℂ × ℂ`. -/
abbrev tatePairComplexBaseChange :
    IsBaseChange ℂ (tateLatticeMap.prodMap tateLatticeMap) :=
  IsBaseChange.prodMap tateLatticeMap tateLatticeMap
    isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap

/-- Nonzero nilpotent monodromy endomorphism `(x, y) ↦ (y, 0)` on `ℚ × ℚ`. -/
def tateDegenerationNℚ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

theorem tateDegenerationNℚ_def :
    tateDegenerationNℚ = (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ) := (rfl)

@[simp, grind =] theorem tateDegenerationNℚ_apply (x : ℚ × ℚ) :
    tateDegenerationNℚ x = (x.2, 0) := (rfl)

/-- The rational monodromy endomorphism `tateDegenerationNℚ` on `ℚ × ℚ` is nonzero. -/
theorem tateDegenerationNℚ_ne_zero : tateDegenerationNℚ ≠ 0 := fun h ↦ by
  have h01 := congrArg Prod.fst (DFunLike.congr_fun h (0, 1)); norm_num at h01

/-- The monodromy endomorphism `tateDegenerationNℚ` has square zero. -/
@[simp] theorem tateDegenerationNℚ_sq_eq_zero : tateDegenerationNℚ ^ 2 = 0 :=
  LinearMap.ext fun _ ↦ by simp [sq]

/-- The monodromy endomorphism `tateDegenerationNℚ` is nilpotent. -/
theorem isNilpotent_tateDegenerationNℚ : IsNilpotent tateDegenerationNℚ :=
  ⟨2, tateDegenerationNℚ_sq_eq_zero⟩

/-- The range of `tateDegenerationNℚ` is the first-factor line `ℚ × 0`. -/
theorem range_tateDegenerationNℚ :
    LinearMap.range tateDegenerationNℚ = (⊤ : Submodule ℚ ℚ).prod ⊥ := by
  ext ⟨x, y⟩; simp only [LinearMap.mem_range, tateDegenerationNℚ_apply, Prod.mk.injEq,
    Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(0, x), rfl, hy.symm⟩⟩

/-- The kernel of `tateDegenerationNℚ` is the first-factor line `ℚ × 0`. -/
theorem ker_tateDegenerationNℚ :
    LinearMap.ker tateDegenerationNℚ = (⊤ : Submodule ℚ ℚ).prod ⊥ := by
  ext ⟨x, y⟩; simp [LinearMap.mem_ker, Prod.ext_iff]

/-- **Rank-`2` Tate degeneration mixed Hodge structure** $\mathbb{Z}(0) \oplus \mathbb{Z}(-1)$. -/
noncomputable def tateDegenerationMHS :
    MixedHodgeStructure tatePairRatBaseChange tatePairComplexBaseChange :=
  (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
    (tate 0)).prod (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ)
      isBaseChange_tateLatticeMap (tate (-1)))

theorem tateDegenerationMHS_def :
    tateDegenerationMHS =
      (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate 0)).prod (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap (tate (-1))) := (rfl)

/-- Explicit 3-region formula for `tateDegenerationMHS.WQ`. -/
theorem tateDegenerationMHS_WQ (k : ℤ) :
    tateDegenerationMHS.WQ k =
      if k ≤ -1 then ⊥ else if k ≤ 1 then (⊤ : Submodule ℚ ℚ).prod ⊥ else ⊤ := by
  rw [tateDegenerationMHS_def, MixedHodgeStructure.prod_WQ, MixedHodgeStructure.ofPure_WQ,
    MixedHodgeStructure.ofPure_WQ]; split_ifs with hk1 hk2
  · rw [concentratedWeightFiltration_of_lt (by omega),
      concentratedWeightFiltration_of_lt (by omega), Submodule.prod_bot]
  · rw [concentratedWeightFiltration_of_le (by omega),
      concentratedWeightFiltration_of_lt (by omega)]
  · rw [concentratedWeightFiltration_of_le (by omega),
      concentratedWeightFiltration_of_le (by omega), Submodule.prod_top]

/-- Explicit 3-region formula for `tateDegenerationMHS.F`. -/
theorem tateDegenerationMHS_F (p : ℤ) :
    tateDegenerationMHS.F p =
      if p ≤ 0 then ⊤ else if p = 1 then (⊥ : Submodule ℂ ℂ).prod ⊤ else ⊥ := by
  rw [tateDegenerationMHS_def, MixedHodgeStructure.prod_F, MixedHodgeStructure.ofPure_F,
    MixedHodgeStructure.ofPure_F, tate_F, tate_F]
  split_ifs <;> first | rfl | omega | simp [Submodule.prod_top, Submodule.prod_bot]

/-- `tateDegenerationMHS.WQ` equals Deligne's monodromy weight filtration at center `w = 1`. -/
theorem tateDegenerationMHS_WQ_eq_monodromyWeightFiltration :
    tateDegenerationMHS.WQ =
      LinearMap.monodromyWeightFiltration tateDegenerationNℚ isNilpotent_tateDegenerationNℚ 1 := by
  funext k; rw [tateDegenerationMHS_WQ, LinearMap.monodromyWeightFiltration_of_sq_eq_zero
    isNilpotent_tateDegenerationNℚ tateDegenerationNℚ_sq_eq_zero 1 k, range_tateDegenerationNℚ,
    ker_tateDegenerationNℚ]; split_ifs <;> first | rfl | omega

@[simp] theorem rationalMapToComplex_tateDegenerationNℚ_apply (z : ℂ × ℂ) :
    rationalMapToComplex tatePairRatBaseChange tatePairComplexBaseChange
      tatePairRatBaseChange tatePairComplexBaseChange tateDegenerationNℚ z = (z.2, 0) := by
  rw [tateDegenerationNℚ_def, rationalMapToComplex_comp tatePairRatBaseChange
    tatePairComplexBaseChange (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
    tatePairRatBaseChange tatePairComplexBaseChange,
    rationalMapToComplex_inl (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap,
    rationalMapToComplex_snd (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap]; rfl

/-- `tateDegenerationMHS` satisfies Griffiths's `(-1)` horizontality for `tateDegenerationNℚ`. -/
theorem tateDegenerationMHS_griffiths (p : ℤ) {z : ℂ × ℂ} (hz : z ∈ tateDegenerationMHS.F p) :
    rationalMapToComplex tatePairRatBaseChange tatePairComplexBaseChange
      tatePairRatBaseChange tatePairComplexBaseChange tateDegenerationNℚ z ∈
      tateDegenerationMHS.F (p - 1) := by
  rw [rationalMapToComplex_tateDegenerationNℚ_apply]
  by_cases hp1 : p ≤ 1
  · rw [tateDegenerationMHS_F]; split_ifs <;> first | exact Submodule.mem_top | omega
  · rw [tateDegenerationMHS_F] at hz; split_ifs at hz <;> try omega
    rw [Submodule.mem_bot] at hz; subst hz; exact Submodule.zero_mem _

/-- Sharpness of Griffiths's `(-1)`-shift: `(0, 1) ∈ F 1`, whereas `Nℂ (0, 1) ∉ F 1`. -/
theorem tateDegenerationMHS_not_mem_F_one :
    ((0 : ℂ), (1 : ℂ)) ∈ tateDegenerationMHS.F 1 ∧
      rationalMapToComplex tatePairRatBaseChange tatePairComplexBaseChange
        tatePairRatBaseChange tatePairComplexBaseChange tateDegenerationNℚ (0, 1) ∉
        tateDegenerationMHS.F 1 := by
  rw [rationalMapToComplex_tateDegenerationNℚ_apply, tateDegenerationMHS_F 1]; simp

/-- Explicit 3-region formula for the unshifted monodromy filtration $M(N_{\mathbb{Q}}, 0)$. -/
theorem monodromyWeightFiltration_tateDegenerationNℚ_zero (k : ℤ) :
    LinearMap.monodromyWeightFiltration tateDegenerationNℚ isNilpotent_tateDegenerationNℚ 0 k =
      if k ≤ -2 then ⊥ else if k ≤ 0 then (⊤ : Submodule ℚ ℚ).prod ⊥ else ⊤ := by
  rw [LinearMap.monodromyWeightFiltration_of_sq_eq_zero isNilpotent_tateDegenerationNℚ
    tateDegenerationNℚ_sq_eq_zero 0 k, range_tateDegenerationNℚ, ker_tateDegenerationNℚ]
  split_ifs <;> first | rfl | omega

/-- The weight-`1` rational graded piece $\mathrm{gr}^W_1 V_{\mathbb{Q}}$ of `tateDegenerationMHS`
vanishes (`Subsingleton`). -/
instance instSubsingletonWeightGradedRatTateDegenerationOne :
    Subsingleton (weightGradedRat tateDegenerationMHS.WQ 1) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
  rw [tateDegenerationMHS_WQ 1, tateDegenerationMHS_WQ (1 - 1)]; simp

/-- The weight-`1` complexified graded piece $\mathrm{gr}^W_1$ of `tateDegenerationMHS` vanishes. -/
instance instSubsingletonComplexWeightGradedTateDegenerationOne :
    Subsingleton (ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 1) :=
  ⟨fun x y ↦ by
    have h0 : ∀ t : ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 1, t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul z q => rw [Subsingleton.elim q 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact (h0 x).trans (h0 y).symm⟩

/-- Rational `ℚ`-linear equivalence $\mathrm{gr}^W_0 V_{\mathbb{Q}} \simeq_{\mathbb{Q}} \mathbb{Q}$
for `tateDegenerationMHS`. -/
noncomputable def tateDegenerationGradedRatZeroEquiv :
    weightGradedRat tateDegenerationMHS.WQ 0 ≃ₗ[ℚ] ℚ where
  toLinearMap := Submodule.liftQ _ ((LinearMap.fst ℚ ℚ ℚ) ∘ₗ (tateDegenerationMHS.WQ 0).subtype)
    fun x hx ↦ by
      change x.1 ∈ tateDegenerationMHS.WQ (-1) at hx
      rw [tateDegenerationMHS_WQ (-1), ite_eq_left le_rfl, Submodule.mem_bot] at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, hx]; rfl
  invFun q := Submodule.Quotient.mk ⟨(q, 0), by rw [tateDegenerationMHS_WQ]; simp⟩
  left_inv q := Submodule.Quotient.induction_on _ q fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    have hy0 : y = 0 := by rw [tateDegenerationMHS_WQ] at hxy; simpa using hxy
    apply (Submodule.Quotient.eq _).mpr
    change ((x, (0 : ℚ)) - (x, y) : ℚ × ℚ) ∈ tateDegenerationMHS.WQ (-1)
    rw [tateDegenerationMHS_WQ (-1), ite_eq_left le_rfl]; simp [hy0]
  right_inv _ := rfl

theorem tateDegenerationGradedRatZeroEquiv_def :
    tateDegenerationGradedRatZeroEquiv.toLinearMap =
      Submodule.liftQ _ ((LinearMap.fst ℚ ℚ ℚ) ∘ₗ (tateDegenerationMHS.WQ 0).subtype)
        (by
          intro x hx
          change x.1 ∈ tateDegenerationMHS.WQ (-1) at hx
          rw [tateDegenerationMHS_WQ (-1), ite_eq_left le_rfl, Submodule.mem_bot] at hx
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, hx]; rfl) := by
  ext ⟨_⟩; rw [tateDegenerationGradedRatZeroEquiv]

@[simp, grind =] theorem tateDegenerationGradedRatZeroEquiv_mk (x : tateDegenerationMHS.WQ 0) :
    tateDegenerationGradedRatZeroEquiv (Submodule.Quotient.mk x) = x.1.1 := by
  rw [tateDegenerationGradedRatZeroEquiv]; rfl

@[simp, grind =] theorem tateDegenerationGradedRatZeroEquiv_symm_apply (q : ℚ) :
    tateDegenerationGradedRatZeroEquiv.symm q =
      Submodule.Quotient.mk ⟨(q, 0), by rw [tateDegenerationMHS_WQ]; simp⟩ := by
  apply tateDegenerationGradedRatZeroEquiv.injective; simp

/-- Complexified `ℂ`-linear equivalence $\mathbb{C} \otimes_{\mathbb{Q}} \mathrm{gr}^W_0
V_{\mathbb{Q}} \simeq_{\mathbb{C}} \mathbb{C}$ for `tateDegenerationMHS`. -/
noncomputable def tateDegenerationGradedZeroComplexEquiv :
    (ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 0) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.baseChange ℚ ℂ _ _ tateDegenerationGradedRatZeroEquiv).trans
    (rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap)

theorem tateDegenerationGradedZeroComplexEquiv_def :
    tateDegenerationGradedZeroComplexEquiv =
      (LinearEquiv.baseChange ℚ ℂ _ _ tateDegenerationGradedRatZeroEquiv).trans
        (rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap) :=
  by rw [tateDegenerationGradedZeroComplexEquiv]

private theorem rationalToComplexLinearEquiv_one_tmul_rat (r : ℚ) :
    rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (1 ⊗ₜ[ℚ] r) = (r : ℂ) := by
  have heq : rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ)
      isBaseChange_tateLatticeMap (1 ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
    simpa using rationalToComplexLinearEquiv_one_tmul_ι (IsBaseChange.linearMap ℤ ℚ)
      isBaseChange_tateLatticeMap (1 : ℤ)
  have hten : (1 : ℂ) ⊗ₜ[ℚ] r = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) := by
    calc (1 : ℂ) ⊗ₜ[ℚ] r = (1 : ℂ) ⊗ₜ[ℚ] (r • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
      _ = (r • (1 : ℂ)) ⊗ₜ[ℚ] (1 : ℚ) := (TensorProduct.smul_tmul r (1 : ℂ) (1 : ℚ)).symm
      _ = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) := by
        rw [Algebra.smul_def, mul_one, eq_ratCast, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hten, map_smul, heq, smul_eq_mul, mul_one]

@[simp, grind =] theorem tateDegenerationGradedZeroComplexEquiv_tmul
    (z : ℂ) (q : weightGradedRat tateDegenerationMHS.WQ 0) :
    tateDegenerationGradedZeroComplexEquiv (z ⊗ₜ[ℚ] q) =
      z * (tateDegenerationGradedRatZeroEquiv q : ℂ) := by
  have hz : z ⊗ₜ[ℚ] tateDegenerationGradedRatZeroEquiv q =
      z • ((1 : ℂ) ⊗ₜ[ℚ] tateDegenerationGradedRatZeroEquiv q) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [tateDegenerationGradedZeroComplexEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, hz, map_smul, rationalToComplexLinearEquiv_one_tmul_rat,
    smul_eq_mul]

@[simp, grind =] theorem tateDegenerationGradedZeroComplexEquiv_symm_apply (z : ℂ) :
    tateDegenerationGradedZeroComplexEquiv.symm z =
      z ⊗ₜ[ℚ] tateDegenerationGradedRatZeroEquiv.symm 1 := by
  apply tateDegenerationGradedZeroComplexEquiv.injective; simp

/-- `tateDegenerationGradedZeroComplexEquiv` intertwines the canonical lattice conjugations. -/
theorem tateDegenerationGradedZeroComplexEquiv_conj
    (t : ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 0) :
    tateDegenerationGradedZeroComplexEquiv
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ _)).toEquiv t) =
      (latticeConjugation isBaseChange_tateLatticeMap).toEquiv
        (tateDegenerationGradedZeroComplexEquiv t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z q =>
    simp only [tateDegenerationGradedZeroComplexEquiv, LinearEquiv.trans_apply,
      latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul, LinearEquiv.baseChange_tmul,
      latticeConj_rationalToComplexLinearEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Weight-`0` graded identification**: `tateDegenerationMHS.gradedHodgeStructure 0` pulls back
`tate 0` ($\mathbb{Z}(0)$) along `tateDegenerationGradedZeroComplexEquiv`. -/
theorem tateDegenerationMHS_gradedHodgeStructure_zero_eq_comap :
    tateDegenerationMHS.gradedHodgeStructure 0 =
      (tate 0).comap tateDegenerationGradedZeroComplexEquiv
        tateDegenerationGradedZeroComplexEquiv_conj := by
  ext p t
  rw [MixedHodgeStructure.gradedHodgeStructure_F, HodgeStructureOn.comap_F, tate_F, neg_zero]
  by_cases hp : p ≤ 0
  · rw [ite_eq_left hp, Submodule.comap_top, gradedF_of_eq_top _ _ _ _ _
      (by rw [tateDegenerationMHS_F, ite_eq_left hp])]
  · rw [ite_eq_right hp, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr
      tateDegenerationGradedZeroComplexEquiv.injective]
    by_cases hp1 : p = 1
    · subst p
      refine ⟨fun ht ↦ ?_, fun ht ↦ (Submodule.mem_bot ℂ).mp ht ▸ Submodule.zero_mem _⟩
      rw [mem_gradedF_iff] at ht; obtain ⟨y, hyF, hyt⟩ := ht
      have hy0 : (y : ℂ × ℂ) = 0 := by
        have hW0 : y.1 ∈ rationalToComplexSubmodule tatePairRatBaseChange tatePairComplexBaseChange
            ((⊤ : Submodule ℚ ℚ).prod ⊥) := by simpa [tateDegenerationMHS_WQ] using y.2
        have h2 : (y : ℂ × ℂ).2 = 0 := by
          have hsnd := map_rationalToComplexSubmodule_le tatePairRatBaseChange
            tatePairComplexBaseChange (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
            (LinearMap.snd ℚ ℚ ℚ) (by rintro _ ⟨⟨_, b⟩, ⟨-, hb⟩, rfl⟩; exact hb) ⟨y.1, hW0, rfl⟩
          rw [rationalToComplexSubmodule_bot, rationalMapToComplex_snd (IsBaseChange.linearMap ℤ ℚ)
            isBaseChange_tateLatticeMap (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap]
            at hsnd
          exact (Submodule.mem_bot ℂ).mp hsnd
        have h1 : (y : ℂ × ℂ).1 = 0 := by
          rw [tateDegenerationMHS_F 1] at hyF; exact hyF.1
        ext <;> [exact h1; exact h2]
      have hy_sub : y = 0 := Subtype.ext hy0
      rw [hy_sub, Submodule.Quotient.mk_zero] at hyt
      exact (Submodule.mem_bot ℂ).mpr ((gradedComplexEquiv _ _ _ _ 0).injective
        (hyt.symm.trans (map_zero _).symm))
    · rw [gradedF_of_eq_bot _ _ _ _ _
        (by rw [tateDegenerationMHS_F, ite_eq_right hp, ite_eq_right hp1])]

/-- Rational `ℚ`-linear equivalence $\mathrm{gr}^W_2 V_{\mathbb{Q}} \simeq_{\mathbb{Q}} \mathbb{Q}$
for `tateDegenerationMHS`. -/
noncomputable def tateDegenerationGradedRatTwoEquiv :
    weightGradedRat tateDegenerationMHS.WQ 2 ≃ₗ[ℚ] ℚ where
  toLinearMap := Submodule.liftQ _ ((LinearMap.snd ℚ ℚ ℚ) ∘ₗ (tateDegenerationMHS.WQ 2).subtype)
    fun x hx ↦ by
      change x.1 ∈ tateDegenerationMHS.WQ 1 at hx
      have hy0 : x.1.2 = 0 := by rw [tateDegenerationMHS_WQ 1] at hx; simpa using hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply, hy0]
  invFun q := Submodule.Quotient.mk ⟨(0, q), by rw [tateDegenerationMHS_WQ]; simp⟩
  left_inv q := Submodule.Quotient.induction_on _ q fun ⟨⟨x, y⟩, _⟩ ↦ by
    apply (Submodule.Quotient.eq _).mpr
    change (((0 : ℚ), y) - (x, y) : ℚ × ℚ) ∈ tateDegenerationMHS.WQ 1
    rw [tateDegenerationMHS_WQ 1]; simp
  right_inv _ := rfl

theorem tateDegenerationGradedRatTwoEquiv_def :
    tateDegenerationGradedRatTwoEquiv.toLinearMap =
      Submodule.liftQ _ ((LinearMap.snd ℚ ℚ ℚ) ∘ₗ (tateDegenerationMHS.WQ 2).subtype)
        (by
          intro x hx
          change x.1 ∈ tateDegenerationMHS.WQ 1 at hx
          have hy0 : x.1.2 = 0 := by rw [tateDegenerationMHS_WQ 1] at hx; simpa using hx
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply,
            hy0]) := by
  ext ⟨_⟩; rw [tateDegenerationGradedRatTwoEquiv]

@[simp, grind =] theorem tateDegenerationGradedRatTwoEquiv_mk (x : tateDegenerationMHS.WQ 2) :
    tateDegenerationGradedRatTwoEquiv (Submodule.Quotient.mk x) = x.1.2 := by
  rw [tateDegenerationGradedRatTwoEquiv]; rfl

@[simp, grind =] theorem tateDegenerationGradedRatTwoEquiv_symm_apply (q : ℚ) :
    tateDegenerationGradedRatTwoEquiv.symm q =
      Submodule.Quotient.mk ⟨(0, q), by rw [tateDegenerationMHS_WQ]; simp⟩ := by
  apply tateDegenerationGradedRatTwoEquiv.injective; simp

/-- Complexified `ℂ`-linear equivalence $\mathbb{C} \otimes_{\mathbb{Q}} \mathrm{gr}^W_2
V_{\mathbb{Q}} \simeq_{\mathbb{C}} \mathbb{C}$ for `tateDegenerationMHS`. -/
noncomputable def tateDegenerationGradedTwoComplexEquiv :
    (ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 2) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.baseChange ℚ ℂ _ _ tateDegenerationGradedRatTwoEquiv).trans
    (rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap)

theorem tateDegenerationGradedTwoComplexEquiv_def :
    tateDegenerationGradedTwoComplexEquiv =
      (LinearEquiv.baseChange ℚ ℂ _ _ tateDegenerationGradedRatTwoEquiv).trans
        (rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap) :=
  by rw [tateDegenerationGradedTwoComplexEquiv]

@[simp, grind =] theorem tateDegenerationGradedTwoComplexEquiv_tmul
    (z : ℂ) (q : weightGradedRat tateDegenerationMHS.WQ 2) :
    tateDegenerationGradedTwoComplexEquiv (z ⊗ₜ[ℚ] q) =
      z * (tateDegenerationGradedRatTwoEquiv q : ℂ) := by
  have hz : z ⊗ₜ[ℚ] tateDegenerationGradedRatTwoEquiv q =
      z • ((1 : ℂ) ⊗ₜ[ℚ] tateDegenerationGradedRatTwoEquiv q) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [tateDegenerationGradedTwoComplexEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, hz, map_smul, rationalToComplexLinearEquiv_one_tmul_rat,
    smul_eq_mul]

@[simp, grind =] theorem tateDegenerationGradedTwoComplexEquiv_symm_apply (z : ℂ) :
    tateDegenerationGradedTwoComplexEquiv.symm z =
      z ⊗ₜ[ℚ] tateDegenerationGradedRatTwoEquiv.symm 1 := by
  apply tateDegenerationGradedTwoComplexEquiv.injective; simp

/-- `tateDegenerationGradedTwoComplexEquiv` intertwines the canonical lattice conjugations. -/
theorem tateDegenerationGradedTwoComplexEquiv_conj
    (t : ℂ ⊗[ℚ] weightGradedRat tateDegenerationMHS.WQ 2) :
    tateDegenerationGradedTwoComplexEquiv
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ _)).toEquiv t) =
      (latticeConjugation isBaseChange_tateLatticeMap).toEquiv
        (tateDegenerationGradedTwoComplexEquiv t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z q =>
    simp only [tateDegenerationGradedTwoComplexEquiv, LinearEquiv.trans_apply,
      latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul, LinearEquiv.baseChange_tmul,
      latticeConj_rationalToComplexLinearEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Weight-`2` graded filtration identification**: `tateDegenerationGradedTwoComplexEquiv` pulls
back `(tate (-1)).F` to `(tateDegenerationMHS.gradedHodgeStructure 2).F`. -/
theorem tateDegenerationMHS_gradedHodgeStructure_two_F (p : ℤ) :
    (tateDegenerationMHS.gradedHodgeStructure 2).F p =
      ((tate (-1)).F p).comap tateDegenerationGradedTwoComplexEquiv.toLinearMap := by
  ext t
  rw [MixedHodgeStructure.gradedHodgeStructure_F, tate_F, neg_neg]
  by_cases hp : p ≤ 1
  · rw [ite_eq_left hp, Submodule.comap_top]
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    rw [mem_gradedF_iff]
    generalize gradedComplexEquiv tatePairRatBaseChange tatePairComplexBaseChange
      tateDegenerationMHS.WQ tateDegenerationMHS.WQ_monotone 2 t = u
    refine Submodule.Quotient.induction_on _ u fun ⟨⟨z₁, z₂⟩, hz⟩ ↦ ?_
    have htop2 : rationalToComplexSubmodule tatePairRatBaseChange tatePairComplexBaseChange
        (tateDegenerationMHS.WQ 2) = ⊤ := by
      rw [tateDegenerationMHS_WQ 2]; simp [rationalToComplexSubmodule_top]
    refine ⟨⟨(0, z₂), htop2 ▸ Submodule.mem_top⟩,
      tateDegenerationMHS.F_antitone hp (by rw [tateDegenerationMHS_F 1]; simp), ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    change ((0 : ℂ), z₂) - (z₁, z₂) ∈ rationalToComplexSubmodule
      tatePairRatBaseChange tatePairComplexBaseChange (tateDegenerationMHS.WQ (2 - 1))
    have hmemQ : ((-1 : ℚ), (0 : ℚ)) ∈ tateDegenerationMHS.WQ (2 - 1) := by
      rw [tateDegenerationMHS_WQ]; simp
    have hinl : ((-z₁, (0 : ℂ)) : ℂ × ℂ) = z₁ •
        rationalToComplexLinearEquiv tatePairRatBaseChange tatePairComplexBaseChange
          (1 ⊗ₜ[ℚ] ((-1 : ℚ), (0 : ℚ))) := by
      have h1 := rationalToComplexLinearEquiv_one_tmul_ι tatePairRatBaseChange
        tatePairComplexBaseChange ((-1 : ℤ), (0 : ℤ))
      have hq : ((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)) ((-1 : ℤ), (0 : ℤ)) =
          ((-1 : ℚ), (0 : ℚ)) := by ext <;> simp
      rw [hq] at h1; rw [h1]; ext <;> simp
    have hdiff : ((0 : ℂ), z₂) - (z₁, z₂) = (-z₁, 0) := by ext <;> simp
    rw [hdiff, hinl]
    exact Submodule.smul_mem _ z₁ (rationalToComplexLinearEquiv_one_tmul_mem
      tatePairRatBaseChange tatePairComplexBaseChange hmemQ)
  · rw [ite_eq_right hp, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr
      tateDegenerationGradedTwoComplexEquiv.injective,
      gradedF_of_eq_bot _ _ _ _ _
        (by rw [tateDegenerationMHS_F]; split_ifs <;> [omega; omega; rfl])]

/-- **Weight-`2` graded Hodge equivalence**: `tateDegenerationGradedTwoComplexEquiv` is an
equal-weight (`(0, 0)`) pure Hodge isomorphism from `gr^W_2` onto `tate (-1)` ($\mathbb{Z}(-1)$). -/
theorem isTypedMorphism_tateDegenerationGradedTwoComplexEquiv :
    HodgeStructureOn.IsTypedMorphism 0 (tateDegenerationMHS.gradedHodgeStructure 2) (tate (-1))
      tateDegenerationGradedTwoComplexEquiv.toLinearMap := by
  refine ⟨by ring, tateDegenerationGradedTwoComplexEquiv_conj, fun p ↦ ?_⟩
  rw [add_zero, tateDegenerationMHS_gradedHodgeStructure_two_F p]
  exact Submodule.map_comap_le _ _

/-- **Negative witness on `ℚ × ℚ`**: $M(N, 0)$ fails `IsMonodromyWeightFiltration` at `w = 1`. -/
theorem not_isMonodromyWeightFiltration_tateDegeneration_zero_at_one :
    ¬ LinearMap.IsMonodromyWeightFiltration tateDegenerationNℚ 1
      (LinearMap.monodromyWeightFiltration tateDegenerationNℚ
        isNilpotent_tateDegenerationNℚ 0) := by
  intro hbad
  have heq := congrFun (hbad.eq_monodromyWeightFiltration isNilpotent_tateDegenerationNℚ) 1
  rw [LinearMap.monodromyWeightFiltration_of_sq_eq_zero isNilpotent_tateDegenerationNℚ
    tateDegenerationNℚ_sq_eq_zero 0 1, LinearMap.monodromyWeightFiltration_of_sq_eq_zero
    isNilpotent_tateDegenerationNℚ tateDegenerationNℚ_sq_eq_zero 1 1, ker_tateDegenerationNℚ] at heq
  split_ifs at heq <;> try omega
  exact one_ne_zero (heq ▸ (Submodule.mem_top : ((0 : ℚ), (1 : ℚ)) ∈ ⊤)).2

/-- Non-vacuity and non-tautology pair on the nontrivial rational carrier `ℚ × ℚ`. -/
theorem exists_not_isMonodromyWeightFiltration_ratProd :
    (∃ W : ℤ → Submodule ℚ (ℚ × ℚ), LinearMap.IsMonodromyWeightFiltration tateDegenerationNℚ 1 W) ∧
    (∃ W : ℤ → Submodule ℚ (ℚ × ℚ), Monotone W ∧ (∃ b, W b = ⊤) ∧ (∃ a, W a = ⊥) ∧
      (∀ k, ∀ x ∈ W k, tateDegenerationNℚ x ∈ W (k - 2)) ∧
      ¬ LinearMap.IsMonodromyWeightFiltration tateDegenerationNℚ 1 W) :=
  ⟨⟨tateDegenerationMHS.WQ, tateDegenerationMHS_WQ_eq_monodromyWeightFiltration ▸
      LinearMap.isMonodromyWeightFiltration_monodromyWeightFiltration _ _ 1⟩,
    ⟨LinearMap.monodromyWeightFiltration tateDegenerationNℚ isNilpotent_tateDegenerationNℚ 0,
      LinearMap.monodromyWeightFiltration_monotone _ _ 0,
      LinearMap.monodromyWeightFiltration_exists_top _ _ 0,
      LinearMap.monodromyWeightFiltration_exists_bot _ _ 0,
      fun k _ hx ↦ LinearMap.monodromyWeightFiltration_map_mem _ _ 0 k hx,
      not_isMonodromyWeightFiltration_tateDegeneration_zero_at_one⟩⟩
end Witnesses

end TauCeti.Hodge
