module

public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Semisimple.Split

/-!
# Pointed Fusion Categories `Vec_G^ω`: Rigidity, Braiding, Semisimplicity, and Simple Classes

Completes the fusion and braided-fusion structure on `PointedGradedVec k G ω`:
rigid duality (`(Vᘁ)_g = Dual k (V_{g⁻¹})`), braided and symmetric structures from
`AbelianThreeCocycle G k`, finite semisimplicity `TauCeti.IsFiniteSemisimpleCategory` and
`simpleClassesEquiv : TauCeti.SimpleClasses (PointedGradedVec k G ω) ≃ G`, fusion and duality
isomorphisms on `simpleObj`, explicit braiding/monodromy/`TauCeti.drinfeldIso`/braided-loop
scalars, and the four `Multiplicative (ZMod 2)` witnesses `b⁰`, `b¹`, `b^i`, `b^{-i}`.

## Main declarations

* `dualObj`, `instRigidCategory`, `braidingIso`, `instBraidedCategory`, `symmetricCategoryOf`,
  `instSymmetricCategoryOfFact`, `instIsFiniteSemisimpleCategory`, `instFiniteDimensionalHom`,
  `instSimpleTensorUnit`, `instFiniteSimpleClasses`, `simpleClassesEquiv`, `simpleObjTensorIso`,
  `simpleObjDualIso`, `braiding_simpleObj_self`, `monodromy_simpleObj`, `drinfeldIso_hom_app_apply`,
  `coev_comp_braiding_comp_eval_simpleObj`, and `ZMod 2` witnesses.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TensorProduct

universe u v

namespace CategoryTheory.MonoidalCategory.PointedGradedVec

/-! ### Rigid Structure on `PointedGradedVec k G ω` -/

section Rigid

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

/-- Dual object `(Vᘁ)_g = Dual k (V_{g⁻¹})` in `PointedGradedVec k G ω`. -/
abbrev dualObj (V : PointedGradedVec k G ω) : PointedGradedVec k G ω :=
  ⟨fun g ↦ FGModuleCat.of k (Module.Dual k (V.deg g⁻¹))⟩

private def dualDegEquiv {V : PointedGradedVec k G ω} {g h : G} (e : g = h) :
    Module.Dual k (V.deg g) ≃ₗ[k] Module.Dual k (V.deg h) :=
  e ▸ LinearEquiv.refl k (Module.Dual k (V.deg g))

omit [Fintype G] [DecidableEq G] in
private lemma dualDegEquiv_apply {V : PointedGradedVec k G ω} {g h : G} (e : g = h)
    (f : Module.Dual k (V.deg g)) (v : V.deg h) :
    dualDegEquiv e f v = f (degEquiv e.symm v) := by subst e; rfl

omit [Field k] [Group G] [Fintype G] in
private lemma pi_single_sum {ι : Type*} {M : G → Type (max u v)} [∀ g, AddCommMonoid (M g)]
    (s : Finset ι) (g : G) (f : ι → M g) :
    Pi.single g (∑ i ∈ s, f i) = ∑ i ∈ s, Pi.single (M := M) g (f i) := by
  funext h; rw [Finset.sum_apply]; by_cases hh : h = g
  · subst hh; simp
  · simp [Pi.single_eq_of_ne hh]

private lemma dual_basis_sum {V : Type (max u v)} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.Dual k V) :
    ∑ i : Module.Basis.ofVectorSpaceIndex k V,
      f (Module.Basis.ofVectorSpace k V i) • (Module.Basis.ofVectorSpace k V).coord i = f := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
  conv_rhs => rw [← (Module.Basis.ofVectorSpace k V).sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private def rightCoevLinear (V : PointedGradedVec k G ω) :
    ((tensorUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) →ₗ[k]
      ((tensorObj V (dualObj V)).deg 1 : Type (max u v)) :=
  LinearMap.pi fun h ↦ ((ω.ω h h⁻¹ h)⁻¹ : k) •
    (TensorProduct.congr (LinearEquiv.refl k (V.deg h))
      (dualDegEquiv (V := V) (show h = (h⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv]))).toLinearMap.comp
      ((coevaluation k (V.deg h)).comp (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).toLinearMap)

private def rightEvalLinear (V : PointedGradedVec k G ω) :
    ((tensorObj (dualObj V) V).deg 1 : Type (max u v)) →ₗ[k]
      ((tensorUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) :=
  ∑ h : G, (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap.comp
    ((contractLeft k (V.deg h⁻¹)).comp
      ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (V.deg h⁻¹)))
          (degEquiv (V := V) (mul_one h⁻¹))).toLinearMap.comp
        (LinearMap.proj (R := k)
          (φ := fun h' ↦ ((dualObj V).deg h' : Type (max u v)) ⊗[k] V.deg (h'⁻¹ * 1)) h)))

private def degOneHom {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v))) : X ⟶ Y where
  app g := if hg : g = 1 then
      (eqToIso (congrArg X.deg hg)).hom ≫ fgHom L ≫ (eqToIso (congrArg Y.deg hg.symm)).hom
    else 0

omit [Fintype G] in
private lemma degOneHom_app_eq_one {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v)))
    {e : G} (he : e = 1) (x : X.deg e) :
    ((degOneHom L).app e).hom.hom x = degEquiv (V := Y) he.symm (L (degEquiv (V := X) he x)) := by
  subst he; simp [degOneHom, fgHom_hom_hom, degEquiv_rfl]

omit [Fintype G] in
private lemma degOneHom_app_ne {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v)))
    {g : G} (hg : g ≠ 1) : (degOneHom L).app g = 0 := by
  simp [degOneHom, hg]

private abbrev rightCoev (V : PointedGradedVec k G ω) : tensorUnit ⟶ tensorObj V (dualObj V) :=
  degOneHom (rightCoevLinear V)

private abbrev rightEval (V : PointedGradedVec k G ω) : tensorObj (dualObj V) V ⟶ tensorUnit :=
  degOneHom (rightEvalLinear V)

omit [Fintype G] [DecidableEq G] in
private lemma omega_inv_mul_inv (g : G) (c : k) :
    (((ω.ω g⁻¹ (g⁻¹)⁻¹ g⁻¹)⁻¹ : kˣ) : k) * c * ((ω.ω g g⁻¹ g : k)⁻¹) = c := by
  rw [inv_inv, Units.val_inv_eq_inv_val, mul_right_comm, ← mul_inv,
    mul_comm (ω.ω g⁻¹ g g⁻¹ : k), ← Units.val_mul, ω.mul_inv_self g, Units.val_one, inv_one,
    one_mul]

omit [Fintype G] [DecidableEq G] in
private lemma omega_inv_mul_self (g : G) (c : k) :
    (((ω.ω g g⁻¹ g)⁻¹ : kˣ) : k) * c * (ω.ω g g⁻¹ g : k) = c := by
  rw [Units.val_inv_eq_inv_val, mul_right_comm, inv_mul_cancel₀ (ω.ω g g⁻¹ g).ne_zero, one_mul]

omit [Fintype G] in
private lemma pi_single_cast_unit (V : PointedGradedVec k G ω) (g : G) {e : G} (he : e = 1)
    (v : V.deg g) :
    (he ▸ (degEquiv (V := tensorUnit (k := k) (ω := ω)) he.symm (simpleObjUnit 1) ⊗ₜ[k]
        degEquiv (V := V) (show g = e⁻¹ * g by rw [he, inv_one, one_mul]) v :
      ((tensorUnit (k := k) (ω := ω)).deg e : Type (max u v)) ⊗[k] V.deg (e⁻¹ * g)) :
      ((tensorUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) ⊗[k] V.deg ((1 : G)⁻¹ * g)) =
    simpleObjUnit (k := k) (ω := ω) 1 ⊗ₜ[k]
      degEquiv (V := V) (show g = (1 : G)⁻¹ * g by rw [inv_one, one_mul]) v := by
  subst he; simp [degEquiv_rfl]

private lemma rightEvalLinear_single (V : PointedGradedVec k G ω) (h : G)
    (f : (dualObj V).deg h) (v : V.deg (h⁻¹ * 1)) :
    rightEvalLinear V (Pi.single h (f ⊗ₜ[k] v)) =
      (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm (f (degEquiv (V := V) (mul_one h⁻¹) v)) := by
  unfold rightEvalLinear; rw [LinearMap.sum_apply, Finset.sum_eq_single h]
  · simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, contractLeft_apply]
  · intro h' _ hh'; simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hh']
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

private lemma rightCoevLinear_apply (V : PointedGradedVec k G ω)
    (u : (tensorUnit (k := k) (ω := ω)).deg 1) :
    rightCoevLinear V u = ∑ c : G, Pi.single
      (M := fun h ↦ (V.deg h : Type (max u v)) ⊗[k] ((dualObj V).deg (h⁻¹ * 1))) c
      (((ω.ω c c⁻¹ c)⁻¹ * simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) •
        ∑ i : Module.Basis.ofVectorSpaceIndex k (V.deg c),
          Module.Basis.ofVectorSpace k (V.deg c) i ⊗ₜ[k]
            dualDegEquiv (V := V) (show c = (c⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
              ((Module.Basis.ofVectorSpace k (V.deg c)).coord i)) := by
  funext h; rw [Finset.sum_apply, Finset.sum_eq_single h, Pi.single_eq_same]
  · unfold rightCoevLinear
    rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      show coevaluation k (V.deg h) (simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) =
        simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u • coevaluation k (V.deg h) 1 by
          rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, smul_smul, coevaluation_apply_one, map_sum]; simp [TensorProduct.congr_tmul]
  · intro c _ hc; exact Pi.single_eq_of_ne hc.symm _
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

private lemma right_eval_coev (V : PointedGradedVec k G ω) :
    whiskerRight (rightCoev V) V ≫ (associator V (dualObj V) V).hom ≫
        whiskerLeft V (rightEval V) =
      (leftUnitor V).hom ≫ (rightUnitor V).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u v ↦ ?_
  by_cases hh : h = 1
  · subst hh
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [whiskerRight_single, associator_hom_app,
      show ((rightCoev V).app 1).hom.hom u = rightCoevLinear V u by
        simp [degOneHom, fgHom_hom_hom],
      rightCoevLinear_apply, TensorProduct.sum_tmul]
    change ((whiskerLeft V (rightEval V)).app g).hom.hom
        (assocHomLinear V (dualObj V) V g (LinearMap.single k _ 1 (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g]
    · simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k (V.deg g),
          ((whiskerLeft V (rightEval V)).app g).hom.hom
            (assocHomLinear V (dualObj V) V g (Pi.single 1
              (Pi.single g (Module.Basis.ofVectorSpace k (V.deg g) i ⊗ₜ[k]
                dualDegEquiv (V := V) (show g = (g⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
                  ((Module.Basis.ofVectorSpace k (V.deg g)).coord i)) ⊗ₜ[k] v))) =
          (ω.ω g g⁻¹ g : k) • Pi.single g
            (((Module.Basis.ofVectorSpace k (V.deg g)).coord i
                (degEquiv (V := V) (by rw [inv_one, one_mul]) v) •
                Module.Basis.ofVectorSpace k (V.deg g) i) ⊗ₜ[k]
              degEquiv (V := tensorUnit) (inv_mul_cancel g).symm (simpleObjUnit 1)) := fun i ↦ by
        rw [assocHomLinear_single, map_smul, whiskerLeft_single,
          degOneHom_app_eq_one (rightEvalLinear V) (inv_mul_cancel g),
          degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), rightEvalLinear_single,
          dualDegEquiv_apply, degEquiv_apply_degEquiv, degEquiv_apply_degEquiv,
          degEquiv_apply_degEquiv, simpleObjDegSelfEquiv_symm_apply, map_smul,
          show (ω.ω g (g⁻¹ * 1) ((1 : G)⁻¹ * g) : k) = (ω.ω g g⁻¹ g : k) by
            rw [mul_one, inv_one, one_mul],
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.sum_tmul, smul_smul]
      simp_rw [Module.Basis.coord_apply]
      rw [(Module.Basis.ofVectorSpace k (V.deg g)).sum_repr, omega_inv_mul_self,
        leftUnitor_hom_single, map_smul, rightUnitor_inv_apply]
    · intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [assocHomLinear_single, map_smul, whiskerLeft_single,
        degOneHom_app_ne _ (fun h ↦ hc (by rw [← inv_mul_eq_one.mp h]))]; simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

private lemma right_coev_eval (V : PointedGradedVec k G ω) :
    whiskerLeft (dualObj V) (rightCoev V) ≫ (associator (dualObj V) V (dualObj V)).inv ≫
        whiskerRight (rightEval V) (dualObj V) =
      (rightUnitor (dualObj V)).hom ≫ (leftUnitor (dualObj V)).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h f u ↦ ?_
  by_cases hh : h = g
  · subst h
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [whiskerLeft_single, associator_inv_app,
      degOneHom_app_eq_one (rightCoevLinear V) (inv_mul_cancel g),
      rightCoevLinear_apply, map_sum, TensorProduct.tmul_sum]
    change ((whiskerRight (rightEval V) (dualObj V)).app g).hom.hom
        (assocInvLinear (dualObj V) V (dualObj V) g (LinearMap.single k _ g (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g⁻¹]
    · simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k (V.deg g⁻¹),
          ((whiskerRight (rightEval V) (dualObj V)).app g).hom.hom
            (assocInvLinear (dualObj V) V (dualObj V) g
              (Pi.single g (f ⊗ₜ[k] degEquiv (V := tensorObj V (dualObj V))
                (inv_mul_cancel g).symm
                (Pi.single g⁻¹ (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i ⊗ₜ[k]
                  dualDegEquiv (V := V)
                    (show g⁻¹ = ((g⁻¹)⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
                    ((Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i)))))) =
          ((ω.ω g g⁻¹ g : k)⁻¹) • Pi.single (g * g⁻¹)
            (degEquiv (V := tensorUnit) (mul_inv_cancel g).symm (simpleObjUnit 1) ⊗ₜ[k]
              (f (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i) •
                degEquiv (V := dualObj V) (by rw [mul_inv_cancel, inv_one, one_mul])
                  ((Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i))) := fun i ↦ by
        rw [degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), assocInvLinear_single,
          map_smul, whiskerRight_single,
          degOneHom_app_eq_one (rightEvalLinear V) (mul_inv_cancel g),
          degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), rightEvalLinear_single,
          degEquiv_apply_degEquiv, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
          simpleObjDegSelfEquiv_symm_apply, map_smul,
          show ((ω.ω g g⁻¹ ((g⁻¹)⁻¹ * (g⁻¹ * g)) : k)⁻¹) = ((ω.ω g g⁻¹ g : k)⁻¹) by
            rw [inv_mul_cancel, mul_one, inv_inv],
          TensorProduct.smul_tmul, degEquiv_apply_degEquiv]
        have hgen : ∀ (a b c : G) (e₁ : a⁻¹ = b⁻¹) (e₂ : b = c) (e₃ : a = c)
            (φ : (dualObj V).deg a),
            degEquiv (V := dualObj V) e₂ (dualDegEquiv (V := V) e₁ φ) =
              degEquiv (V := dualObj V) e₃ φ := by
          rintro a b _ e₁ rfl _ φ; have hab := inv_injective e₁; subst hab; rfl
        rw [hgen g ((g⁻¹)⁻¹ * 1) ((g * g⁻¹)⁻¹ * g) _ _ _ _]
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.tmul_sum, smul_smul]
      simp_rw [← map_smul]
      rw [← map_sum, dual_basis_sum, omega_inv_mul_inv, pi_single_cast (mul_inv_cancel g),
        rightUnitor_hom_single, map_smul, leftUnitor_inv_apply,
        pi_single_cast_unit (dualObj V) g (mul_inv_cancel g) f]
    · intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), assocInvLinear_single,
        map_smul, whiskerRight_single,
        degOneHom_app_ne _ (fun h ↦ hc (eq_inv_of_mul_eq_one_right h))]; simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
      (show h⁻¹ * g ≠ 1 from fun heq ↦ hh (by rw [← inv_mul_eq_one.mp heq]))
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- Right exact pairing `(V, dualObj V)` in `PointedGradedVec k G ω`. -/
@[instance_reducible]
def rightExactPairing (V : PointedGradedVec k G ω) : ExactPairing V (dualObj V) where
  coevaluation' := rightCoev V
  evaluation' := rightEval V
  coevaluation_evaluation' := private right_coev_eval V
  evaluation_coevaluation' := private right_eval_coev V

instance instHasRightDual (V : PointedGradedVec k G ω) : HasRightDual V where
  rightDual := dualObj V
  exact := rightExactPairing V

instance instRightRigidCategory : RightRigidCategory (PointedGradedVec k G ω) where

private def leftCoevLinear (V : PointedGradedVec k G ω) :
    ((tensorUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) →ₗ[k]
      ((tensorObj (dualObj V) V).deg 1 : Type (max u v)) :=
  LinearMap.pi fun h ↦ ((ω.ω h h⁻¹ h)⁻¹ : k) •
    ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (V.deg h⁻¹)))
        (degEquiv (V := V) (mul_one h⁻¹).symm)).toLinearMap.comp
      ((TensorProduct.comm k (V.deg h⁻¹) (Module.Dual k (V.deg h⁻¹))).toLinearMap.comp
        ((coevaluation k (V.deg h⁻¹)).comp
          (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).toLinearMap)))

private def leftEvalLinear (V : PointedGradedVec k G ω) :
    ((tensorObj V (dualObj V)).deg 1 : Type (max u v)) →ₗ[k]
      ((tensorUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) :=
  ∑ h : G, (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap.comp
    ((contractLeft k (V.deg h)).comp
      ((TensorProduct.comm k (V.deg h) (Module.Dual k (V.deg h))).toLinearMap.comp
        ((TensorProduct.congr (LinearEquiv.refl k (V.deg h))
            (dualDegEquiv (V := V)
              (show (h⁻¹ * 1)⁻¹ = h by rw [mul_one, inv_inv]))).toLinearMap.comp
          (LinearMap.proj (R := k)
            (φ := fun h' ↦ (V.deg h' : Type (max u v)) ⊗[k]
              ((dualObj V).deg (h'⁻¹ * 1))) h))))

private abbrev leftCoev (V : PointedGradedVec k G ω) : tensorUnit ⟶ tensorObj (dualObj V) V :=
  degOneHom (leftCoevLinear V)

private abbrev leftEval (V : PointedGradedVec k G ω) : tensorObj V (dualObj V) ⟶ tensorUnit :=
  degOneHom (leftEvalLinear V)

private lemma leftEvalLinear_single (V : PointedGradedVec k G ω) (h : G)
    (v : V.deg h) (f : (dualObj V).deg (h⁻¹ * 1)) :
    leftEvalLinear V (Pi.single h (v ⊗ₜ[k] f)) =
      (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm
        (f (degEquiv (V := V) (show h = (h⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv]) v)) := by
  unfold leftEvalLinear; rw [LinearMap.sum_apply, Finset.sum_eq_single h]
  · simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      TensorProduct.comm_tmul, contractLeft_apply, dualDegEquiv_apply]
  · intro h' _ hh'; simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hh']
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

private lemma leftCoevLinear_apply (V : PointedGradedVec k G ω)
    (u : (tensorUnit (k := k) (ω := ω)).deg 1) :
    leftCoevLinear V u = ∑ c : G, Pi.single
      (M := fun h ↦ ((dualObj V).deg h : Type (max u v)) ⊗[k] V.deg (h⁻¹ * 1)) c
      (((ω.ω c c⁻¹ c)⁻¹ * simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) •
        ∑ i : Module.Basis.ofVectorSpaceIndex k (V.deg c⁻¹),
          (Module.Basis.ofVectorSpace k (V.deg c⁻¹)).coord i ⊗ₜ[k]
            degEquiv (V := V) (mul_one c⁻¹).symm
              (Module.Basis.ofVectorSpace k (V.deg c⁻¹) i)) := by
  funext h; rw [Finset.sum_apply, Finset.sum_eq_single h, Pi.single_eq_same]
  · unfold leftCoevLinear
    rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
      show coevaluation k (V.deg h⁻¹) (simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) =
        simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u • coevaluation k (V.deg h⁻¹) 1 by
          rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, map_smul, smul_smul, coevaluation_apply_one, map_sum, map_sum]
    simp [TensorProduct.comm_tmul, TensorProduct.congr_tmul]
  · intro c _ hc; exact Pi.single_eq_of_ne hc.symm _
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

private lemma left_eval_coev (V : PointedGradedVec k G ω) :
    whiskerRight (leftCoev V) (dualObj V) ≫ (associator (dualObj V) V (dualObj V)).hom ≫
        whiskerLeft (dualObj V) (leftEval V) =
      (leftUnitor (dualObj V)).hom ≫ (rightUnitor (dualObj V)).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u f ↦ ?_
  by_cases hh : h = 1
  · subst hh
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [whiskerRight_single, associator_hom_app,
      show ((leftCoev V).app 1).hom.hom u = leftCoevLinear V u by simp [degOneHom, fgHom_hom_hom],
      leftCoevLinear_apply, TensorProduct.sum_tmul]
    change ((whiskerLeft (dualObj V) (leftEval V)).app g).hom.hom
        (assocHomLinear (dualObj V) V (dualObj V) g (LinearMap.single k _ 1 (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g]
    · simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k (V.deg g⁻¹),
          ((whiskerLeft (dualObj V) (leftEval V)).app g).hom.hom
            (assocHomLinear (dualObj V) V (dualObj V) g (Pi.single 1
              (Pi.single g ((Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i ⊗ₜ[k]
                degEquiv (V := V) (mul_one g⁻¹).symm
                  (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i)) ⊗ₜ[k] f))) =
          (ω.ω g g⁻¹ g : k) • Pi.single g
            (((degEquiv (V := dualObj V) (by rw [inv_one, one_mul]) f)
                (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i) •
                (Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i) ⊗ₜ[k]
              degEquiv (V := tensorUnit) (inv_mul_cancel g).symm (simpleObjUnit 1)) := fun i ↦ by
        rw [assocHomLinear_single, map_smul, whiskerLeft_single,
          degOneHom_app_eq_one (leftEvalLinear V) (inv_mul_cancel g),
          degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), leftEvalLinear_single,
          degEquiv_apply_degEquiv (V := dualObj V), degEquiv_apply_degEquiv (V := V)]
        have hfeq : ∀ (a b : G) (e₁ : a = b) (e₂ : g⁻¹ = b⁻¹) (e₃ : a = g)
            (f' : (dualObj V).deg a) (x : V.deg g⁻¹),
            (degEquiv (V := dualObj V) e₁ f') (degEquiv (V := V) e₂ x) =
              (degEquiv (V := dualObj V) e₃ f') x := by
          rintro a b rfl e₂ rfl f' x; simp [degEquiv_rfl]
        rw [hfeq _ _ _ _ (by rw [inv_one, one_mul]) f _, simpleObjDegSelfEquiv_symm_apply,
          map_smul, show (ω.ω g (g⁻¹ * 1) ((1 : G)⁻¹ * g) : k) = (ω.ω g g⁻¹ g : k) by
            rw [mul_one, inv_one, one_mul],
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.sum_tmul, smul_smul, dual_basis_sum,
        omega_inv_mul_self, leftUnitor_hom_single, map_smul, rightUnitor_inv_apply]
    · intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [assocHomLinear_single, map_smul, whiskerLeft_single,
        degOneHom_app_ne _ (fun h ↦ hc (by rw [← inv_mul_eq_one.mp h]))]; simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

private lemma left_coev_eval (V : PointedGradedVec k G ω) :
    whiskerLeft V (leftCoev V) ≫ (associator V (dualObj V) V).inv ≫
        whiskerRight (leftEval V) V =
      (rightUnitor V).hom ≫ (leftUnitor V).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h v u ↦ ?_
  by_cases hh : h = g
  · subst h
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [whiskerLeft_single, associator_inv_app,
      degOneHom_app_eq_one (leftCoevLinear V) (inv_mul_cancel g),
      leftCoevLinear_apply, map_sum, TensorProduct.tmul_sum]
    change ((whiskerRight (leftEval V) V).app g).hom.hom
        (assocInvLinear V (dualObj V) V g (LinearMap.single k _ g (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g⁻¹]
    · simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k (V.deg (g⁻¹)⁻¹),
          ((whiskerRight (leftEval V) V).app g).hom.hom
            (assocInvLinear V (dualObj V) V g
              (Pi.single g (v ⊗ₜ[k] degEquiv (V := tensorObj (dualObj V) V)
                (inv_mul_cancel g).symm
                (Pi.single g⁻¹
                  ((Module.Basis.ofVectorSpace k (V.deg (g⁻¹)⁻¹)).coord i ⊗ₜ[k]
                    degEquiv (V := V) (mul_one (g⁻¹)⁻¹).symm
                      (Module.Basis.ofVectorSpace k (V.deg (g⁻¹)⁻¹) i)))))) =
          ((ω.ω g g⁻¹ g : k)⁻¹) • Pi.single (g * g⁻¹)
            (degEquiv (V := tensorUnit) (mul_inv_cancel g).symm (simpleObjUnit 1) ⊗ₜ[k]
              ((Module.Basis.ofVectorSpace k (V.deg (g⁻¹)⁻¹)).coord i
                (degEquiv (V := V) (inv_inv g).symm v) •
                degEquiv (V := V) (by rw [mul_inv_cancel, inv_one, one_mul, inv_inv])
                  (Module.Basis.ofVectorSpace k (V.deg (g⁻¹)⁻¹) i))) := fun i ↦ by
        rw [degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), assocInvLinear_single,
          map_smul, whiskerRight_single,
          degOneHom_app_eq_one (leftEvalLinear V) (mul_inv_cancel g),
          degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), leftEvalLinear_single,
          degEquiv_apply_degEquiv]
        have hfeq : ∀ (a b : G) (e₁ : a = b) (e₂ : g = b⁻¹) (f' : (dualObj V).deg a),
            (degEquiv (V := dualObj V) e₁ f') (degEquiv (V := V) e₂ v) =
              f' (degEquiv (V := V) (by rw [e₂, e₁]) v) := by
          rintro a _ rfl e₂ f'; simp [degEquiv_rfl]
        rw [hfeq _ _ _ _ _, simpleObjDegSelfEquiv_symm_apply, map_smul,
          show ((ω.ω g g⁻¹ ((g⁻¹)⁻¹ * (g⁻¹ * g)) : k)⁻¹) = ((ω.ω g g⁻¹ g : k)⁻¹) by
            rw [inv_mul_cancel, mul_one, inv_inv],
          TensorProduct.smul_tmul]
        simp only [degEquiv_apply_degEquiv]
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.tmul_sum, smul_smul]
      simp_rw [← map_smul, Module.Basis.coord_apply]
      rw [← map_sum, Module.Basis.sum_repr, degEquiv_apply_degEquiv, omega_inv_mul_inv,
        pi_single_cast (mul_inv_cancel g), rightUnitor_hom_single, map_smul,
        leftUnitor_inv_apply, pi_single_cast_unit V g (mul_inv_cancel g) v]
    · intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), assocInvLinear_single,
        map_smul, whiskerRight_single,
        degOneHom_app_ne _ (fun h ↦ hc (eq_inv_of_mul_eq_one_right h))]; simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
      (show h⁻¹ * g ≠ 1 from fun heq ↦ hh (by rw [← inv_mul_eq_one.mp heq]))
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- Left exact pairing `(dualObj V, V)` in `PointedGradedVec k G ω`. -/
@[instance_reducible]
def leftExactPairing (V : PointedGradedVec k G ω) : ExactPairing (dualObj V) V where
  coevaluation' := leftCoev V
  evaluation' := leftEval V
  coevaluation_evaluation' := private left_coev_eval V
  evaluation_coevaluation' := private left_eval_coev V

instance instHasLeftDual (V : PointedGradedVec k G ω) : HasLeftDual V where
  leftDual := dualObj V
  exact := leftExactPairing V

instance instLeftRigidCategory : LeftRigidCategory (PointedGradedVec k G ω) where

instance instRigidCategory : RigidCategory (PointedGradedVec k G ω) where

end Rigid

/-! ### Finite Semisimplicity and Classification of Simple Objects -/

section Semisimple

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : NormalizedThreeCocycle G k}

/-- Every monomorphism in `PointedGradedVec k G ω` splits degreewise via linear retractions. -/
instance instSplitMonoCategory : SplitMonoCategory (PointedGradedVec k G ω) where
  isSplitMono_of_mono {X Y} f _ := by
    have hsplit : ∀ g : G, IsSplitMono (f.app g) := fun g ↦ by
      have hm : Mono (f.app g) :=
        ((toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor ⋙
          GradedObject.eval g).map_mono f
      have hinj : Function.Injective (f.app g).hom.hom := by
        have hm' : Mono ((forget₂ (FGModuleCat.{max u v} k) (ModuleCat.{max u v} k)).map
            (f.app g)) := inferInstance
        exact (ModuleCat.mono_iff_injective _).mp hm'
      obtain ⟨r, hr⟩ := (f.app g).hom.hom.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hinj)
      exact IsSplitMono.mk' ⟨fgHom r, FGModuleCat.hom_ext <| by
        rw [FGModuleCat.hom_hom_comp, fgHom_hom_hom, FGModuleCat.hom_hom_id]; exact hr⟩
    exact IsSplitMono.mk' ⟨⟨fun g ↦ retraction (f.app g)⟩,
      hom_ext fun g ↦ IsSplitMono.id (f.app g)⟩

/-- When `G` is finite, `PointedGradedVec k G ω` is finite semisimple
(`TauCeti.IsFiniteSemisimpleCategory`), via `V ↦ ∏_g V_g` into `FGModuleCat.{u} k`. -/
instance instIsFiniteSemisimpleCategory [Finite G] :
    TauCeti.IsFiniteSemisimpleCategory (PointedGradedVec k G ω) := by
  have := Fintype.ofFinite G
  have hsmall (V : PointedGradedVec k G ω) : Small.{u} (∀ g : G, (V.deg g : Type (max u v))) :=
    small_of_injective
      (Module.finBasis k (∀ g : G, (V.deg g : Type (max u v)))).equivFun.injective
  let e (V : PointedGradedVec k G ω) :
      Shrink.{u} (∀ g : G, (V.deg g : Type (max u v))) ≃ₗ[k]
        (∀ g : G, (V.deg g : Type (max u v))) :=
    have := hsmall V; Shrink.linearEquiv k (∀ g : G, (V.deg g : Type (max u v)))
  let totMap {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
      (∀ g : G, (V.deg g : Type (max u v))) →ₗ[k] (∀ g : G, (W.deg g : Type (max u v))) :=
    LinearMap.pi fun g ↦ (f.app g).hom.hom.comp
      (LinearMap.proj (R := k) (φ := fun h ↦ (V.deg h : Type (max u v))) g)
  let F : PointedGradedVec k G ω ⥤ FGModuleCat.{u} k :=
    { obj := fun V ↦
        have := hsmall V
        have : Module.Finite k (Shrink.{u} (∀ g : G, (V.deg g : Type (max u v)))) :=
          Module.Finite.equiv (e V).symm
        FGModuleCat.of k (Shrink.{u} (∀ g : G, (V.deg g : Type (max u v))))
      map := fun {V W} f ↦ fgHom (((e W).symm.toLinearMap.comp (totMap f)).comp (e V).toLinearMap)
      map_id := fun V ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ (e V).injective <| by
        funext g; simp [totMap, fgHom_hom_hom]
      map_comp := fun {U V W} f g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
        (e W).injective <| by funext h; simp [totMap, fgHom_hom_hom] }
  have : F.Additive := ⟨fun {V W} {f g} ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (e W).injective <| by funext h; simp [F, totMap, fgHom_hom_hom]⟩
  have : F.Faithful := ⟨fun {V W} {f₁ f₂} h ↦ hom_ext fun g ↦ FGModuleCat.hom_ext <|
    LinearMap.ext fun v ↦ by
      classical
      simpa [F, totMap, fgHom_hom_hom] using congrArg (fun m : F.obj V ⟶ F.obj W ↦
        (e W (m.hom.hom ((e V).symm (Pi.single g v)))) g) h⟩
  exact TauCeti.IsFiniteSemisimpleCategory.of_faithful F

private def homFromSimpleObj [DecidableEq G] {V : PointedGradedVec k G ω} (g : G) (v : V.deg g) :
    simpleObj (k := k) (ω := ω) g ⟶ V where
  app h := if hh : h = g then
      (eqToIso (congrArg (simpleObj g).deg hh)).hom ≫ fgHom ((LinearMap.toSpanSingleton k (V.deg g)
        v).comp (simpleObjDegSelfEquiv (k := k) (ω := ω) g).toLinearMap) ≫
        (eqToIso (congrArg V.deg hh.symm)).hom
    else 0

/-- Distinct `simpleObj g` and `simpleObj h` (`g ≠ h`) are not isomorphic. -/
theorem simpleObj_not_iso_of_ne [DecidableEq G] {g h : G} (hne : g ≠ h) :
    IsEmpty (simpleObj (k := k) (ω := ω) g ≅ simpleObj h) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : (e.hom.app g).hom.hom (simpleObjUnit g) = 0 := by
    have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) (g := h) (h := g) hne
    exact Subsingleton.elim _ _
  have h1 := congrArg (fun m : simpleObj (k := k) (ω := ω) g ⟶ simpleObj g ↦
      simpleObjDegSelfEquiv g ((m.app g).hom.hom (simpleObjUnit g))) e.hom_inv_id
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, id_app,
    FGModuleCat.hom_hom_id, LinearMap.id_apply, h0, map_zero] at h1
  rw [simpleObjDegSelfEquiv_unit] at h1; exact zero_ne_one h1

/-- Every simple object `S` of `PointedGradedVec k G ω` is isomorphic to `simpleObj g` for a unique
`g : G`. -/
theorem existsUnique_iso_simpleObj [DecidableEq G] (S : PointedGradedVec k G ω) [Simple S] :
    ∃! g : G, Nonempty (S ≅ simpleObj g) := by
  obtain ⟨g, v, hv⟩ : ∃ (g : G) (v : S.deg g), v ≠ 0 := by
    by_contra h; push Not at h
    exact CategoryTheory.id_ne_zero S
      (hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by simp [h g v])
  let f : simpleObj (k := k) (ω := ω) g ⟶ S := homFromSimpleObj g v
  have hf : f ≠ 0 := fun h0 ↦ hv <| by
    have h1 := congrArg (fun m : simpleObj (k := k) (ω := ω) g ⟶ S ↦
      (m.app g).hom.hom (simpleObjUnit g)) h0
    simp only [f, homFromSimpleObj, ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      Category.comp_id, fgHom_hom_hom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.toSpanSingleton_apply, zero_app] at h1
    rw [simpleObjDegSelfEquiv_unit, one_smul] at h1; exact h1
  have := isIso_of_hom_simple hf
  exact ⟨g, ⟨(asIso f).symm⟩, fun h ⟨eh⟩ ↦ by_contra fun hne ↦
    (simpleObj_not_iso_of_ne (k := k) (ω := ω) hne).false (eh.symm ≪≫ (asIso f).symm)⟩

/-- Canonical bijection `TauCeti.SimpleClasses (PointedGradedVec k G ω) ≃ G`. -/
def simpleClassesEquiv [DecidableEq G] :
    TauCeti.SimpleClasses (PointedGradedVec k G ω) ≃ G where
  toFun S := (existsUnique_iso_simpleObj S.repr).choose
  invFun g := TauCeti.SimpleClasses.classOf (simpleObj g)
  left_inv S := by
    obtain ⟨e⟩ := (existsUnique_iso_simpleObj S.repr).choose_spec.1
    exact (TauCeti.SimpleClasses.eq_iff_nonempty_iso _ _).mpr
      ⟨TauCeti.SimpleClasses.classOfReprIso _ ≪≫ e.symm⟩
  right_inv g := ((existsUnique_iso_simpleObj
    (TauCeti.SimpleClasses.classOf (simpleObj (k := k) (ω := ω) g)).repr).choose_spec.2
      g ⟨TauCeti.SimpleClasses.classOfReprIso (simpleObj g)⟩).symm

@[simp]
theorem simpleClassesEquiv_classOf_simpleObj [DecidableEq G] (g : G) :
    simpleClassesEquiv (k := k) (ω := ω) (TauCeti.SimpleClasses.classOf (simpleObj g)) = g :=
  (simpleClassesEquiv (k := k) (ω := ω)).apply_symm_apply g

@[simp]
theorem simpleClassesEquiv_symm_apply [DecidableEq G] (g : G) :
    (simpleClassesEquiv (k := k) (ω := ω)).symm g =
      TauCeti.SimpleClasses.classOf (simpleObj g) := by rfl

/-- For a finite group `G`, morphism spaces in `PointedGradedVec k G ω` are finite-dimensional
over `k`. -/
instance instFiniteDimensionalHom [Finite G] (V W : PointedGradedVec k G ω) :
    FiniteDimensional k (V ⟶ W) := by
  let ePi : (V ⟶ W) ≃ₗ[k]
      (∀ g : G, (V.deg g : Type (max u v)) →ₗ[k] (W.deg g : Type (max u v))) :=
    { toFun := fun f g ↦ (f.app g).hom.hom
      invFun := fun f ↦ ⟨fun g ↦ fgHom (f g)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional k
      (∀ g : G, (V.deg g : Type (max u v)) →ₗ[k] (W.deg g : Type (max u v))) :=
    Module.Finite.pi
  exact Module.Finite.equiv ePi.symm

/-- The tensor unit `𝟙_ (PointedGradedVec k G ω)` (`simpleObj 1`) is simple. -/
instance instSimpleTensorUnit [Fintype G] [DecidableEq G] :
    Simple (𝟙_ (PointedGradedVec k G ω)) :=
  instSimpleSimpleObj (k := k) (ω := ω) 1

/-- When `G` is finite, `PointedGradedVec k G ω` has finitely many simple isomorphism classes. -/
instance instFiniteSimpleClasses [Finite G] :
    Finite (TauCeti.SimpleClasses (PointedGradedVec k G ω)) := by
  have := Fintype.ofFinite G; classical
  exact Finite.of_equiv G (simpleClassesEquiv (k := k) (G := G) (ω := ω)).symm

end Semisimple

/-! ### Braided and Symmetric Structure from `AbelianThreeCocycle` -/

section Braided

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G] [DecidableEq G]
  {ac : AbelianThreeCocycle G k}

omit [Fintype G] [DecidableEq G] in
private lemma comm_inv_mul_inv (h g : G) : (h⁻¹ * g)⁻¹ * g = h := by
  rw [mul_inv_rev, inv_inv, mul_comm g⁻¹ h, mul_assoc, inv_mul_cancel, mul_one]

private def braidScaleLinear (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle) (g : G)
    (s : G → G → k) :
    ((V ⊗ W).deg g : Type (max u v)) →ₗ[k] ((W ⊗ V).deg g : Type (max u v)) :=
  LinearMap.pi fun h ↦ s (h⁻¹ * g) h •
    (TensorProduct.comm k (V.deg (h⁻¹ * g)) (W.deg h)).toLinearMap.comp
      ((TensorProduct.congr (LinearEquiv.refl k (V.deg (h⁻¹ * g)))
          (degEquiv (V := W) (comm_inv_mul_inv h g))).toLinearMap.comp
        (LinearMap.proj (R := k)
          (φ := fun h' ↦ (V.deg h' : Type (max u v)) ⊗[k] W.deg (h'⁻¹ * g)) (h⁻¹ * g)))

private lemma braidScaleLinear_single (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle)
    (g a : G) (s : G → G → k) (v : V.deg a) (w : W.deg (a⁻¹ * g)) :
    braidScaleLinear V W g s (Pi.single a (v ⊗ₜ[k] w)) =
      s a (a⁻¹ * g) • Pi.single (a⁻¹ * g)
        (w ⊗ₜ[k] degEquiv (V := V) (comm_inv_mul_inv a g).symm v) := by
  funext h
  rw [Pi.smul_apply]; unfold braidScaleLinear
  rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  by_cases hh : h = a⁻¹ * g
  · subst hh
    have hcast : ∀ (a' : G) (ea : a' = a) (v' : V.deg a) (w' : W.deg (a⁻¹ * g)),
        s a' (a⁻¹ * g) • ((TensorProduct.comm k (V.deg a') (W.deg (a⁻¹ * g)))
          ((TensorProduct.congr (LinearEquiv.refl k (V.deg a'))
              (degEquiv (V := W) (show a'⁻¹ * g = a⁻¹ * g by rw [ea])))
            ((Pi.single a (v' ⊗ₜ[k] w') :
              ∀ h' : G, (V.deg h' : Type (max u v)) ⊗[k] W.deg (h'⁻¹ * g)) a'))) =
        s a (a⁻¹ * g) • (w' ⊗ₜ[k] degEquiv (V := V) ea.symm v') := by
      rintro _ rfl v' w'; simp [degEquiv_rfl]
    simpa only [LinearEquiv.coe_toLinearMap, Pi.single_eq_same] using
      hcast _ (comm_inv_mul_inv a g) v w
  · have hne : h⁻¹ * g ≠ a := fun heq ↦ hh (by rw [← heq, comm_inv_mul_inv])
    rw [Pi.single_eq_of_ne hh, smul_zero, Pi.single_eq_of_ne hne, map_zero, map_zero, smul_zero]

private abbrev braidLinear (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle) (g : G) :=
  braidScaleLinear V W g fun a b ↦ (ac.c a b : k)

private abbrev braidInvLinear (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle) (g : G) :=
  braidScaleLinear W V g fun b a ↦ ((ac.c a b)⁻¹ : k)

private lemma braidLinear_single (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle)
    (g a : G) (v : V.deg a) (w : W.deg (a⁻¹ * g)) :
    braidLinear V W g (Pi.single a (v ⊗ₜ[k] w)) =
      (ac.c a (a⁻¹ * g) : k) • Pi.single (a⁻¹ * g)
        (w ⊗ₜ[k] degEquiv (V := V) (comm_inv_mul_inv a g).symm v) :=
  braidScaleLinear_single V W g a (fun a b ↦ (ac.c a b : k)) v w

private lemma braidInvLinear_single (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle)
    (g b : G) (w : W.deg b) (v : V.deg (b⁻¹ * g)) :
    braidInvLinear V W g (Pi.single b (w ⊗ₜ[k] v)) =
      ((ac.c (b⁻¹ * g) b)⁻¹ : k) • Pi.single (b⁻¹ * g)
        (v ⊗ₜ[k] degEquiv (V := W) (comm_inv_mul_inv b g).symm w) :=
  braidScaleLinear_single W V g b (fun b a ↦ ((ac.c a b)⁻¹ : k)) w v

omit [Fintype G] in
private lemma pi_single_tmul_eq {V W : PointedGradedVec k G ac.toNormalizedThreeCocycle}
    {g a₁ a₂ : G} (ha : a₁ = a₂) (v : V.deg a₁) (w : W.deg (a₁⁻¹ * g))
    (ev : a₁ = a₂) (ew : a₁⁻¹ * g = a₂⁻¹ * g) :
    Pi.single (M := fun x ↦ (V.deg x : Type (max u v)) ⊗[k] W.deg (x⁻¹ * g))
        a₁ (v ⊗ₜ[k] w) =
      Pi.single a₂ (degEquiv (V := V) ev v ⊗ₜ[k] degEquiv (V := W) ew w) := by
  subst ha; simp [degEquiv_rfl]

/-- The braiding isomorphism `V ⊗ W ≅ W ⊗ V` induced by `ac : AbelianThreeCocycle G k`. -/
def braidingIso (V W : PointedGradedVec k G ac.toNormalizedThreeCocycle) : V ⊗ W ≅ W ⊗ V where
  hom := ⟨fun g ↦ fgHom (braidLinear V W g)⟩
  inv := ⟨fun g ↦ fgHom (braidInvLinear V W g)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a v w ↦ by
    change braidInvLinear V W g (braidLinear V W g (Pi.single a (v ⊗ₜ[k] w))) = _
    rw [braidLinear_single, map_smul, braidInvLinear_single, smul_smul,
      show (ac.c a (a⁻¹ * g) : k) * ((ac.c ((a⁻¹ * g)⁻¹ * g) (a⁻¹ * g))⁻¹ : k) = 1 by
        rw [comm_inv_mul_inv, mul_inv_cancel₀ (ac.c a (a⁻¹ * g)).ne_zero], one_smul]
    exact (pi_single_tmul_eq (comm_inv_mul_inv a g).symm v w _ _).symm
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun b w v ↦ by
    change braidLinear V W g (braidInvLinear V W g (Pi.single b (w ⊗ₜ[k] v))) = _
    rw [braidInvLinear_single, map_smul, braidLinear_single, smul_smul,
      show ((ac.c (b⁻¹ * g) b)⁻¹ : k) * (ac.c (b⁻¹ * g) ((b⁻¹ * g)⁻¹ * g) : k) = 1 by
        rw [comm_inv_mul_inv, inv_mul_cancel₀ (ac.c (b⁻¹ * g) b).ne_zero], one_smul]
    exact (pi_single_tmul_eq (comm_inv_mul_inv b g).symm w v _ _).symm

private lemma hexagon_forward_aux (X Y Z : PointedGradedVec k G ac.toNormalizedThreeCocycle) :
    (associator X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (associator Y Z X).hom =
      whiskerRight (braidingIso X Y).hom Z ≫ (associator Y X Z).hom ≫
        whiskerLeft Y (braidingIso X Z).hom := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b x y z ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single, associator_hom_app, associator_hom_app, associator_hom_app]
  change assocHomLinear Y Z X g (braidLinear X (Y ⊗ Z) g
      (assocHomLinear X Y Z g (Pi.single a (Pi.single b (x ⊗ₜ[k] y) ⊗ₜ[k] z)))) =
    ((whiskerLeft Y (braidingIso X Z).hom).app g).hom.hom
      (assocHomLinear Y X Z g
        (Pi.single a (braidLinear X Y a (Pi.single b (x ⊗ₜ[k] y)) ⊗ₜ[k] z)))
  rw [assocHomLinear_single, map_smul, map_smul, braidLinear_single, map_smul,
    assocHomLinear_single, smul_smul, smul_smul, braidLinear_single, ← TensorProduct.smul_tmul',
    Pi.single_smul, map_smul, map_smul, assocHomLinear_single, map_smul, whiskerLeft_single,
    show (((braidingIso X Z).hom.app ((b⁻¹ * a)⁻¹ * g)).hom.hom) =
      braidLinear X Z ((b⁻¹ * a)⁻¹ * g) from rfl,
    braidLinear_single, TensorProduct.tmul_smul, Pi.single_smul, smul_smul, smul_smul]
  have h1 : (b⁻¹ * a)⁻¹ * (b⁻¹ * g) = a⁻¹ * g := inv_mul_cancel_step a b g
  have h2 : (b⁻¹ * g)⁻¹ * g = b := comm_inv_mul_inv b g
  have hba : (b⁻¹ * a)⁻¹ * a = b := comm_inv_mul_inv b a
  have hbg : b⁻¹ * a * (a⁻¹ * g) = b⁻¹ * g := by rw [mul_assoc, mul_inv_cancel_left]
  have hag : b⁻¹ * ((b⁻¹ * a)⁻¹ * g) = a⁻¹ * g := by
    rw [mul_inv_rev, inv_inv, mul_comm a⁻¹ b, ← mul_assoc, inv_mul_cancel_left]
  rw [show (ac.ω b (b⁻¹ * a) (a⁻¹ * g) : k) * (ac.c b (b⁻¹ * g) : k) *
        (ac.ω (b⁻¹ * a) ((b⁻¹ * a)⁻¹ * (b⁻¹ * g)) ((b⁻¹ * g)⁻¹ * g) : k) =
      (ac.c b (b⁻¹ * a) : k) * (ac.ω (b⁻¹ * a) ((b⁻¹ * a)⁻¹ * a) (a⁻¹ * g) : k) *
        (ac.c ((b⁻¹ * a)⁻¹ * a) (((b⁻¹ * a)⁻¹ * a)⁻¹ * ((b⁻¹ * a)⁻¹ * g)) : k) by
    rw [h1, h2, hba, hag, ← hbg]; exact_mod_cast ac.hexagon_forward b (b⁻¹ * a) (a⁻¹ * g)]
  congr 1; congr 1; congr 1
  have hd : (b⁻¹ * a)⁻¹ * (b⁻¹ * g) = ((b⁻¹ * a)⁻¹ * a)⁻¹ * ((b⁻¹ * a)⁻¹ * g) := by
    rw [h1, hba, hag]
  have hstep := pi_single_tmul_eq (V := Z) (W := X) (g := (b⁻¹ * a)⁻¹ * g) hd
    (degEquiv (V := Z) (inv_mul_cancel_step a b g).symm z)
    (degEquiv (V := X) (by rw [h1, ← hag, comm_inv_mul_inv]) x) hd (by rw [hd])
  simpa only [degEquiv_apply_degEquiv] using hstep

private lemma hexagon_reverse_aux (X Y Z : PointedGradedVec k G ac.toNormalizedThreeCocycle) :
    (associator X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (associator Z X Y).inv =
      whiskerLeft X (braidingIso Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (braidingIso X Z).hom Y := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_right_hom_ext fun b c x y z ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_single, associator_inv_app, associator_inv_app, associator_inv_app]
  change assocInvLinear Z X Y g (braidLinear (X ⊗ Y) Z g
      (assocInvLinear X Y Z g (Pi.single b (x ⊗ₜ[k] Pi.single c (y ⊗ₜ[k] z))))) =
    ((whiskerRight (braidingIso X Z).hom Y).app g).hom.hom
      (assocInvLinear X Z Y g
        (Pi.single b (x ⊗ₜ[k] braidLinear Y Z (b⁻¹ * g) (Pi.single c (y ⊗ₜ[k] z)))))
  rw [assocInvLinear_single, map_smul, map_smul, braidLinear_single, map_smul,
    degEquiv_tensorObj_single (k := k) (Y := X) (Z := Y), assocInvLinear_single, smul_smul,
    smul_smul, braidLinear_single, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
    assocInvLinear_single, map_smul, whiskerRight_single,
    show (((braidingIso X Z).hom.app (b * (c⁻¹ * (b⁻¹ * g)))).hom.hom) =
      braidLinear X Z (b * (c⁻¹ * (b⁻¹ * g))) from rfl,
    braidLinear_single, ← TensorProduct.smul_tmul', Pi.single_smul, smul_smul, smul_smul]
  have h1 : (b * c)⁻¹ * g = c⁻¹ * (b⁻¹ * g) := mul_inv_step b c g
  have h2 : ((b * c)⁻¹ * g)⁻¹ * g = b * c := comm_inv_mul_inv (b * c) g
  have hbc : b⁻¹ * (((b * c)⁻¹ * g)⁻¹ * g) = c := by rw [h2, inv_mul_cancel_left]
  have hc' : (c⁻¹ * (b⁻¹ * g))⁻¹ * (b⁻¹ * g) = c := comm_inv_mul_inv c (b⁻¹ * g)
  have hbg : b⁻¹ * (b * (c⁻¹ * (b⁻¹ * g))) = c⁻¹ * (b⁻¹ * g) := inv_mul_cancel_left _ _
  rw [show ((ac.ω b c (c⁻¹ * (b⁻¹ * g)))⁻¹ : k) * (ac.c (b * c) ((b * c)⁻¹ * g) : k) *
        ((ac.ω ((b * c)⁻¹ * g) b (b⁻¹ * (((b * c)⁻¹ * g)⁻¹ * g)))⁻¹ : k) =
      (ac.c c (c⁻¹ * (b⁻¹ * g)) : k) *
        ((ac.ω b (c⁻¹ * (b⁻¹ * g)) ((c⁻¹ * (b⁻¹ * g))⁻¹ * (b⁻¹ * g)))⁻¹ : k) *
        (ac.c b (b⁻¹ * (b * (c⁻¹ * (b⁻¹ * g)))) : k) by
    rw [hbc, h1, hc', hbg]; exact_mod_cast ac.hexagon_reverse b c (c⁻¹ * (b⁻¹ * g))]
  have houter : ((b * c)⁻¹ * g) * b = b * (c⁻¹ * (b⁻¹ * g)) := by rw [h1, mul_comm]
  congr 1
  have hcast : ∀ (d₁ d₂ : G) (hd : d₁ = d₂) (z' : Z.deg ((b * c)⁻¹ * g))
      (x' : X.deg b) (y' : Y.deg (d₁⁻¹ * g))
      (ex₁ : b = ((b * c)⁻¹ * g)⁻¹ * d₁) (ez : (b * c)⁻¹ * g = b⁻¹ * d₂)
      (ex₂ : b = (b⁻¹ * d₂)⁻¹ * d₂) (ey : d₁⁻¹ * g = d₂⁻¹ * g),
      Pi.single (M := fun a ↦ ((Z ⊗ X).deg a : Type (max u v)) ⊗[k] Y.deg (a⁻¹ * g)) d₁
        (Pi.single ((b * c)⁻¹ * g) (z' ⊗ₜ[k] degEquiv (V := X) ex₁ x') ⊗ₜ[k] y') =
      Pi.single d₂
        (Pi.single (b⁻¹ * d₂)
          (degEquiv (V := Z) ez z' ⊗ₜ[k] degEquiv (V := X) ex₂ x') ⊗ₜ[k]
          degEquiv (V := Y) ey y') := by
    rintro d _ rfl z' x' y' ex₁ ez ex₂ ey
    simp only [degEquiv_rfl, LinearEquiv.refl_apply]; congr 1; congr 1
    have hinner := pi_single_tmul_eq (V := Z) (W := X) (g := d)
      ez z' (degEquiv (V := X) ex₁ x') ez (by rw [ez])
    simpa only [degEquiv_apply_degEquiv] using hinner
  simp only [degEquiv_apply_degEquiv]
  have hfin := hcast _ _ houter (degEquiv (V := Z) (mul_inv_step b c g).symm z) x
    (degEquiv (V := Y) (show c = (((b * c)⁻¹ * g) * b)⁻¹ * g by
      rw [houter, mul_inv_rev, mul_assoc]; exact hc'.symm) y)
    (inv_mul_cancel_left _ _).symm (by rw [← houter, mul_comm _ b, inv_mul_cancel_left])
    (comm_inv_mul_inv b _).symm (by rw [houter])
  simpa only [degEquiv_apply_degEquiv] using hfin

instance instBraidedCategory :
    BraidedCategory (PointedGradedVec k G ac.toNormalizedThreeCocycle) where
  braiding := braidingIso
  braiding_naturality_left {X Y} f Z := private hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun a v w ↦ by
      simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      change braidLinear Y Z g (((whiskerRight f Z).app g).hom.hom (Pi.single a (v ⊗ₜ[k] w))) =
        ((whiskerLeft Z f).app g).hom.hom (braidLinear X Z g (Pi.single a (v ⊗ₜ[k] w)))
      rw [whiskerRight_single, braidLinear_single, braidLinear_single, map_smul,
        whiskerLeft_single, degEquiv_naturality]
  braiding_naturality_right X {Y Z} f := private hom_ext fun d ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun a v w ↦ by
      simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      change braidLinear X Z d (((whiskerLeft X f).app d).hom.hom (Pi.single a (v ⊗ₜ[k] w))) =
        ((whiskerRight f X).app d).hom.hom (braidLinear X Y d (Pi.single a (v ⊗ₜ[k] w)))
      rw [whiskerLeft_single, braidLinear_single, braidLinear_single, map_smul, whiskerRight_single]
  hexagon_forward := private hexagon_forward_aux
  hexagon_reverse := private hexagon_reverse_aux

/-- Symmetric monoidal structure on `PointedGradedVec k G ac.toNormalizedThreeCocycle` when
`ac.IsSymmetric`. -/
@[instance_reducible]
def symmetricCategoryOf (hsym : ac.IsSymmetric) :
    SymmetricCategory (PointedGradedVec k G ac.toNormalizedThreeCocycle) where
  symmetry X Y := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a v w ↦ by
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, id_app,
      FGModuleCat.hom_hom_id, LinearMap.id_apply]
    change braidLinear Y X g (braidLinear X Y g (Pi.single a (v ⊗ₜ[k] w))) = _
    rw [braidLinear_single, map_smul, braidLinear_single, smul_smul,
      show (ac.c a (a⁻¹ * g) : k) * (ac.c (a⁻¹ * g) ((a⁻¹ * g)⁻¹ * g) : k) = 1 by
        rw [comm_inv_mul_inv]
        simpa only [Units.val_mul, Units.val_one] using
          congrArg Units.val ((AbelianThreeCocycle.isSymmetric_iff ac).mp hsym a (a⁻¹ * g)),
      one_smul]
    exact (pi_single_tmul_eq (comm_inv_mul_inv a g).symm v w _ _).symm

instance instSymmetricCategoryOfFact [Fact ac.IsSymmetric] :
    SymmetricCategory (PointedGradedVec k G ac.toNormalizedThreeCocycle) :=
  symmetricCategoryOf Fact.out

instance instFactIsSymmetricZModTwoTrivial :
    Fact (AbelianThreeCocycle.zmodTwoTrivial k).IsSymmetric :=
  ⟨AbelianThreeCocycle.isSymmetric_zmodTwoTrivial k⟩

instance instFactIsSymmetricZModTwoSuper :
    Fact (AbelianThreeCocycle.zmodTwoSuper k).IsSymmetric :=
  ⟨AbelianThreeCocycle.isSymmetric_zmodTwoSuper k⟩

end Braided

/-! ### Fusion Rules, Duals, Braiding Scalars, and `TauCeti.drinfeldIso` on `simpleObj` -/

section SimpleFusion

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

private def degHom {X Y : PointedGradedVec k G ω} (g : G)
    (L : (X.deg g : Type (max u v)) →ₗ[k] (Y.deg g : Type (max u v))) : X ⟶ Y where
  app d := if hd : d = g then
      (eqToIso (congrArg X.deg hd)).hom ≫ fgHom L ≫ (eqToIso (congrArg Y.deg hd.symm)).hom
    else 0

/-- Fusion isomorphism `simpleObj g ⊗ simpleObj h ≅ simpleObj (g * h)`. -/
def simpleObjTensorIso (g h : G) :
    simpleObj (k := k) (ω := ω) g ⊗ simpleObj h ≅ simpleObj (g * h) where
  hom := degHom (g * h) <|
    ((simpleObjDegSelfEquiv (k := k) (ω := ω) (g * h)).symm.toLinearMap.comp
      ((TensorProduct.lid k k).toLinearMap.comp
        (TensorProduct.congr (simpleObjDegSelfEquiv g)
          ((degEquiv (V := simpleObj h) (inv_mul_cancel_left g h)).trans
            (simpleObjDegSelfEquiv h))).toLinearMap)).comp
      (LinearMap.proj (R := k) (φ := fun x ↦ ((simpleObj (k := k) (ω := ω) g).deg x :
        Type (max u v)) ⊗[k] (simpleObj h).deg (x⁻¹ * (g * h))) g)
  inv := degHom (g * h) <|
    (LinearMap.single k (fun x ↦ ((simpleObj (k := k) (ω := ω) g).deg x : Type (max u v))
        ⊗[k] (simpleObj h).deg (x⁻¹ * (g * h))) g).comp
      ((TensorProduct.congr (simpleObjDegSelfEquiv g).symm
          ((degEquiv (V := simpleObj h) (inv_mul_cancel_left g h)).trans
            (simpleObjDegSelfEquiv h)).symm).toLinearMap.comp
        ((TensorProduct.lid k k).symm.toLinearMap.comp
          (simpleObjDegSelfEquiv (g * h)).toLinearMap))
  hom_inv_id := hom_ext fun d ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun x u v ↦ by
    by_cases hxg : x = g
    · subst hxg; by_cases hd : d = x * h
      · subst hd
        simp only [degHom, comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
          ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
          fgHom_hom_hom, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply,
          Pi.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
          TensorProduct.lid_tmul, LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply,
          LinearMap.single_apply, smul_eq_mul]
        congr 1
        set e : (simpleObj (k := k) (ω := ω) h).deg (x⁻¹ * (x * h)) ≃ₗ[k] k :=
          (degEquiv (V := simpleObj h) (inv_mul_cancel_left x h)).trans (simpleObjDegSelfEquiv h)
        calc (simpleObjDegSelfEquiv (k := k) (ω := ω) x).symm 1 ⊗ₜ[k]
              e.symm (simpleObjDegSelfEquiv x u * e v)
            = (simpleObjDegSelfEquiv x).symm 1 ⊗ₜ[k]
                (simpleObjDegSelfEquiv x u • e.symm (e v)) := by rw [← map_smul, smul_eq_mul]
          _ = (simpleObjDegSelfEquiv x u • (simpleObjDegSelfEquiv x).symm 1) ⊗ₜ[k] v := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearEquiv.symm_apply_apply]
          _ = u ⊗ₜ[k] v := by rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
      · have hne : x⁻¹ * d ≠ h := fun heq ↦ hd (by rw [← heq, mul_inv_cancel_left])
        have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hne
        have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hxg
      have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp
  inv_hom_id := hom_ext fun d ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    by_cases hd : d = g * h
    · subst hd
      simp only [degHom, comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
        ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, fgHom_hom_hom,
        LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, LinearMap.single_apply]
      rw [LinearMap.proj_apply, Pi.single_eq_same, TensorProduct.congr_tmul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul,
        one_smul, LinearEquiv.symm_apply_apply]
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hd; exact Subsingleton.elim _ _

/-- Duality isomorphism `(simpleObj g)ᘁ ≅ simpleObj g⁻¹`. -/
def simpleObjDualIso (g : G) :
    (simpleObj (k := k) (ω := ω) g)ᘁ ≅ simpleObj g⁻¹ where
  hom := degHom g⁻¹ <|
    (simpleObjDegSelfEquiv (k := k) (ω := ω) g⁻¹).symm.toLinearMap.comp
      (LinearMap.applyₗ (degEquiv (V := simpleObj g) (inv_inv g).symm (simpleObjUnit g)))
  inv := degHom g⁻¹ <|
    (LinearMap.smulRight (LinearMap.id (R := k) (M := k))
        ((simpleObjDegSelfEquiv (k := k) (ω := ω) g).toLinearMap.comp
          (degEquiv (V := simpleObj g) (inv_inv g)).toLinearMap)).comp
      (simpleObjDegSelfEquiv (k := k) (ω := ω) g⁻¹).toLinearMap
  hom_inv_id := hom_ext fun d ↦ FGModuleCat.hom_ext <|
    LinearMap.ext fun (f : Module.Dual k _) ↦ by
      by_cases hd : d = g⁻¹
      · subst hd; apply LinearMap.ext; intro x
        simp only [degHom, comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
          ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
          fgHom_hom_hom, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [LinearMap.applyₗ_apply_apply]
        have hx : x = simpleObjDegSelfEquiv g (degEquiv (V := simpleObj g) (inv_inv g) x) •
            degEquiv (V := simpleObj g) (inv_inv g).symm (simpleObjUnit g) := by
          apply (degEquiv (V := simpleObj g) (inv_inv g)).injective
          apply (simpleObjDegSelfEquiv g).injective
          rw [map_smul, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply, map_smul,
            simpleObjDegSelfEquiv_unit, smul_eq_mul, mul_one]
        conv_rhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
      · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) (g := g) (h := d⁻¹)
          (fun heq ↦ hd (by rw [← heq, inv_inv]))
        apply LinearMap.ext; intro x; have hx : x = 0 := Subsingleton.elim _ _
        simp only [degHom, comp_app, id_app, FGModuleCat.hom_hom_id, hd, ↓reduceDIte, zero_comp,
          LinearMap.id_apply, hx, map_zero]
  inv_hom_id := hom_ext fun d ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    by_cases hd : d = g⁻¹
    · subst hd
      simp only [degHom, comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
        ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, fgHom_hom_hom,
        LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.smulRight_apply]
      rw [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, degEquiv_apply_degEquiv,
        degEquiv_rfl, LinearEquiv.refl_apply, simpleObjDegSelfEquiv_unit, smul_eq_mul, mul_one,
        LinearEquiv.symm_apply_apply]
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hd; exact Subsingleton.elim _ _

end SimpleFusion

section BraidedComputations

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G] [DecidableEq G]
  {ac : AbelianThreeCocycle G k}

/-- On `simpleObj g ⊗ simpleObj g`, the braiding acts as the scalar `ac.c g g`. -/
theorem braiding_simpleObj_self (g : G) :
    (β_ (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) g) (simpleObj g)).hom =
      (ac.c g g : k) • 𝟙 _ := by
  refine hom_ext fun d ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  by_cases ha : a = g
  · subst ha; by_cases hd : d = a * a
    · subst hd
      change braidLinear (simpleObj a) (simpleObj a) (a * a) (Pi.single a (u ⊗ₜ[k] v)) =
        (ac.c a a : k) • Pi.single a (u ⊗ₜ[k] v)
      rw [braidLinear_single,
        show (ac.c a (a⁻¹ * (a * a)) : k) = (ac.c a a : k) by rw [inv_mul_cancel_left]]
      congr 1
      have hcast : ∀ (a' : G) (e : a' = a)
          (u' : (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) a).deg a)
          (v' : (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) a).deg a'),
          Pi.single (M := fun x ↦
              ((simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) a).deg x : Type (max u v))
                ⊗[k] (simpleObj a).deg (x⁻¹ * (a * a)))
            a' (v' ⊗ₜ[k] degEquiv (V := simpleObj a)
              (show a = a'⁻¹ * (a * a) by rw [e, inv_mul_cancel_left]) u') =
          Pi.single a (u' ⊗ₜ[k] degEquiv (V := simpleObj a)
            (show a' = a⁻¹ * (a * a) by rw [e, inv_mul_cancel_left]) v') := by
        rintro a' e u' v'; subst e
        have hrepr : ∀ w : (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) a').deg a',
            w = simpleObjDegSelfEquiv a' w • simpleObjUnit a' := fun w ↦
          (simpleObjDegSelfEquiv a').injective <| by
            rw [map_smul, simpleObjDegSelfEquiv_unit, smul_eq_mul, mul_one]
        congr 1; conv_lhs => rw [hrepr u', hrepr v']
        conv_rhs => rw [hrepr u', hrepr v']
        simp only [map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
      simpa only [degEquiv_rfl, LinearEquiv.refl_apply] using
        hcast (a⁻¹ * (a * a)) (inv_mul_cancel_left a a) u v
    · have hne : a⁻¹ * d ≠ a := fun heq ↦ hd (by rw [← mul_inv_cancel_left a d, heq])
      have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) hne
      have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) ha
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- The double braiding (monodromy) on `simpleObj g ⊗ simpleObj h` acts as
`ac.c g h * ac.c h g`. -/
theorem monodromy_simpleObj (g h : G) :
    (β_ (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) g) (simpleObj h)).hom ≫
        (β_ (simpleObj h) (simpleObj g)).hom =
      (ac.c g h * ac.c h g : k) • 𝟙 _ := by
  refine hom_ext fun d ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  by_cases ha : a = g
  · subst ha; by_cases hd : d = a * h
    · subst hd
      change braidLinear (simpleObj h) (simpleObj a) (a * h)
          (braidLinear (simpleObj a) (simpleObj h) (a * h) (Pi.single a (u ⊗ₜ[k] v))) =
        (ac.c a h * ac.c h a : k) • Pi.single a (u ⊗ₜ[k] v)
      rw [braidLinear_single, map_smul, braidLinear_single, smul_smul,
        show (ac.c a (a⁻¹ * (a * h)) : k) *
            (ac.c (a⁻¹ * (a * h)) ((a⁻¹ * (a * h))⁻¹ * (a * h)) : k) =
            (ac.c a h : k) * (ac.c h a : k) by rw [comm_inv_mul_inv, inv_mul_cancel_left]]
      congr 1
      exact (pi_single_tmul_eq (comm_inv_mul_inv a (a * h)).symm u v _ _).symm
    · have hne : a⁻¹ * d ≠ h := fun heq ↦ hd (by rw [← heq, mul_inv_cancel_left])
      have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) hne
      have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) ha
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- Explicit computation of the Drinfeld isomorphism `TauCeti.drinfeldIso V : V ≅ Vᘁᘁ` on any
object `V` of `PointedGradedVec k G ac.toNormalizedThreeCocycle`: in degree `g`, it acts as
`ac.c g g⁻¹` times double-dual evaluation. -/
theorem drinfeldIso_hom_app_apply (V : PointedGradedVec k G ac.toNormalizedThreeCocycle)
    (g : G) (v : V.deg g) (f : Module.Dual k (V.deg g⁻¹⁻¹)) :
    (show Module.Dual k ((dualObj V).deg g⁻¹) from ((TauCeti.drinfeldIso V).hom.app g).hom.hom v)
        f =
      (ac.c g g⁻¹ : k) * f (degEquiv (V := V) (inv_inv g).symm v) := by
  have h1 := congrArg (fun m : V ⊗ Vᘁ ⟶ 𝟙_ _ ↦
    simpleObjDegSelfEquiv (k := k) (ω := ac.toNormalizedThreeCocycle) 1
      ((m.app 1).hom.hom (Pi.single g (v ⊗ₜ[k]
        degEquiv (V := dualObj V) (mul_one g⁻¹).symm (f : (dualObj V).deg g⁻¹)))))
    (TauCeti.drinfeldIso_hom_comp_evaluation V)
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at h1
  change simpleObjDegSelfEquiv 1 (((rightEval (dualObj V)).app 1).hom.hom
      (((whiskerRight (TauCeti.drinfeldIso V).hom (dualObj V)).app 1).hom.hom _)) =
    simpleObjDegSelfEquiv 1 (((rightEval V).app 1).hom.hom (braidLinear V (dualObj V) 1 _)) at h1
  rw [whiskerRight_single, braidLinear_single, map_smul, map_smul,
    show ((rightEval (dualObj V)).app 1).hom.hom = rightEvalLinear (dualObj V) by
      simp [degOneHom, fgHom_hom_hom],
    show ((rightEval V).app 1).hom.hom = rightEvalLinear V by simp [degOneHom, fgHom_hom_hom],
    rightEvalLinear_single, rightEvalLinear_single] at h1
  simp only [LinearEquiv.apply_symm_apply, degEquiv_apply_degEquiv, mul_one, smul_eq_mul] at h1
  have hstep : ∀ (a : G) (ea : a = g⁻¹),
      (degEquiv (V := dualObj V) ea.symm
          (f : (dualObj V).deg g⁻¹) : Module.Dual k (V.deg a⁻¹))
        (degEquiv (V := V) (by rw [ea, inv_inv]) v) =
        f (degEquiv (V := V) (inv_inv g).symm v) := by rintro _ rfl; simp [degEquiv_rfl]
  rw [show degEquiv (V := dualObj V) (mul_one g⁻¹)
      (degEquiv (V := dualObj V) (mul_one g⁻¹).symm (f : (dualObj V).deg g⁻¹)) = f by
        rw [degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply],
    hstep (g⁻¹ * 1) (mul_one g⁻¹)] at h1
  exact h1

/-- Explicit Drinfeld isomorphism scalar `ac.c g g⁻¹` on every simple object `simpleObj g`. -/
theorem drinfeldIso_simpleObj_hom_app (g : G)
    (v : (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) g).deg g)
    (f : Module.Dual k ((simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) g).deg g⁻¹⁻¹)) :
    (show Module.Dual k ((dualObj (simpleObj g)).deg g⁻¹) from
        ((TauCeti.drinfeldIso (simpleObj g)).hom.app g).hom.hom v) f =
      (ac.c g g⁻¹ : k) * f (degEquiv (V := simpleObj g) (inv_inv g).symm v) :=
  drinfeldIso_hom_app_apply (simpleObj g) g v f

/-- On `simpleObj g`, the braided loop `η ≫ β ≫ ε` equals `(ac.c g g)⁻¹ • 𝟙 _`. -/
theorem coev_comp_braiding_comp_eval_simpleObj (g : G) :
    η_ (simpleObj (k := k) (ω := ac.toNormalizedThreeCocycle) g) (simpleObj g)ᘁ ≫
        (β_ (simpleObj g) (simpleObj g)ᘁ).hom ≫ ε_ (simpleObj g) (simpleObj g)ᘁ =
      ((ac.c g g)⁻¹ : k) • 𝟙 (𝟙_ _) := by
  refine hom_ext fun d ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ ?_
  by_cases hd : d = 1
  · subst hd
    apply (simpleObjDegSelfEquiv (k := k) (ω := ac.toNormalizedThreeCocycle) 1).injective
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, smul_app, id_app]
    rw [show simpleObjDegSelfEquiv (k := k) (ω := ac.toNormalizedThreeCocycle) 1
        ((((ac.c g g)⁻¹ : k) •
          𝟙 ((𝟙_ (PointedGradedVec k G ac.toNormalizedThreeCocycle)).deg 1)).hom.hom u) =
        ((ac.c g g)⁻¹ : k) * simpleObjDegSelfEquiv 1 u by
      change simpleObjDegSelfEquiv 1 (((ac.c g g)⁻¹ : k) • u) = _; rw [map_smul, smul_eq_mul]]
    let S : PointedGradedVec k G ac.toNormalizedThreeCocycle := simpleObj g
    change simpleObjDegSelfEquiv 1 (((rightEval S).app 1).hom.hom
        (braidLinear S (dualObj S) 1 (((rightCoev S).app 1).hom.hom u))) = _
    rw [show ((rightCoev S).app 1).hom.hom u = rightCoevLinear S u by
        simp [degOneHom, fgHom_hom_hom],
      show ((rightEval S).app 1).hom.hom = rightEvalLinear S by simp [degOneHom, fgHom_hom_hom],
      rightCoevLinear_apply, map_sum, map_sum, map_sum, Finset.sum_eq_single g]
    · rw [Pi.single_smul, map_smul, map_smul, map_smul, pi_single_sum, map_sum, map_sum, map_sum]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k (S.deg g),
          simpleObjDegSelfEquiv 1 (rightEvalLinear S (braidLinear S (dualObj S) 1
            (Pi.single g (Module.Basis.ofVectorSpace k (S.deg g) i ⊗ₜ[k]
              dualDegEquiv (V := S) (show g = (g⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
                ((Module.Basis.ofVectorSpace k (S.deg g)).coord i))))) = (ac.c g g⁻¹ : k) := by
        intro i; classical
        rw [braidLinear_single, map_smul, map_smul, rightEvalLinear_single,
          LinearEquiv.apply_symm_apply, dualDegEquiv_apply, degEquiv_apply_degEquiv,
          degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self_apply]; simp
      simp_rw [hterm, Finset.sum_const, smul_eq_mul]
      rw [show Finset.card (Finset.univ :
            Finset (Module.Basis.ofVectorSpaceIndex k (S.deg g))) = 1 by
          rw [Finset.card_univ, ← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace k _),
            (simpleObjDegSelfEquiv (k := k) (ω := ac.toNormalizedThreeCocycle) g).finrank_eq,
            Module.finrank_self k],
        one_nsmul, mul_right_comm]; congr 1
      have hω : (ac.ω g g⁻¹ g : k) = (ac.c g g : k) * (ac.c g g⁻¹ : k) := by
        exact_mod_cast ac.omega_self_inv_self g
      rw [Units.val_inv_eq_inv_val, hω, mul_inv, mul_assoc,
        inv_mul_cancel₀ (ac.c g g⁻¹).ne_zero, mul_one]
    · intro c _ hc
      have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) hc
      have hz : ∀ x : S.deg c, x = 0 := fun x ↦ Subsingleton.elim x 0; simp [hz]
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ac.toNormalizedThreeCocycle) hd
    exact Subsingleton.elim _ _

/-- Concrete witness `b⁰`: on `Vec_{ZMod 2}` with trivial braiding `b⁰`, the nontrivial simple
object has braiding `𝟙`. -/
theorem braiding_zmodTwoTrivial_simpleObj_one :
    let X := simpleObj (k := k)
      (ω := (AbelianThreeCocycle.zmodTwoTrivial k).toNormalizedThreeCocycle)
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ X X).hom = 𝟙 _ := by
  simpa using braiding_simpleObj_self (k := k) (ac := AbelianThreeCocycle.zmodTwoTrivial k)
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- Concrete witness `b¹`: on `Vec_{ZMod 2}` with super braiding `b¹`, the nontrivial simple
object has braiding `-𝟙`. -/
theorem braiding_zmodTwoSuper_simpleObj_one :
    let X := simpleObj (k := k) (ω := (AbelianThreeCocycle.zmodTwoSuper k).toNormalizedThreeCocycle)
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ X X).hom = (-1 : k) • 𝟙 _ := by
  simpa using braiding_simpleObj_self (k := k) (ac := AbelianThreeCocycle.zmodTwoSuper k)
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- Concrete witness `b^i`: on `Vec_{ZMod 2}^ω` with semion braiding `b^i`, the nontrivial simple
object has monodromy `(-1) • 𝟙 _`. -/
theorem monodromy_zmodTwoSemion_simpleObj_one (i : k) (hi : i * i = -1) :
    let X := simpleObj (k := k)
      (ω := (AbelianThreeCocycle.zmodTwoSemion i hi).toNormalizedThreeCocycle)
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ X X).hom ≫ (β_ X X).hom = (-1 : k) • 𝟙 _ := by
  simpa [hi] using monodromy_simpleObj (k := k) (ac := AbelianThreeCocycle.zmodTwoSemion i hi)
    (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Concrete witness `b^{-i}`: on `Vec_{ZMod 2}^ω` with conjugate semion braiding `b^{-i}`, the
nontrivial simple object also has monodromy `(-1) • 𝟙 _`. -/
theorem monodromy_zmodTwoAntiSemion_simpleObj_one (i : k) (hi : i * i = -1) :
    let X := simpleObj (k := k)
      (ω := (AbelianThreeCocycle.zmodTwoAntiSemion i hi).toNormalizedThreeCocycle)
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ X X).hom ≫ (β_ X X).hom = (-1 : k) • 𝟙 _ := by
  simpa [hi] using monodromy_simpleObj (k := k) (ac := AbelianThreeCocycle.zmodTwoAntiSemion i hi)
    (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))

end BraidedComputations
end CategoryTheory.MonoidalCategory.PointedGradedVec
