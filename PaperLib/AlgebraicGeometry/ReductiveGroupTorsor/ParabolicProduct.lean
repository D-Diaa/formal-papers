module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.CohomologicalInvariant.ReductiveComparison
public import TauCeti.Algebra.AlgebraicGroup.Connected.Product
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.TensorProduct.Ideal

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Properties
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.Algebra.BrauerGroup.Real

/-!
# Brauer Cohomology Functors and Product Parabolics

Provides the (under standard Lean axioms) Brauer-group cohomology functor, normalized Brauer
invariant order
comparison, and product Hopf-ideal theory for Borel and parabolic subgroups of direct products
of finite-type affine group schemes:

1. **Brauer cohomology functor and normalized order preservation (`AlgebraicGeometry`)**:
   packages `K ↦ Additive (BrauerGroup.{u, u} K)` as a `CohomologyFunctor.{u, u + 1} F`
   (`brauerCohomologyFunctor`), provides `evalNormalizedHom`, proves order-divisibility and
   order-equality criteria for normalized Brauer invariants (including along pointwise-surjective
   `TorsorFunctorMorphism`s via `pullbackNormHom`), and records algebraic-closure vanishing.
2. **Product Hopf ideals, Borel subgroups, and parabolics (`TauCeti.HopfIdeal`)**: constructs the
   product Hopf ideal `prodIdeal I₁ I₂` cutting out
   $(H_1 \otimes H_2) / \mathrm{prodIdeal}(I_1, I_2) \cong (H_1 / I_1) \otimes (H_2 / I_2)$,
   establishes its factor retractions (`comap_includeLeft_prodIdeal`,
   `comap_includeRight_prodIdeal`), base-change compatibility
   (`map_baseChangeHopfIdeal_prodIdeal`), smoothness, closure of `IsBorelCandidate`,
   `IsBorelOverAlgClosed`, `IsBorel`, `IsParabolicOverAlgClosed`, and `IsParabolic` under
   `prodIdeal`, and the properness criterion `prodIdeal I₁ ⊥ ≠ ⊥ ↔ I₁ ≠ ⊥`.
3. **Active `[Nontrivial]` witnesses**: exhibits a nontrivial element of order $2$ in
   `(brauerCohomologyFunctor ℝ).obj ℝ` (from $[ℍ[\mathbb{R}]]$), vanishing over $\mathbb{C}$,
   a non-zero normalized Brauer invariant of exact order $2$, a proper parabolic subgroup
   `prodIdeal P₁ ⊥ ≠ ⊥` of $\mathrm{GL}_2 \times \mathrm{GL}_2$ over $\mathbb{Q}$, and a
   non-parabolic trivial subgroup `augmentation` of $\mathrm{GL}_2$.

## Main declarations

- **Brauer cohomology functor (`namespace AlgebraicGeometry`)**:
  `AlgebraicGeometry.brauerCohomologyFunctor`, `AlgebraicGeometry.brauerCohomologyFunctor_def`,
  `AlgebraicGeometry.brauerCohomologyFunctor_obj`,
  `AlgebraicGeometry.brauerCohomologyFunctor_map`,
  `AlgebraicGeometry.brauerCohomologyFunctor_map_of_algebra`,
  `AlgebraicGeometry.evalNormalizedHom`, `AlgebraicGeometry.evalNormalizedHom_def`,
  `AlgebraicGeometry.evalNormalizedHom_apply`,
  `AlgebraicGeometry.brauerCohomologyFunctor_eval_eq_zero_of_isAlgClosed`,
  `AlgebraicGeometry.pow_eval_eq_one_of_nsmul_eq_zero`,
  `AlgebraicGeometry.pow_addOrderOf_eval_eq_one`,
  `AlgebraicGeometry.orderOf_eval_dvd_addOrderOf`,
  `AlgebraicGeometry.addOrderOf_eval_eq_of_injective`,
  `AlgebraicGeometry.orderOf_eval_eq_addOrderOf_of_injective`,
  `AlgebraicGeometry.addOrderOf_pullbackNormHom_dvd`,
  `AlgebraicGeometry.addOrderOf_pullbackNormHom_eq_of_surjective`.
- **Product Hopf ideals and parabolics (`namespace TauCeti.HopfIdeal`)**:
  `TauCeti.HopfIdeal.prodIdeal`, `TauCeti.HopfIdeal.prodIdeal_def`,
  `TauCeti.HopfIdeal.prodIdeal_toIdeal`, `TauCeti.HopfIdeal.prodIdeal_le_iff_toIdeal`,
  `TauCeti.HopfIdeal.prodIdeal_le_iff`, `TauCeti.HopfIdeal.comap_includeLeft_prodIdeal`,
  `TauCeti.HopfIdeal.comap_includeRight_prodIdeal`, `TauCeti.HopfIdeal.prodIdeal_le_prodIdeal_iff`,
  `TauCeti.HopfIdeal.prodIdeal_inj`, `TauCeti.HopfIdeal.prodIdeal_eq_bot_iff`,
  `TauCeti.HopfIdeal.prodIdeal_bot_ne_bot_iff`, `TauCeti.HopfIdeal.quotientProdIdealIso`,
  `TauCeti.HopfIdeal.quotientProdIdealFiniteTypeIso`,
  `TauCeti.HopfIdeal.smooth_quotient_prodIdeal`,
  `TauCeti.HopfIdeal.map_baseChangeHopfIdeal_prodIdeal`,
  `TauCeti.HopfIdeal.IsBorelCandidate.prodIdeal`,
  `TauCeti.HopfIdeal.IsBorelCandidate.comap_includeLeft`,
  `TauCeti.HopfIdeal.IsBorelCandidate.comap_includeRight`,
  `TauCeti.HopfIdeal.IsBorelOverAlgClosed.prodIdeal`,
  `TauCeti.HopfIdeal.IsBorel.prodIdeal`,
  `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.prodIdeal`,
  `TauCeti.HopfIdeal.IsParabolic.prodIdeal`,
  `TauCeti.HopfIdeal.IsParabolic.prodIdeal_bot`,
  `TauCeti.HopfIdeal.IsParabolic.bot_prodIdeal`.
- **Active `[Nontrivial]` witnesses**:
  `AlgebraicGeometry.exists_brauerCohomologyFunctor_real_order_two`,
  `AlgebraicGeometry.brauerCohomologyFunctor_complex_subsingleton`,
  `AlgebraicGeometry.exists_brauerNormalizedInvariant_addOrderOf_eq_two`,
  `TauCeti.HopfIdeal.exists_nontrivial_isParabolic_prodIdeal_bot`,
  `TauCeti.HopfIdeal.exists_not_isParabolic`.
-/

@[expose] public section

universe u v w v₁ v₂

/-! ### 1. Brauer Cohomology Functor and Normalized Order Preservation -/

namespace AlgebraicGeometry

open scoped TensorProduct

section BrauerFunctor

private lemma algebra_eq_of_algebraMap_eq {R A : Type*} [CommSemiring R] [Semiring A]
    (P Q : Algebra R A) (h : ∀ r, @algebraMap R A _ _ P r = @algebraMap R A _ _ Q r) :
    P = Q :=
  Algebra.algebra_ext P Q h

private lemma brauerGroup_baseChange_id_algHom {F K : Type u} [Field F] [Field K] [Algebra F K]
    (x : BrauerGroup.{u, u} K) :
    let _ : Algebra K K := (AlgHom.id F K).toRingHom.toAlgebra
    TauCeti.BrauerGroup.baseChange K K x = x := by
  have heq : (AlgHom.id F K).toRingHom.toAlgebra = Algebra.id K :=
    algebra_eq_of_algebraMap_eq _ _ fun _ ↦ rfl
  change @TauCeti.BrauerGroup.baseChange K _ K _ (AlgHom.id F K).toRingHom.toAlgebra x = x
  have hcongr : @TauCeti.BrauerGroup.baseChange K _ K _ (AlgHom.id F K).toRingHom.toAlgebra x =
      TauCeti.BrauerGroup.baseChange K K x :=
    congrArg (fun inst ↦ @TauCeti.BrauerGroup.baseChange K _ K _ inst x) heq
  rw [hcongr]
  exact DFunLike.congr_fun (TauCeti.BrauerGroup.baseChange_self K) x

/-- The Brauer cohomology functor over a base field `F`, sending each field extension `K / F`
to `Additive (BrauerGroup.{u, u} K)` and each `F`-algebra homomorphism `σ : K →ₐ[F] L`
to Brauer base change along `σ`. -/
noncomputable def brauerCohomologyFunctor (F : Type u) [Field F] :
    CohomologyFunctor.{u, u + 1} F where
  obj K _ _ := Additive (BrauerGroup.{u, u} K)
  map {K L} _ _ _ _ σ :=
    let _ : Algebra K L := σ.toRingHom.toAlgebra
    (TauCeti.BrauerGroup.baseChange K L).toAdditive
  map_id K _ _ x := by
    apply Additive.toMul.injective
    exact brauerGroup_baseChange_id_algHom (F := F) (K := K) (Additive.toMul x)
  map_comp {K L M} _ _ _ _ _ _ τ σ x := by
    let instKL : Algebra K L := σ.toRingHom.toAlgebra
    let instLM : Algebra L M := τ.toRingHom.toAlgebra
    let instKM : Algebra K M := (τ.comp σ).toRingHom.toAlgebra
    let instTower : IsScalarTower K L M :=
      @IsScalarTower.of_algebraMap_eq K L M _ _ _ instKL instLM instKM fun _ ↦ rfl
    apply Additive.toMul.injective
    exact DFunLike.congr_fun
      (@TauCeti.BrauerGroup.baseChange_comp K _ L _ instKL M _ instKM instLM instTower).symm
      (Additive.toMul x)

/-- Definitional unfolding of `brauerCohomologyFunctor`. -/
theorem brauerCohomologyFunctor_def (F : Type u) [Field F] :
    brauerCohomologyFunctor F =
      { obj := fun K _ _ ↦ Additive (BrauerGroup.{u, u} K)
        map := fun {K L} _ _ _ _ σ ↦
          let _ : Algebra K L := σ.toRingHom.toAlgebra
          (TauCeti.BrauerGroup.baseChange K L).toAdditive
        map_id := (brauerCohomologyFunctor F).map_id
        map_comp := (brauerCohomologyFunctor F).map_comp } :=
  rfl

/-- Evaluation of `brauerCohomologyFunctor F` on a field extension `K / F`. -/
@[grind =]
theorem brauerCohomologyFunctor_obj (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K] :
    (brauerCohomologyFunctor F).obj K = Additive (BrauerGroup.{u, u} K) :=
  rfl

/-- Action of `brauerCohomologyFunctor F` on an `F`-algebra homomorphism `σ : K →ₐ[F] L`. -/
@[simp, grind =]
theorem brauerCohomologyFunctor_map (F : Type u) [Field F] {K L : Type u} [Field K] [Algebra F K]
    [Field L] [Algebra F L] (σ : K →ₐ[F] L) :
    (brauerCohomologyFunctor F).map σ =
      let _ : Algebra K L := σ.toRingHom.toAlgebra
      (TauCeti.BrauerGroup.baseChange K L).toAdditive :=
  rfl

/-- When `[Algebra K L] [IsScalarTower F K L]` is already in scope, `brauerCohomologyFunctor`
acts on `IsScalarTower.toAlgHom F K L` by `TauCeti.BrauerGroup.baseChange K L`. -/
theorem brauerCohomologyFunctor_map_of_algebra (F : Type u) [Field F] (K L : Type u) [Field K]
    [Algebra F K] [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    (brauerCohomologyFunctor F).map (IsScalarTower.toAlgHom F K L) =
      (TauCeti.BrauerGroup.baseChange K L).toAdditive := by
  have heq : (IsScalarTower.toAlgHom F K L).toRingHom.toAlgebra = ‹Algebra K L› :=
    algebra_eq_of_algebraMap_eq _ _ fun _ ↦ rfl
  ext x
  apply Additive.toMul.injective
  exact congrArg (fun inst ↦ @TauCeti.BrauerGroup.baseChange K _ L _ inst (Additive.toMul x)) heq

end BrauerFunctor

section NormalizedOrder

variable {F : Type u} [Field F] {T T₁ T₂ : PointedFieldFunctor.{u, v} F}
  {H : CohomologyFunctor.{u, w} F}

/-- Evaluation of normalized cohomological invariants at a fixed torsor class `z : T.obj K` as
an additive group homomorphism `normalizedInvariants T H →+ H.obj K`. -/
def evalNormalizedHom (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    normalizedInvariants T H →+ H.obj K where
  toFun α := α.1.eval K z
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `evalNormalizedHom`. -/
theorem evalNormalizedHom_def (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    (evalNormalizedHom T H K z : normalizedInvariants T H → H.obj K) =
      fun α ↦ α.1.eval K z :=
  rfl

/-- Pointwise evaluation of `evalNormalizedHom`. -/
@[simp, grind =]
theorem evalNormalizedHom_apply (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (K : Type u) [Field K] [Algebra F K] (z : T.obj K)
    (α : normalizedInvariants T H) :
    evalNormalizedHom T H K z α = α.1.eval K z :=
  rfl

/-- Every Brauer-valued cohomological invariant vanishes over any algebraically closed field
extension `K / F`. -/
@[simp]
theorem brauerCohomologyFunctor_eval_eq_zero_of_isAlgClosed
    (α : CohomologicalInvariant T (brauerCohomologyFunctor F))
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] (z : T.obj K) :
    α.eval K z = 0 := by
  have hsub : Subsingleton (BrauerGroup.{u, u} K) :=
    TauCeti.subsingleton_brauerGroup_of_isAlgClosed K
  have hsubAdd : Subsingleton (Additive (BrauerGroup.{u, u} K)) :=
    Additive.toMul.injective.subsingleton
  exact @Subsingleton.elim ((brauerCohomologyFunctor F).obj K) hsubAdd _ _

/-- If `n • α = 0` for a normalized Brauer invariant `α`, then `α(z) ^ n = 1` in
`BrauerGroup K` for every field extension `K / F` and every `z : T.obj K`. -/
theorem pow_eval_eq_one_of_nsmul_eq_zero
    {α : normalizedInvariants T (brauerCohomologyFunctor F)} {n : ℕ} (hn : n • α = 0)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    (Additive.toMul (α := BrauerGroup.{u, u} K) (α.1.eval K z)) ^ n = 1 := by
  have h1 : n • α.1.eval K z = 0 := by
    rw [← evalNormalizedHom_apply, ← map_nsmul, evalNormalizedHom_apply, hn]
    rfl
  exact congrArg (Additive.toMul (α := BrauerGroup.{u, u} K)) h1

/-- Evaluating a normalized Brauer invariant `α` at any `z : T.obj K` produces a Brauer class
killed by `addOrderOf α`. -/
theorem pow_addOrderOf_eval_eq_one
    (α : normalizedInvariants T (brauerCohomologyFunctor F))
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    (Additive.toMul (α := BrauerGroup.{u, u} K) (α.1.eval K z)) ^ addOrderOf α = 1 :=
  pow_eval_eq_one_of_nsmul_eq_zero (addOrderOf_nsmul_eq_zero α) K z

/-- The multiplicative order of `α.1.eval K z` in `BrauerGroup K` divides `addOrderOf α`. -/
theorem orderOf_eval_dvd_addOrderOf
    (α : normalizedInvariants T (brauerCohomologyFunctor F))
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    orderOf (Additive.toMul (α := BrauerGroup.{u, u} K) (α.1.eval K z)) ∣ addOrderOf α :=
  orderOf_dvd_iff_pow_eq_one.mpr (pow_addOrderOf_eval_eq_one α K z)

/-- If evaluation of normalized invariants at `z₀ : T.obj K₀` is injective, then the additive
order of `α.1.eval K₀ z₀` equals `addOrderOf α`. -/
theorem addOrderOf_eval_eq_of_injective
    {K₀ : Type u} [Field K₀] [Algebra F K₀] {z₀ : T.obj K₀}
    (hinj : Function.Injective (evalNormalizedHom T H K₀ z₀))
    (α : normalizedInvariants T H) :
    addOrderOf (α.1.eval K₀ z₀) = addOrderOf α :=
  _root_.addOrderOf_injective (evalNormalizedHom T H K₀ z₀) hinj α

private lemma toMul_zero_brauerObj (K : Type u) [Field K] [Algebra F K] :
    Additive.toMul (α := BrauerGroup.{u, u} K) (0 : (brauerCohomologyFunctor F).obj K) = 1 :=
  rfl

private lemma toMul_add_brauerObj (K : Type u) [Field K] [Algebra F K]
    (x y : (brauerCohomologyFunctor F).obj K) :
    Additive.toMul (α := BrauerGroup.{u, u} K) (x + y) =
      Additive.toMul (α := BrauerGroup.{u, u} K) x *
        Additive.toMul (α := BrauerGroup.{u, u} K) y :=
  rfl

private lemma toMul_nsmul_brauerObj (K : Type u) [Field K] [Algebra F K]
    (n : ℕ) (x : (brauerCohomologyFunctor F).obj K) :
    Additive.toMul (α := BrauerGroup.{u, u} K) (n • x) =
      (Additive.toMul (α := BrauerGroup.{u, u} K) x) ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, toMul_zero_brauerObj]
  | succ n ih => rw [add_nsmul, one_nsmul, toMul_add_brauerObj, ih, pow_succ]

/-- If evaluation of normalized Brauer invariants at `z₀ : T.obj K₀` is injective, then the
multiplicative order of `α.1.eval K₀ z₀` in `BrauerGroup K₀` equals `addOrderOf α`. -/
theorem orderOf_eval_eq_addOrderOf_of_injective
    {K₀ : Type u} [Field K₀] [Algebra F K₀] {z₀ : T.obj K₀}
    (hinj : Function.Injective (evalNormalizedHom T (brauerCohomologyFunctor F) K₀ z₀))
    (α : normalizedInvariants T (brauerCohomologyFunctor F)) :
    orderOf (Additive.toMul (α := BrauerGroup.{u, u} K₀) (α.1.eval K₀ z₀)) =
      addOrderOf α := by
  refine dvd_antisymm (orderOf_eval_dvd_addOrderOf α K₀ z₀) ?_
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  apply hinj
  rw [map_nsmul, map_zero, evalNormalizedHom_apply]
  apply (Additive.toMul (α := BrauerGroup.{u, u} K₀)).injective
  rw [toMul_nsmul_brauerObj, toMul_zero_brauerObj]
  exact pow_orderOf_eq_one _

/-- The additive order of a pulled-back normalized invariant divides the additive order of the
original invariant. -/
theorem addOrderOf_pullbackNormHom_dvd (φ : TorsorFunctorMorphism T₁ T₂)
    (α : normalizedInvariants T₂ H) :
    addOrderOf (pullbackNormHom φ α) ∣ addOrderOf α := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

/-- Pullback along a componentwise-surjective `TorsorFunctorMorphism` preserves the additive
order of every normalized invariant. -/
theorem addOrderOf_pullbackNormHom_eq_of_surjective (φ : TorsorFunctorMorphism T₁ T₂)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (α : normalizedInvariants T₂ H) :
    addOrderOf (pullbackNormHom φ α) = addOrderOf α :=
  _root_.addOrderOf_injective (pullbackNormHom φ)
    (pullbackNormHom_injective_of_surjective φ hSurj) α

end NormalizedOrder

end AlgebraicGeometry

/-! ### 2. Product Hopf Ideals, Borel Subgroups, and Parabolics -/

namespace TauCeti.HopfIdeal

open CategoryTheory TensorProduct

section ProductIdeal

variable {R : Type u} [CommRing R]
variable {H₁ : Type v₁} {H₂ : Type v₂} [CommRing H₁] [CommRing H₂]
variable [HopfAlgebra R H₁] [HopfAlgebra R H₂]

/-- The product Hopf ideal `I₁ ⊠ I₂` in `H₁ ⊗[R] H₂` cutting out the direct product of
the closed subgroup schemes defined by `I₁` and `I₂`: generated by the left inclusion of `I₁`
and the right inclusion of `I₂`. -/
noncomputable def prodIdeal (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    HopfIdeal R (H₁ ⊗[R] H₂) :=
  I₁.map Bialgebra.TensorProduct.includeLeft ⊔
    I₂.map Bialgebra.TensorProduct.includeRight

/-- Definitional unfolding of `prodIdeal`. -/
theorem prodIdeal_def (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    prodIdeal I₁ I₂ =
      I₁.map Bialgebra.TensorProduct.includeLeft ⊔
        I₂.map Bialgebra.TensorProduct.includeRight :=
  rfl

/-- The underlying ideal of `prodIdeal I₁ I₂` is the join of the left and right tensor
ideals. -/
@[simp]
theorem prodIdeal_toIdeal (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (prodIdeal I₁ I₂).toIdeal =
      Ideal.leftTensorIdeal R H₂ I₁.toIdeal ⊔ Ideal.rightTensorIdeal R H₁ I₂.toIdeal := by
  rw [prodIdeal_def, sup_toIdeal, map_toIdeal, map_toIdeal, Ideal.leftTensorIdeal_def,
    Ideal.rightTensorIdeal_def]
  have hL : (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
      H₁ →+* H₁ ⊗[R] H₂) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H₁) (B := H₂)).toRingHom := by
    ext x
    exact Bialgebra.TensorProduct.includeLeft_apply (R := R) (H₁ := H₁) (H₂ := H₂) x
  have hR : (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂) :
      H₂ →+* H₁ ⊗[R] H₂) =
      (Algebra.TensorProduct.includeRight (R := R) (A := H₁) (B := H₂)).toRingHom := by
    ext y
    exact Bialgebra.TensorProduct.includeRight_apply (R := R) (H₁ := H₁) (H₂ := H₂) y
  rw [hL, hR]

/-- A pure tensor `x ⊗ₜ y` with `x ∈ I₁` belongs to `prodIdeal I₁ I₂`. -/
theorem tmul_mem_prodIdeal_left {I₁ : HopfIdeal R H₁} (I₂ : HopfIdeal R H₂) {x : H₁}
    (hx : x ∈ I₁) (y : H₂) : x ⊗ₜ[R] y ∈ prodIdeal I₁ I₂ := by
  rw [← mem_toIdeal, prodIdeal_toIdeal]
  exact Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal R H₂ (mem_toIdeal.mpr hx) y)

/-- A pure tensor `x ⊗ₜ y` with `y ∈ I₂` belongs to `prodIdeal I₁ I₂`. -/
theorem tmul_mem_prodIdeal_right (I₁ : HopfIdeal R H₁) {I₂ : HopfIdeal R H₂}
    (x : H₁) {y : H₂} (hy : y ∈ I₂) : x ⊗ₜ[R] y ∈ prodIdeal I₁ I₂ := by
  rw [← mem_toIdeal, prodIdeal_toIdeal]
  exact Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal R H₁ x (mem_toIdeal.mpr hy))

/-- Monotonicity of `prodIdeal` in both arguments. -/
theorem prodIdeal_mono {I₁ J₁ : HopfIdeal R H₁} {I₂ J₂ : HopfIdeal R H₂}
    (h₁ : I₁ ≤ J₁) (h₂ : I₂ ≤ J₂) : prodIdeal I₁ I₂ ≤ prodIdeal J₁ J₂ :=
  sup_le_sup (map_mono _ h₁) (map_mono _ h₂)

/-- Ideal-level universal property of `prodIdeal` over any commutative ring. -/
theorem prodIdeal_le_iff_toIdeal (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂)
    (J : HopfIdeal R (H₁ ⊗[R] H₂)) :
    prodIdeal I₁ I₂ ≤ J ↔
      I₁.toIdeal ≤ J.toIdeal.comap
          (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
            H₁ →+* H₁ ⊗[R] H₂) ∧
        I₂.toIdeal ≤ J.toIdeal.comap
          (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂) :
            H₂ →+* H₁ ⊗[R] H₂) := by
  rw [prodIdeal_def, sup_le_iff, map_le_iff, map_le_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ hx ↦ h₁ hx, fun _ hy ↦ h₂ hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun _ hx ↦ h₁ hx, fun _ hy ↦ h₂ hy⟩⟩

private theorem comap_toIdeal_includeLeft_prodIdeal
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (prodIdeal I₁ I₂).toIdeal.comap
        (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
          H₁ →+* H₁ ⊗[R] H₂) = I₁.toIdeal := by
  refine le_antisymm ?_ ((prodIdeal_le_iff_toIdeal I₁ I₂ (prodIdeal I₁ I₂)).mp le_rfl).1
  intro x hx
  have hmem : Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂) x ∈
      (prodIdeal I₁ I₂).toIdeal := Ideal.mem_comap.mp hx
  have hproj : Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)
      (Bialgebra.TensorProduct.includeLeft x) ∈
      Ideal.map (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
        H₁ ⊗[R] H₂ →+* H₁) (prodIdeal I₁ I₂).toIdeal :=
    Ideal.mem_map_of_mem _ hmem
  rw [← BialgHom.comp_apply, Bialgebra.TensorProduct.projectLeft_comp_includeLeft,
    BialgHom.id_apply] at hproj
  have hle : Ideal.map
      (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
        H₁ ⊗[R] H₂ →+* H₁) (prodIdeal I₁ I₂).toIdeal ≤ I₁.toIdeal := by
    rw [prodIdeal_toIdeal, Ideal.leftTensorIdeal_def, Ideal.rightTensorIdeal_def, Ideal.map_sup,
      Ideal.map_map, Ideal.map_map]
    refine sup_le ?_ ?_
    · have hcomp : ((Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂) :
          H₁ ⊗[R] H₂ →+* H₁).comp
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H₁) (B := H₂)).toRingHom) =
          RingHom.id H₁ := by
        ext a
        change Bialgebra.TensorProduct.projectLeft (R := R) (a ⊗ₜ[R] (1 : H₂)) = a
        simp
      rw [hcomp, Ideal.map_id]
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      change Bialgebra.TensorProduct.projectLeft (R := R) ((1 : H₁) ⊗ₜ[R] y) ∈ I₁.toIdeal
      rw [Bialgebra.TensorProduct.projectLeft_tmul, I₂.counit_eq_zero (mem_toIdeal.mp hy),
        zero_smul]
      exact Ideal.zero_mem _
  exact hle hproj

private theorem comap_toIdeal_includeRight_prodIdeal
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (prodIdeal I₁ I₂).toIdeal.comap
        (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂) :
          H₂ →+* H₁ ⊗[R] H₂) = I₂.toIdeal := by
  refine le_antisymm ?_ ((prodIdeal_le_iff_toIdeal I₁ I₂ (prodIdeal I₁ I₂)).mp le_rfl).2
  intro y hy
  have hmem : Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂) y ∈
      (prodIdeal I₁ I₂).toIdeal := Ideal.mem_comap.mp hy
  have hproj : Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂)
      (Bialgebra.TensorProduct.includeRight y) ∈
      Ideal.map (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂) :
        H₁ ⊗[R] H₂ →+* H₂) (prodIdeal I₁ I₂).toIdeal :=
    Ideal.mem_map_of_mem _ hmem
  rw [← BialgHom.comp_apply, Bialgebra.TensorProduct.projectRight_comp_includeRight,
    BialgHom.id_apply] at hproj
  have hle : Ideal.map
      (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂) :
        H₁ ⊗[R] H₂ →+* H₂) (prodIdeal I₁ I₂).toIdeal ≤ I₂.toIdeal := by
    rw [prodIdeal_toIdeal, Ideal.leftTensorIdeal_def, Ideal.rightTensorIdeal_def, Ideal.map_sup,
      Ideal.map_map, Ideal.map_map]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change Bialgebra.TensorProduct.projectRight (R := R) (x ⊗ₜ[R] (1 : H₂)) ∈ I₂.toIdeal
      rw [Bialgebra.TensorProduct.projectRight_tmul, I₁.counit_eq_zero (mem_toIdeal.mp hx),
        zero_smul]
      exact Ideal.zero_mem _
    · have hcomp : ((Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂) :
          H₁ ⊗[R] H₂ →+* H₂).comp
          (Algebra.TensorProduct.includeRight (R := R) (A := H₁) (B := H₂)).toRingHom) =
          RingHom.id H₂ := by
        ext b
        change Bialgebra.TensorProduct.projectRight (R := R) ((1 : H₁) ⊗ₜ[R] b) = b
        simp
      rw [hcomp, Ideal.map_id]
  exact hle hproj

/-- Order on product Hopf ideals agrees with componentwise order. -/
@[simp]
theorem prodIdeal_le_prodIdeal_iff {I₁ J₁ : HopfIdeal R H₁} {I₂ J₂ : HopfIdeal R H₂} :
    prodIdeal I₁ I₂ ≤ prodIdeal J₁ J₂ ↔ I₁ ≤ J₁ ∧ I₂ ≤ J₂ := by
  constructor
  · intro h
    have hto : (prodIdeal I₁ I₂).toIdeal ≤ (prodIdeal J₁ J₂).toIdeal :=
      toIdeal_le_toIdeal.mpr h
    refine ⟨toIdeal_le_toIdeal.mp ?_, toIdeal_le_toIdeal.mp ?_⟩
    · rw [← comap_toIdeal_includeLeft_prodIdeal I₁ I₂,
        ← comap_toIdeal_includeLeft_prodIdeal J₁ J₂]
      exact Ideal.comap_mono hto
    · rw [← comap_toIdeal_includeRight_prodIdeal I₁ I₂,
        ← comap_toIdeal_includeRight_prodIdeal J₁ J₂]
      exact Ideal.comap_mono hto
  · rintro ⟨h₁, h₂⟩
    exact prodIdeal_mono h₁ h₂

/-- `prodIdeal` is injective in both factors. -/
theorem prodIdeal_inj {I₁ J₁ : HopfIdeal R H₁} {I₂ J₂ : HopfIdeal R H₂} :
    prodIdeal I₁ I₂ = prodIdeal J₁ J₂ ↔ I₁ = J₁ ∧ I₂ = J₂ := by
  simp only [le_antisymm_iff, prodIdeal_le_prodIdeal_iff]
  tauto

/-- The product of the two zero Hopf ideals is zero. -/
@[simp]
theorem prodIdeal_bot_bot :
    prodIdeal (⊥ : HopfIdeal R H₁) (⊥ : HopfIdeal R H₂) = ⊥ := by
  simp [prodIdeal]

/-- `prodIdeal I₁ I₂ = ⊥` if and only if both `I₁ = ⊥` and `I₂ = ⊥`. -/
@[simp]
theorem prodIdeal_eq_bot_iff (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    prodIdeal I₁ I₂ = ⊥ ↔ I₁ = ⊥ ∧ I₂ = ⊥ := by
  simpa only [prodIdeal_bot_bot] using
    prodIdeal_inj (I₁ := I₁) (J₁ := ⊥) (I₂ := I₂) (J₂ := ⊥)

/-- Properness criterion for a factor-product closed subgroup `P₁ × G₂`:
`prodIdeal I₁ ⊥ ≠ ⊥` if and only if `I₁ ≠ ⊥`. -/
theorem prodIdeal_bot_ne_bot_iff (I₁ : HopfIdeal R H₁) :
    prodIdeal I₁ (⊥ : HopfIdeal R H₂) ≠ ⊥ ↔ I₁ ≠ ⊥ := by
  simp [prodIdeal_eq_bot_iff]

end ProductIdeal

section ProductComapField

variable {k : Type u} [Field k]
variable {H₁ : Type v₁} {H₂ : Type v₂} [CommRing H₁] [CommRing H₂]
variable [HopfAlgebra k H₁] [HopfAlgebra k H₂]

/-- Universal property of `prodIdeal` over a field in terms of `HopfIdeal.comap`. -/
theorem prodIdeal_le_iff (I₁ : HopfIdeal k H₁) (I₂ : HopfIdeal k H₂)
    (J : HopfIdeal k (H₁ ⊗[k] H₂)) :
    prodIdeal I₁ I₂ ≤ J ↔
      I₁ ≤ J.comap Bialgebra.TensorProduct.includeLeft ∧
        I₂ ≤ J.comap Bialgebra.TensorProduct.includeRight := by
  rw [prodIdeal_le_iff_toIdeal, ← toIdeal_le_toIdeal, ← toIdeal_le_toIdeal,
    comap_toIdeal, comap_toIdeal]

/-- Retracting `prodIdeal I₁ I₂` along the left coordinate inclusion recovers `I₁`. -/
@[simp]
theorem comap_includeLeft_prodIdeal (I₁ : HopfIdeal k H₁) (I₂ : HopfIdeal k H₂) :
    (prodIdeal I₁ I₂).comap Bialgebra.TensorProduct.includeLeft = I₁ := by
  apply ext
  intro x
  rw [← mem_toIdeal, ← mem_toIdeal, comap_toIdeal, comap_toIdeal_includeLeft_prodIdeal]

/-- Retracting `prodIdeal I₁ I₂` along the right coordinate inclusion recovers `I₂`. -/
@[simp]
theorem comap_includeRight_prodIdeal (I₁ : HopfIdeal k H₁) (I₂ : HopfIdeal k H₂) :
    (prodIdeal I₁ I₂).comap Bialgebra.TensorProduct.includeRight = I₂ := by
  apply ext
  intro y
  rw [← mem_toIdeal, ← mem_toIdeal, comap_toIdeal, comap_toIdeal_includeRight_prodIdeal]

end ProductComapField

section QuotientIso

variable {R : Type u} [CommRing R]

/-- The quotient coordinate Hopf algebra of `H₁ ⊗[R] H₂` by `prodIdeal I₁ I₂` is
isomorphic to `(H₁ ⧸ I₁) ⊗[R] (H₂ ⧸ I₂)`. -/
noncomputable def quotientProdIdealIso
    (H₁ H₂ : _root_.CommHopfAlgCat.{v} R)
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    CommHopfAlgCat.quotient
        (_root_.CommHopfAlgCat.of R (H₁ ⊗[R] H₂)) (prodIdeal I₁ I₂) ≅
      _root_.CommHopfAlgCat.of R
        ((CommHopfAlgCat.quotient H₁ I₁) ⊗[R] (CommHopfAlgCat.quotient H₂ I₂)) := by
  let q₁ := Bialgebra.Quotient.mkBialgHom (R := R) I₁.toIdeal
  let q₂ := Bialgebra.Quotient.mkBialgHom (R := R) I₂.toIdeal
  let q : _root_.CommHopfAlgCat.of R (H₁ ⊗[R] H₂) ⟶
      _root_.CommHopfAlgCat.of R
        ((CommHopfAlgCat.quotient H₁ I₁) ⊗[R] (CommHopfAlgCat.quotient H₂ I₂)) :=
    _root_.CommHopfAlgCat.ofHom (_root_.Bialgebra.TensorProduct.map q₁ q₂)
  have hsurj : Function.Surjective q.hom := by
    change Function.Surjective
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁.toIdeal)
        (Ideal.Quotient.mkₐ R I₂.toIdeal))
    exact Algebra.TensorProduct.map_surjective _ _
      (Ideal.Quotient.mkₐ_surjective R I₁.toIdeal)
      (Ideal.Quotient.mkₐ_surjective R I₂.toIdeal)
  have hker : kerOfSurjective q.hom hsurj = prodIdeal I₁ I₂ := by
    apply ext
    intro x
    rw [← mem_toIdeal, ← mem_toIdeal, kerOfSurjective_toIdeal, prodIdeal_toIdeal]
    change x ∈ RingHom.ker (Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ R I₁.toIdeal) (Ideal.Quotient.mkₐ R I₂.toIdeal)) ↔ _
    rw [AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
      _ _ (Ideal.Quotient.mkₐ_surjective R I₁.toIdeal)
      (Ideal.Quotient.mkₐ_surjective R I₂.toIdeal),
      AlgHom.ker_coe, AlgHom.ker_coe, Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
  exact CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq q hsurj hker

/-- Finite-type version of `quotientProdIdealIso`. -/
noncomputable def quotientProdIdealFiniteTypeIso
    (H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, v} R)
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
        (prodIdeal I₁ I₂) ≅
      FiniteTypeCommHopfAlgCat.tensorProduct
        (FiniteTypeCommHopfAlgCat.quotient H₁ I₁)
        (FiniteTypeCommHopfAlgCat.quotient H₂ I₂) :=
  ObjectProperty.isoMk _ (quotientProdIdealIso H₁.obj H₂.obj I₁ I₂)

/-- The product of two smooth closed subgroups is smooth. -/
theorem smooth_quotient_prodIdeal
    {H₁ H₂ : _root_.CommHopfAlgCat.{v} R} {I₁ : HopfIdeal R H₁} {I₂ : HopfIdeal R H₂}
    (h₁ : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H₁ I₁))
    (h₂ : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H₂ I₂)) :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient
        (_root_.CommHopfAlgCat.of R (H₁ ⊗[R] H₂)) (prodIdeal I₁ I₂)) :=
  (smoothCommHopfAlgProperty R).prop_of_iso (quotientProdIdealIso H₁ H₂ I₁ I₂).symm
    (smoothCommHopfAlgProperty.tensorProduct _ _ h₁ h₂)

/-- Scalar extension commutes with `prodIdeal` across `baseChangeTensorProductIso`. -/
theorem map_baseChangeHopfIdeal_prodIdeal
    (K : Type w) [CommRing K] [Algebra R K]
    (H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, v} R)
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (prodIdeal I₁ I₂)).map
        (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).hom) =
      prodIdeal (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₁)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₂) := by
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  let f := FiniteTypeCommHopfAlgCat.toBialgHom e.hom
  have hfx : ∀ x : H₁, f ((1 : K) ⊗ₜ[R] (x ⊗ₜ[R] (1 : H₂))) =
      ((1 : K) ⊗ₜ[R] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] (1 : H₂)) := by
    intro x
    change (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        ((1 : K) ⊗ₜ[R] (x ⊗ₜ[R] (1 : H₂))) = _
    rw [FiniteTypeCommHopfAlgCat.toBialgHom_baseChangeTensorProductIso_hom]
    exact Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul R K H₁ H₂ 1 x 1
  have hfy : ∀ y : H₂, f ((1 : K) ⊗ₜ[R] ((1 : H₁) ⊗ₜ[R] y)) =
      ((1 : K) ⊗ₜ[R] (1 : H₁)) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] y) := by
    intro y
    change (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        ((1 : K) ⊗ₜ[R] ((1 : H₁) ⊗ₜ[R] y)) = _
    rw [FiniteTypeCommHopfAlgCat.toBialgHom_baseChangeTensorProductIso_hom]
    exact Bialgebra.TensorProduct.baseChangeTensorBialgEquiv_tmul R K H₁ H₂ 1 1 y
  refine le_antisymm ?_ ?_
  · rw [← toIdeal_le_toIdeal, map_toIdeal, Ideal.map_le_iff_le_comap,
      CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro z hz
    change z ∈ (prodIdeal I₁ I₂).toIdeal at hz
    rw [Ideal.mem_comap, Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply]
    change (f ((1 : K) ⊗ₜ[R] z)) ∈ (prodIdeal _ _).toIdeal
    have hz' : z ∈ (Ideal.map (Algebra.TensorProduct.includeLeft
          (R := R) (S := R) (A := H₁) (B := H₂)).toRingHom I₁.toIdeal ⊔
        Ideal.map (Algebra.TensorProduct.includeRight
          (R := R) (A := H₁) (B := H₂)).toRingHom I₂.toIdeal) := by
      rw [← Ideal.leftTensorIdeal_def, ← Ideal.rightTensorIdeal_def, ← prodIdeal_toIdeal]
      exact hz
    have hle : (Ideal.map (Algebra.TensorProduct.includeLeft
          (R := R) (S := R) (A := H₁) (B := H₂)).toRingHom I₁.toIdeal ⊔
        Ideal.map (Algebra.TensorProduct.includeRight
          (R := R) (A := H₁) (B := H₂)).toRingHom I₂.toIdeal) ≤
        ((prodIdeal (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₁)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₂)).toIdeal.comap
            (f.toAlgHom.toRingHom.comp (Algebra.TensorProduct.includeRight
              (R := R) (A := K) (B := H₁ ⊗[R] H₂)).toRingHom)) := by
      rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · change f ((1 : K) ⊗ₜ[R] (x ⊗ₜ[R] (1 : H₂))) ∈ (prodIdeal _ _).toIdeal
        rw [hfx x, mem_toIdeal]
        refine tmul_mem_prodIdeal_left _ ?_ _
        rw [← mem_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
        exact Ideal.mem_map_of_mem _ hx
      · change f ((1 : K) ⊗ₜ[R] ((1 : H₁) ⊗ₜ[R] y)) ∈ (prodIdeal _ _).toIdeal
        rw [hfy y, mem_toIdeal]
        refine tmul_mem_prodIdeal_right _ _ ?_
        rw [← mem_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
        exact Ideal.mem_map_of_mem _ hy
    exact hle hz'
  · rw [← toIdeal_le_toIdeal, prodIdeal_toIdeal, sup_le_iff,
      Ideal.leftTensorIdeal_le_iff, Ideal.rightTensorIdeal_le_iff]
    refine ⟨?_, ?_⟩
    · rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      change (((1 : K) ⊗ₜ[R] x) ⊗ₜ[K] (1 : K ⊗[R] H₂)) ∈
          ((CommHopfAlgCat.baseChangeHopfIdeal (K := K) (prodIdeal I₁ I₂)).map f).toIdeal
      rw [Algebra.TensorProduct.one_def, ← hfx x, map_toIdeal]
      refine Ideal.mem_map_of_mem _ ?_
      rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
      exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr (tmul_mem_prodIdeal_left I₂ hx 1))
    · rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
      intro y hy
      change ((1 : K ⊗[R] H₁) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] y)) ∈
          ((CommHopfAlgCat.baseChangeHopfIdeal (K := K) (prodIdeal I₁ I₂)).map f).toIdeal
      rw [Algebra.TensorProduct.one_def, ← hfy y, map_toIdeal]
      refine Ideal.mem_map_of_mem _ ?_
      rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
      exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr (tmul_mem_prodIdeal_right I₁ 1 hy))

end QuotientIso

section BorelAndParabolic

variable {k : Type u} [Field k]

/-- The product of two Borel candidates is a Borel candidate. -/
theorem IsBorelCandidate.prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I₁ : HopfIdeal k H₁} {I₂ : HopfIdeal k H₂}
    (h₁ : IsBorelCandidate k H₁ I₁) (h₂ : IsBorelCandidate k H₂ I₂) :
    IsBorelCandidate k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
      (HopfIdeal.prodIdeal I₁ I₂) := by
  let iso := quotientProdIdealIso H₁.obj H₂.obj I₁ I₂
  refine IsBorelCandidate.mk ?_ ?_ ?_
  · exact smooth_quotient_prodIdeal h₁.smooth h₂.smooth
  · exact (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso iso.symm
      (geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _
        h₁.geometricallyConnected h₂.geometricallyConnected)
  · refine (geometricallySolvablePointsCommHopfAlgProperty k).prop_of_iso iso.symm ?_
    exact (geometricallySolvablePointsCommHopfAlgProperty_tensorProduct_iff k _ _).mpr
      ⟨h₁.geometricallySolvable, h₂.geometricallySolvable⟩

/-- The scheme-theoretic projection of a Borel candidate in `H₁ ⊗[k] H₂` to the first factor
is a Borel candidate in `H₁`. -/
theorem IsBorelCandidate.comap_includeLeft
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : IsBorelCandidate k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) J) :
    IsBorelCandidate k H₁
      (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂))) := by
  let f : H₁.obj ⟶ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (_root_.CommHopfAlgCat.{u} k)).map
      (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂)
  let g : H₁.obj ⟶ CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj J :=
    f ≫ CommHopfAlgCat.mkQuotient _ J
  have hker : ker g.hom =
      J.comap (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂)) := by
    simp only [g, _root_.CommHopfAlgCat.hom_comp, ker_comp,
      CommHopfAlgCat.hom_mkQuotient, ker_mkBialgHom J]
    rfl
  have hsmooth : smoothCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    smoothCommHopfAlgProperty.image g hJ.smooth
  have hsolv : geometricallySolvablePointsCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    geometricallySolvablePointsCommHopfAlgProperty.of_injective_of_smooth
      (CommHopfAlgCat.imageι g) (CommHopfAlgCat.imageι_injective g)
      ((smoothCommHopfAlgProperty_iff _).mp hJ.smooth) hJ.geometricallySolvable
  have hconn : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    geometricallyConnectedCommHopfAlgProperty.image g hJ.geometricallyConnected
  rw [CommHopfAlgCat.image, hker] at hsmooth hsolv hconn
  exact IsBorelCandidate.mk hsmooth hconn hsolv

/-- The scheme-theoretic projection of a Borel candidate in `H₁ ⊗[k] H₂` to the second factor
is a Borel candidate in `H₂`. -/
theorem IsBorelCandidate.comap_includeRight
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : IsBorelCandidate k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) J) :
    IsBorelCandidate k H₂
      (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂))) := by
  let f : H₂.obj ⟶ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (_root_.CommHopfAlgCat.{u} k)).map
      (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂)
  let g : H₂.obj ⟶ CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj J :=
    f ≫ CommHopfAlgCat.mkQuotient _ J
  have hker : ker g.hom =
      J.comap (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂)) := by
    simp only [g, _root_.CommHopfAlgCat.hom_comp, ker_comp,
      CommHopfAlgCat.hom_mkQuotient, ker_mkBialgHom J]
    rfl
  have hsmooth : smoothCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    smoothCommHopfAlgProperty.image g hJ.smooth
  have hsolv : geometricallySolvablePointsCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    geometricallySolvablePointsCommHopfAlgProperty.of_injective_of_smooth
      (CommHopfAlgCat.imageι g) (CommHopfAlgCat.imageι_injective g)
      ((smoothCommHopfAlgProperty_iff _).mp hJ.smooth) hJ.geometricallySolvable
  have hconn : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    geometricallyConnectedCommHopfAlgProperty.image g hJ.geometricallyConnected
  rw [CommHopfAlgCat.image, hker] at hsmooth hsolv hconn
  exact IsBorelCandidate.mk hsmooth hconn hsolv

/-- Over an algebraically closed field, the product of two Borel subgroups is a Borel
subgroup. -/
theorem IsBorelOverAlgClosed.prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B₁ : HopfIdeal k H₁} {B₂ : HopfIdeal k H₂}
    (hB₁ : IsBorelOverAlgClosed k H₁ B₁) (hB₂ : IsBorelOverAlgClosed k H₂ B₂) :
    IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
      (HopfIdeal.prodIdeal B₁ B₂) := by
  have hB₁' := (isBorelOverAlgClosed_iff k H₁ B₁).mp hB₁
  have hB₂' := (isBorelOverAlgClosed_iff k H₂ B₂).mp hB₂
  rw [isBorelOverAlgClosed_iff]
  refine ⟨hB₁'.1, ⟨hB₁'.2.prop.prodIdeal hB₂'.2.prop, ?_⟩⟩
  intro J hJ hJle
  have hL :
      J.comap
        (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) ≤ B₁ := by
    simpa only [comap_includeLeft_prodIdeal] using
      comap_mono (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) hJle
  have hR :
      J.comap
        (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) ≤ B₂ := by
    simpa only [comap_includeRight_prodIdeal] using
      comap_mono (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) hJle
  exact (prodIdeal_le_iff B₁ B₂ J).mpr
    ⟨hB₁'.2.le_of_le hJ.comap_includeLeft hL, hB₂'.2.le_of_le hJ.comap_includeRight hR⟩

/-- Over an arbitrary field, the product of two Borel subgroups is a Borel subgroup. -/
theorem IsBorel.prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B₁ : HopfIdeal k H₁} {B₂ : HopfIdeal k H₂}
    (hB₁ : IsBorel k H₁.obj B₁) (hB₂ : IsBorel k H₂.obj B₂) :
    @IsBorel k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
      (HopfIdeal.prodIdeal B₁ B₂) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  have hB₁' : IsBorelOverAlgClosed (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) B₁) :=
    (isBorel_iff_isBorelOverAlgClosed_baseChange k H₁.obj B₁).mp hB₁
  have hB₂' : IsBorelOverAlgClosed (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₂)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) B₂) :=
    (isBorel_iff_isBorelOverAlgClosed_baseChange k H₂.obj B₂).mp hB₂
  exact (isBorel_iff_isBorelOverAlgClosed_baseChange k
    (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj (HopfIdeal.prodIdeal B₁ B₂)).mpr
    (IsBorelOverAlgClosed.of_map_eq
      (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso (AlgebraicClosure k) H₁ H₂)
      (map_baseChangeHopfIdeal_prodIdeal (AlgebraicClosure k) H₁ H₂ B₁ B₂)
      (IsBorelOverAlgClosed.prodIdeal hB₁' hB₂'))

/-- Over an algebraically closed field, the product of two parabolic subgroups is parabolic. -/
theorem IsParabolicOverAlgClosed.prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I₁ : HopfIdeal k H₁} {I₂ : HopfIdeal k H₂}
    (hI₁ : IsParabolicOverAlgClosed k H₁ I₁) (hI₂ : IsParabolicOverAlgClosed k H₂ I₂) :
    IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
      (HopfIdeal.prodIdeal I₁ I₂) := by
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.exists_le_isBorelOverAlgClosed
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.exists_le_isBorelOverAlgClosed
  rw [isParabolicOverAlgClosed_iff]
  refine ⟨hI₁.isAlgClosed, smooth_quotient_prodIdeal hI₁.smooth hI₂.smooth,
    HopfIdeal.prodIdeal B₁ B₂, IsBorelOverAlgClosed.prodIdeal hB₁ hB₂,
    prodIdeal_mono hI₁B₁ hI₂B₂⟩

/-- Over an arbitrary field, the product of two parabolic subgroups is parabolic. -/
theorem IsParabolic.prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I₁ : HopfIdeal k H₁} {I₂ : HopfIdeal k H₂}
    (hI₁ : IsParabolic k H₁.obj I₁) (hI₂ : IsParabolic k H₂.obj I₂) :
    @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
      (HopfIdeal.prodIdeal I₁ I₂) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  refine (@isParabolic_iff k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj _
    (HopfIdeal.prodIdeal I₁ I₂)).mpr
      ⟨smooth_quotient_prodIdeal hI₁.smooth hI₂.smooth, ?_⟩
  let K := AlgebraicClosure k
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.exists_le_isBorelOverAlgClosed
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.exists_le_isBorelOverAlgClosed
  let f := FiniteTypeCommHopfAlgCat.toBialgHom e.hom
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso e.hom
  refine ⟨(HopfIdeal.prodIdeal B₁ B₂).comapOfSurjective f hf.2,
    (IsBorelOverAlgClosed.prodIdeal hB₁ hB₂).comapOfIso e, ?_⟩
  have hmap : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (HopfIdeal.prodIdeal I₁ I₂)).map f =
      HopfIdeal.prodIdeal (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₁)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₂) :=
    map_baseChangeHopfIdeal_prodIdeal K H₁ H₂ I₁ I₂
  calc
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (HopfIdeal.prodIdeal I₁ I₂) =
        (HopfIdeal.prodIdeal (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₁)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I₂)).comapOfSurjective f hf.2 := by
      rw [← hmap]
      exact (comapOfSurjective_map_of_bijective _ f hf).symm
    _ ≤ (HopfIdeal.prodIdeal B₁ B₂).comapOfSurjective f hf.2 :=
      comapOfSurjective_mono f hf.2 (prodIdeal_mono hI₁B₁ hI₂B₂)

/-- If `I₁` defines a parabolic subgroup of `G₁` and `G₂` is smooth, then `prodIdeal I₁ ⊥`
defines the parabolic subgroup `P₁ × G₂` of `G₁ × G₂`. -/
theorem IsParabolic.prodIdeal_bot
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k} {I₁ : HopfIdeal k H₁}
    (hI₁ : IsParabolic k H₁.obj I₁) (hH₂ : smoothCommHopfAlgProperty k H₂.obj) :
    @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
      (HopfIdeal.prodIdeal I₁ (⊥ : HopfIdeal k H₂)) :=
  IsParabolic.prodIdeal hI₁ ((isParabolic_bot_iff H₂.obj).mpr hH₂)

/-- If `G₁` is smooth and `I₂` defines a parabolic subgroup of `G₂`, then `prodIdeal ⊥ I₂`
defines the parabolic subgroup `G₁ × P₂` of `G₁ × G₂`. -/
theorem IsParabolic.bot_prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k} {I₂ : HopfIdeal k H₂}
    (hH₁ : smoothCommHopfAlgProperty k H₁.obj) (hI₂ : IsParabolic k H₂.obj I₂) :
    @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
      (HopfIdeal.prodIdeal (⊥ : HopfIdeal k H₁) I₂) :=
  IsParabolic.prodIdeal ((isParabolic_bot_iff H₁.obj).mpr hH₁) hI₂

end BorelAndParabolic

end TauCeti.HopfIdeal

/-! ### 3. Active `[Nontrivial]` Witnesses -/

namespace AlgebraicGeometry

open scoped Quaternion

/-- Positive `[Nontrivial]` Brauer witness: `(brauerCohomologyFunctor ℝ).obj ℝ` has a nonzero
element of exact additive order `2` (the Hamilton quaternion class `[ℍ[ℝ]]`). -/
theorem exists_brauerCohomologyFunctor_real_order_two :
    ∃ x : (brauerCohomologyFunctor ℝ).obj ℝ, x ≠ 0 ∧ addOrderOf x = 2 := by
  let q : (brauerCohomologyFunctor ℝ).obj ℝ :=
    Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]))
  refine ⟨q, fun h0 ↦ TauCeti.Quaternion.mk_ne_one (congrArg Additive.toMul h0), ?_⟩
  change addOrderOf (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]))) = 2
  rw [addOrderOf_ofMul_eq_orderOf]
  exact TauCeti.Quaternion.orderOf_mk_eq_two

/-- Vanishing `[Nontrivial]` Brauer witness: `(brauerCohomologyFunctor ℝ).obj ℂ` is a
subsingleton, and base change from `ℝ` to `ℂ` kills every Brauer class. -/
theorem brauerCohomologyFunctor_complex_subsingleton :
    Subsingleton ((brauerCohomologyFunctor ℝ).obj ℂ) ∧
      (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ ℂ) = 0 := by
  have hsub : Subsingleton (BrauerGroup.{0, 0} ℂ) :=
    TauCeti.subsingleton_brauerGroup_of_isAlgClosed ℂ
  have hsubAdd : Subsingleton (Additive (BrauerGroup.{0, 0} ℂ)) :=
    Additive.toMul.injective.subsingleton
  refine ⟨?_, ?_⟩
  · rw [brauerCohomologyFunctor_obj]
    exact hsubAdd
  · ext x
    exact @Subsingleton.elim (Additive (BrauerGroup.{0, 0} ℂ)) hsubAdd _ _

private abbrev zmodTwoRealFun : PointedFieldFunctor.{0, 0} ℝ where
  obj _ _ _ := ZMod 2
  triv _ _ _ := 0
  map _ x := x
  map_triv _ := rfl
  map_id _ _ _ _ := rfl
  map_comp _ _ _ := rfl

private noncomputable def realQuatNormalizedInv :
    normalizedInvariants zmodTwoRealFun (brauerCohomologyFunctor ℝ) :=
  let q₀ : (brauerCohomologyFunctor ℝ).obj ℝ :=
    Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]))
  ⟨{ eval := fun K _ _ z ↦
       if (z : ZMod 2) = 0 then 0
       else (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ K) q₀
     map_eval := fun {K L} _ _ _ _ σ z ↦ by
       by_cases hz : (z : ZMod 2) = 0
       · change (if (z : ZMod 2) = 0 then 0 else _) = (brauerCohomologyFunctor ℝ).map σ
             (if (z : ZMod 2) = 0 then 0 else _)
         simp only [hz, ↓reduceIte, map_zero]
       · have hcomp : σ.comp (Algebra.ofId ℝ K) = Algebra.ofId ℝ L := Subsingleton.elim _ _
         change (if (z : ZMod 2) = 0 then 0
             else (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ L) q₀) =
           (brauerCohomologyFunctor ℝ).map σ
             (if (z : ZMod 2) = 0 then 0
              else (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ K) q₀)
         simp only [hz, ↓reduceIte,
           ← (brauerCohomologyFunctor ℝ).map_comp σ (Algebra.ofId ℝ K) q₀, hcomp] },
    by
      rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff]
      dsimp only [zmodTwoRealFun]
      simp⟩

/-- Active `[Nontrivial]` witness of a normalized Brauer invariant of exact additive order `2`
over `ℝ` whose evaluation at `1 : ZMod 2` over `ℝ` is injective and recovers `[ℍ[ℝ]]` of
multiplicative order `2`. -/
theorem exists_brauerNormalizedInvariant_addOrderOf_eq_two :
    ∃ (T : PointedFieldFunctor.{0, 0} ℝ)
      (α : normalizedInvariants T (brauerCohomologyFunctor ℝ)) (z₀ : T.obj ℝ),
      α ≠ 0 ∧ addOrderOf α = 2 ∧
        Function.Injective (evalNormalizedHom T (brauerCohomologyFunctor ℝ) ℝ z₀) ∧
        orderOf (Additive.toMul (α := BrauerGroup.{0, 0} ℝ) (α.1.eval ℝ z₀)) = 2 := by
  have hinj :
      Function.Injective
        (evalNormalizedHom zmodTwoRealFun (brauerCohomologyFunctor ℝ) ℝ (1 : ZMod 2)) := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    apply Subtype.ext
    refine CohomologicalInvariant.ext_eval fun K _ _ z ↦ ?_
    have hz : (z : ZMod 2) = 0 ∨ (z : ZMod 2) = 1 := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h2 z
    rcases hz with hz0 | hz1
    · change β.1.eval K (z : ZMod 2) = 0
      rw [hz0]
      exact normalizedInvariants_eval_triv β K
    · change β.1.eval K (z : ZMod 2) = 0
      rw [hz1]
      have hnat := β.1.map_eval (Algebra.ofId ℝ K) (1 : ZMod 2)
      have htriv : zmodTwoRealFun.map (Algebra.ofId ℝ K) (1 : ZMod 2) = (1 : ZMod 2) := rfl
      have hβ1 : β.1.eval ℝ (1 : ZMod 2) = 0 := hβ
      rw [htriv, hβ1, map_zero] at hnat
      exact hnat
  have hid : Algebra.ofId ℝ ℝ = AlgHom.id ℝ ℝ := Subsingleton.elim _ _
  have hval : Additive.toMul (α := BrauerGroup.{0, 0} ℝ)
      (realQuatNormalizedInv.1.eval ℝ (1 : ZMod 2)) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]) := by
    let q₀ : (brauerCohomologyFunctor ℝ).obj ℝ :=
      Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]))
    have hite : realQuatNormalizedInv.1.eval ℝ (1 : ZMod 2) =
        (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ ℝ) q₀ := by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      change (if (1 : ZMod 2) = 0 then (0 : (brauerCohomologyFunctor ℝ).obj ℝ)
        else (brauerCohomologyFunctor ℝ).map (Algebra.ofId ℝ ℝ) q₀) = _
      rw [ite_eq_right_iff]
      intro h
      exact absurd h h10
    rw [hite, hid, (brauerCohomologyFunctor ℝ).map_id]
    rfl
  refine ⟨zmodTwoRealFun, realQuatNormalizedInv, (1 : ZMod 2), ?_, ?_, hinj, ?_⟩
  · intro h0
    have h1 : realQuatNormalizedInv.1.eval ℝ (1 : ZMod 2) = 0 :=
      congrArg (fun γ : normalizedInvariants zmodTwoRealFun (brauerCohomologyFunctor ℝ) ↦
        γ.1.eval ℝ (1 : ZMod 2)) h0
    have hq := congrArg (Additive.toMul (α := BrauerGroup.{0, 0} ℝ)) h1
    rw [hval] at hq
    exact TauCeti.Quaternion.mk_ne_one hq
  · have hord := orderOf_eval_eq_addOrderOf_of_injective hinj realQuatNormalizedInv
    rw [hval, TauCeti.Quaternion.orderOf_mk_eq_two] at hord
    exact hord.symm
  · rw [hval, TauCeti.Quaternion.orderOf_mk_eq_two]

end AlgebraicGeometry

namespace TauCeti.HopfIdeal

open CategoryTheory WithConv

/-- Positive `[Nontrivial]` parabolic witness: over `ℚ`, `GL₂ × GL₂` admits a proper
parabolic subgroup `prodIdeal P₁ ⊥ ≠ ⊥` obtained from the upper-triangular Borel subgroup
of `GL₂`. -/
theorem exists_nontrivial_isParabolic_prodIdeal_bot :
    ∃ (H₁ H₂ : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (P₁ : HopfIdeal ℚ H₁),
      P₁ ≠ ⊥ ∧
        prodIdeal P₁ (⊥ : HopfIdeal ℚ H₂) ≠ ⊥ ∧
        @IsParabolic ℚ _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
          (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
          (prodIdeal P₁ (⊥ : HopfIdeal ℚ H₂)) := by
  let H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
    FiniteTypeCommHopfAlgCat.of ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2)
  let P₁ : HopfIdeal ℚ H := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal ℚ 2
  have hP₁_ne : P₁ ≠ ⊥ := by
    intro hbot
    let x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2 :=
      TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ 2
        (TauCeti.GeneralLinear.coordinateRingMap ℚ 2 (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))))
    have hx_mem : x ∈ P₁ := by
      rw [← mem_toIdeal, TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
      apply Ideal.subset_span
      rw [TauCeti.GeneralLinear.UpperTriangular.mem_definingRelationSet_iff]
      exact ⟨1, 0, by decide, rfl⟩
    rw [hbot] at hx_mem
    have hx_zero : x = 0 := hx_mem
    let sMat : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]
    have hdet : IsUnit sMat.det := by
      have hd : sMat.det = -1 := by rw [Matrix.det_fin_two]; norm_num [sMat]
      rw [hd]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    let sGL : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mk'' sMat hdet
    let g := (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm sGL
    have hval := congrArg (fun z ↦ g.ofConv z) hx_zero
    rw [map_zero] at hval
    have hentry : g.ofConv x = (sGL : Matrix (Fin 2) (Fin 2) ℚ) 1 0 := by
      have hg := TauCeti.GeneralLinear.pointsMulEquiv_apply 2 g
      have hmat : ((TauCeti.GeneralLinear.pointToGeneralLinear 2 g : GL (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (sGL : Matrix (Fin 2) (Fin 2) ℚ) 1 0 := by
        rw [← hg, MulEquiv.apply_symm_apply]
      simpa [x, TauCeti.GeneralLinear.pointToGeneralLinear_apply] using hmat
    rw [hentry] at hval
    have h1 : (sMat 1 0 : ℚ) = 1 := by simp [sMat]
    have h1' : ((sGL : Matrix (Fin 2) (Fin 2) ℚ) 1 0) = 1 := by simpa [sGL] using h1
    rw [h1'] at hval
    exact one_ne_zero hval
  have hpar : IsParabolic ℚ H.obj P₁ :=
    (TauCeti.GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal ℚ 2).isParabolic
  have hsmooth : smoothCommHopfAlgProperty ℚ H.obj :=
    (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  exact ⟨H, H, P₁, hP₁_ne, (prodIdeal_bot_ne_bot_iff P₁).mpr hP₁_ne,
    IsParabolic.prodIdeal_bot hpar hsmooth⟩

/-- Negative `[Nontrivial]` parabolic witness: the trivial subgroup `augmentation` of `GL₂` over
`ℚ` is not parabolic. -/
theorem exists_not_isParabolic :
    ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (I : HopfIdeal ℚ H),
      ¬ IsParabolic ℚ H.obj I := by
  let H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
    FiniteTypeCommHopfAlgCat.of ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2)
  refine ⟨H, augmentation ℚ H, fun hpar ↦ ?_⟩
  let K := AlgebraicClosure ℚ
  let HK := FiniteTypeCommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2)
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := K) H ≅ HK :=
    ObjectProperty.isoMk _ (TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ K 2)
  have hparK : IsParabolicOverAlgClosed K HK (augmentation K HK) := by
    have h1 : IsParabolicOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (augmentation ℚ H)) :=
      (isParabolic_iff_isParabolicOverAlgClosed_baseChange ℚ H.obj _).mp hpar
    have h2 : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (augmentation ℚ H)).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom e.symm.hom)
        (ConcreteCategory.bijective_of_isIso e.symm.hom).2 = augmentation K HK := by
      rw [CommHopfAlgCat.baseChangeHopfIdeal_augmentation]
      exact comapOfSurjective_augmentation _ (ConcreteCategory.bijective_of_isIso e.symm.hom).2
    rw [← h2]
    exact h1.comapOfIso e.symm
  obtain ⟨B, hB, hle⟩ := hparK.exists_le_isBorelOverAlgClosed
  have hBeq : B = augmentation K HK := le_antisymm (le_augmentation K HK B) hle
  subst hBeq
  obtain ⟨g, hg⟩ :=
    TauCeti.GeneralLinear.UpperTriangular.exists_conjugate_eq_of_isBorelOverAlgClosed
      (TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal K 2) hB
  have hconjAug : (augmentation K (HK : Type 0)).conjugate g⁻¹ =
      augmentation K (HK : Type 0) := by
    rw [conjugate_eq_comapOfSurjective]
    exact comapOfSurjective_augmentation _ _
  have hEq : TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2 =
      augmentation K (HK : Type 0) := by
    have h' := congrArg (fun J : HopfIdeal K HK ↦ J.conjugate g⁻¹) hg
    simpa only [conjugate_inv_conjugate, hconjAug] using h'
  let dMat : Matrix (Fin 2) (Fin 2) K := ![![2, 0], ![0, 1]]
  have hdet : IsUnit dMat.det := by
    have hd : dMat.det = 2 := by rw [Matrix.det_fin_two]; norm_num [dMat]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let dGL : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' dMat hdet
  let pt := (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) 2).symm dGL
  have hmemUT :
      pt ∈ CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2)
        (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2) (CommAlgCat.of K K) := by
    rw [TauCeti.GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
      MulEquiv.apply_symm_apply, TauCeti.UpperTriangularGroup.mem_iff]
    intro i j hji
    change dMat i j = 0
    fin_cases i <;> fin_cases j <;> simp_all [dMat]
  rw [hEq] at hmemUT
  have hptOne : pt = 1 := by
    apply WithConv.ofConv_injective
    ext x
    exact AlgHom.apply_eq_counit_of_augmentation_le_ker pt.ofConv
      (fun y hy ↦ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hmemUT y hy) x
  have hdOne : dGL = 1 := by
    have h := congrArg (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) 2) hptOne
    have hone : TauCeti.GeneralLinear.pointsMulEquiv 2
        (1 : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2 →ₐ[K] K)) = 1 :=
      map_one _
    simpa [pt, hone] using h
  have h00 : (dGL : Matrix (Fin 2) (Fin 2) K) 0 0 = (1 : Matrix (Fin 2) (Fin 2) K) 0 0 :=
    congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 0 0) hdOne
  change dMat 0 0 = 1 at h00
  simp [dMat] at h00

end TauCeti.HopfIdeal
