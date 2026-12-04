module

public import PaperLib.RingTheory.Derivation.HigherDerivation
public import PaperLib.RingTheory.Homological.HigherOrderHochschild.LodayFunctor
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.LinearAlgebra.PiTensorProduct.Option

import TauCeti.RingTheory.Derivation.Basic

/-!
# Lie Derivatives, UEA Actions, and Higher Derivations on the Loday Functor

This module develops the natural action of ordinary derivations, the universal enveloping algebra
$\mathcal{U}(\mathrm{Der}_k(A, A))$, and Hasse–Schmidt higher derivations on Pirashvili's Loday
functor $\mathcal{L}(A) : \mathsf{Fin}_* \to \mathsf{Mod}_k$ and on the associated simplicial
$k$-module $\mathcal{L}^Y(A) = \mathcal{L}(A) \circ Y$ for any pointed simplicial finite set
$Y : \Delta^{\mathrm{op}} \to \mathsf{Fin}_*$.

## Main definitions

* `PaperLib.HigherOrderHochschild.lodayLieDerivMap`, `lodayLieDerivNatTrans`,
  `lodayGammaLieDerivNatTrans`, `lodaySimplicialLieDeriv`: the slot-wise Lie derivative
  endomorphism $L_D(X) : A^{\otimes X} \to_k A^{\otimes X}$ for a $k$-derivation
  $D : \mathrm{Der}_k(A, A)$, the induced natural endomorphism $L_D : \mathcal{L}(A) \to
  \mathcal{L}(A)$ on $\mathsf{Fin}_*$ and $\Gamma^{\mathrm{op}}$, and its simplicial whiskering
  $L_D^Y : \mathcal{L}^Y(A) \to \mathcal{L}^Y(A)$.
* `PaperLib.HigherOrderHochschild.lodayLieDerivMapLieHom`, `lodayLieDerivLieHom`,
  `lodaySimplicialLieDerivLieHom`: Lie-algebra homomorphism structure of $D \mapsto L_D$ at the
  tensor, functor, and simplicial levels.
* `PaperLib.HigherOrderHochschild.lodayTensorUEAAction`, `lodayUEAAction`,
  `lodaySimplicialUEAAction`, `derivationUEAAction`: the universal enveloping algebra actions of
  $\mathcal{U}(\mathrm{Der}_k(A, A))$ on $A^{\otimes X}$, $\mathcal{L}(A)$, $\mathcal{L}^Y(A)$,
  and $A$.
* `PaperLib.HigherOrderHochschild.lodayHigherDerivMap`, `lodayHigherDerivNatTrans`,
  `lodaySimplicialHigherDeriv`: natural endomorphisms $L_D^r : \mathcal{L}(A) \to \mathcal{L}(A)$
  and $L_D^{Y, r} : \mathcal{L}^Y(A) \to \mathcal{L}^Y(A)$ induced by an arbitrary Hasse–Schmidt
  higher derivation `D : Algebra.HigherDerivation k A`.

## Main results

* `PaperLib.HigherOrderHochschild.lodayMap_comp_lodayLieDerivMap`,
  `PaperLib.HigherOrderHochschild.lodayNatTransExtend_lodayGammaLieDerivNatTrans`: naturality of
  $L_D$ with respect to finite-set maps and agreement with the Kan-extension prolongation
  `lodayNatTransExtend`.
* `PaperLib.HigherOrderHochschild.lodayLieDerivMap_commutator`,
  `PaperLib.HigherOrderHochschild.lodayUEAAction_app`,
  `PaperLib.HigherOrderHochschild.lodayMap_comp_lodayTensorUEAAction`,
  `PaperLib.HigherOrderHochschild.lodayTensorUEAAction_optionEquiv`: Lie-bracket preservation,
  evaluation and naturality of the UEA action, and bialgebra coproduct compatibility on `Option X`.
* `PaperLib.HigherOrderHochschild.lodayHigherDerivMap_zero`, `lodayHigherDerivMap_one`,
  `lodayMap_comp_lodayHigherDerivMap`: degree-$0$ and degree-$1$ normalization and naturality of
  the higher-derivation Loday operators.
* `PaperLib.HigherOrderHochschild.lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul`,
  `PaperLib.HigherOrderHochschild.lodayUEAAction_eq_lodayHigherDerivNatTrans_of_comul`,
  `PaperLib.HigherOrderHochschild.lodaySimplicialUEAAction_eq_lodaySimplicialHigherDeriv_of_comul`:
  identification of any divided-power sequence in $\mathcal{U}(\mathrm{Der}_k(A, A))$ with the
  higher-derivation Loday operators.
* `PaperLib.HigherOrderHochschild.lodayLieDerivMap_polynomial_derivative'_ne_zero`,
  `PaperLib.HigherOrderHochschild.lodayHigherDerivMap_exp_derivative'_ne_zero`: `[Nontrivial]`
  non-vacuity witnesses on `k[X]` over `Fin 2`.

## References

* T. Pirashvili, *Hodge decomposition for higher order Hochschild homology*,
  Ann. Sci. École Norm. Sup. (4) 33 (2000), 151–179, `doi:10.1016/s0012-9593(00)00107-5`.
* G. Ginot, *Higher order Hochschild cohomology*,
  C. R. Math. Acad. Sci. Paris 346 (2008), 5–10, `doi:10.1016/j.crma.2007.11.010`.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften 301,
  Springer, Berlin, 1998, `doi:10.1007/978-3-662-11389-9`.
* H. Hasse and F. K. Schmidt, *Noch eine Begründung der Theorie der höheren Differentialquotienten
  in einem algebraischen Funktionenkörper einer Unbestimmten*,
  J. Reine Angew. Math. 177 (1937), 215–237, `doi:10.1515/crll.1937.177.215`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987, `doi:10.1017/cbo9781139171762`.
-/

public section

open CategoryTheory
open scoped BigOperators TensorProduct Polynomial

namespace PaperLib.HigherOrderHochschild

open scoped FinPointed

/-! ### 1. Lie Derivative Natural Endomorphisms on the Loday Functor -/

section LodayLieDerivMap

universe u v w z

variable (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The Lie derivative endomorphism $L_D(X) : A^{\otimes X} \to_k A^{\otimes X}$ associated to a
$k$-derivation `D : Derivation k A A` and a finite index type `X`, sending a pure tensor
`⨂ₜ a` to `∑ x : X, ⨂ₜ (Function.update a x (D (a x)))`. -/
noncomputable def lodayLieDerivMap (D : Derivation k A A) (X : Type w)
    [Fintype X] [DecidableEq X] : (⨂[k] _ : X, A) →ₗ[k] (⨂[k] _ : X, A) :=
  ∑ x : X, PiTensorProduct.map fun y : X ↦ if y = x then D.toLinearMap else LinearMap.id

lemma lodayLieDerivMap_def (D : Derivation k A A) (X : Type w) [Fintype X] [DecidableEq X] :
    lodayLieDerivMap k A D X =
      ∑ x : X, PiTensorProduct.map
        (fun y : X ↦ if y = x then D.toLinearMap else LinearMap.id) := by
  rfl

@[simp, grind =] lemma lodayLieDerivMap_tprod (D : Derivation k A A) {X : Type w}
    [Fintype X] [DecidableEq X] (a : X → A) :
    lodayLieDerivMap k A D X (PiTensorProduct.tprod k a) =
      ∑ x : X, PiTensorProduct.tprod k (Function.update a x (D (a x))) := by
  rw [lodayLieDerivMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PiTensorProduct.map_tprod]
  congr 1; funext y
  by_cases hy : y = x <;> simp [hy]

lemma lodayLieDerivMap_congr_inst (D : Derivation k A A) {X : Type w}
    (hF₁ hF₂ : Fintype X) (hD₁ hD₂ : DecidableEq X) :
    @lodayLieDerivMap k A _ _ _ D X hF₁ hD₁ = @lodayLieDerivMap k A _ _ _ D X hF₂ hD₂ := by
  obtain rfl : hF₁ = hF₂ := Subsingleton.elim _ _
  obtain rfl : hD₁ = hD₂ := Subsingleton.elim _ _
  rfl

@[simp] lemma lodayLieDerivMap_zero (X : Type w) [Fintype X] [DecidableEq X] :
    lodayLieDerivMap k A (0 : Derivation k A A) X = 0 := by
  apply PiTensorProduct.ext; ext a; simp [lodayLieDerivMap_tprod]

lemma lodayLieDerivMap_add (D₁ D₂ : Derivation k A A) (X : Type w)
    [Fintype X] [DecidableEq X] :
    lodayLieDerivMap k A (D₁ + D₂) X =
      lodayLieDerivMap k A D₁ X + lodayLieDerivMap k A D₂ X := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, lodayLieDerivMap_tprod,
    add_apply, MultilinearMap.map_update_add, Finset.sum_add_distrib]

lemma lodayLieDerivMap_smul (c : k) (D : Derivation k A A) (X : Type w)
    [Fintype X] [DecidableEq X] :
    lodayLieDerivMap k A (c • D) X = c • lodayLieDerivMap k A D X := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, lodayLieDerivMap_tprod,
    smul_apply, MultilinearMap.map_update_smul, Finset.smul_sum, RingHom.id_apply]

private lemma lodayFiberProd_update_eq_mul_erase {X : Type w} {Y : Type z}
    [Fintype X] [DecidableEq X] [DecidableEq Y] (f : X → Y) (a : X → A) (x₀ : X) (z : A) :
    lodayFiberProd f (Function.update a x₀ z) =
      Function.update (lodayFiberProd f a) (f x₀)
        ((∏ x ∈ (Finset.univ.filter (fun x ↦ f x = f x₀)).erase x₀, a x) * z) := by
  funext y
  by_cases hy : y = f x₀
  · subst hy
    have hx₀ : x₀ ∈ Finset.univ.filter (fun x ↦ f x = f x₀) := by simp
    rw [Function.update_self, lodayFiberProd_def, ← Finset.mul_prod_erase _ _ hx₀,
      Function.update_self, mul_comm]
    exact congrArg (· * z) <|
      Finset.prod_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.1 hx).1 z a
  · rw [Function.update_of_ne hy, lodayFiberProd_def, lodayFiberProd_def]
    exact Finset.prod_congr rfl fun x hx ↦ Function.update_of_ne
      (fun h ↦ hy (by subst h; exact (Finset.mem_filter.1 hx).2.symm)) z a

/-- Naturality of the Loday Lie derivative $L_D$ with respect to every finite-set map $f : X \to Y$:
$\mathcal{L}(A)(f) \circ L_D(X) = L_D(Y) \circ \mathcal{L}(A)(f)$. -/
theorem lodayMap_comp_lodayLieDerivMap (D : Derivation k A A) {X : Type w} {Y : Type z}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (f : X → Y) :
    lodayMap k A f ∘ₗ lodayLieDerivMap k A D X =
      lodayLieDerivMap k A D Y ∘ₗ lodayMap k A f := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, lodayLieDerivMap_tprod,
    map_sum, lodayMap_tprod]
  symm
  calc
    ∑ y : Y, PiTensorProduct.tprod k
        (Function.update (lodayFiberProd f a) y (D (lodayFiberProd f a y)))
      = ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y),
          PiTensorProduct.tprod k (lodayFiberProd f (Function.update a x (D (a x)))) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [lodayFiberProd_def, D.leibniz_prod, MultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx : f x = y := (Finset.mem_filter.1 hx).2
        subst hfx; rw [smul_eq_mul, lodayFiberProd_update_eq_mul_erase]
    _ = ∑ x : X, PiTensorProduct.tprod k (lodayFiberProd f (Function.update a x (D (a x)))) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

end LodayLieDerivMap

section LodayLieDerivFunctor

universe u v w

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- The Lie derivative natural endomorphism $L_D : \mathcal{L}(A) \longrightarrow \mathcal{L}(A)$
on `FinPointed.{w}` induced by a $k$-derivation `D : Derivation k A A`. -/
noncomputable def lodayLieDerivNatTrans (D : Derivation k A A) :
    lodayFunctor.{u, v, w} k A ⟶ lodayFunctor.{u, v, w} k A where
  app T := ModuleCat.ofHom (X := (lodayFunctor.{u, v, w} k A).obj T)
    (Y := (lodayFunctor.{u, v, w} k A).obj T)
    (@lodayLieDerivMap k A _ _ _ D T.obj.X (Fintype.ofFinite _) (Classical.decEq _))
  naturality {T₁ T₂} f := ModuleCat.hom_ext <| by
    let _ := Fintype.ofFinite T₁.obj.X; let _ := Fintype.ofFinite T₂.obj.X
    let _ := Classical.decEq T₁.obj.X; let _ := Classical.decEq T₂.obj.X
    change lodayLieDerivMap k A D T₂.obj.X ∘ₗ ((lodayFunctor.{u, v, w} k A).map f).hom =
      ((lodayFunctor.{u, v, w} k A).map f).hom ∘ₗ lodayLieDerivMap k A D T₁.obj.X
    rw [lodayFunctor_map_eq_lodayMap]
    exact (lodayMap_comp_lodayLieDerivMap k A D f.hom.toFun).symm

lemma lodayLieDerivNatTrans_app_hom (D : Derivation k A A) (T : FinPointed.{w})
    [Fintype T.obj.X] [DecidableEq T.obj.X] :
    ((lodayLieDerivNatTrans.{u, v, w} k A D).app T).hom = lodayLieDerivMap k A D T.obj.X :=
  lodayLieDerivMap_congr_inst k A D _ _ _ _

@[simp] lemma lodayLieDerivNatTrans_app_tprod (D : Derivation k A A) (T : FinPointed.{w})
    [Fintype T.obj.X] [DecidableEq T.obj.X] (a : T.obj.X → A) :
    (lodayLieDerivNatTrans.{u, v, w} k A D).app T (PiTensorProduct.tprod k a) =
      ∑ x : T.obj.X, PiTensorProduct.tprod k (Function.update a x (D (a x))) :=
  (congrArg (fun φ ↦ φ (PiTensorProduct.tprod k a))
    (lodayLieDerivNatTrans_app_hom k A D T)).trans (lodayLieDerivMap_tprod k A D a)

/-- Restriction of the Lie derivative natural endomorphism $L_D$ to Segal's skeletal category
$\Gamma^{\mathrm{op}}$, i.e. on `lodayGammaFunctor k A`. -/
noncomputable def lodayGammaLieDerivNatTrans (D : Derivation k A A) :
    lodayGammaFunctor k A ⟶ lodayGammaFunctor k A :=
  Functor.whiskerLeft SegalGammaOp.toFinPointed (lodayLieDerivNatTrans.{u, v, 0} k A D)

@[simp] lemma lodayGammaLieDerivNatTrans_app_tprod (D : Derivation k A A) (X : SegalGammaOp)
    (a : Fin (X.arity + 1) → A) :
    (lodayGammaLieDerivNatTrans k A D).app X (PiTensorProduct.tprod k a) =
      ∑ i : Fin (X.arity + 1), PiTensorProduct.tprod k (Function.update a i (D (a i))) :=
  @lodayLieDerivNatTrans_app_tprod k A _ _ _ D (SegalGammaOp.toFinPointed.obj X)
    (inferInstanceAs (Fintype (Fin (X.arity + 1))))
    (inferInstanceAs (DecidableEq (Fin (X.arity + 1)))) a

/-- The Kan-extension prolongation `lodayNatTransExtend` of the $\Gamma^{\mathrm{op}}$ Lie
derivative agrees with `lodayLieDerivNatTrans` on all of $\mathsf{Fin}_*$. -/
theorem lodayNatTransExtend_lodayGammaLieDerivNatTrans (D : Derivation k A A) :
    lodayNatTransExtend (lodayGammaLieDerivNatTrans k A D) =
      lodayLieDerivNatTrans.{u, v, 0} k A D :=
  natTrans_ext_of_toFinPointed (whiskerLeft_lodayNatTransExtend _)

/-- Whiskered simplicial Lie derivative $L_D^Y : \mathcal{L}^Y(A) \longrightarrow \mathcal{L}^Y(A)$
for any pointed simplicial finite set `Y : SimplicialObject FinPointed.{w}`. -/
noncomputable def lodaySimplicialLieDeriv (Y : SimplicialObject FinPointed.{w})
    (D : Derivation k A A) : lodaySimplicial k A Y ⟶ lodaySimplicial k A Y :=
  Functor.whiskerLeft Y (lodayLieDerivNatTrans.{u, v, w} k A D)

lemma lodaySimplicialLieDeriv_app_hom (Y : SimplicialObject FinPointed.{w})
    (D : Derivation k A A) (n : SimplexCategoryᵒᵖ)
    [Fintype (Y.obj n).obj.X] [DecidableEq (Y.obj n).obj.X] :
    ((lodaySimplicialLieDeriv k A Y D).app n).hom = lodayLieDerivMap k A D (Y.obj n).obj.X :=
  lodayLieDerivNatTrans_app_hom k A D (Y.obj n)

lemma lodaySimplicialLieDeriv_app_tprod (Y : SimplicialObject FinPointed.{w})
    (D : Derivation k A A) (n : SimplexCategoryᵒᵖ)
    [Fintype (Y.obj n).obj.X] [DecidableEq (Y.obj n).obj.X] (a : (Y.obj n).obj.X → A) :
    (lodaySimplicialLieDeriv k A Y D).app n (PiTensorProduct.tprod k a) =
      ∑ x : (Y.obj n).obj.X, PiTensorProduct.tprod k (Function.update a x (D (a x))) :=
  lodayLieDerivNatTrans_app_tprod k A D (Y.obj n) a

end LodayLieDerivFunctor

/-! ### 2. Lie Algebra Homomorphism and Universal Enveloping Algebra Action -/

section LieBracketAndUEAAction

universe u v w

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Loday Lie derivative preserves the Lie bracket of derivations on $A^{\otimes X}$:
$L_{[D, D']}(X) = L_D(X) \circ L_{D'}(X) - L_{D'}(X) \circ L_D(X)$. -/
theorem lodayLieDerivMap_commutator (D D' : Derivation k A A) (X : Type w)
    [Fintype X] [DecidableEq X] :
    lodayLieDerivMap k A ⁅D, D'⁆ X =
      lodayLieDerivMap k A D X ∘ₗ lodayLieDerivMap k A D' X -
        lodayLieDerivMap k A D' X ∘ₗ lodayLieDerivMap k A D X := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    lodayLieDerivMap_tprod, map_sum, Derivation.commutator_apply, MultilinearMap.map_update_sub,
    Finset.sum_sub_distrib]
  have hexpand : ∀ (E₁ E₂ : Derivation k A A),
      ∑ x : X, ∑ y : X, PiTensorProduct.tprod k
          (Function.update (Function.update a x (E₂ (a x))) y
            (E₁ (Function.update a x (E₂ (a x)) y))) =
        (∑ x : X, PiTensorProduct.tprod k (Function.update a x (E₁ (E₂ (a x))))) +
          ∑ x : X, ∑ y : X, if y ≠ x then
            PiTensorProduct.tprod k
              (Function.update (Function.update a x (E₂ (a x))) y (E₁ (a y)))
          else 0 := fun E₁ E₂ ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.sum_filter]
    congr 1
    · rw [Function.update_self, Function.update_idem]
    · refine Finset.sum_congr (by ext y; simp) fun y hy ↦ ?_
      rw [Function.update_of_ne (Finset.mem_filter.1 hy).2]
  rw [hexpand D D', hexpand D' D]
  have hoff :
      ∑ x : X, ∑ y : X, (if y ≠ x then
          PiTensorProduct.tprod k (Function.update (Function.update a x (D' (a x))) y (D (a y)))
        else 0) =
      ∑ x : X, ∑ y : X, (if y ≠ x then
          PiTensorProduct.tprod k (Function.update (Function.update a x (D (a x))) y (D' (a y)))
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x ≠ y
    · rw [ite_eq_left hxy, ite_eq_left hxy.symm, Function.update_comm hxy.symm]
    · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy h.symm)]
  rw [hoff, add_sub_add_right_eq_sub]

/-- The Lie algebra homomorphism $\mathrm{Der}_k(A, A) \to_{\mathrm{Lie}}
\mathrm{End}_k(A^{\otimes X})$ sending $D \mapsto L_D(X)$. -/
noncomputable def lodayLieDerivMapLieHom (X : Type w) [Fintype X] [DecidableEq X] :
    Derivation k A A →ₗ⁅k⁆ Module.End k (⨂[k] _ : X, A) where
  toFun D := lodayLieDerivMap k A D X
  map_add' D₁ D₂ := lodayLieDerivMap_add k A D₁ D₂ X
  map_smul' c D := lodayLieDerivMap_smul k A c D X
  map_lie' {D₁ D₂} := lodayLieDerivMap_commutator k A D₁ D₂ X

@[simp, grind =] lemma lodayLieDerivMapLieHom_apply (X : Type w) [Fintype X] [DecidableEq X]
    (D : Derivation k A A) :
    lodayLieDerivMapLieHom k A X D = lodayLieDerivMap k A D X := by rfl

/-- The Lie algebra homomorphism $\mathrm{Der}_k(A, A) \to_{\mathrm{Lie}}
\mathrm{End}(\mathcal{L}(A))$ sending $D \mapsto L_D$. -/
noncomputable def lodayLieDerivLieHom :
    Derivation k A A →ₗ⁅k⁆ End (lodayFunctor.{u, v, w} k A) where
  toFun D := End.of (lodayLieDerivNatTrans.{u, v, w} k A D)
  map_add' D₁ D₂ := by
    apply End.ext; ext T : 2; apply ModuleCat.hom_ext
    let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
    change ((lodayLieDerivNatTrans k A (D₁ + D₂)).app T).hom =
      ((lodayLieDerivNatTrans k A D₁).app T).hom + ((lodayLieDerivNatTrans k A D₂).app T).hom
    simp only [lodayLieDerivNatTrans_app_hom]; exact lodayLieDerivMap_add k A D₁ D₂ T.obj.X
  map_smul' c D := by
    apply End.ext; ext T : 2; apply ModuleCat.hom_ext
    let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
    change ((lodayLieDerivNatTrans k A (c • D)).app T).hom =
      c • ((lodayLieDerivNatTrans k A D).app T).hom
    simp only [lodayLieDerivNatTrans_app_hom]; exact lodayLieDerivMap_smul k A c D T.obj.X
  map_lie' {D₁ D₂} := by
    apply End.ext; ext T : 2; apply ModuleCat.hom_ext
    let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
    change ((lodayLieDerivNatTrans k A ⁅D₁, D₂⁆).app T).hom =
      ((lodayLieDerivNatTrans k A D₁).app T).hom ∘ₗ
          ((lodayLieDerivNatTrans k A D₂).app T).hom -
        ((lodayLieDerivNatTrans k A D₂).app T).hom ∘ₗ
          ((lodayLieDerivNatTrans k A D₁).app T).hom
    simp only [lodayLieDerivNatTrans_app_hom]
    exact lodayLieDerivMap_commutator k A D₁ D₂ T.obj.X

@[simp, grind =] lemma lodayLieDerivLieHom_asHom (D : Derivation k A A) :
    (lodayLieDerivLieHom.{u, v, w} k A D).asHom = lodayLieDerivNatTrans.{u, v, w} k A D := by rfl

/-- The Lie algebra homomorphism $\mathrm{Der}_k(A, A) \to_{\mathrm{Lie}}
\mathrm{End}(\mathcal{L}^Y(A))$ sending $D \mapsto L_D^Y$ for any pointed simplicial finite set
`Y : SimplicialObject FinPointed.{w}`. -/
noncomputable def lodaySimplicialLieDerivLieHom (Y : SimplicialObject FinPointed.{w}) :
    Derivation k A A →ₗ⁅k⁆ End (lodaySimplicial k A Y) where
  toFun D := End.of (lodaySimplicialLieDeriv k A Y D)
  map_add' D₁ D₂ := by
    apply End.ext; ext n : 2
    exact congrArg ModuleCat.Hom.hom
      (congr_app (congrArg End.asHom ((lodayLieDerivLieHom k A).map_add D₁ D₂)) (Y.obj n))
  map_smul' c D := by
    apply End.ext; ext n : 2
    exact congrArg ModuleCat.Hom.hom
      (congr_app (congrArg End.asHom ((lodayLieDerivLieHom k A).map_smul c D)) (Y.obj n))
  map_lie' {D₁ D₂} := by
    apply End.ext; ext n : 2
    exact congrArg ModuleCat.Hom.hom
      (congr_app (congrArg End.asHom ((lodayLieDerivLieHom k A).map_lie (x := D₁) (y := D₂)))
        (Y.obj n))

@[simp, grind =] lemma lodaySimplicialLieDerivLieHom_asHom (Y : SimplicialObject FinPointed.{w})
    (D : Derivation k A A) :
    (lodaySimplicialLieDerivLieHom k A Y D).asHom = lodaySimplicialLieDeriv k A Y D := by rfl

/-- The universal enveloping algebra representation
$\mathcal{U}(\mathrm{Der}_k(A, A)) \to_{\mathrm{Alg}_k} \mathrm{End}_k(A^{\otimes X})$ lifting
`lodayLieDerivMapLieHom k A X`. -/
noncomputable def lodayTensorUEAAction (X : Type w) [Fintype X] [DecidableEq X] :
    UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k] Module.End k (⨂[k] _ : X, A) :=
  UniversalEnvelopingAlgebra.lift k (lodayLieDerivMapLieHom k A X)

lemma lodayTensorUEAAction_ι (X : Type w) [Fintype X] [DecidableEq X] (D : Derivation k A A) :
    lodayTensorUEAAction k A X (UniversalEnvelopingAlgebra.ι k D) = lodayLieDerivMap k A D X :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (lodayLieDerivMapLieHom k A X) D

@[simp] lemma lodayTensorUEAAction_ι' (X : Type w) [Fintype X] [DecidableEq X]
    (D : Derivation k A A) :
    lodayTensorUEAAction k A X
        (UniversalEnvelopingAlgebra.mkAlgHom k (Derivation k A A) (TensorAlgebra.ι k D)) =
      lodayLieDerivMap k A D X :=
  UniversalEnvelopingAlgebra.lift_ι_apply' k (lodayLieDerivMapLieHom k A X) D

/-- The universal enveloping algebra action
$\mathcal{U}(\mathrm{Der}_k(A, A)) \to_{\mathrm{Alg}_k} \mathrm{End}(\mathcal{L}(A))$ on
Pirashvili's Loday functor. -/
noncomputable def lodayUEAAction :
    UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k] End (lodayFunctor.{u, v, w} k A) :=
  UniversalEnvelopingAlgebra.lift k (lodayLieDerivLieHom.{u, v, w} k A)

lemma lodayUEAAction_ι (D : Derivation k A A) :
    (lodayUEAAction.{u, v, w} k A (UniversalEnvelopingAlgebra.ι k D)).asHom =
      lodayLieDerivNatTrans.{u, v, w} k A D :=
  congrArg End.asHom (UniversalEnvelopingAlgebra.lift_ι_apply k _ D)

/-- The universal enveloping algebra action
$\mathcal{U}(\mathrm{Der}_k(A, A)) \to_{\mathrm{Alg}_k} \mathrm{End}(\mathcal{L}^Y(A))$ on the
Loday simplicial $k$-module associated to `Y : SimplicialObject FinPointed.{w}`. -/
noncomputable def lodaySimplicialUEAAction (Y : SimplicialObject FinPointed.{w}) :
    UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k] End (lodaySimplicial k A Y) :=
  UniversalEnvelopingAlgebra.lift k (lodaySimplicialLieDerivLieHom k A Y)

lemma lodaySimplicialUEAAction_ι (Y : SimplicialObject FinPointed.{w}) (D : Derivation k A A) :
    (lodaySimplicialUEAAction k A Y (UniversalEnvelopingAlgebra.ι k D)).asHom =
      lodaySimplicialLieDeriv k A Y D :=
  congrArg End.asHom (UniversalEnvelopingAlgebra.lift_ι_apply k _ D)

/-- Evaluation of the functorial UEA action `lodayUEAAction` at an object `T : FinPointed.{w}`
recovers `lodayTensorUEAAction k A T.obj.X` as a $k$-linear map. -/
theorem lodayUEAAction_app_hom (T : FinPointed.{w}) [Fintype T.obj.X] [DecidableEq T.obj.X]
    (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    ((lodayUEAAction.{u, v, w} k A u).asHom.app T).hom = lodayTensorUEAAction k A T.obj.X u := by
  let evalAlg : End (lodayFunctor.{u, v, w} k A) →ₐ[k] Module.End k (⨂[k] _ : T.obj.X, A) :=
    { toFun := fun e ↦ (e.asHom.app T).hom
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl }
  have hcomp : evalAlg.comp (lodayUEAAction.{u, v, w} k A) = lodayTensorUEAAction k A T.obj.X := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro D
    change ((lodayUEAAction.{u, v, w} k A (UniversalEnvelopingAlgebra.ι k D)).asHom.app T).hom =
      lodayTensorUEAAction k A T.obj.X (UniversalEnvelopingAlgebra.ι k D)
    rw [lodayUEAAction_ι, lodayLieDerivNatTrans_app_hom, lodayTensorUEAAction_ι]
  exact AlgHom.congr_fun hcomp u

/-- Evaluation of the functorial UEA action `lodayUEAAction` at an object `T : FinPointed.{w}`
equals `ModuleCat.ofHom (lodayTensorUEAAction k A T.obj.X u)`. -/
theorem lodayUEAAction_app (T : FinPointed.{w}) [Fintype T.obj.X] [DecidableEq T.obj.X]
    (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    (lodayUEAAction.{u, v, w} k A u).asHom.app T =
      ModuleCat.ofHom (X := (lodayFunctor.{u, v, w} k A).obj T)
        (Y := (lodayFunctor.{u, v, w} k A).obj T) (lodayTensorUEAAction k A T.obj.X u) :=
  ModuleCat.hom_ext (lodayUEAAction_app_hom k A T u)

/-- Evaluation of the simplicial UEA action `lodaySimplicialUEAAction` at a simplex `n` equals
evaluation of `lodayUEAAction` at `Y.obj n`. -/
theorem lodaySimplicialUEAAction_app (Y : SimplicialObject FinPointed.{w})
    (n : SimplexCategoryᵒᵖ) (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    (lodaySimplicialUEAAction k A Y u).asHom.app n =
      (lodayUEAAction.{u, v, w} k A u).asHom.app (Y.obj n) := by
  let whiskerAlg : End (lodayFunctor.{u, v, w} k A) →ₐ[k] End (lodaySimplicial k A Y) :=
    { toFun := fun e ↦ End.of (Functor.whiskerLeft Y e.asHom)
      map_one' := by apply End.ext; ext m : 2; rfl
      map_mul' := fun _ _ ↦ by apply End.ext; ext m : 2; rfl
      map_zero' := by apply End.ext; ext m : 2; rfl
      map_add' := fun _ _ ↦ by apply End.ext; ext m : 2; rfl
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        apply End.ext; ext m : 2; rfl }
  have hcomp :
      whiskerAlg.comp (lodayUEAAction.{u, v, w} k A) = lodaySimplicialUEAAction k A Y := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro D; apply End.ext
    change Functor.whiskerLeft Y
        (lodayUEAAction.{u, v, w} k A (UniversalEnvelopingAlgebra.ι k D)).asHom =
      (lodaySimplicialUEAAction k A Y (UniversalEnvelopingAlgebra.ι k D)).asHom
    rw [lodayUEAAction_ι, lodaySimplicialUEAAction_ι]; rfl
  exact congr_app (congrArg End.asHom (AlgHom.congr_fun hcomp u)).symm n

/-- Naturality of the tensor-level UEA action `lodayTensorUEAAction` with respect to every
finite-set map $f : X \to Y$. -/
theorem lodayMap_comp_lodayTensorUEAAction {X : Type w} {Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    lodayMap k A f ∘ₗ lodayTensorUEAAction k A X u =
      lodayTensorUEAAction k A Y u ∘ₗ lodayMap k A f := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι D =>
    rw [lodayTensorUEAAction_ι, lodayTensorUEAAction_ι]
    exact lodayMap_comp_lodayLieDerivMap k A D f
  | algebraMap c =>
    simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, LinearMap.comp_smul,
      LinearMap.smul_comp]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hu₁, hu₂]
  | mul u₁ u₂ hu₁ hu₂ =>
    simp only [map_mul, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, hu₁, LinearMap.comp_assoc, hu₂, ← LinearMap.comp_assoc]

/-- The canonical universal enveloping algebra action
$\mathcal{U}(\mathrm{Der}_k(A, A)) \to_{\mathrm{Alg}_k} \mathrm{End}_k(A)$ lifting
`Derivation.toEndLieHom`. -/
noncomputable def derivationUEAAction :
    UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k] Module.End k A :=
  UniversalEnvelopingAlgebra.lift k (Derivation.toEndLieHom (R := k) (A := A))

/-- Evaluation of `derivationUEAAction` on a Lie generator $\iota(D)$. -/
lemma derivationUEAAction_ι (D : Derivation k A A) :
    derivationUEAAction k A (UniversalEnvelopingAlgebra.ι k D) = D.toLinearMap :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (Derivation.toEndLieHom (R := k) (A := A)) D

@[simp] lemma derivationUEAAction_ι' (D : Derivation k A A) :
    derivationUEAAction k A
        (UniversalEnvelopingAlgebra.mkAlgHom k (Derivation k A A) (TensorAlgebra.ι k D)) =
      D.toLinearMap :=
  UniversalEnvelopingAlgebra.lift_ι_apply' k (Derivation.toEndLieHom (R := k) (A := A)) D

/-- On an empty index type `X`, `lodayTensorUEAAction` acts by scalar multiplication with the
bialgebra counit `Coalgebra.counit u`. -/
theorem lodayTensorUEAAction_isEmpty (X : Type w) [IsEmpty X] [Fintype X] [DecidableEq X]
    (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    lodayTensorUEAAction k A X u = Coalgebra.counit (R := k) u • LinearMap.id := by
  let rhs : UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k]
      Module.End k (⨂[k] _ : X, A) :=
    (Algebra.ofId k (Module.End k (⨂[k] _ : X, A))).comp (Bialgebra.counitAlgHom k _)
  have heq : lodayTensorUEAAction k A X = rhs := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro D
    change lodayTensorUEAAction k A X (UniversalEnvelopingAlgebra.ι k D) =
      algebraMap k _ (Bialgebra.counitAlgHom k _ (UniversalEnvelopingAlgebra.ι k D))
    rw [lodayTensorUEAAction_ι, Bialgebra.counitAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, map_zero]
    apply PiTensorProduct.ext; ext a; simp [lodayLieDerivMap_tprod]
  simpa [rhs, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] using AlgHom.congr_fun heq u

/-- Under the splitting `PiTensorProduct.optionEquiv`, the UEA action on `Option X` is intertwined
with `Module.endTensorEndAlgHom ∘ (lodayTensorUEAAction X ⊗ derivationUEAAction) ∘ comul`. -/
theorem lodayTensorUEAAction_optionEquiv (X : Type w) [Fintype X] [DecidableEq X]
    (u : UniversalEnvelopingAlgebra k (Derivation k A A)) :
    (PiTensorProduct.optionEquiv (R := k) (fun _ : Option X ↦ A)).conjAlgEquiv k
        (lodayTensorUEAAction k A (Option X) u) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := ⨂[k] _ : X, A) (N := A)
        ((Algebra.TensorProduct.map (lodayTensorUEAAction k A X) (derivationUEAAction k A))
          (Coalgebra.comul (R := k) u)) := by
  let e := PiTensorProduct.optionEquiv (R := k) (fun _ : Option X ↦ A)
  let rhs : UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k]
      Module.End k ((⨂[k] _ : X, A) ⊗[k] A) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := ⨂[k] _ : X, A) (N := A)).comp
      ((Algebra.TensorProduct.map (lodayTensorUEAAction k A X) (derivationUEAAction k A)).comp
        (Bialgebra.comulAlgHom k _))
  let rhs' : UniversalEnvelopingAlgebra k (Derivation k A A) →ₐ[k]
      Module.End k (⨂[k] _ : Option X, A) :=
    ((e.conjAlgEquiv k).symm : Module.End k ((⨂[k] _ : X, A) ⊗[k] A) →ₐ[k] _).comp rhs
  have heq : lodayTensorUEAAction k A (Option X) = rhs' := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro D
    apply (e.conjAlgEquiv k).injective
    have hconj : (e.conjAlgEquiv k) (rhs' (UniversalEnvelopingAlgebra.ι k D)) =
        rhs (UniversalEnvelopingAlgebra.ι k D) :=
      (e.conjAlgEquiv k).apply_symm_apply _
    rw [show (rhs'.toLieHom.comp (UniversalEnvelopingAlgebra.ι k)) D =
        rhs' (UniversalEnvelopingAlgebra.ι k D) from rfl, hconj]
    change e.conjAlgEquiv k
        (lodayTensorUEAAction k A (Option X) (UniversalEnvelopingAlgebra.ι k D)) =
      Module.endTensorEndAlgHom
        (Algebra.TensorProduct.map (lodayTensorUEAAction k A X) (derivationUEAAction k A)
          (Bialgebra.comulAlgHom k _ (UniversalEnvelopingAlgebra.ι k D)))
    rw [lodayTensorUEAAction_ι, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      lodayTensorUEAAction_ι, derivationUEAAction_ι, map_one, map_one]
    apply TensorProduct.ext; refine LinearMap.ext fun t ↦ ?_
    induction t using PiTensorProduct.induction_on with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
    | smul_tprod r a =>
      refine LinearMap.ext fun b ↦ ?_
      let ab : Option X → A := Option.elim' b a
      have hab : e.symm (PiTensorProduct.tprod k a ⊗ₜ[k] b) = PiTensorProduct.tprod k ab :=
        (PiTensorProduct.optionEquiv_symm_tmul (R := k) (fun _ : Option X ↦ A) a b).trans
          (congrArg _ (funext fun | none => rfl | some _ => rfl))
      change e (lodayLieDerivMap k A D (Option X)
          (e.symm ((r • PiTensorProduct.tprod k a) ⊗ₜ b))) =
        (Module.endTensorEndAlgHom (lodayLieDerivMap k A D X ⊗ₜ[k] (1 : Module.End k A)) +
          Module.endTensorEndAlgHom ((1 : Module.End k (⨂[k] _ : X, A)) ⊗ₜ[k] D.toLinearMap))
          ((r • PiTensorProduct.tprod k a) ⊗ₜ b)
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [LinearMap.add_apply, Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.id_apply, LinearMap.id_apply,
        Derivation.coeFn_coe, hab, lodayLieDerivMap_tprod, map_sum, Fintype.sum_option, add_comm]
      congr 1
      · rw [lodayLieDerivMap_tprod, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PiTensorProduct.optionEquiv_tprod]
        refine congrArg₂ (· ⊗ₜ[k] ·) (congrArg (PiTensorProduct.tprod k) ?_) (by simp [ab])
        funext y; by_cases hy : y = x <;> simp [ab, hy]
      · rw [PiTensorProduct.optionEquiv_tprod]
        refine congrArg₂ (· ⊗ₜ[k] ·) (congrArg (PiTensorProduct.tprod k) ?_) (by simp [ab])
        funext y; simp [ab]
  have hu := congrArg (e.conjAlgEquiv k) (AlgHom.congr_fun heq u)
  simpa [rhs', rhs] using hu

end LieBracketAndUEAAction

/-! ### 3. Higher-Derivation Natural Endomorphisms on the Loday Functor -/

section LodayHigherDerivMap

universe u v w z

variable (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The degree-$r$ higher-derivation Loday endomorphism
$L_D^r(X) : A^{\otimes X} \to_k A^{\otimes X}$ associated to an arbitrary Hasse–Schmidt higher
derivation `D : Algebra.HigherDerivation k A`, sending
`⨂ₜ a ↦ ∑ p ∈ Finset.piAntidiag Finset.univ r, ⨂ₜ (fun x ↦ D (p x) (a x))`. -/
noncomputable def lodayHigherDerivMap (D : Algebra.HigherDerivation k A) (r : ℕ)
    (X : Type w) [Fintype X] [DecidableEq X] : (⨂[k] _ : X, A) →ₗ[k] (⨂[k] _ : X, A) :=
  ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset X) r, PiTensorProduct.map fun x ↦ D (p x)

lemma lodayHigherDerivMap_def (D : Algebra.HigherDerivation k A) (r : ℕ)
    (X : Type w) [Fintype X] [DecidableEq X] :
    lodayHigherDerivMap k A D r X =
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset X) r,
        PiTensorProduct.map fun x ↦ D (p x) := by
  rfl

@[simp, grind =] lemma lodayHigherDerivMap_tprod (D : Algebra.HigherDerivation k A) (r : ℕ)
    {X : Type w} [Fintype X] [DecidableEq X] (a : X → A) :
    lodayHigherDerivMap k A D r X (PiTensorProduct.tprod k a) =
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset X) r,
        PiTensorProduct.tprod k (fun x ↦ D (p x) (a x)) := by
  rw [lodayHigherDerivMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ PiTensorProduct.map_tprod _ a

lemma lodayHigherDerivMap_congr_inst (D : Algebra.HigherDerivation k A) (r : ℕ) {X : Type w}
    (hF₁ hF₂ : Fintype X) (hD₁ hD₂ : DecidableEq X) :
    @lodayHigherDerivMap k A _ _ _ D r X hF₁ hD₁ =
      @lodayHigherDerivMap k A _ _ _ D r X hF₂ hD₂ := by
  obtain rfl : hF₁ = hF₂ := Subsingleton.elim _ _
  obtain rfl : hD₁ = hD₂ := Subsingleton.elim _ _
  rfl

/-- For a normalized higher derivation $D$, the degree-$0$ Loday operator $L_D^0(X)$ is the
identity on $A^{\otimes X}$. -/
theorem lodayHigherDerivMap_zero {D : Algebra.HigherDerivation k A} (hD : D.IsNormalized)
    (X : Type w) [Fintype X] [DecidableEq X] :
    lodayHigherDerivMap k A D 0 X = LinearMap.id := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, lodayHigherDerivMap_tprod, Finset.piAntidiag_zero,
    Finset.sum_singleton, Pi.zero_apply, hD.apply_zero, LinearMap.id_apply]

/-- For a normalized higher derivation $D$, the degree-$1$ Loday operator $L_D^1(X)$ coincides with
the Lie derivative $L_{D_1}(X)$ of the degree-$1$ derivation `hD.toDerivation`. -/
theorem lodayHigherDerivMap_one {D : Algebra.HigherDerivation k A} (hD : D.IsNormalized)
    (X : Type w) [Fintype X] [DecidableEq X] :
    lodayHigherDerivMap k A D 1 X = lodayLieDerivMap k A hD.toDerivation X := by
  have hpi : ∀ {p : X → ℕ}, p ∈ Finset.piAntidiag (Finset.univ : Finset X) 1 →
      ∃ x : X, p = Pi.single x 1 := fun {p} hp ↦ by
    have hsum : ∑ y : X, p y = 1 := (Finset.mem_piAntidiag.1 hp).1
    have hne : ∑ y : X, p y ≠ 0 := by rw [hsum]; exact one_ne_zero
    obtain ⟨x, _, hpx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hle : p x ≤ 1 := by
      have := Finset.single_le_sum (fun y _ ↦ Nat.zero_le (p y)) (Finset.mem_univ x); omega
    have hpx : p x = 1 := by omega
    have hrest : ∑ y ∈ Finset.univ.erase x, p y = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum; omega
    refine ⟨x, funext fun y ↦ ?_⟩
    by_cases hy : y = x
    · subst hy; simp [hpx]
    · have hpy := Finset.sum_eq_zero_iff.1 hrest y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)
      simp [hy, hpy]
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, lodayHigherDerivMap_tprod, lodayLieDerivMap_tprod]
  refine Finset.sum_bij' (fun p hp ↦ (hpi hp).choose) (fun x _ ↦ Pi.single x 1) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x _; rw [Finset.mem_piAntidiag]; exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  · intro p hp; exact (hpi hp).choose_spec.symm
  · intro x _
    have hmem : Pi.single x (1 : ℕ) ∈ Finset.piAntidiag (Finset.univ : Finset X) 1 := by
      rw [Finset.mem_piAntidiag]; exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
    have hx := (hpi hmem).choose_spec
    by_contra hne
    have := congrFun hx x
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
  · intro p hp
    set x := (hpi hp).choose
    have hpx : p = Pi.single x 1 := (hpi hp).choose_spec
    congr 1; funext y
    by_cases hy : y = x
    · subst hy; simp [hpx]
    · simp [hpx, hy, hD.apply_zero]

/-- Naturality of the degree-$r$ higher-derivation Loday operator $L_D^r$ with respect to every
finite-set map $f : X \to Y$:
$\mathcal{L}(A)(f) \circ L_D^r(X) = L_D^r(Y) \circ \mathcal{L}(A)(f)$.
Holds for every `D : Algebra.HigherDerivation k A` without requiring normalization. -/
theorem lodayMap_comp_lodayHigherDerivMap (D : Algebra.HigherDerivation k A) (r : ℕ)
    {X : Type w} {Y : Type z} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) :
    lodayMap k A f ∘ₗ lodayHigherDerivMap k A D r X =
      lodayHigherDerivMap k A D r Y ∘ₗ lodayMap k A f := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, lodayHigherDerivMap_tprod,
    map_sum, lodayMap_tprod]
  symm
  have hleib :
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset Y) r,
          PiTensorProduct.tprod k (fun y ↦ D (p y) (lodayFiberProd f a y)) =
        ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset Y) r,
          ∑ q ∈ Fintype.piFinset
              (fun y : Y ↦ Finset.piAntidiag (Finset.univ.filter (fun x ↦ f x = y)) (p y)),
            PiTensorProduct.tprod k
              (fun y ↦ ∏ x ∈ Finset.univ.filter (fun x ↦ f x = y), D (q y x) (a x)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [show (fun y : Y ↦ D (p y) (lodayFiberProd f a y)) =
          fun y : Y ↦ ∑ q ∈ Finset.piAntidiag (Finset.univ.filter (fun x ↦ f x = y)) (p y),
            ∏ x ∈ Finset.univ.filter (fun x ↦ f x = y), D (q x) (a x) from
        funext fun y ↦ by
          rw [lodayFiberProd_def]
          exact D.apply_prod_piAntidiag (Finset.univ.filter (fun x ↦ f x = y)) a (p y)]
      exact (PiTensorProduct.tprod k).map_sum_finset _ _
  rw [hleib, Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun pq _ x ↦ pq.2 (f x) x)
    (fun s _ ↦ ⟨fun y ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), s x,
      fun y x ↦ if f x = y then s x else 0⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_sigma, Finset.mem_piAntidiag, Fintype.mem_piFinset] at hpq ⊢
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    calc
      ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), q (f x) x
        = ∑ y : Y, p y := Finset.sum_congr rfl fun y _ ↦
          (Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]).trans (hpq.2 y).1
      _ = r := hpq.1.1
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_piAntidiag, Fintype.mem_piFinset] at hs ⊢
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun y ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
    · rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]; exact hs.1
    · exact Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left (Finset.mem_filter.1 hx).2]
    · by_cases hfx : f x = y
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hfx⟩
      · exact absurd (ite_eq_right hfx) hx
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_sigma, Finset.mem_piAntidiag, Fintype.mem_piFinset] at hpq
    refine Sigma.ext (funext fun y ↦ ?_) (heq_of_eq (funext fun y ↦ funext fun x ↦ ?_))
    · exact (Finset.sum_congr rfl fun x hx ↦ by
        dsimp only; rw [(Finset.mem_filter.1 hx).2]).trans (hpq.2 y).1
    · dsimp only
      by_cases hfx : f x = y
      · rw [ite_eq_left hfx, hfx]
      · rw [ite_eq_right hfx]; by_contra hne
        exact hfx (Finset.mem_filter.1 ((hpq.2 y).2 x (Ne.symm hne))).2
  · intro s _; funext x; simp
  · rintro ⟨p, q⟩ _
    congr 1; funext y; rw [lodayFiberProd_def]
    exact Finset.prod_congr rfl fun x hx ↦ by dsimp only; rw [(Finset.mem_filter.1 hx).2]

end LodayHigherDerivMap

section LodayHigherDerivFunctor

universe u v w

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- The degree-$r$ higher-derivation natural endomorphism
$L_D^r : \mathcal{L}(A) \longrightarrow \mathcal{L}(A)$ on `FinPointed.{w}` induced by any
Hasse–Schmidt higher derivation `D : Algebra.HigherDerivation k A`. -/
noncomputable def lodayHigherDerivNatTrans (D : Algebra.HigherDerivation k A) (r : ℕ) :
    lodayFunctor.{u, v, w} k A ⟶ lodayFunctor.{u, v, w} k A where
  app T := ModuleCat.ofHom (X := (lodayFunctor.{u, v, w} k A).obj T)
    (Y := (lodayFunctor.{u, v, w} k A).obj T)
    (@lodayHigherDerivMap k A _ _ _ D r T.obj.X (Fintype.ofFinite _) (Classical.decEq _))
  naturality {T₁ T₂} f := ModuleCat.hom_ext <| by
    let _ := Fintype.ofFinite T₁.obj.X; let _ := Fintype.ofFinite T₂.obj.X
    let _ := Classical.decEq T₁.obj.X; let _ := Classical.decEq T₂.obj.X
    change lodayHigherDerivMap k A D r T₂.obj.X ∘ₗ ((lodayFunctor.{u, v, w} k A).map f).hom =
      ((lodayFunctor.{u, v, w} k A).map f).hom ∘ₗ lodayHigherDerivMap k A D r T₁.obj.X
    rw [lodayFunctor_map_eq_lodayMap]
    exact (lodayMap_comp_lodayHigherDerivMap k A D r f.hom.toFun).symm

lemma lodayHigherDerivNatTrans_app_hom (D : Algebra.HigherDerivation k A) (r : ℕ)
    (T : FinPointed.{w}) [Fintype T.obj.X] [DecidableEq T.obj.X] :
    ((lodayHigherDerivNatTrans.{u, v, w} k A D r).app T).hom =
      lodayHigherDerivMap k A D r T.obj.X :=
  lodayHigherDerivMap_congr_inst k A D r _ _ _ _

@[simp] lemma lodayHigherDerivNatTrans_app_tprod (D : Algebra.HigherDerivation k A) (r : ℕ)
    (T : FinPointed.{w}) [Fintype T.obj.X] [DecidableEq T.obj.X] (a : T.obj.X → A) :
    (lodayHigherDerivNatTrans.{u, v, w} k A D r).app T (PiTensorProduct.tprod k a) =
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset T.obj.X) r,
        PiTensorProduct.tprod k (fun x ↦ D (p x) (a x)) :=
  (congrArg (fun φ ↦ φ (PiTensorProduct.tprod k a))
    (lodayHigherDerivNatTrans_app_hom k A D r T)).trans (lodayHigherDerivMap_tprod k A D r a)

/-- For a normalized higher derivation $D$,
`lodayHigherDerivNatTrans k A D 0 = 𝟙 (lodayFunctor k A)`. -/
theorem lodayHigherDerivNatTrans_zero {D : Algebra.HigherDerivation k A} (hD : D.IsNormalized) :
    lodayHigherDerivNatTrans.{u, v, w} k A D 0 = 𝟙 (lodayFunctor.{u, v, w} k A) := by
  ext T : 2; apply ModuleCat.hom_ext
  let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
  rw [lodayHigherDerivNatTrans_app_hom]; exact lodayHigherDerivMap_zero k A hD T.obj.X

/-- For a normalized higher derivation $D$, `lodayHigherDerivNatTrans k A D 1` agrees with
`lodayLieDerivNatTrans k A hD.toDerivation`. -/
theorem lodayHigherDerivNatTrans_one {D : Algebra.HigherDerivation k A} (hD : D.IsNormalized) :
    lodayHigherDerivNatTrans.{u, v, w} k A D 1 =
      lodayLieDerivNatTrans.{u, v, w} k A hD.toDerivation := by
  ext T : 2; apply ModuleCat.hom_ext
  let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
  rw [lodayHigherDerivNatTrans_app_hom, lodayLieDerivNatTrans_app_hom]
  exact lodayHigherDerivMap_one k A hD T.obj.X

/-- Whiskered simplicial higher-derivation endomorphism
$L_D^{Y, r} : \mathcal{L}^Y(A) \longrightarrow \mathcal{L}^Y(A)$ for any pointed simplicial finite
set `Y : SimplicialObject FinPointed.{w}`. -/
noncomputable def lodaySimplicialHigherDeriv (Y : SimplicialObject FinPointed.{w})
    (D : Algebra.HigherDerivation k A) (r : ℕ) :
    lodaySimplicial k A Y ⟶ lodaySimplicial k A Y :=
  Functor.whiskerLeft Y (lodayHigherDerivNatTrans.{u, v, w} k A D r)

lemma lodaySimplicialHigherDeriv_app_hom (Y : SimplicialObject FinPointed.{w})
    (D : Algebra.HigherDerivation k A) (r : ℕ) (n : SimplexCategoryᵒᵖ)
    [Fintype (Y.obj n).obj.X] [DecidableEq (Y.obj n).obj.X] :
    ((lodaySimplicialHigherDeriv k A Y D r).app n).hom =
      lodayHigherDerivMap k A D r (Y.obj n).obj.X :=
  lodayHigherDerivNatTrans_app_hom k A D r (Y.obj n)

lemma lodaySimplicialHigherDeriv_app_tprod (Y : SimplicialObject FinPointed.{w})
    (D : Algebra.HigherDerivation k A) (r : ℕ) (n : SimplexCategoryᵒᵖ)
    [Fintype (Y.obj n).obj.X] [DecidableEq (Y.obj n).obj.X] (a : (Y.obj n).obj.X → A) :
    (lodaySimplicialHigherDeriv k A Y D r).app n (PiTensorProduct.tprod k a) =
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset (Y.obj n).obj.X) r,
        PiTensorProduct.tprod k (fun x ↦ D (p x) (a x)) :=
  lodayHigherDerivNatTrans_app_tprod k A D r (Y.obj n) a

end LodayHigherDerivFunctor

/-! ### 4. Coproduct-Compatible UEA Sequences and Higher-Derivation Operators -/

section UEADividedPowerBridge

universe u v w

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

private lemma reindex_eq_lodayMap {X Y : Type*} [Fintype X] [DecidableEq Y] (e : X ≃ Y) :
    (PiTensorProduct.reindex k (fun _ ↦ A) e).toLinearMap = lodayMap k A e := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, lodayMap_tprod]
  congr 1; funext y
  rw [lodayFiberProd_def, Finset.prod_eq_single (e.symm y)]
  · intro x hx hne; exact absurd ((e.eq_symm_apply).2 (Finset.mem_filter.1 hx).2) hne
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (e.symm y), e.apply_symm_apply y⟩) hnot

private lemma lodayTensorUEAAction_eq_of_equiv {X : Type w} {Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    {D : Algebra.HigherDerivation k A} {u : UniversalEnvelopingAlgebra k (Derivation k A A)}
    {m : ℕ} (hX : lodayTensorUEAAction k A X u = lodayHigherDerivMap k A D m X) :
    lodayTensorUEAAction k A Y u = lodayHigherDerivMap k A D m Y := by
  have h1 := lodayMap_comp_lodayTensorUEAAction k A e u
  have h2 := lodayMap_comp_lodayHigherDerivMap k A D m e
  rw [← reindex_eq_lodayMap k A e] at h1 h2
  rw [hX] at h1
  apply LinearMap.ext; intro x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    LinearMap.congr_fun (h1.symm.trans h2) ((PiTensorProduct.reindex k _ e).symm x)

private lemma counit_eq_zero_of_comul_antidiagonal
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)) (hu0 : u 0 = 1)
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2) :
    ∀ m : ℕ, Coalgebra.counit (R := k) (u (m + 1)) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hco : TensorProduct.lid k _
        ((Coalgebra.counit (R := k)).rTensor _ (Coalgebra.comul (R := k) (u (m + 1)))) =
        u (m + 1) := by simp
    rw [hcomul (m + 1), map_sum, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Finset.sum_range_succ] at hco
    have hmid : ∑ x ∈ Finset.range m,
        TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _
          (u (x + 1) ⊗ₜ[k] u (m + 1 - (x + 1)))) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [ih x hx]
    rw [hmid, zero_add] at hco
    simp only [Nat.sub_zero, Nat.sub_self, hu0, LinearMap.rTensor_tmul, Bialgebra.counit_one,
      TensorProduct.lid_tmul, one_smul] at hco
    have hzero : Coalgebra.counit (R := k) (u (m + 1)) • (1 : UniversalEnvelopingAlgebra k
        (Derivation k A A)) = 0 := by
      simpa [add_sub_cancel_right] using congrArg (· - u (m + 1)) hco
    simpa [Bialgebra.counit_one] using congrArg (Coalgebra.counit (R := k)) hzero

private lemma lodayTensorUEAAction_option_of_comul {D : Algebra.HigherDerivation k A}
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A))
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2)
    (hact : ∀ m : ℕ, derivationUEAAction k A (u m) = D m)
    {X : Type w} [Fintype X] [DecidableEq X]
    (hX : ∀ m : ℕ, lodayTensorUEAAction k A X (u m) = lodayHigherDerivMap k A D m X) (m : ℕ) :
    lodayTensorUEAAction k A (Option X) (u m) = lodayHigherDerivMap k A D m (Option X) := by
  let e := PiTensorProduct.optionEquiv (R := k) (fun _ : Option X ↦ A)
  have hconj := lodayTensorUEAAction_optionEquiv k A X (u m)
  rw [hcomul m, map_sum, map_sum] at hconj
  apply PiTensorProduct.ext; ext a; apply e.injective
  have heval : e (lodayTensorUEAAction k A (Option X) (u m) (PiTensorProduct.tprod k a)) =
      (e.conjAlgEquiv k (lodayTensorUEAAction k A (Option X) (u m)))
        (PiTensorProduct.tprod k (fun x ↦ a (some x)) ⊗ₜ[k] a none) := by
    simp only [e, LinearEquiv.conjAlgEquiv_apply_apply, EmbeddingLike.apply_eq_iff_eq,
      PiTensorProduct.optionEquiv_symm_tmul]
    congr 2; funext t; cases t <;> rfl
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, heval, hconj,
    LinearMap.sum_apply, lodayHigherDerivMap_tprod, map_sum]
  have hrhs :
      ∑ ij ∈ Finset.antidiagonal m,
          Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (M := ⨂[k] _ : X, A) (N := A)
            (Algebra.TensorProduct.map (lodayTensorUEAAction k A X) (derivationUEAAction k A)
              (u ij.1 ⊗ₜ[k] u ij.2))
            (PiTensorProduct.tprod k (fun x ↦ a (some x)) ⊗ₜ[k] a none) =
        ∑ ij ∈ Finset.antidiagonal m,
          ∑ q ∈ Finset.piAntidiag (Finset.univ : Finset X) ij.1,
            PiTensorProduct.tprod k (fun x ↦ D (q x) (a (some x))) ⊗ₜ[k] D ij.2 (a none) :=
    Finset.sum_congr rfl fun ij _ ↦ by
      rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, hX ij.1, hact ij.2,
        lodayHigherDerivMap_tprod, TensorProduct.sum_tmul]
  rw [hrhs, Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ ↦ Option.elim' s.1.2 s.2)
    (fun p _ ↦ ⟨(∑ x : X, p (some x), p none), fun x ↦ p (some x)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, q⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hs ⊢
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [Fintype.sum_option]; change j + ∑ x : X, q x = m; rw [hs.2.1]; omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hp ⊢
    refine ⟨?_, trivial, fun _ _ ↦ Finset.mem_univ _⟩
    have hsum := hp.1; rw [Fintype.sum_option] at hsum; omega
  · rintro ⟨⟨i, j⟩, q⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hs
    exact Sigma.ext (Prod.ext hs.2.1 rfl) (heq_of_eq rfl)
  · intro p _; funext o; cases o <;> rfl
  · rintro ⟨⟨i, j⟩, q⟩ _; dsimp only [e]; rw [PiTensorProduct.optionEquiv_tprod]; rfl

private lemma lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul_fin
    {D : Algebra.HigherDerivation k A}
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)) (hu0 : u 0 = 1)
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2)
    (hact : ∀ m : ℕ, derivationUEAAction k A (u m) = D m) :
    ∀ (n m : ℕ), lodayTensorUEAAction k A (Fin n) (u m) = lodayHigherDerivMap k A D m (Fin n)
  | 0, m => by
    rw [lodayTensorUEAAction_isEmpty]
    cases m with
    | zero =>
      rw [hu0, Bialgebra.counit_one, one_smul]
      apply PiTensorProduct.ext; ext a
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        lodayHigherDerivMap_tprod, Finset.piAntidiag_zero, Finset.sum_singleton, LinearMap.id_apply]
      congr 1; funext x; exact Fin.elim0 x
    | succ m =>
      rw [counit_eq_zero_of_comul_antidiagonal k A u hu0 hcomul m, zero_smul]
      apply PiTensorProduct.ext; ext a
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        lodayHigherDerivMap_tprod, LinearMap.zero_apply, Finset.univ_eq_empty,
        Finset.piAntidiag_empty_of_ne_zero (Nat.succ_ne_zero m), Finset.sum_empty]
  | n + 1, m =>
    lodayTensorUEAAction_eq_of_equiv k A
      { toFun := Option.elim' 0 Fin.succ, invFun := Fin.cases none some
        left_inv := fun o ↦ by cases o <;> rfl, right_inv := Fin.cases rfl fun _ ↦ rfl }
      (lodayTensorUEAAction_option_of_comul k A u hcomul hact
        (lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul_fin u hu0 hcomul hact n) m)

/-- General divided-power coproduct bridge: for any sequence
`u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)` with `u 0 = 1`, antidiagonal coproduct
`Coalgebra.comul (u m) = ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ u ij.2`, and single-factor
action `derivationUEAAction k A (u m) = D m`, the tensor-level UEA action
`lodayTensorUEAAction k A X (u m)` coincides with the higher-derivation Loday operator
`lodayHigherDerivMap k A D m X` for every finite type `X`. -/
theorem lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul
    {D : Algebra.HigherDerivation k A}
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)) (hu0 : u 0 = 1)
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2)
    (hact : ∀ m : ℕ, derivationUEAAction k A (u m) = D m)
    (X : Type w) [Fintype X] [DecidableEq X] (m : ℕ) :
    lodayTensorUEAAction k A X (u m) = lodayHigherDerivMap k A D m X :=
  lodayTensorUEAAction_eq_of_equiv k A (Fintype.equivFin X).symm
    (lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul_fin k A u hu0 hcomul hact
      (Fintype.card X) m)

/-- Functorial corollary of `lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul`:
`(lodayUEAAction k A (u m)).asHom = lodayHigherDerivNatTrans k A D m`. -/
theorem lodayUEAAction_eq_lodayHigherDerivNatTrans_of_comul
    {D : Algebra.HigherDerivation k A}
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)) (hu0 : u 0 = 1)
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2)
    (hact : ∀ m : ℕ, derivationUEAAction k A (u m) = D m) (m : ℕ) :
    (lodayUEAAction.{u, v, w} k A (u m)).asHom = lodayHigherDerivNatTrans.{u, v, w} k A D m := by
  ext T : 2
  let _ := Fintype.ofFinite T.obj.X; let _ := Classical.decEq T.obj.X
  apply ModuleCat.hom_ext
  rw [lodayUEAAction_app_hom, lodayHigherDerivNatTrans_app_hom]
  exact lodayTensorUEAAction_eq_lodayHigherDerivMap_of_comul k A u hu0 hcomul hact T.obj.X m

/-- Simplicial corollary of `lodayUEAAction_eq_lodayHigherDerivNatTrans_of_comul`:
`(lodaySimplicialUEAAction k A Y (u m)).asHom = lodaySimplicialHigherDeriv k A Y D m`. -/
theorem lodaySimplicialUEAAction_eq_lodaySimplicialHigherDeriv_of_comul
    (Y : SimplicialObject FinPointed.{w}) {D : Algebra.HigherDerivation k A}
    (u : ℕ → UniversalEnvelopingAlgebra k (Derivation k A A)) (hu0 : u 0 = 1)
    (hcomul : ∀ m : ℕ, Coalgebra.comul (R := k) (u m) =
      ∑ ij ∈ Finset.antidiagonal m, u ij.1 ⊗ₜ[k] u ij.2)
    (hact : ∀ m : ℕ, derivationUEAAction k A (u m) = D m) (m : ℕ) :
    (lodaySimplicialUEAAction k A Y (u m)).asHom = lodaySimplicialHigherDeriv k A Y D m := by
  ext n : 2
  rw [lodaySimplicialUEAAction_app,
    lodayUEAAction_eq_lodayHigherDerivNatTrans_of_comul k A u hu0 hcomul hact m]
  rfl

end UEADividedPowerBridge

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

universe u

private lemma tprod_ones_ne_zero (k : Type u) [CommRing k] [Nontrivial k] :
    PiTensorProduct.tprod k (fun _ : Fin 2 ↦ (1 : k[X])) ≠ 0 := by
  intro hzero
  have hev : PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin 2) k[X])
      (PiTensorProduct.tprod k (fun _ : Fin 2 ↦ (1 : k[X]))) = 0 := by rw [hzero, map_zero]
  rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one] at hev
  exact one_ne_zero hev

/-- Non-vacuity witness for `lodayLieDerivMap`: over any nontrivial commutative ring `k`, the Lie
derivative of `Polynomial.derivative'` on `k[X] ⊗_k k[X]` maps `X ⊗ 1` to `1 ⊗ 1 ≠ 0`. -/
theorem lodayLieDerivMap_polynomial_derivative'_ne_zero (k : Type u) [CommRing k] [Nontrivial k] :
    lodayLieDerivMap k k[X] (Polynomial.derivative' : Derivation k k[X] k[X]) (Fin 2)
        (PiTensorProduct.tprod k ![Polynomial.X, (1 : k[X])]) ≠ 0 := by
  rw [lodayLieDerivMap_tprod, Fin.sum_univ_two]
  have h0 : Function.update (![Polynomial.X, (1 : k[X])] : Fin 2 → k[X]) 0
      (Polynomial.derivative' (Polynomial.X : k[X])) = fun _ ↦ (1 : k[X]) := by
    funext i; fin_cases i <;> simp
  have h1 : PiTensorProduct.tprod k
      (Function.update (![Polynomial.X, (1 : k[X])] : Fin 2 → k[X]) 1
        (Polynomial.derivative' (1 : k[X]))) = 0 := by
    rw [Derivation.map_one_eq_zero]; exact (PiTensorProduct.tprod k).map_update_zero _ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h0, h1, add_zero]
  exact tprod_ones_ne_zero k

/-- Non-vacuity witness for `lodayHigherDerivMap` in degree $1$: over any nontrivial commutative
`ℚ`-algebra `k`, the degree-$1$ higher-derivation Loday operator for
`Algebra.HigherDerivation.exp derivative'` on `k[X] ⊗_k k[X]` is nonzero on `X ⊗ 1`. -/
theorem lodayHigherDerivMap_exp_derivative'_ne_zero (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] :
    lodayHigherDerivMap k k[X]
        (Algebra.HigherDerivation.exp (Polynomial.derivative' : Derivation k k[X] k[X])) 1 (Fin 2)
        (PiTensorProduct.tprod k ![Polynomial.X, (1 : k[X])]) ≠ 0 := by
  rw [lodayHigherDerivMap_one k k[X] (Algebra.HigherDerivation.isNormalized_exp _),
    Algebra.HigherDerivation.exp_toDerivation_eq]
  exact lodayLieDerivMap_polynomial_derivative'_ne_zero k

/-- Non-vacuity witness for `lodayHigherDerivMap` in degree $2$: over any nontrivial commutative
`ℚ`-algebra `k`, the degree-$2$ higher-derivation Loday operator for
`Algebra.HigherDerivation.exp derivative'` on `k[X] ⊗_k k[X]` maps `X ⊗ X` to `1 ⊗ 1`
(which is nonzero). -/
theorem lodayHigherDerivMap_exp_derivative'_two_ne_zero (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] :
    lodayHigherDerivMap k k[X]
        (Algebra.HigherDerivation.exp (Polynomial.derivative' : Derivation k k[X] k[X])) 2 (Fin 2)
        (PiTensorProduct.tprod k ![Polynomial.X, Polynomial.X]) ≠ 0 := by
  rw [lodayHigherDerivMap_tprod]
  let p11 : Fin 2 → ℕ := ![1, 1]
  have hp11 : p11 ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simp [p11, Fin.sum_univ_two], fun _ _ ↦ Finset.mem_univ _⟩
  rw [Finset.sum_eq_single p11]
  · convert tprod_ones_ne_zero k using 2; funext i; fin_cases i <;> simp [p11]
  · intro p hp hne
    have hsum : p 0 + p 1 = 2 := by simpa [Fin.sum_univ_two] using (Finset.mem_piAntidiag.1 hp).1
    have hgt : p 0 ≥ 2 ∨ p 1 ≥ 2 := by
      by_contra hlt; push Not at hlt
      apply hne; funext i; fin_cases i <;> simp [p11] <;> omega
    have hkill : ∀ n ≥ 2, Algebra.HigherDerivation.exp
        (Polynomial.derivative' : Derivation k k[X] k[X]) n Polynomial.X = 0 := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Algebra.HigherDerivation.exp_apply, Function.iterate_add_apply,
        show (Polynomial.derivative' : Derivation k k[X] k[X])^[2] Polynomial.X = 0 by
          simp [Function.iterate_succ_apply'], iterate_map_zero, smul_zero]
    rcases hgt with h0 | h1
    · exact (PiTensorProduct.tprod k).map_coord_zero 0 (by simpa using hkill (p 0) h0)
    · exact (PiTensorProduct.tprod k).map_coord_zero 1 (by simpa using hkill (p 1) h1)
  · exact fun hnot ↦ absurd hp11 hnot

end NonVacuityWitnesses

end PaperLib.HigherOrderHochschild
