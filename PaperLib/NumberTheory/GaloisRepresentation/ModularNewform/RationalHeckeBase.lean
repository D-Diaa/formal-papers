/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveLevel
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveSpan
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Rational Simultaneous Moduli `Y₁(L; Γ¹(ℓ))_ℚ`, Invariant Quotient `Y₁(L; ℓ)_ℚ`, and `π₁^*`

For integers $L \ge 5$ and prime $\ell \nmid L$, this module constructs the algebraic
$\mathbb{Q}$-model of the simultaneous moduli scheme $Y_1(L; \Gamma^1(\ell))_{\mathbb{Q}}$,
establishes its cartesian base-change pullback square along
$\mathrm{Spec}\,\mathbb{C} \to \mathrm{Spec}\,\mathbb{Q}$, passes to
$(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariants to define the rational Hecke curve coordinate ring
`Y1EllRatCoordRing` and function field `Y1EllRatFunctionField`, establishes its exact constant
field $\mathbb{Q}$, one-variable function-field structure, and complex comparison isomorphism
$\mathrm{Frac}(\mathbb{C} \otimes_{\mathbb{Q}} \mathrm{Y1EllRatFunctionField})
\simeq_{\mathbb{C}} \mathcal{M}(X_1(L; \ell))$, and constructs the first rational Hecke
degeneracy embedding `y1RatHeckeComap₁`.

## Main definitions

* `invariantSubalgebraBaseChangeEquiv`: compatibility of finite-group invariant subalgebras with
  $\mathbb{C} \otimes_{\mathbb{Q}} (-)$.
* `yOneSimRat`, `yOneSimRatForget`, `Y1SimRatCoordRing`, `yOneSimRatDeckAut`: the simultaneous
  $\mathbb{Q}$-moduli scheme, forgetful morphism, coordinate ring, and
  $(\mathbb{Z}/\ell\mathbb{Z})^\times$-deck action.
* `Y1EllRatCoordRing`, `Y1EllRatFunctionField`: the $(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariant
  coordinate ring and function field of $Y_1(L; \ell)_{\mathbb{Q}}$.
* `y1EllRatComplexEquiv`: the complex meromorphic comparison isomorphism
  `FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) ≃ₐ[ℂ] ℳ(X1Upper0 L ℓ)`.
* `y1RatHeckeComap₁`: the first rational Hecke degeneracy embedding classifying
  $(E, P, C) \mapsto (E, P)$.

## Main results

* `isPullback_yOneSim_baseChange`, `y1SimRatBaseChangeCoordEquiv`: cartesian base change for
  `yOneSimRat L ℓ`.
* `y1EllRatBaseChangeCoordEquiv`, `isIntegrallyClosedIn_y1EllRatFunctionField`,
  `isFunctionField_y1EllRatFunctionField`: exact constant field and function-field structure of
  `Y1EllRatFunctionField`.
* `y1EllRatComplexEquiv_heckeComap₁`: complex base-change compatibility of `y1RatHeckeComap₁` with
  `ModularCurveHecke.heckeComap₁`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 3–4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer GTM 228, 2005, §§5.2, 7.7.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory WeierstrassCurve
  CongruenceSubgroup TauCeti TauCeti.AlgebraicGeometry TauCeti.Fuchsian UpperHalfPlane
  ModularGroup
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel

open scoped TensorProduct IntermediateField

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase

/-! ### Section 1: Invariant Subalgebra Base Change and Function-Field Finiteness -/

section InvariantBaseChange

/-- **Denominator-norm descent over $\mathbb{Q}$**: if a finite group $G$ acts by
$\mathbb{Q}$-algebra automorphisms on an integral domain $R$, then every $G$-invariant element of
$\mathrm{Frac}(R)$ lies in the image of $\mathrm{Frac}(R^G)$. -/
theorem exists_eq_fractionRing_fixedPoints_rat {G R : Type*} [Group G] [Finite G]
    [CommRing R] [IsDomain R] [Algebra ℚ R] (act : G →* (R ≃ₐ[ℚ] R))
    (R₀ : Subalgebra ℚ R) (hR₀ : ∀ r : R, r ∈ R₀ ↔ ∀ g : G, act g r = r)
    {a : FractionRing R}
    (ha : ∀ g : G,
      IsLocalization.map (M := nonZeroDivisors R) (T := nonZeroDivisors R) (FractionRing R)
        (act g).toRingHom (fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ (act g).injective).mpr (nonZeroDivisors.ne_zero hr))) a = a) :
    ∃ b : FractionRing R₀,
      IsLocalization.map (M := nonZeroDivisors R₀) (T := nonZeroDivisors R) (FractionRing R)
        R₀.val.toRingHom (fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
          (fun h ↦ nonZeroDivisors.ne_zero hr (Subtype.ext h))) b = a := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨⟨x, ⟨y, hy⟩⟩, ha_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) a
  change IsLocalization.mk' (FractionRing R) x ⟨y, hy⟩ = a at ha_eq
  subst ha_eq
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  let N : R := ∏ g : G, act g y
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦
    (map_ne_zero_iff _ (act g).injective).mpr hy0
  have hN_mem : N ∈ R₀ := (hR₀ N).mpr fun g ↦ by
    simp only [N, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
    simp [map_mul]
  let rest : R := ∏ g ∈ Finset.univ.erase (1 : G), act g y
  have hrest_mul : y * rest = N := by
    have h1 : act (1 : G) y = y := by simp
    rw [← h1]
    exact Finset.mul_prod_erase Finset.univ (fun g ↦ act g y) (Finset.mem_univ 1)
  let x' : R := x * rest
  have hx'_eq : IsLocalization.mk' (FractionRing R) x ⟨y, hy⟩ =
      IsLocalization.mk' (FractionRing R) x' ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ := by
    rw [IsLocalization.mk'_eq_iff_eq]
    apply congrArg (algebraMap R (FractionRing R))
    dsimp only [x']
    rw [← hrest_mul]
    ring
  have hx'_mem : x' ∈ R₀ := (hR₀ x').mpr fun g ↦ by
    have hag := ha g
    rw [hx'_eq] at hag
    have hmap := IsLocalization.map_mk' (M := nonZeroDivisors R) (S := FractionRing R)
      (T := nonZeroDivisors R) (Q := FractionRing R) (g := (act g).toRingHom)
      (hy := fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ (act g).injective).mpr (nonZeroDivisors.ne_zero hr)))
      x' ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩
    rw [hmap] at hag
    have hNg : act g N = N := (hR₀ N).mp hN_mem g
    have hfrac := IsFractionRing.injective R (FractionRing R)
      ((IsLocalization.mk'_eq_iff_eq).mp hag)
    change N * act g x' = act g N * x' at hfrac
    rw [hNg] at hfrac
    exact mul_left_cancel₀ hN0 hfrac
  let x₀ : R₀ := ⟨x', hx'_mem⟩
  let N₀ : R₀ := ⟨N, hN_mem⟩
  have hN0' : N₀ ≠ 0 := fun h ↦ hN0 (congrArg Subtype.val h)
  refine ⟨IsLocalization.mk' (FractionRing R₀) x₀ ⟨N₀, mem_nonZeroDivisors_of_ne_zero hN0'⟩, ?_⟩
  have hmap := IsLocalization.map_mk' (M := nonZeroDivisors R₀) (S := FractionRing R₀)
    (T := nonZeroDivisors R) (Q := FractionRing R) (g := R₀.val.toRingHom)
    (hy := fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
      (fun h ↦ nonZeroDivisors.ne_zero hr (Subtype.ext h)))
    x₀ ⟨N₀, mem_nonZeroDivisors_of_ne_zero hN0'⟩
  rw [hmap, hx'_eq]
  rfl

private theorem exists_basis_tensor_expand {M : Type*} [AddCommGroup M] [Module ℚ M]
    (t : ℂ ⊗[ℚ] M) :
    let b := Module.Basis.ofVectorSpace ℚ ℂ
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ),
      t = ∑ i ∈ S, b i ⊗ₜ[ℚ]
        (TensorProduct.lift ((LinearMap.lsmul ℚ M).comp (b.coord i)) t) := by
  classical
  intro b
  induction t using TensorProduct.inductionOn with
  | tmul c m =>
    refine ⟨(b.repr c).support, ?_⟩
    have hc : ∑ i ∈ (b.repr c).support, (b.repr c i) • b i = c := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr c
    conv_lhs => rw [← hc]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [TensorProduct.smul_tmul, Module.Basis.coord_apply]
  | add x y hx hy =>
    obtain ⟨Sx, hSx⟩ := hx
    obtain ⟨Sy, hSy⟩ := hy
    refine ⟨Sx ∪ Sy, ?_⟩
    have hzero_x (i : Module.Basis.ofVectorSpaceIndex ℚ ℂ) (hi : i ∉ Sx) :
        TensorProduct.lift ((LinearMap.lsmul ℚ M).comp (b.coord i)) x = 0 := by
      rw [hSx, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne]
    have hzero_y (i : Module.Basis.ofVectorSpaceIndex ℚ ℂ) (hi : i ∉ Sy) :
        TensorProduct.lift ((LinearMap.lsmul ℚ M).comp (b.coord i)) y = 0 := by
      rw [hSy, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne]
    have hx' : x = ∑ i ∈ Sx ∪ Sy, b i ⊗ₜ[ℚ]
        (TensorProduct.lift ((LinearMap.lsmul ℚ M).comp (b.coord i)) x) := by
      conv_lhs => rw [hSx]
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
      rw [hzero_x i hi, TensorProduct.tmul_zero]
    have hy' : y = ∑ i ∈ Sx ∪ Sy, b i ⊗ₜ[ℚ]
        (TensorProduct.lift ((LinearMap.lsmul ℚ M).comp (b.coord i)) y) := by
      conv_lhs => rw [hSy]
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
      rw [hzero_y i hi, TensorProduct.tmul_zero]
    conv_lhs => rw [hx', hy']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, TensorProduct.tmul_add]

/-- **Invariant-subalgebra base change**: if `e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC` intertwines a group action
`actQ` on `AQ` with `actC` on `AC`, then `e` restricts to a $\mathbb{C}$-algebra isomorphism
`ℂ ⊗[ℚ] AQ₀ ≃ₐ[ℂ] AC₀` between the invariant subalgebras. -/
def invariantSubalgebraBaseChangeEquiv {G AQ AC : Type*} [Group G]
    [CommRing AQ] [CommRing AC] [Algebra ℚ AQ] [Algebra ℂ AC]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC)
    (actQ : G →* (AQ ≃ₐ[ℚ] AQ)) (actC : G →* (AC ≃ₐ[ℂ] AC))
    (hinter : ∀ (g : G) (c : ℂ) (a : AQ), e (c ⊗ₜ[ℚ] actQ g a) = actC g (e (c ⊗ₜ[ℚ] a)))
    (AQ₀ : Subalgebra ℚ AQ) (hAQ₀ : ∀ a : AQ, a ∈ AQ₀ ↔ ∀ g : G, actQ g a = a)
    (AC₀ : Subalgebra ℂ AC) (hAC₀ : ∀ y : AC, y ∈ AC₀ ↔ ∀ g : G, actC g y = y) :
    ℂ ⊗[ℚ] AQ₀ ≃ₐ[ℂ] AC₀ := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  let ι := Module.Basis.ofVectorSpaceIndex ℚ ℂ
  let eval (i : ι) : ℂ ⊗[ℚ] AQ →ₗ[ℚ] AQ :=
    TensorProduct.lift ((LinearMap.lsmul ℚ AQ).comp (b.coord i))
  let eval₀ (i : ι) : ℂ ⊗[ℚ] AQ₀ →ₗ[ℚ] AQ₀ :=
    TensorProduct.lift ((LinearMap.lsmul ℚ AQ₀).comp (b.coord i))
  have heval_tmul (i : ι) (c : ℂ) (a : AQ) : eval i (c ⊗ₜ[ℚ] a) = b.coord i c • a := by
    simp [eval]
  have heval₀_tmul (i : ι) (c : ℂ) (a : AQ₀) : eval₀ i (c ⊗ₜ[ℚ] a) = b.coord i c • a := by
    simp [eval₀]
  let inc : ℂ ⊗[ℚ] AQ₀ →ₐ[ℂ] ℂ ⊗[ℚ] AQ :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℂ) (B := AQ))
      ((Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)).comp AQ₀.val)
      (fun _ _ ↦ Commute.all _ _)
  have hinc_tmul (c : ℂ) (a : AQ₀) : inc (c ⊗ₜ[ℚ] a) = c ⊗ₜ[ℚ] a.1 := by
    simp [inc]
  have hinc_mem (t : ℂ ⊗[ℚ] AQ₀) : e (inc t) ∈ AC₀ := by
    induction t using TensorProduct.inductionOn with
    | tmul c a =>
      rw [hinc_tmul, hAC₀]
      intro g
      rw [← hinter g c a.1, (hAQ₀ a.1).mp a.2 g]
    | add x y hx hy => rw [map_add, map_add]; exact AC₀.add_mem hx hy
  let φ : ℂ ⊗[ℚ] AQ₀ →ₐ[ℂ] AC₀ := (e.toAlgHom.comp inc).codRestrict AC₀ hinc_mem
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h12
    have hinc_eq : inc t₁ = inc t₂ :=
      e.injective (congrArg Subtype.val h12)
    have heval_eq (i : ι) (t : ℂ ⊗[ℚ] AQ₀) : (eval₀ i t).1 = eval i (inc t) := by
      induction t using TensorProduct.inductionOn with
      | tmul c a => rw [hinc_tmul, heval₀_tmul, heval_tmul]; rfl
      | add x y hx hy => rw [map_add, map_add, map_add, Subalgebra.coe_add, hx, hy]
    obtain ⟨S₁, hS₁⟩ := exists_basis_tensor_expand t₁
    obtain ⟨S₂, hS₂⟩ := exists_basis_tensor_expand t₂
    have ht12 : ∀ i : ι, eval₀ i t₁ = eval₀ i t₂ := fun i ↦
      Subtype.ext (by rw [heval_eq i t₁, heval_eq i t₂, hinc_eq])
    have hzero₁ (i : ι) (hi : i ∉ S₁) : eval₀ i t₁ = 0 := by
      rw [hS₁, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [heval₀_tmul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne,
        zero_smul]
    have hzero₂ (i : ι) (hi : i ∉ S₂) : eval₀ i t₂ = 0 := by
      rw [hS₂, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [heval₀_tmul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne,
        zero_smul]
    have h1' : t₁ = ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[ℚ] eval₀ i t₁ := by
      conv_lhs => rw [hS₁]
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
      rw [hzero₁ i hi, TensorProduct.tmul_zero]
    have h2' : t₂ = ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[ℚ] eval₀ i t₂ := by
      conv_lhs => rw [hS₂]
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
      rw [hzero₂ i hi, TensorProduct.tmul_zero]
    rw [h1', h2']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ht12 i]
  have hφ_surj : Function.Surjective φ := by
    intro y
    let t : ℂ ⊗[ℚ] AQ := e.symm y.1
    have ht_fix (g : G) : Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (actQ g).toAlgHom t = t := by
      apply e.injective
      have hmap : ∀ u : ℂ ⊗[ℚ] AQ,
          e (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (actQ g).toAlgHom u) = actC g (e u) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul c a =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
          exact hinter g c a
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      rw [hmap t, AlgEquiv.apply_symm_apply]
      exact (hAC₀ y.1).mp y.2 g
    have heval_comm (g : G) (i : ι) (u : ℂ ⊗[ℚ] AQ) :
        eval i (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (actQ g).toAlgHom u) =
          actQ g (eval i u) := by
      induction u using TensorProduct.inductionOn with
      | tmul c a =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
          heval_tmul, map_smul]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    have heval_mem (i : ι) : eval i t ∈ AQ₀ := (hAQ₀ _).mpr fun g ↦ by
      rw [← heval_comm g i t, ht_fix g]
    obtain ⟨S, hS⟩ := exists_basis_tensor_expand t
    let t₀ : ℂ ⊗[ℚ] AQ₀ := ∑ i ∈ S, b i ⊗ₜ[ℚ] (⟨eval i t, heval_mem i⟩ : AQ₀)
    refine ⟨t₀, Subtype.ext ?_⟩
    change e (inc t₀) = y.1
    have hinc_t₀ : inc t₀ = t := by
      dsimp only [t₀]
      rw [map_sum]
      conv_rhs => rw [hS]
      exact Finset.sum_congr rfl fun i _ ↦ hinc_tmul (b i) ⟨eval i t, heval_mem i⟩
    rw [hinc_t₀, AlgEquiv.apply_symm_apply]
  exact AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

theorem invariantSubalgebraBaseChangeEquiv_tmul {G AQ AC : Type*} [Group G]
    [CommRing AQ] [CommRing AC] [Algebra ℚ AQ] [Algebra ℂ AC]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC)
    (actQ : G →* (AQ ≃ₐ[ℚ] AQ)) (actC : G →* (AC ≃ₐ[ℂ] AC))
    (hinter : ∀ (g : G) (c : ℂ) (a : AQ), e (c ⊗ₜ[ℚ] actQ g a) = actC g (e (c ⊗ₜ[ℚ] a)))
    (AQ₀ : Subalgebra ℚ AQ) (hAQ₀ : ∀ a : AQ, a ∈ AQ₀ ↔ ∀ g : G, actQ g a = a)
    (AC₀ : Subalgebra ℂ AC) (hAC₀ : ∀ y : AC, y ∈ AC₀ ↔ ∀ g : G, actC g y = y)
    (c : ℂ) (a : AQ₀) :
    (invariantSubalgebraBaseChangeEquiv e actQ actC hinter AQ₀ hAQ₀ AC₀ hAC₀
      (c ⊗ₜ[ℚ] a) : AC) = e (c ⊗ₜ[ℚ] a.1) := by
  change e (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℂ) (B := AQ))
      ((Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)).comp AQ₀.val)
      (fun _ _ ↦ Commute.all _ _) (c ⊗ₜ[ℚ] a)) = e (c ⊗ₜ[ℚ] a.1)
  simp

/-- Any $k$-algebra embedding `ι : F →ₐ[k] E` between one-variable algebraic function fields makes
`E` finite-dimensional over `ι.fieldRange`. -/
theorem finiteDimensional_fieldRange_of_isFunctionField {k F E : Type*} [Field k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (ι : F →ₐ[k] E) : FiniteDimensional ι.fieldRange E := by
  obtain ⟨x₀, hx₀⟩ := hF.exists_transcendental
  have htr : Transcendental k (ι x₀) := hx₀.algHom ι ι.injective
  have _ : FiniteDimensional k⟮ι x₀⟯ E := hE.finiteDimensional_adjoin htr
  have hle : k⟮ι x₀⟯ ≤ ι.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨x₀, rfl⟩)
  let _ : Algebra k⟮ι x₀⟯ ι.fieldRange := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower k⟮ι x₀⟯ ι.fieldRange E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact FiniteDimensional.right k⟮ι x₀⟯ ι.fieldRange E

end InvariantBaseChange

/-! ### Section 2: Simultaneous Moduli `yOneSimRat L ℓ` over `Spec ℚ` and Base Change -/

section RationalSimultaneousModuli

open MonObj

/-- The fine moduli object in `Ell/Spec ℚ` representing `[Γ₁(ℓ)]_naive ⊗ [Γ₁(L)]_naive`. -/
def yOneSimRat (L ℓ : ℕ) [NeZero L] [NeZero ℓ] : EllObj specQ :=
  (EllObj.yOne specQ L).baseChangeFunctor.obj
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).rep (EllObj.yOne specQ L))

/-- The forgetful morphism `yOneSimRat L ℓ ⟶ EllObj.yOne specQ L` forgetting the $\ell$-torsion
point `Q`. -/
def yOneSimRatForget (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    yOneSimRat L ℓ ⟶ EllObj.yOne specQ L :=
  (EllObj.yOne specQ L).baseChangeFunctorHom
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).rep (EllObj.yOne specQ L))

/-- Representability of `gammaOneNaive specQ ℓ ⊗ gammaOneNaive specQ L` by `yOneSimRat L ℓ` for
$L \ge 4$. -/
def yOneSimRatRepresentableBy {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    (ModuliProblem.gammaOneNaive specQ ℓ ⊗ ModuliProblem.gammaOneNaive specQ L).RepresentableBy
      (yOneSimRat L ℓ) :=
  (ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).tensorRepresentableBy
    (ModuliProblem.gammaOneNaiveRepresentableBy hL)

/-- The universal $\ell$-torsion point `Q` on `yOneSimRat L ℓ`. -/
def yOneSimRatUniversalQ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    𝟙_ (Over (yOneSimRat L ℓ).base) ⟶ Over.mk (yOneSimRat L ℓ).curve.structureMap :=
  (ModuliProblem.naiveLevelEquiv (yOneSimRat L ℓ)
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).universal
      (EllObj.yOne specQ L))).1 (.ofAdd 1)

/-- The universal $L$-torsion point `P` on `yOneSimRat L ℓ`. -/
def yOneSimRatUniversalP (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    𝟙_ (Over (yOneSimRat L ℓ).base) ⟶ Over.mk (yOneSimRat L ℓ).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (yOneSimRatForget L ℓ).isPullback
    (yOneSimRatForget L ℓ).zero_total EllObj.yOnePoint

theorem isOfNaiveExactOrder_yOneSimRatUniversalQ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (yOneSimRat L ℓ).curve.IsOfNaiveExactOrder (yOneSimRatUniversalQ L ℓ) ℓ :=
  EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
    (ModuliProblem.naiveLevelEquiv (yOneSimRat L ℓ)
      ((ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).universal
        (EllObj.yOne specQ L))).2

theorem isOfNaiveExactOrder_yOneSimRatUniversalP (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (yOneSimRat L ℓ).curve.IsOfNaiveExactOrder (yOneSimRatUniversalP L ℓ) L :=
  EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
    (yOneSimRatForget L ℓ).isPullback (yOneSimRatForget L ℓ).zero_total

private theorem pointsPullback_yOneSimRatUniversalQ {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specQ} (f : X ⟶ yOneSimRat L ℓ) :
    (ModuliProblem.naiveLevelEquiv X
      ((yOneSimRatRepresentableBy (ℓ := ℓ) hL).homEquiv f).1).1 (.ofAdd 1) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimRatUniversalQ L ℓ) := by
  dsimp only [yOneSimRatRepresentableBy]
  have h := congrArg (fun p : (ModuliProblem.gammaOneNaive specQ ℓ).obj (op X) ×
        (ModuliProblem.gammaOneNaive specQ L).obj (op X) ↦
      (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1))
    (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv
      (ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ))
      (ModuliProblem.gammaOneNaiveRepresentableBy (B := specQ) hL) f)
  dsimp only at h
  have h2 := congrArg (fun ρ : Multiplicative (ZMod ℓ) →*
        (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) ↦ ρ (.ofAdd 1))
    (ModuliProblem.naiveLevelEquiv_map f
      ((ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ)).universal
        (EllObj.yOne specQ L)))
  exact h.trans h2

private lemma pointsPullback_universalTatePoint_congr {B : Scheme.{0}} {X : EllObj B}
    {f₁ f₂ : X ⟶ EllObj.universalTate B} (h : f₁ = f₂) :
    EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total (EllObj.universalTatePoint B) =
      EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
        (EllObj.universalTatePoint B) := by
  subst h; rfl

private theorem pointsPullback_yOneSimRatUniversalP {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specQ} (f : X ⟶ yOneSimRat L ℓ) :
    (ModuliProblem.naiveLevelEquiv X
      ((yOneSimRatRepresentableBy (ℓ := ℓ) hL).homEquiv f).2).1 (.ofAdd 1) =
      EllipticCurveGeom.pointsPullback
        (f ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
        (f ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) := by
  dsimp only [yOneSimRatRepresentableBy]
  have h := congrArg (fun p : (ModuliProblem.gammaOneNaive specQ ℓ).obj (op X) ×
        (ModuliProblem.gammaOneNaive specQ L).obj (op X) ↦
      (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1))
    (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv
      (ModuliProblem.gammaOneNaiveRelRepData (B := specQ) (N := ℓ))
      (ModuliProblem.gammaOneNaiveRepresentableBy (B := specQ) hL) f)
  dsimp only at h
  rw [ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL] at h
  exact h.trans (pointsPullback_universalTatePoint_congr
    (Category.assoc f (yOneSimRatForget L ℓ) (EllObj.yOneι specQ L)))

theorem pointsPullback_yOneSimRat_comp_Q {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X Y : EllObj specQ} (f : X ⟶ Y) (g : Y ⟶ yOneSimRat L ℓ) :
    EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total
        (yOneSimRatUniversalQ L ℓ) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total
          (yOneSimRatUniversalQ L ℓ)) := by
  rw [← pointsPullback_yOneSimRatUniversalQ hL (f ≫ g),
    (yOneSimRatRepresentableBy (ℓ := ℓ) hL).homEquiv_comp,
    Functor.Monoidal.tensorObj_map_apply_fst, ModuliProblem.naiveLevelEquiv_map,
    MonoidHom.comp_apply, pointsPullback_yOneSimRatUniversalQ hL g]

theorem pointsPullback_yOneSimRatForget_yOneι {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    EllipticCurveGeom.pointsPullback (yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
        (yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) =
      yOneSimRatUniversalP L ℓ := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := specQ) hL
  have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv (yOneSimRat L ℓ) α).1 (.ofAdd 1))
    (R.homEquiv_comp (yOneSimRatForget L ℓ) (𝟙 _))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id hL] at h
  exact h

/-- **Point-level universal property of `yOneSimRat L ℓ`** over `Spec ℚ`. -/
theorem existsUnique_hom_yOneSimRat {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specQ}
    {Q P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hQ : X.curve.IsOfNaiveExactOrder Q ℓ) (hP : X.curve.IsOfNaiveExactOrder P L) :
    ∃! f : X ⟶ yOneSimRat L ℓ,
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimRatUniversalQ L ℓ) = Q ∧
      EllipticCurveGeom.pointsPullback
        (f ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
        (f ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) = P := by
  let R := yOneSimRatRepresentableBy (L := L) (ℓ := ℓ) hL
  let αQ : (ModuliProblem.gammaOneNaive specQ ℓ).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(zmodMonoidHomEquiv ℓ _).symm ⟨Q, hQ.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]; exact hQ)⟩
  let αP : (ModuliProblem.gammaOneNaive specQ L).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(zmodMonoidHomEquiv L _).symm ⟨P, hP.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]; exact hP)⟩
  have hαQ : (ModuliProblem.naiveLevelEquiv X αQ).1 (.ofAdd 1) = Q := by
    dsimp only [αQ]; rw [Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  have hαP : (ModuliProblem.naiveLevelEquiv X αP).1 (.ofAdd 1) = P := by
    dsimp only [αP]; rw [Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  let α : (ModuliProblem.gammaOneNaive specQ ℓ ⊗ ModuliProblem.gammaOneNaive specQ L).obj (op X) :=
    (αQ, αP)
  refine ⟨R.homEquiv.symm α, ?_, fun f ⟨hfQ, hfP⟩ ↦ R.homEquiv.injective ?_⟩
  · constructor
    · rw [← pointsPullback_yOneSimRatUniversalQ hL]
      have h1 := congrArg (fun p : (ModuliProblem.gammaOneNaive specQ ℓ).obj (op X) ×
            (ModuliProblem.gammaOneNaive specQ L).obj (op X) ↦
          (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1)) (R.homEquiv.apply_symm_apply α)
      exact h1.trans hαQ
    · rw [← pointsPullback_yOneSimRatUniversalP hL]
      have h2 := congrArg (fun p : (ModuliProblem.gammaOneNaive specQ ℓ).obj (op X) ×
            (ModuliProblem.gammaOneNaive specQ L).obj (op X) ↦
          (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1)) (R.homEquiv.apply_symm_apply α)
      exact h2.trans hαP
  · rw [R.homEquiv.apply_symm_apply α]
    refine Prod.ext ?_ ?_
    · refine (ModuliProblem.naiveLevelEquiv X).injective (Subtype.ext
        ((zmodMonoidHomEquiv ℓ _).injective (Subtype.ext ?_)))
      rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
        pointsPullback_yOneSimRatUniversalQ hL, hfQ, hαQ]
    · refine (ModuliProblem.naiveLevelEquiv X).injective (Subtype.ext
        ((zmodMonoidHomEquiv L _).injective (Subtype.ext ?_)))
      rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
        pointsPullback_yOneSimRatUniversalP hL, hfP, hαP]

/-- The coordinate ring $\Gamma(Y_1(L; \Gamma^1(\ell))_{\mathbb{Q}}, \mathcal{O})$. -/
abbrev Y1SimRatCoordRing (L ℓ : ℕ) [NeZero L] [NeZero ℓ] : Type :=
  Γ((yOneSimRat L ℓ).base, ⊤)

/-- The canonical $\mathbb{Q}$-algebra structure on `Y1SimRatCoordRing L ℓ`. -/
instance instAlgebraY1SimRatCoordRing (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Algebra ℚ (Y1SimRatCoordRing L ℓ) :=
  algebraOfSpecQ (yOneSimRat L ℓ).structureMap

theorem y1SimRatCoordRing_algebraMap_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    algebraMap ℚ (Y1SimRatCoordRing L ℓ) =
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (yOneSimRat L ℓ).structureMap.appTop).hom := rfl

instance isFinite_yOneSimRatForget_base (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    IsFinite (yOneSimRatForget L ℓ).base := by
  rw [yOneSimRatForget, EllObj.baseChangeFunctorHom_base]
  exact (ModuliProblem.RelRepData.hasProperty_iff _).mp
    (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData (B := specQ) (N := ℓ)
      (natCast_residueField_specQ_ne_zero ℓ))
    (EllObj.yOne specQ L)

instance isAffine_yOneSimRat_base (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    IsAffine (yOneSimRat L ℓ).base :=
  isAffine_of_isAffineHom (yOneSimRatForget L ℓ).base

/-- The $\mathbb{Q}$-algebra homomorphism `Y1RatCoordRing L →ₐ[ℚ] Y1SimRatCoordRing L ℓ` induced
by `yOneSimRatForget L ℓ`. -/
def yOneSimRatForgetCoord (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Y1RatCoordRing L →ₐ[ℚ] Y1SimRatCoordRing L ℓ where
  toRingHom := (yOneSimRatForget L ℓ).base.appTop.hom
  commutes' q := by
    change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (EllObj.yOne specQ L).structureMap.appTop ≫
      (yOneSimRatForget L ℓ).base.appTop) q =
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (yOneSimRat L ℓ).structureMap.appTop) q
    rw [← Scheme.Hom.comp_appTop, (yOneSimRatForget L ℓ).base_structureMap]

theorem specOfAlgHomQ_comp_yOneSimRatForget {L ℓ : ℕ} [NeZero L] [NeZero ℓ] {R : Type}
    [CommRing R] [Algebra ℚ R] (ψ : Y1SimRatCoordRing L ℓ →ₐ[ℚ] R) :
    specOfAlgHomQ ψ ≫ (yOneSimRatForget L ℓ).base =
      specOfAlgHomQ (ψ.comp (yOneSimRatForgetCoord L ℓ)) := by
  have hg : specOfAlgHomQ ψ ≫ (yOneSimRat L ℓ).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) :=
    specOfAlgHomQ_comp (y1SimRatCoordRing_algebraMap_eq L ℓ) ψ
  have hcomp_eq : algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L)
      (specOfAlgHomQ ψ ≫ (yOneSimRatForget L ℓ).base)
      (by rw [Category.assoc, (yOneSimRatForget L ℓ).base_structureMap, hg]) =
      ψ.comp (yOneSimRatForgetCoord L ℓ) := by
    refine AlgHom.ext fun x ↦ ?_
    have h := congrArg (fun ρ : Y1SimRatCoordRing L ℓ →ₐ[ℚ] R ↦ ρ (yOneSimRatForgetCoord L ℓ x))
      (algHomOfSpecQ_specOfAlgHomQ (y1SimRatCoordRing_algebraMap_eq L ℓ) ψ)
    rw [algHomOfSpecQ_apply, Scheme.Hom.comp_appTop]
    rw [algHomOfSpecQ_apply] at h
    exact h
  rw [← hcomp_eq]
  exact (specOfAlgHomQ_algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L)
    (specOfAlgHomQ ψ ≫ (yOneSimRatForget L ℓ).base) _).symm

/-- Canonical base-change morphism `yOneSim L ℓ ⟶ yOneSimRat L ℓ` over `specCtoQ`. -/
def yOneSimBaseChangeHom {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    forgetBaseEllObj specCtoQ (yOneSim L ℓ) ⟶ yOneSimRat L ℓ :=
  (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) hL
    (X := forgetBaseEllObj specCtoQ (yOneSim L ℓ))
    (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).choose

theorem yOneSimBaseChangeHom_spec {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    EllipticCurveGeom.pointsPullback (yOneSimBaseChangeHom (ℓ := ℓ) hL).isPullback
        (yOneSimBaseChangeHom (ℓ := ℓ) hL).zero_total (yOneSimRatUniversalQ L ℓ) =
      yOneSimUniversalQ L ℓ ∧
    EllipticCurveGeom.pointsPullback
        (yOneSimBaseChangeHom (ℓ := ℓ) hL ≫ yOneSimRatForget L ℓ ≫
          EllObj.yOneι specQ L).isPullback
        (yOneSimBaseChangeHom (ℓ := ℓ) hL ≫ yOneSimRatForget L ℓ ≫
          EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) =
      yOneSimUniversalP L ℓ :=
  (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) hL
    (X := forgetBaseEllObj specCtoQ (yOneSim L ℓ))
    (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).choose_spec.1

theorem yOneSimBaseChangeHom_comp_forget {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    yOneSimBaseChangeHom (ℓ := ℓ) hL ≫ yOneSimRatForget L ℓ =
      forgetBaseEllHom specCtoQ (yOneSimForget L ℓ) ≫ yOneBaseChangeHom hL := by
  refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := forgetBaseEllObj specCtoQ (yOneSim L ℓ)) hL
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).unique ?_ ?_
  · rw [pointsPullback_universalTatePoint_congr
      (Category.assoc (yOneSimBaseChangeHom (ℓ := ℓ) hL) (yOneSimRatForget L ℓ)
        (EllObj.yOneι specQ L))]
    exact (yOneSimBaseChangeHom_spec (ℓ := ℓ) hL).2
  · rw [pointsPullback_yOneι_comp_gen hL, yOneBaseChangeHom_pullback_point hL]
    rfl

/-- **Cartesian base-change pullback square for `yOneSimRat L ℓ`**. -/
theorem isPullback_yOneSim_baseChange {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    IsPullback (yOneSimBaseChangeHom (ℓ := ℓ) hL).base (yOneSim L ℓ).structureMap
      (yOneSimRat L ℓ).structureMap specCtoQ := by
  refine ⟨⟨(yOneSimBaseChangeHom (ℓ := ℓ) hL).base_structureMap⟩,
    ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  let g : s.pt ⟶ (yOneSimRat L ℓ).base := s.fst
  let h : s.pt ⟶ specC := s.snd
  have hgh : g ≫ (yOneSimRat L ℓ).structureMap = h ≫ specCtoQ := s.condition
  let gObj := (yOneSimRat L ℓ).baseChangeFunctor.obj (Over.mk g)
  let gHom : gObj ⟶ yOneSimRat L ℓ := (yOneSimRat L ℓ).baseChangeFunctorHom (Over.mk g)
  have hgHom_base : gHom.base = g := EllObj.baseChangeFunctorHom_base _
  let Y : EllObj specC :=
    { base := s.pt
      structureMap := h
      curve := gObj.curve }
  let gHomY : forgetBaseEllObj specCtoQ Y ⟶ yOneSimRat L ℓ :=
    { base := gHom.base
      base_structureMap := by
        change gHom.base ≫ (yOneSimRat L ℓ).structureMap = h ≫ specCtoQ
        rw [hgHom_base]; exact hgh
      total := gHom.total
      isPullback := gHom.isPullback
      zero_total := gHom.zero_total }
  have hgHomY_base : gHomY.base = g := hgHom_base
  let Q_Y : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap :=
    EllipticCurveGeom.pointsPullback gHomY.isPullback gHomY.zero_total (yOneSimRatUniversalQ L ℓ)
  let P_Y : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap :=
    EllipticCurveGeom.pointsPullback
      (gHomY ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
      (gHomY ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
      (EllObj.universalTatePoint specQ)
  have hQ_Y : Y.curve.IsOfNaiveExactOrder Q_Y ℓ :=
    (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ).pointsPullback gHomY.isPullback gHomY.zero_total
  have hP_Y : Y.curve.IsOfNaiveExactOrder P_Y L := by
    have hP1 := (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ).pointsPullback
      gHomY.isPullback gHomY.zero_total
    have heq : P_Y = EllipticCurveGeom.pointsPullback gHomY.isPullback gHomY.zero_total
        (yOneSimRatUniversalP L ℓ) := by
      rw [← pointsPullback_yOneSimRatForget_yOneι (ℓ := ℓ) hL]
      exact EllipticCurveGeom.pointsPullback_comp _ _ gHomY.isPullback gHomY.zero_total _
    rw [heq]; exact hP1
  have hEx := existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) hL (X := Y) hQ_Y hP_Y
  let k : Y ⟶ yOneSim L ℓ := hEx.choose
  have hk := hEx.choose_spec.1
  have hk_uniq := hEx.choose_spec.2
  have hcomp_base : k.base ≫ (yOneSimBaseChangeHom (ℓ := ℓ) hL).base = g := by
    have hk_comp : forgetBaseEllHom specCtoQ k ≫ yOneSimBaseChangeHom (ℓ := ℓ) hL = gHomY := by
      refine (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) hL
        (X := forgetBaseEllObj specCtoQ Y) hQ_Y hP_Y).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · rw [pointsPullback_yOneSimRat_comp_Q hL, (yOneSimBaseChangeHom_spec (ℓ := ℓ) hL).1]
        exact hk.1
      · have hass : (forgetBaseEllHom specCtoQ k ≫ yOneSimBaseChangeHom (ℓ := ℓ) hL) ≫
              yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L =
            (forgetBaseEllHom specCtoQ (k ≫ yOneSimForget L ℓ) ≫ yOneBaseChangeHom hL) ≫
              EllObj.yOneι specQ L := by
          rw [Category.assoc, ← Category.assoc (yOneSimBaseChangeHom (ℓ := ℓ) hL),
            yOneSimBaseChangeHom_comp_forget (ℓ := ℓ) hL, Category.assoc, Category.assoc]
          rfl
        rw [pointsPullback_universalTatePoint_congr hass, pointsPullback_yOneι_comp_gen hL,
          yOneBaseChangeHom_pullback_point hL]
        have hcomp_C := pointsPullback_yOnePoint_gen (B := specC) hL (k ≫ yOneSimForget L ℓ)
        exact hcomp_C.trans (by
          rw [pointsPullback_universalTatePoint_congr
            (Category.assoc k (yOneSimForget L ℓ) (EllObj.yOneι specC L))]
          exact hk.2)
    simpa [hgHomY_base] using congrArg EllObj.Hom.base hk_comp
  refine ⟨k.base, hcomp_base, k.base_structureMap, fun {m} hm₁ hm₂ ↦ ?_⟩
  let mQ : forgetBaseEllObj specCtoQ Y ⟶ forgetBaseEllObj specCtoQ (yOneSim L ℓ) :=
    EllObj.Hom.lift (yOneSimBaseChangeHom (ℓ := ℓ) hL) gHomY m (hm₁.trans hgHomY_base.symm)
  have hmQ_base : mQ.base = m := EllObj.Hom.lift_base _ _ _ _
  let mC : Y ⟶ yOneSim L ℓ :=
    { base := mQ.base
      base_structureMap := hmQ_base.symm ▸ hm₂
      total := mQ.total
      isPullback := mQ.isPullback
      zero_total := mQ.zero_total }
  have hmC_Q : EllipticCurveGeom.pointsPullback mC.isPullback mC.zero_total
      (yOneSimUniversalQ L ℓ) = Q_Y := by
    change EllipticCurveGeom.pointsPullback mQ.isPullback mQ.zero_total (yOneSimUniversalQ L ℓ) = _
    rw [← (yOneSimBaseChangeHom_spec (ℓ := ℓ) hL).1, ← pointsPullback_yOneSimRat_comp_Q hL,
      EllObj.Hom.lift_comp]
  have hmC_P : EllipticCurveGeom.pointsPullback
        (mC ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (mC ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) = P_Y := by
    have hcongrC : ∀ {f₁ f₂ : Y ⟶ EllObj.universalTate specC} (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specC) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specC) := by
      rintro _ _ rfl; rfl
    rw [← hcongrC (Category.assoc mC (yOneSimForget L ℓ) (EllObj.yOneι specC L)),
      ← pointsPullback_yOnePoint_gen (B := specC) hL (mC ≫ yOneSimForget L ℓ)]
    change EllipticCurveGeom.pointsPullback
      (mQ ≫ forgetBaseEllHom specCtoQ (yOneSimForget L ℓ)).isPullback
      (mQ ≫ forgetBaseEllHom specCtoQ (yOneSimForget L ℓ)).zero_total
      (EllObj.yOnePoint (B := specC) (N := L)) = P_Y
    rw [← yOneBaseChangeHom_pullback_point hL, ← pointsPullback_yOneι_comp_gen hL]
    have hcongrQ : ∀ {f₁ f₂ : forgetBaseEllObj specCtoQ Y ⟶ EllObj.universalTate specQ}
        (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by
      rintro _ _ rfl; rfl
    have heqQ : ((mQ ≫ forgetBaseEllHom specCtoQ (yOneSimForget L ℓ)) ≫ yOneBaseChangeHom hL) ≫
          EllObj.yOneι specQ L =
        gHomY ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L := by
      rw [Category.assoc, Category.assoc,
        ← Category.assoc (forgetBaseEllHom specCtoQ (yOneSimForget L ℓ)),
        ← yOneSimBaseChangeHom_comp_forget (ℓ := ℓ) hL, Category.assoc,
        ← Category.assoc mQ, EllObj.Hom.lift_comp]
    exact hcongrQ heqQ
  have hmC_eq : mC = k := hk_uniq mC ⟨hmC_Q, hmC_P⟩
  exact hmQ_base.symm.trans (congrArg EllObj.Hom.base hmC_eq)

/-- Base-change $\mathbb{C}$-algebra isomorphism
`ℂ ⊗[ℚ] Y1SimRatCoordRing L ℓ ≃ₐ[ℂ] Y1SimCoordRing L ℓ`. -/
def y1SimRatBaseChangeCoordEquiv {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    ℂ ⊗[ℚ] Y1SimRatCoordRing L ℓ ≃ₐ[ℂ] Y1SimCoordRing L ℓ :=
  baseChangeCoordEquivOfIsPullback (y1SimCoordRing_algebraMap_eq L ℓ)
    (y1SimRatCoordRing_algebraMap_eq L ℓ) (isPullback_yOneSim_baseChange hL)

theorem y1SimRatBaseChangeCoordEquiv_tmul {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    (c : ℂ) (a : Y1SimRatCoordRing L ℓ) :
    y1SimRatBaseChangeCoordEquiv hL (c ⊗ₜ[ℚ] a) =
      algebraMap ℂ (Y1SimCoordRing L ℓ) c *
        (yOneSimBaseChangeHom (ℓ := ℓ) hL).base.appTop.hom a :=
  baseChangeCoordEquivOfIsPullback_tmul (y1SimCoordRing_algebraMap_eq L ℓ)
    (y1SimRatCoordRing_algebraMap_eq L ℓ) (isPullback_yOneSim_baseChange hL) c a

theorem y1SimRatBaseChangeCoordEquiv_forgetCoord {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    (c : ℂ) (a : Y1RatCoordRing L) :
    y1SimRatBaseChangeCoordEquiv hL (c ⊗ₜ[ℚ] yOneSimRatForgetCoord L ℓ a) =
      yOneSimForgetCoord L ℓ (y1RatBaseChangeCoordEquiv hL (c ⊗ₜ[ℚ] a)) := by
  rw [y1SimRatBaseChangeCoordEquiv_tmul, y1RatBaseChangeCoordEquiv_tmul, map_mul,
    AlgHom.commutes]
  congr 1
  change ((yOneSimRatForget L ℓ).base.appTop ≫ (yOneSimBaseChangeHom (ℓ := ℓ) hL).base.appTop) a =
    ((yOneBaseChangeHom hL).base.appTop ≫ (yOneSimForget L ℓ).base.appTop) a
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
    yOneSimBaseChangeHom_comp_forget (ℓ := ℓ) hL, EllObj.comp_base]

/-- `Y1SimRatCoordRing L ℓ` is an integral domain for $L \ge 5$ and prime $\ell \nmid L$. -/
theorem isDomain_y1SimRatCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) : IsDomain (Y1SimRatCoordRing L ℓ) :=
  let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
  isDomain_of_complex_baseChange (y1SimRatBaseChangeCoordEquiv (by omega))

/-- The algebraic deck endomorphism of `yOneSimRat L ℓ` sending `(E, Q, P) ↦ (E, c • Q, P)`. -/
def yOneSimRatDeckEndo {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) :
    yOneSimRat L ℓ ⟶ yOneSimRat L ℓ :=
  (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) (X := yOneSimRat L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ) c)
    (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ)).choose

theorem yOneSimRatDeckEndo_spec {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) :
    EllipticCurveGeom.pointsPullback (yOneSimRatDeckEndo hL c).isPullback
        (yOneSimRatDeckEndo hL c).zero_total (yOneSimRatUniversalQ L ℓ) =
      yOneSimRatUniversalQ L ℓ ^ (c : ZMod ℓ).val ∧
    EllipticCurveGeom.pointsPullback
        (yOneSimRatDeckEndo hL c ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
        (yOneSimRatDeckEndo hL c ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) =
      yOneSimRatUniversalP L ℓ :=
  (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) (X := yOneSimRat L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ) c)
    (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ)).choose_spec.1

theorem yOneSimRatDeckEndo_comp_forget {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) :
    yOneSimRatDeckEndo hL c ≫ yOneSimRatForget L ℓ = yOneSimRatForget L ℓ := by
  refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L) (X := yOneSimRat L ℓ) (by omega)
    (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ)).unique ?_
    (pointsPullback_yOneSimRatForget_yOneι (by omega))
  have hcongr : ∀ {f₁ f₂ : yOneSimRat L ℓ ⟶ EllObj.universalTate specQ} (_ : f₁ = f₂),
      EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
          (EllObj.universalTatePoint specQ) =
        EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
          (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
  rw [hcongr (Category.assoc _ _ _)]
  exact (yOneSimRatDeckEndo_spec hL c).2

theorem yOneSimRatDeckEndo_one {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    yOneSimRatDeckEndo (L := L) (ℓ := ℓ) hL 1 = 𝟙 (yOneSimRat L ℓ) := by
  refine (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) (X := yOneSimRat L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ) 1)
    (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ)).unique (yOneSimRatDeckEndo_spec hL 1) ⟨?_, ?_⟩
  · have h1 : ((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val = 1 := by
      simpa using ZMod.val_one'' (n := ℓ) (by omega)
    rw [h1, pow_one]; symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]; simp
  · rw [Category.id_comp]; exact pointsPullback_yOneSimRatForget_yOneι (by omega)

theorem yOneSimRatDeckEndo_mul {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c₁ c₂ : (ZMod ℓ)ˣ) :
    yOneSimRatDeckEndo (L := L) (ℓ := ℓ) hL (c₁ * c₂) =
      yOneSimRatDeckEndo hL c₁ ≫ yOneSimRatDeckEndo hL c₂ := by
  refine (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) (X := yOneSimRat L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ) (c₁ * c₂))
    (isOfNaiveExactOrder_yOneSimRatUniversalP L ℓ)).unique
    (yOneSimRatDeckEndo_spec hL (c₁ * c₂)) ⟨?_, ?_⟩
  · rw [pointsPullback_yOneSimRat_comp_Q (by omega), (yOneSimRatDeckEndo_spec hL c₂).1, map_pow,
      (yOneSimRatDeckEndo_spec hL c₁).1, ← pow_mul, Units.val_mul, ZMod.val_mul]
    have hdiv := (Nat.div_add_mod ((c₁ : ZMod ℓ).val * (c₂ : ZMod ℓ).val) ℓ).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul,
      (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ).pow_eq_one, one_pow, _root_.one_mul]
  · have hcongr : ∀ {f₁ f₂ : yOneSimRat L ℓ ⟶ EllObj.universalTate specQ} (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
    rw [hcongr (show (yOneSimRatDeckEndo hL c₁ ≫ yOneSimRatDeckEndo hL c₂) ≫
        yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L =
      yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L by
      rw [Category.assoc, ← Category.assoc (yOneSimRatDeckEndo hL c₂),
        yOneSimRatDeckEndo_comp_forget, ← Category.assoc, yOneSimRatDeckEndo_comp_forget])]
    exact pointsPullback_yOneSimRatForget_yOneι (by omega)

/-- The algebraic deck $\mathbb{Q}$-algebra automorphism of `Y1SimRatCoordRing L ℓ`. -/
def yOneSimRatDeckAut {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) : Y1SimRatCoordRing L ℓ ≃ₐ[ℚ] Y1SimRatCoordRing L ℓ := by
  let mkHom (v : (ZMod ℓ)ˣ) : Y1SimRatCoordRing L ℓ →ₐ[ℚ] Y1SimRatCoordRing L ℓ :=
    { toRingHom := (yOneSimRatDeckEndo hL v).base.appTop.hom
      commutes' a := by
        change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (yOneSimRat L ℓ).structureMap.appTop ≫
          (yOneSimRatDeckEndo hL v).base.appTop) a =
          ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (yOneSimRat L ℓ).structureMap.appTop) a
        rw [← Scheme.Hom.comp_appTop, (yOneSimRatDeckEndo hL v).base_structureMap] }
  have hcomp (v₁ v₂ : (ZMod ℓ)ˣ) (h : v₁ * v₂ = 1) :
      (mkHom v₁).comp (mkHom v₂) = AlgHom.id ℚ _ := by
    ext x
    change ((yOneSimRatDeckEndo hL v₂).base.appTop ≫ (yOneSimRatDeckEndo hL v₁).base.appTop) x = x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, ← yOneSimRatDeckEndo_mul, h,
      yOneSimRatDeckEndo_one hL hℓ, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  exact AlgEquiv.ofAlgHom (mkHom c) (mkHom c⁻¹) (hcomp c c⁻¹ (mul_inv_cancel c))
    (hcomp c⁻¹ c (inv_mul_cancel c))

/-- The group action `(ZMod ℓ)ˣ →* (Y1SimRatCoordRing L ℓ ≃ₐ[ℚ] Y1SimRatCoordRing L ℓ)`. -/
def yOneSimRatDeckAction {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    (ZMod ℓ)ˣ →* (Y1SimRatCoordRing L ℓ ≃ₐ[ℚ] Y1SimRatCoordRing L ℓ) where
  toFun c := yOneSimRatDeckAut hL hℓ c
  map_one' := by
    ext x
    change (yOneSimRatDeckEndo hL 1).base.appTop x = x
    rw [yOneSimRatDeckEndo_one hL hℓ, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  map_mul' c₁ c₂ := by
    ext x
    change (yOneSimRatDeckEndo hL (c₁ * c₂)).base.appTop x =
      ((yOneSimRatDeckEndo hL c₂).base.appTop ≫ (yOneSimRatDeckEndo hL c₁).base.appTop) x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, ← yOneSimRatDeckEndo_mul]

@[simp]
theorem yOneSimRatDeckAction_apply {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) : yOneSimRatDeckAction hL hℓ c = yOneSimRatDeckAut hL hℓ c := by
  rfl

theorem yOneSimRatDeckAut_forgetCoord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) (x : Y1RatCoordRing L) :
    yOneSimRatDeckAut hL hℓ c (yOneSimRatForgetCoord L ℓ x) = yOneSimRatForgetCoord L ℓ x := by
  change ((yOneSimRatForget L ℓ).base.appTop ≫ (yOneSimRatDeckEndo hL c).base.appTop) x =
    (yOneSimRatForget L ℓ).base.appTop x
  rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, yOneSimRatDeckEndo_comp_forget]

theorem yOneSimBaseChangeHom_deckEndo {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) :
    forgetBaseEllHom specCtoQ (yOneSimDeckEndo hL c) ≫ yOneSimBaseChangeHom (ℓ := ℓ) (by omega) =
      yOneSimBaseChangeHom (ℓ := ℓ) (by omega) ≫ yOneSimRatDeckEndo hL c := by
  refine (existsUnique_hom_yOneSimRat (L := L) (ℓ := ℓ) (by omega)
    (X := forgetBaseEllObj specCtoQ (yOneSim L ℓ))
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ) c)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [pointsPullback_yOneSimRat_comp_Q (by omega),
      (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).1]
    exact (yOneSimDeckEndo_spec hL c).1
  · have hcongr : ∀ {f₁ f₂ : forgetBaseEllObj specCtoQ (yOneSim L ℓ) ⟶ EllObj.universalTate specQ}
        (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
    have heq : (forgetBaseEllHom specCtoQ (yOneSimDeckEndo hL c) ≫
          yOneSimBaseChangeHom (ℓ := ℓ) (by omega)) ≫ yOneSimRatForget L ℓ ≫
          EllObj.yOneι specQ L =
        yOneSimBaseChangeHom (ℓ := ℓ) (by omega) ≫ yOneSimRatForget L ℓ ≫
          EllObj.yOneι specQ L := by
      have hfg : forgetBaseEllHom specCtoQ (yOneSimDeckEndo hL c) ≫
            forgetBaseEllHom specCtoQ (yOneSimForget L ℓ) =
          forgetBaseEllHom specCtoQ (yOneSimForget L ℓ) :=
        congrArg (forgetBaseEllHom specCtoQ) (yOneSimDeckEndo_comp_forget hL c)
      rw [Category.assoc, ← Category.assoc (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)),
        yOneSimBaseChangeHom_comp_forget (ℓ := ℓ) (by omega),
        ← Category.assoc (forgetBaseEllHom specCtoQ (yOneSimDeckEndo hL c)),
        ← Category.assoc (forgetBaseEllHom specCtoQ (yOneSimDeckEndo hL c)), hfg,
        ← yOneSimBaseChangeHom_comp_forget (ℓ := ℓ) (by omega), Category.assoc]
    rw [hcongr heq]
    exact (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).2
  · rw [pointsPullback_yOneSimRat_comp_Q (by omega), (yOneSimRatDeckEndo_spec hL c).1, map_pow,
      (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).1]
  · have hcongr : ∀ {f₁ f₂ : forgetBaseEllObj specCtoQ (yOneSim L ℓ) ⟶ EllObj.universalTate specQ}
        (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
    have heq : (yOneSimBaseChangeHom (ℓ := ℓ) (by omega) ≫ yOneSimRatDeckEndo hL c) ≫
          yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L =
        yOneSimBaseChangeHom (ℓ := ℓ) (by omega) ≫ yOneSimRatForget L ℓ ≫
          EllObj.yOneι specQ L := by
      rw [Category.assoc, ← Category.assoc (yOneSimRatDeckEndo hL c),
        yOneSimRatDeckEndo_comp_forget]
    rw [hcongr heq]
    exact (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).2

theorem y1SimRatBaseChangeCoordEquiv_deckAut {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) (z : ℂ) (a : Y1SimRatCoordRing L ℓ) :
    y1SimRatBaseChangeCoordEquiv (by omega) (z ⊗ₜ[ℚ] yOneSimRatDeckAut hL hℓ c a) =
      yOneSimDeckAut hL hℓ c (y1SimRatBaseChangeCoordEquiv (by omega) (z ⊗ₜ[ℚ] a)) := by
  rw [y1SimRatBaseChangeCoordEquiv_tmul, y1SimRatBaseChangeCoordEquiv_tmul, map_mul,
    AlgEquiv.commutes]
  congr 1
  change ((yOneSimRatDeckEndo hL c).base.appTop ≫
      (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base.appTop) a =
    ((yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base.appTop ≫
      (yOneSimDeckEndo hL c).base.appTop) a
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
    ← yOneSimBaseChangeHom_deckEndo hL c, EllObj.comp_base]

end RationalSimultaneousModuli

/-! ### Section 3: Invariant Quotient `Y1EllRatCoordRing`, `Y1EllRatFunctionField`, and `π₁^*` -/

section RationalEllModel

/-- The $(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariant $\mathbb{Q}$-subalgebra of
`Y1SimRatCoordRing L ℓ`. -/
def Y1EllRatCoordSubalg {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    Subalgebra ℚ (Y1SimRatCoordRing L ℓ) where
  carrier := {x | ∀ c : (ZMod ℓ)ˣ, yOneSimRatDeckAut hL hℓ c x = x}
  mul_mem' hx hy c := by rw [map_mul, hx c, hy c]
  one_mem' c := map_one _
  add_mem' hx hy c := by rw [map_add, hx c, hy c]
  zero_mem' c := map_zero _
  algebraMap_mem' q c := AlgEquiv.commutes _ q

@[simp]
theorem mem_Y1EllRatCoordSubalg {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (x : Y1SimRatCoordRing L ℓ) :
    x ∈ Y1EllRatCoordSubalg hL hℓ ↔ ∀ c : (ZMod ℓ)ˣ, yOneSimRatDeckAut hL hℓ c x = x :=
  Iff.rfl

/-- The coordinate ring of $Y_1(L; \ell)_{\mathbb{Q}}$, realized as a dedicated type wrapping
`Y1EllRatCoordSubalg hL hℓ` so that `FractionRing (ℂ ⊗[ℚ] FractionRing _)` avoids subtype
typeclass backtracking. -/
def Y1EllRatCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] : Type :=
  Y1EllRatCoordSubalg hL hℓ

instance instCommRingY1EllRatCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] : CommRing (Y1EllRatCoordRing hL hℓ) :=
  inferInstanceAs (CommRing (Y1EllRatCoordSubalg hL hℓ))

instance instAlgebraY1EllRatCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] : Algebra ℚ (Y1EllRatCoordRing hL hℓ) :=
  inferInstanceAs (Algebra ℚ (Y1EllRatCoordSubalg hL hℓ))

/-- Canonical $\mathbb{Q}$-algebra equivalence between `Y1EllRatCoordRing hL hℓ` and
`Y1EllRatCoordSubalg hL hℓ`. -/
def y1EllRatCoordRingEquivSubalg {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    Y1EllRatCoordRing hL hℓ ≃ₐ[ℚ] Y1EllRatCoordSubalg hL hℓ :=
  AlgEquiv.refl

/-- Canonical inclusion `Y1EllRatCoordRing hL hℓ →ₐ[ℚ] Y1SimRatCoordRing L ℓ`. -/
def y1EllRatCoordRingVal {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    Y1EllRatCoordRing hL hℓ →ₐ[ℚ] Y1SimRatCoordRing L ℓ :=
  (Y1EllRatCoordSubalg hL hℓ).val.comp (y1EllRatCoordRingEquivSubalg hL hℓ).toAlgHom

theorem y1EllRatCoordRingVal_injective {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] : Function.Injective (y1EllRatCoordRingVal hL hℓ) :=
  Subtype.val_injective.comp (y1EllRatCoordRingEquivSubalg hL hℓ).injective

/-- Construct an element of `Y1EllRatCoordRing hL hℓ` from a deck-invariant element of
`Y1SimRatCoordRing L ℓ`. -/
def y1EllRatCoordRingMk {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (x : Y1SimRatCoordRing L ℓ) (hx : x ∈ Y1EllRatCoordSubalg hL hℓ) :
    Y1EllRatCoordRing hL hℓ :=
  (y1EllRatCoordRingEquivSubalg hL hℓ).symm ⟨x, hx⟩

@[simp]
theorem y1EllRatCoordRingVal_mk {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (x : Y1SimRatCoordRing L ℓ) (hx : x ∈ Y1EllRatCoordSubalg hL hℓ) :
    y1EllRatCoordRingVal hL hℓ (y1EllRatCoordRingMk hL hℓ x hx) = x := by
  unfold y1EllRatCoordRingVal y1EllRatCoordRingMk
  simp

/-- Base-change $\mathbb{C}$-algebra isomorphism
`ℂ ⊗[ℚ] Y1EllRatCoordRing hL hℓ ≃ₐ[ℂ] Y1EllCoordRing hL hℓ`. -/
def y1EllRatBaseChangeCoordEquiv {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    ℂ ⊗[ℚ] Y1EllRatCoordRing hL hℓ ≃ₐ[ℂ] Y1EllCoordRing hL hℓ :=
  let eT : ℂ ⊗[ℚ] Y1EllRatCoordRing hL hℓ ≃ₐ[ℂ] ℂ ⊗[ℚ] Y1EllRatCoordSubalg hL hℓ :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℚ) (A₁ := ℂ))
        (y1EllRatCoordRingEquivSubalg hL hℓ)).toRingEquiv)
      (fun c ↦ by simp)
  eT.trans <|
    invariantSubalgebraBaseChangeEquiv (y1SimRatBaseChangeCoordEquiv (by omega))
      (yOneSimRatDeckAction hL hℓ) (yOneSimDeckAction hL hℓ)
      (fun c z a ↦ by
        rw [yOneSimRatDeckAction_apply, yOneSimDeckAction_apply]
        exact y1SimRatBaseChangeCoordEquiv_deckAut hL hℓ c z a)
      (Y1EllRatCoordSubalg hL hℓ)
      (fun x ↦ by simp only [mem_Y1EllRatCoordSubalg, yOneSimRatDeckAction_apply])
      (Y1EllCoordRing hL hℓ)
      (fun x ↦ by simp only [mem_Y1EllCoordRing, yOneSimDeckAction_apply])

theorem y1EllRatBaseChangeCoordEquiv_tmul {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (z : ℂ) (a : Y1EllRatCoordRing hL hℓ) :
    (y1EllRatBaseChangeCoordEquiv hL hℓ (z ⊗ₜ[ℚ] a) : Y1SimCoordRing L ℓ) =
      y1SimRatBaseChangeCoordEquiv (by omega) (z ⊗ₜ[ℚ] y1EllRatCoordRingVal hL hℓ a) := by
  unfold y1EllRatBaseChangeCoordEquiv
  dsimp only [AlgEquiv.trans_apply]
  have heT : (AlgEquiv.ofRingEquiv (R := ℂ)
      (f := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℚ) (A₁ := ℂ))
        (y1EllRatCoordRingEquivSubalg hL hℓ)).toRingEquiv)
      (fun c ↦ by simp)) (z ⊗ₜ[ℚ] a) = z ⊗ₜ[ℚ] y1EllRatCoordRingEquivSubalg hL hℓ a := by
    change Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
      (y1EllRatCoordRingEquivSubalg hL hℓ).toAlgHom (z ⊗ₜ[ℚ] a) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
  rw [heT]
  exact invariantSubalgebraBaseChangeEquiv_tmul _ _ _ _ _ _ _ _ z
    (y1EllRatCoordRingEquivSubalg hL hℓ a)

/-- `Y1EllRatCoordRing hL hℓ.two_le` is an integral domain for $L \ge 5$ and prime
$\ell \nmid L$. -/
theorem isDomain_y1EllRatCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    IsDomain (Y1EllRatCoordRing hL hℓ.two_le) :=
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  isDomain_of_complex_baseChange (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le)

/-- The algebraic $\mathbb{Q}$-function field of the Hecke curve $X_1(L; \ell)_{\mathbb{Q}}$. -/
abbrev Y1EllRatFunctionField {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] : Type :=
  FractionRing (Y1EllRatCoordRing hL hℓ)

/-- `ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le` is an integral domain. -/
theorem isDomain_complex_tensorProduct_y1EllRat {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  isDomain_tensorFractionRing_of_baseChange (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le)

/-- $\mathbb{Q}$ is integrally closed in `Y1EllRatFunctionField hL hℓ.two_le`. -/
theorem isIntegrallyClosedIn_y1EllRatFunctionField {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    IsIntegrallyClosedIn ℚ (Y1EllRatFunctionField hL hℓ.two_le) :=
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
    isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
  isIntegrallyClosedIn_of_isDomain_complex_tensorProduct

/-- Base-change function-field isomorphism
`FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) ≃ₐ[ℂ]
FractionRing (Y1EllCoordRing hL hℓ.two_le)`. -/
def y1EllRatBaseChangeFuncEquiv {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) ≃ₐ[ℂ]
      FractionRing (Y1EllCoordRing hL hℓ.two_le) :=
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  tensorFractionRingEquivOfBaseChange (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le)

/-- **Complex meromorphic comparison isomorphism for $X_1(L; \ell)_{\mathbb{Q}}$**:
`FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) ≃ₐ[ℂ] ℳ(X1Upper0 L ℓ)`. -/
def y1EllRatComplexEquiv {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  (y1EllRatBaseChangeFuncEquiv hL hℓ hcop).trans
    (y1EllFunctionFieldEquivMeromorphicX1Upper0 hL hℓ hcop)

theorem y1EllRatComplexEquiv_algebraMap_tmul {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (c : ℂ) (a : Y1EllRatCoordRing hL hℓ.two_le) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    y1EllRatComplexEquiv hL hℓ hcop
        (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
          (c ⊗ₜ[ℚ] algebraMap (Y1EllRatCoordRing hL hℓ.two_le)
            (Y1EllRatFunctionField hL hℓ.two_le) a)) =
      y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop
        (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le (c ⊗ₜ[ℚ] a)) := by
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  change y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
      (tensorFractionRingEquivOfBaseChange (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le)
        (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
          (c ⊗ₜ[ℚ] algebraMap (Y1EllRatCoordRing hL hℓ.two_le)
            (Y1EllRatFunctionField hL hℓ.two_le) a))) = _
  rw [tensorFractionRingEquivOfBaseChange_algebraMap_tmul]
  exact y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap hL hℓ hcop _

private def y1RatHeckeComap₁Coord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    Y1RatCoordRing L →ₐ[ℚ] Y1EllRatCoordRing hL hℓ :=
  (y1EllRatCoordRingEquivSubalg hL hℓ).symm.toAlgHom.comp
    ((yOneSimRatForgetCoord L ℓ).codRestrict (Y1EllRatCoordSubalg hL hℓ)
      (fun x ↦ (mem_Y1EllRatCoordSubalg hL hℓ _).mpr
        (fun c ↦ yOneSimRatDeckAut_forgetCoord hL hℓ c x)))

private theorem y1RatHeckeComap₁Coord_injective {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    Function.Injective (y1RatHeckeComap₁Coord (L := L) (ℓ := ℓ) hL hℓ.two_le) := by
  let _ : IsDomain (ModularCurveAffine.Y1CoordRing L) := ModularCurveAffine.isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  have hg₁_val (x : Y1RatCoordRing L) :
      y1EllRatCoordRingVal hL hℓ.two_le (y1RatHeckeComap₁Coord hL hℓ.two_le x) =
        yOneSimRatForgetCoord L ℓ x := by
    change ((Y1EllRatCoordSubalg hL hℓ.two_le).val
      ((y1EllRatCoordRingEquivSubalg hL hℓ.two_le)
        ((y1EllRatCoordRingEquivSubalg hL hℓ.two_le).symm _))) = _
    rw [AlgEquiv.apply_symm_apply]; rfl
  intro a b hab
  have h1 : y1EllRatBaseChangeCoordEquiv hL hℓ.two_le
        ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁Coord hL hℓ.two_le a) =
      y1EllRatBaseChangeCoordEquiv hL hℓ.two_le
        ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁Coord hL hℓ.two_le b) := by rw [hab]
  have h2 : (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le
        ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁Coord hL hℓ.two_le a) : Y1SimCoordRing L ℓ) =
      (y1EllRatBaseChangeCoordEquiv hL hℓ.two_le
        ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁Coord hL hℓ.two_le b) : Y1SimCoordRing L ℓ) :=
    congrArg Subtype.val h1
  rw [y1EllRatBaseChangeCoordEquiv_tmul, y1EllRatBaseChangeCoordEquiv_tmul,
    hg₁_val, hg₁_val, y1SimRatBaseChangeCoordEquiv_forgetCoord,
    y1SimRatBaseChangeCoordEquiv_forgetCoord] at h2
  have h3 : y1RatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] a) =
      y1RatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] b) := by
    have ha_eq : algebraMap (Y1EllCoordRing hL hℓ.two_le)
          (FractionRing (Y1EllCoordRing hL hℓ.two_le))
          ⟨yOneSimForgetCoord L ℓ (y1RatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] a)),
            (mem_Y1EllCoordRing hL hℓ.two_le _).mpr
              (fun c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c _)⟩ =
        algebraMap (Y1EllCoordRing hL hℓ.two_le)
          (FractionRing (Y1EllCoordRing hL hℓ.two_le))
          ⟨yOneSimForgetCoord L ℓ (y1RatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] b)),
            (mem_Y1EllCoordRing hL hℓ.two_le _).mpr
              (fun c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c _)⟩ :=
      congrArg (algebraMap (Y1EllCoordRing hL hℓ.two_le)
        (FractionRing (Y1EllCoordRing hL hℓ.two_le))) (Subtype.ext h2)
    have ha' := congrArg (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop) ha_eq
    have hf1 (y : ModularCurveAffine.Y1CoordRing L) :
        y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
            (algebraMap (Y1EllCoordRing hL hℓ.two_le)
              (FractionRing (Y1EllCoordRing hL hℓ.two_le))
              ⟨yOneSimForgetCoord L ℓ y,
                (mem_Y1EllCoordRing hL hℓ.two_le _).mpr
                  (fun c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c y)⟩) =
          heckeComap₁ L ℓ (ModularCurveAffine.y1CoordRingToMeromorphicX1 hL y) := by
      rw [y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap]
      apply comapUpper1ToUpper0_injective L ℓ
      rw [comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
        yOneSimCoordToMeromorphicX1Upper1_forgetCoord]
      refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
      rw [comapUpper1ToX1_apply_ofQuotient_mk, comapUpper1ToUpper0_apply_ofQuotient_mk,
        heckeComap₁_apply_ofQuotient_mk]
    rw [hf1, hf1] at ha'
    exact ModularCurveAffine.y1CoordRingToMeromorphicX1_injective hL
      ((heckeComap₁ L ℓ).injective ha')
  have h4 : ((1 : ℂ) ⊗ₜ[ℚ] a : ℂ ⊗[ℚ] Y1RatCoordRing L) = (1 : ℂ) ⊗ₜ[ℚ] b :=
    (y1RatBaseChangeCoordEquiv (by omega)).injective h3
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
  have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
  let proj : ℂ ⊗[ℚ] Y1RatCoordRing L →ₗ[ℚ] Y1RatCoordRing L :=
    TensorProduct.lift ((LinearMap.lsmul ℚ (Y1RatCoordRing L)).comp f)
  have hp := congrArg proj h4
  simpa [proj, hf1] using hp

/-- The first rational Hecke degeneracy embedding
`Y1RatFunctionField L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le` classifying
`(E, P, C) ↦ (E, P)`. -/
def y1RatHeckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    Y1RatFunctionField L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom ℚ (Y1EllRatCoordRing hL hℓ.two_le)
      (Y1EllRatFunctionField hL hℓ.two_le)).comp (y1RatHeckeComap₁Coord hL hℓ.two_le))
    (fun _ _ hab ↦ y1RatHeckeComap₁Coord_injective hL hℓ hcop (IsFractionRing.injective _ _ hab))

theorem y1RatHeckeComap₁_algebraMap {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (a : Y1RatCoordRing L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    y1RatHeckeComap₁ hL hℓ hcop (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a) =
      algebraMap (Y1EllRatCoordRing hL hℓ.two_le) (Y1EllRatFunctionField hL hℓ.two_le)
        (y1EllRatCoordRingMk hL hℓ.two_le (yOneSimRatForgetCoord L ℓ a)
          ((mem_Y1EllRatCoordSubalg hL hℓ.two_le _).mpr
            (fun c ↦ yOneSimRatDeckAut_forgetCoord hL hℓ.two_le c a))) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  change IsFractionRing.lift
      (g := ((IsScalarTower.toAlgHom ℚ (Y1EllRatCoordRing hL hℓ.two_le)
        (Y1EllRatFunctionField hL hℓ.two_le)).comp (y1RatHeckeComap₁Coord hL hℓ.two_le)).toRingHom)
      (fun _ _ hab ↦ y1RatHeckeComap₁Coord_injective hL hℓ hcop (IsFractionRing.injective _ _ hab))
      (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a) = _
  exact IsFractionRing.lift_algebraMap (K := Y1RatFunctionField L)
    (g := ((IsScalarTower.toAlgHom ℚ (Y1EllRatCoordRing hL hℓ.two_le)
      (Y1EllRatFunctionField hL hℓ.two_le)).comp (y1RatHeckeComap₁Coord hL hℓ.two_le)).toRingHom)
    (fun _ _ hab ↦ y1RatHeckeComap₁Coord_injective hL hℓ hcop (IsFractionRing.injective _ _ hab)) a

theorem y1EllRatComplexEquiv_heckeComap₁_tmul {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (c : ℂ) (x : Y1RatFunctionField L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    y1EllRatComplexEquiv hL hℓ hcop
        (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
          (c ⊗ₜ[ℚ] y1RatHeckeComap₁ hL hℓ hcop x)) =
      heckeComap₁ L ℓ (y1RatComplexEquiv hL
        (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
          (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L)) (c ⊗ₜ[ℚ] x))) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
    isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
  let _ : IsDomain (ModularCurveAffine.Y1CoordRing L) := ModularCurveAffine.isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 L)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have h1 : ∀ y : Y1RatFunctionField L,
      y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
            ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁ hL hℓ hcop y)) =
        heckeComap₁ L ℓ (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L)) ((1 : ℂ) ⊗ₜ[ℚ] y))) := by
    let lhs : Y1RatFunctionField L →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
      ((y1EllRatComplexEquiv hL hℓ hcop).toAlgHom.restrictScalars ℚ).comp
        (((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))).comp
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ)
            (B := Y1EllRatFunctionField hL hℓ.two_le))).comp
          (y1RatHeckeComap₁ hL hℓ hcop))
    let rhs : Y1RatFunctionField L →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
      ((heckeComap₁ L ℓ).restrictScalars ℚ).comp
        (((y1RatComplexEquiv hL).toAlgHom.restrictScalars ℚ).comp
          ((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))).comp
            (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Y1RatFunctionField L))))
    have heq : lhs = rhs := by
      apply IsLocalization.algHom_ext (nonZeroDivisors (Y1RatCoordRing L))
      refine AlgHom.ext fun a ↦ ?_
      change y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
            ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁ hL hℓ hcop
              (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a))) =
        heckeComap₁ L ℓ (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
            ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a)))
      rw [y1RatHeckeComap₁_algebraMap, y1EllRatComplexEquiv_algebraMap_tmul,
        y1RatComplexEquiv_algebraMap_tmul]
      apply comapUpper1ToUpper0_injective L ℓ
      rw [comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
        y1EllRatBaseChangeCoordEquiv_tmul, y1EllRatCoordRingVal_mk,
        y1SimRatBaseChangeCoordEquiv_forgetCoord, yOneSimCoordToMeromorphicX1Upper1_forgetCoord]
      refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
      rw [comapUpper1ToX1_apply_ofQuotient_mk, comapUpper1ToUpper0_apply_ofQuotient_mk,
        heckeComap₁_apply_ofQuotient_mk]
    exact fun y ↦ congrArg (fun ρ : Y1RatFunctionField L →ₐ[ℚ] _ ↦ ρ y) heq
  have hsplit (F : Type) [Field F] [Algebra ℚ F] [IsDomain (ℂ ⊗[ℚ] F)] (y : F) :
      algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (c ⊗ₜ[ℚ] y) =
        algebraMap ℂ (FractionRing (ℂ ⊗[ℚ] F)) c *
          algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) ((1 : ℂ) ⊗ₜ[ℚ] y) := by
    rw [IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)), ← map_mul]
    congr 1
    change c ⊗ₜ[ℚ] y = (c ⊗ₜ[ℚ] (1 : F)) * ((1 : ℂ) ⊗ₜ[ℚ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit (Y1EllRatFunctionField hL hℓ.two_le), hsplit (Y1RatFunctionField L),
    map_mul, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes, h1 x]

/-- The rational function embedding `RatFunc ℂ →ₐ[ℂ] ℳ(X1Upper0 L ℓ)` induced by `jGamma1Upper0`. -/
def ratFuncHomX1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1Upper0 L ℓ) (jGamma1Upper0 L ℓ).holomorphic
    (jGamma1Upper0 L ℓ).nonconstant).comp
    RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom

theorem ratFuncHomX1Upper0_apply (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (r : RatFunc ℂ) :
    ratFuncHomX1Upper0 L ℓ r =
      RiemannSurface.MeromorphicFunction.comap (jGamma1Upper0 L ℓ) (jGamma1Upper0 L ℓ).holomorphic
        (jGamma1Upper0 L ℓ).nonconstant (RiemannSurface.MeromorphicFunction.ratFuncEquiv r) := by
  simp only [ratFuncHomX1Upper0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    RiemannSurface.MeromorphicFunction.comapₐ_apply]

theorem ratFuncHomX1Upper0_X (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    ratFuncHomX1Upper0 L ℓ RatFunc.X = heckeComap₁ L ℓ (jFuncX1 L) := by
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  have hj : jGamma1Upper0 L ℓ (.ofQuotient (Quotient.mk'' z)) =
      (TauCeti.ModularForm.j z : OnePoint ℂ) := by
    change (jFiniteHolomorphicMap.comp
      (compactifiedQuotientFiniteHolomorphicMap
        (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R))
      (.ofQuotient (Quotient.mk'' z)) = _
    rw [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
      coe_jFiniteHolomorphicMap, coe_compactifiedQuotientFiniteHolomorphicMap,
      Subgroup.compactifiedQuotientMap_ofQuotient, Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk,
      jSphere_ofQuotient, jQuotient_mk]
  simp only [ratFuncHomX1Upper0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    RiemannSurface.MeromorphicFunction.ratFuncEquiv_X,
    RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply,
    RiemannSurface.MeromorphicFunction.coordinate_apply, hj,
    heckeComap₁_apply_ofQuotient_mk, jFuncX1_apply, jGamma1_ofQuotient_mk]

/-- $\mathcal{M}(X_1(L; \ell))$ is finite-dimensional over `RatFunc ℂ` via `ratFuncHomX1Upper0`. -/
theorem finiteDimensional_ratFunc_meromorphicFunction_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
      (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra
    FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra
  have hrat_eq : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) =
      (ratFuncHomX1Upper0 L ℓ).toRingHom := rfl
  let S : Set (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    {heckeComap₁ L ℓ (jFuncX1 L), heckeComap₁ L ℓ (tateA L), heckeComap₁ L ℓ (tateB L),
      heckeComap₂ hcop (tateA L), heckeComap₂ hcop (tateB L)}
  have hS_fin : S.Finite := by
    simp [S]
  have _ : Finite S := hS_fin.to_subtype
  have hS_int : ∀ x ∈ S, IsIntegral (RatFunc ℂ) x := fun x _ ↦
    RiemannSurface.MeromorphicFunction.isIntegral_ratFunc (jGamma1Upper0 L ℓ) x hrat_eq
  have _ : FiniteDimensional (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ) S) :=
    IntermediateField.finiteDimensional_adjoin hS_int
  have htop : IntermediateField.adjoin (RatFunc ℂ) S = ⊤ := by
    have _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((ratFuncHomX1Upper0 L ℓ).commutes c).symm
    have hC := adjoin_heckeComap_eq_top hL hcop
    rw [eq_top_iff]
    intro f _
    have hfC : f ∈ IntermediateField.adjoin ℂ S := hC.symm ▸ IntermediateField.mem_top
    have hle : IntermediateField.adjoin ℂ S ≤
        (IntermediateField.adjoin (RatFunc ℂ) S).restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.mpr fun s hs ↦ IntermediateField.subset_adjoin _ S hs
    exact hle hfC
  rw [htop] at ‹FiniteDimensional (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ) S)›
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- $\mathcal{M}(X_1(L; \ell))$ is an algebraic function field in one variable over $\mathbb{C}$. -/
theorem isFunctionField_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    IsFunctionField ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((ratFuncHomX1Upper0 L ℓ).commutes c).symm
  have _ := finiteDimensional_ratFunc_meromorphicFunction_X1Upper0 hL hcop
  exact IsFunctionField.finite_extension (IsFunctionField.ratFunc ℂ)

/-- **`Y1EllRatFunctionField hL hℓ.two_le` is an algebraic function field in one variable over
$\mathbb{Q}$.** -/
theorem isFunctionField_y1EllRatFunctionField {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    IsFunctionField ℚ (Y1EllRatFunctionField hL hℓ.two_le) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
    isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
  let j₀ : Y1EllRatFunctionField hL hℓ.two_le :=
    y1RatHeckeComap₁ hL hℓ hcop
      (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) (y1RatUniversalJ L))
  refine isFunctionField_of_complex_baseChange (y1EllRatComplexEquiv hL hℓ hcop) j₀
    (ratFuncHomX1Upper0 L ℓ) (ratFuncHomX1Upper0 L ℓ).injective ?_
    (finiteDimensional_ratFunc_meromorphicFunction_X1Upper0 hL hcop)
  rw [ratFuncHomX1Upper0_X, y1EllRatComplexEquiv_heckeComap₁_tmul,
    y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalJ_toMeromorphic hL]

end RationalEllModel

end PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase
