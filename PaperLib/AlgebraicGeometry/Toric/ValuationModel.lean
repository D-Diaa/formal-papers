module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.MonoidAlgebra.BaseChange
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Base Change, Valuation-Ring Affine Toric Models, and Toric Gauss Seminorms

Base-change functoriality for affine toric coordinate algebras over commutative rings,
non-Archimedean valuation-ring affine toric algebras for `Γ`-admissible cones in `V × ℝ_{\ge 0}`,
contravariant base-change morphisms and refinement-inclusion duality, non-Archimedean toric Gauss
seminorm domination, and concrete witnesses over `ℚ` and `ℚ(X)`.

## Main declarations

- `affineToricRingMap`, `affineToricBaseChangeAlgEquiv`, `affineToricBaseChangeSpecIso`,
  `isPullback_affineToricSpec`, `affineToricBaseChangeAlgEquiv_comp_map`
- `addVal`, `valGroup`, `valSubring`, `valSubringMap`, `IsGammaAdmissible`, `gammaAdmissibleAlgebra`
- `gammaAdmissibleMap`, `gammaAdmissibleLift`, `gammaAdmissibleBaseChangeHom`,
  `gammaAdmissibleBaseChangeHom_injective`, `gammaAdmissibleBaseChangeHom_comp_map`,
  `gammaAdmissibleSpec`, `gammaAdmissibleSpecMap`, `gammaAdmissibleBaseChangeSpecMap`,
  `gammaAdmissibleSpecMap_comp_baseChangeSpecMap`, `gammaAdmissibleBaseChangeHom_divisor_equation`
- `gammaAdmissibleAlgebra_le_iff`, `gammaAdmissibleAlgebra_eq_iff`,
  `refines_iff_forall_exists_gammaAdmissibleAlgebra_le`
- `toricGaussSeminorm`, `le_toricGaussSeminorm_of_isNonarchimedean`,
  `mulRingSeminorm_le_toricGaussSeminorm`, `mulRingSeminorm_le_toricGaussSeminorm_of_algebraMap`
- `expPadicAbsVal`, `intCastLattice`, `isGammaAdmissible_sigmaTwo`,
  `not_isGammaAdmissible_sigmaNeg`, `not_surjective_gammaAdmissibleBaseChangeHom_ratFunc`
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct AlgebraMonoidAlgebra
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

universe u

/-! ### Internal Helpers -/

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt _ => simp [Finset.sum_insert hxt]

private theorem nonarchimedean_finset_sum_le_const {ι R : Type*} [AddCommMonoid R]
    {v : R → ℝ} (hv0 : v 0 = 0) (hv : IsNonarchimedean v)
    (s : Finset ι) (g : ι → R) {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ x ∈ s, v (g x) ≤ c) :
    v (∑ x ∈ s, g x) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, hv0]; exact hc
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact (hv _ _).trans (max_le (hbound a (Finset.mem_cons_self a t))
      (ih fun y hy ↦ hbound y (Finset.mem_cons_of_mem hy)))

private theorem nonarchimedean_finset_sum_le_exists {ι K : Type*} [Semiring K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (s : Finset ι) (g : ι → K)
    (hsum : ∑ x ∈ s, g x ≠ 0) : ∃ x ∈ s, g x ≠ 0 ∧ v (∑ y ∈ s, g y) ≤ v (g x) := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hsum; exact hsum rfl
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun y ↦ v (g y)) hs
  have hle := nonarchimedean_finset_sum_le_const v.map_zero hv s g (v.nonneg _) hmax
  exact ⟨x, hx, fun h0 ↦ (v.pos hsum).not_ge (by simpa [h0] using hle), hle⟩

private theorem coeff_mul_eq_sum {K M : Type*} [Semiring K] [AddCommMonoid M] [DecidableEq M]
    (f g : AddMonoidAlgebra K M) (m : M) :
    (f * g).coeff m =
      ∑ ab ∈ (f.coeff.support ×ˢ g.coeff.support).filter (fun ab ↦ ab.1 + ab.2 = m),
        f.coeff ab.1 * g.coeff ab.2 := by
  rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum,
    finsupp_finset_sum_apply, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum, finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem coeff_mapDomain_eq_sum {K M₁ M₂ : Type*} [Semiring K] [DecidableEq M₂]
    (φ : M₁ → M₂) (f : AddMonoidAlgebra K M₁) (m₂ : M₂) :
    (Finsupp.mapDomain φ f.coeff) m₂ =
      ∑ m₁ ∈ f.coeff.support.filter (fun m₁ ↦ φ m₁ = m₂), f.coeff m₁ := by
  rw [Finsupp.mapDomain, Finsupp.sum, finsupp_finset_sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m₁ _ ↦ Finsupp.single_apply

/-! ### Base Change of Affine Toric Coordinate Rings and Schemes -/

section AffineBaseChange

variable {N N₁ N₂ N₃ V V₁ V₂ V₃ : Type*}
  [AddCommGroup N] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module ℝ V] [Module ℝ V₁] [Module ℝ V₂] [Module ℝ V₃]
  {i : N →+ V} {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} {i₃ : N₃ →+ V₃}

section RingMap

variable (R : Type*) [CommSemiring R]

/-- Contravariant homomorphism of affine toric coordinate algebras over a commutative semiring `R`
induced by a compatible lattice homomorphism carrying `σ₁` into `σ₂`. -/
noncomputable def affineToricRingMap (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂) (hfg : ∀ n, g (i₁ n) = i₂ (f n))
    {σ₁ : PointedCone ℝ V₁} {σ₂ : PointedCone ℝ V₂} (hστ : Set.MapsTo g σ₁ σ₂) :
    AddMonoidAlgebra R (dualSemigroup hi₂ σ₂) →ₐ[R] AddMonoidAlgebra R (dualSemigroup hi₁ σ₁) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (dualSemigroupMap hi₁ hi₂ f g hfg hστ)

/-- Definitional unfolding of `TauCeti.Toric.affineToricRingMap`. -/
theorem affineToricRingMap_def (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂) (hfg : ∀ n, g (i₁ n) = i₂ (f n))
    {σ₁ : PointedCone ℝ V₁} {σ₂ : PointedCone ℝ V₂} (hστ : Set.MapsTo g σ₁ σ₂) :
    affineToricRingMap R hi₁ hi₂ f g hfg hστ =
      AddMonoidAlgebra.mapDomainAlgHom R R (dualSemigroupMap hi₁ hi₂ f g hfg hστ) := (rfl)

@[simp]
theorem affineToricRingMap_single (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂) (hfg : ∀ n, g (i₁ n) = i₂ (f n))
    {σ₁ : PointedCone ℝ V₁} {σ₂ : PointedCone ℝ V₂} (hστ : Set.MapsTo g σ₁ σ₂)
    (m : dualSemigroup hi₂ σ₂) (a : R) :
    affineToricRingMap R hi₁ hi₂ f g hfg hστ (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (dualSemigroupMap hi₁ hi₂ f g hfg hστ m) a := by
  simp [affineToricRingMap_def]

@[simp]
theorem affineToricRingMap_id (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    affineToricRingMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (Set.mapsTo_id (σ : Set V)) =
      AlgHom.id R (AddMonoidAlgebra R (dualSemigroup hi σ)) := by
  simp only [affineToricRingMap_def, dualSemigroupMap_id, AddMonoidAlgebra.mapDomainAlgHom_id]

/-- `affineToricRingMap` reverses composition of compatible lattice cone maps. -/
theorem affineToricRingMap_comp (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (hi₃ : IsIntegralLattice i₃) (f : N₁ →+ N₂) (f' : N₂ →+ N₃)
    (g : V₁ →ₗ[ℝ] V₂) (g' : V₂ →ₗ[ℝ] V₃)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) (hf'g' : ∀ n, g' (i₂ n) = i₃ (f' n))
    {σ₁ : PointedCone ℝ V₁} {σ₂ : PointedCone ℝ V₂} {σ₃ : PointedCone ℝ V₃}
    (h₁₂ : Set.MapsTo g σ₁ σ₂) (h₂₃ : Set.MapsTo g' σ₂ σ₃) :
    (affineToricRingMap R hi₁ hi₂ f g hfg h₁₂).comp
        (affineToricRingMap R hi₂ hi₃ f' g' hf'g' h₂₃) =
      affineToricRingMap R hi₁ hi₃ (f'.comp f) (g'.comp g)
        (fun n ↦ by simp [hfg, hf'g']) (h₂₃.comp h₁₂) := by
  rw [affineToricRingMap_def, affineToricRingMap_def, affineToricRingMap_def,
    ← AddMonoidAlgebra.mapDomainAlgHom_comp, dualSemigroupMap_comp]

end RingMap

section BaseChangeAlg

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Canonical `S`-algebra isomorphism identifying `S ⊗[R] R[S_σ]` with `S[S_σ]`. -/
noncomputable def affineToricBaseChangeAlgEquiv (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    S ⊗[R] AddMonoidAlgebra R (dualSemigroup hi σ) ≃ₐ[S]
      AddMonoidAlgebra S (dualSemigroup hi σ) :=
  AddMonoidAlgebra.scalarTensorEquiv R S (M := dualSemigroup hi σ)

/-- Definitional unfolding of `TauCeti.Toric.affineToricBaseChangeAlgEquiv`. -/
theorem affineToricBaseChangeAlgEquiv_def (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    affineToricBaseChangeAlgEquiv R S hi σ =
      AddMonoidAlgebra.scalarTensorEquiv R S (M := dualSemigroup hi σ) := (rfl)

@[simp]
theorem affineToricBaseChangeAlgEquiv_tmul (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (s : S) (p : AddMonoidAlgebra R (dualSemigroup hi σ)) :
    affineToricBaseChangeAlgEquiv R S hi σ (s ⊗ₜ[R] p) =
      s • AddMonoidAlgebra.mapAlgHom (dualSemigroup hi σ) (Algebra.ofId R S) p :=
  AddMonoidAlgebra.scalarTensorEquiv_tmul (R := R) (A := S) s p

@[simp]
theorem affineToricBaseChangeAlgEquiv_symm_single (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (m : dualSemigroup hi σ) (s : S) :
    (affineToricBaseChangeAlgEquiv R S hi σ).symm (AddMonoidAlgebra.single m s) =
      s ⊗ₜ[R] AddMonoidAlgebra.single m 1 :=
  AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := R) (A := S) m s

/-- Base change preserves every character monomial `1 ⊗ (r χ^m) ↦ (algebraMap R S r) χ^m`. -/
theorem affineToricBaseChangeAlgEquiv_one_tmul_single (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) (m : dualSemigroup hi σ) (r : R) :
    affineToricBaseChangeAlgEquiv R S hi σ (1 ⊗ₜ[R] AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (algebraMap R S r) := by
  simp [AddMonoidAlgebra.mapAlgHom_single]

/-- Base change commutes with the coordinate-ring pullback induced by any compatible map of
integral lattices and cones (including cone face inclusions `σ₁ ≤ σ₂`). -/
theorem affineToricBaseChangeAlgEquiv_comp_map (hi₁ : IsIntegralLattice i₁)
    (hi₂ : IsIntegralLattice i₂) (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) {σ₁ : PointedCone ℝ V₁} {σ₂ : PointedCone ℝ V₂}
    (hστ : Set.MapsTo g σ₁ σ₂) :
    (affineToricBaseChangeAlgEquiv R S hi₁ σ₁).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (affineToricRingMap R hi₁ hi₂ f g hfg hστ)) =
      (affineToricRingMap S hi₁ hi₂ f g hfg hστ).comp
        (affineToricBaseChangeAlgEquiv R S hi₂ σ₂).toAlgHom := by
  apply Algebra.TensorProduct.ext'; intro s p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [AlgHom.comp_apply, TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | single m r => simp [AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.smul_single]

/-- Base change commutes with cone inclusion maps `σ₁ ≤ σ₂` on dual semigroup algebras. -/
theorem affineToricBaseChangeAlgEquiv_comp_inclusion (hi : IsIntegralLattice i)
    {σ₁ σ₂ : PointedCone ℝ V} (hσ : σ₁ ≤ σ₂) :
    (affineToricBaseChangeAlgEquiv R S hi σ₁).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (affineToricRingMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
            (fun _ hx ↦ hσ hx))) =
      (affineToricRingMap S hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (fun _ hx ↦ hσ hx)).comp (affineToricBaseChangeAlgEquiv R S hi σ₂).toAlgHom :=
  affineToricBaseChangeAlgEquiv_comp_map R S hi hi (AddMonoidHom.id N) LinearMap.id
    (fun _ ↦ rfl) (fun _ hx ↦ hσ hx)

end BaseChangeAlg

end AffineBaseChange

section AffineBaseChangeSpec

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  {N : Type u} [AddCommGroup N] {V : Type*} [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Scheme-level base-change isomorphism for an affine toric scheme over `Spec R` along `R → S`,
reusing `TauCeti.AlgebraicGeometry.addMonoidAlgebraSpecBaseChangeIso`. -/
noncomputable def affineToricBaseChangeSpecIso (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    Over.mk (pullback.snd (Spec.algebraMap R (AddMonoidAlgebra R (dualSemigroup hi σ)))
      (Spec.algebraMap R S)) ≅
        Over.mk (Spec.algebraMap S (AddMonoidAlgebra S (dualSemigroup hi σ))) :=
  addMonoidAlgebraSpecBaseChangeIso R S (dualSemigroup hi σ)

/-- Definitional unfolding of `TauCeti.Toric.affineToricBaseChangeSpecIso`. -/
theorem affineToricBaseChangeSpecIso_def (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    affineToricBaseChangeSpecIso R S hi σ =
      addMonoidAlgebraSpecBaseChangeIso R S (dualSemigroup hi σ) := (rfl)

/-- The base-change square for an affine toric scheme over `Spec R` is Cartesian. -/
theorem isPullback_affineToricSpec (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsPullback
      (Spec.algebraMap (AddMonoidAlgebra R (dualSemigroup hi σ))
        (AddMonoidAlgebra S (dualSemigroup hi σ)))
      (Spec.algebraMap S (AddMonoidAlgebra S (dualSemigroup hi σ)))
      (Spec.algebraMap R (AddMonoidAlgebra R (dualSemigroup hi σ)))
      (Spec.algebraMap R S) :=
  isPullback_addMonoidAlgebraSpec R S (dualSemigroup hi σ)

end AffineBaseChangeSpec

/-! ### Non-Archimedean Valuations, Valuation Subrings, and `Γ`-Admissible Algebras -/

section NonArchimedeanValuation

variable {K K' : Type*} [Field K] [Field K']

/-- Additive valuation `a ↦ -log (v a)` attached to a real-valued absolute value `v` on a field.
All algebraic identities are guarded by `a ≠ 0` so `Real.log 0` is never used mathematically. -/
noncomputable def addVal (v : AbsoluteValue K ℝ) (a : K) : ℝ := -Real.log (v a)

/-- Definitional unfolding of `TauCeti.Toric.addVal`. -/
theorem addVal_def (v : AbsoluteValue K ℝ) (a : K) : addVal v a = -Real.log (v a) := (rfl)

@[simp] theorem addVal_one (v : AbsoluteValue K ℝ) : addVal v 1 = 0 := by simp [addVal_def]

@[simp] theorem addVal_neg (v : AbsoluteValue K ℝ) (a : K) : addVal v (-a) = addVal v a := by
  simp [addVal_def]

/-- On nonzero field elements, `addVal v` converts multiplication to addition. -/
theorem addVal_mul (v : AbsoluteValue K ℝ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    addVal v (a * b) = addVal v a + addVal v b := by
  rw [addVal_def, addVal_def, addVal_def, map_mul,
    Real.log_mul (v.pos ha).ne' (v.pos hb).ne', neg_add]

/-- On field elements, `addVal v` converts inversion to negation. -/
theorem addVal_inv (v : AbsoluteValue K ℝ) (a : K) : addVal v a⁻¹ = -addVal v a := by
  rw [addVal_def, addVal_def, map_inv₀, Real.log_inv, neg_neg]

/-- On nonzero field elements, `0 ≤ addVal v a` iff `v a ≤ 1`. -/
theorem addVal_nonneg_iff (v : AbsoluteValue K ℝ) {a : K} (ha : a ≠ 0) :
    0 ≤ addVal v a ↔ v a ≤ 1 := by
  rw [addVal_def, neg_nonneg, Real.log_nonpos_iff (v.pos ha).le]

/-- On nonzero field elements, `addVal v` reverses the order of `v`. -/
theorem addVal_le_addVal_iff (v : AbsoluteValue K ℝ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    addVal v a ≤ addVal v b ↔ v b ≤ v a := by
  rw [addVal_def, addVal_def, neg_le_neg_iff, Real.log_le_log_iff (v.pos hb) (v.pos ha)]

/-- Additive ultrametric inequality for `addVal v` on nonzero elements with nonzero sum. -/
theorem min_addVal_le_addVal_add {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (addVal v a) (addVal v b) ≤ addVal v (a + b) := by
  rcases le_total (v a) (v b) with hle | hle
  · exact (min_le_right _ _).trans
      ((addVal_le_addVal_iff v hb hab).2 ((hv a b).trans (max_le hle le_rfl)))
  · exact (min_le_left _ _).trans
      ((addVal_le_addVal_iff v ha hab).2 ((hv a b).trans (max_le le_rfl hle)))

/-- The additive value group `Γ = {-log (v a) | a ∈ Kˣ}` inside `ℝ`. -/
def valGroup (v : AbsoluteValue K ℝ) : Set ℝ := {γ : ℝ | ∃ a : K, a ≠ 0 ∧ addVal v a = γ}

/-- Definitional unfolding of `TauCeti.Toric.valGroup`. -/
theorem valGroup_def (v : AbsoluteValue K ℝ) :
    valGroup v = {γ : ℝ | ∃ a : K, a ≠ 0 ∧ addVal v a = γ} := (rfl)

@[simp, grind =] theorem mem_valGroup_iff (v : AbsoluteValue K ℝ) {γ : ℝ} :
    γ ∈ valGroup v ↔ ∃ a : K, a ≠ 0 ∧ addVal v a = γ := Iff.rfl

/-- `0` always belongs to `valGroup v`. -/
theorem zero_mem_valGroup (v : AbsoluteValue K ℝ) : (0 : ℝ) ∈ valGroup v :=
  ⟨1, one_ne_zero, addVal_one v⟩

/-- `valGroup v` is closed under addition. -/
theorem add_mem_valGroup (v : AbsoluteValue K ℝ) {γ₁ γ₂ : ℝ}
    (h₁ : γ₁ ∈ valGroup v) (h₂ : γ₂ ∈ valGroup v) : γ₁ + γ₂ ∈ valGroup v := by
  obtain ⟨a, ha, rfl⟩ := h₁; obtain ⟨b, hb, rfl⟩ := h₂
  exact ⟨a * b, mul_ne_zero ha hb, addVal_mul v ha hb⟩

/-- `valGroup v` is closed under negation. -/
theorem neg_mem_valGroup (v : AbsoluteValue K ℝ) {γ : ℝ} (h : γ ∈ valGroup v) :
    -γ ∈ valGroup v := by
  obtain ⟨a, ha, rfl⟩ := h; exact ⟨a⁻¹, inv_ne_zero ha, addVal_inv v a⟩

/-- An isometric field homomorphism embeds the source value group into the target value group. -/
theorem valGroup_subset_of_isometric {v' : AbsoluteValue K' ℝ} {v : AbsoluteValue K ℝ}
    (ι : K' →+* K) (hiso : ∀ x, v (ι x) = v' x) : valGroup v' ⊆ valGroup v := by
  rintro γ ⟨a, ha, rfl⟩
  exact ⟨ι a, (map_ne_zero ι).2 ha, by rw [addVal_def, addVal_def, hiso]⟩

/-- The valuation subring `K° = {a ∈ K | v a ≤ 1}` of a non-Archimedean absolute value `v`. -/
def valSubring (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) : ValuationSubring K where
  carrier := {a : K | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1; rw [map_mul]
    exact (mul_le_mul ha hb (v.nonneg b) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by change v 1 ≤ 1; rw [map_one]
  add_mem' {a b} ha hb := (hv a b).trans (max_le ha hb)
  zero_mem' := by change v 0 ≤ 1; rw [map_zero]; exact zero_le_one
  neg_mem' {a} ha := by change v (-a) ≤ 1; rwa [v.map_neg]
  mem_or_inv_mem' a := by
    by_cases ha : v a ≤ 1
    · exact Or.inl ha
    · right; change v a⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ (lt_of_not_ge ha).le

/-- Definitional carrier of `TauCeti.Toric.valSubring`. -/
theorem valSubring_carrier (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    (valSubring v hv : Set K) = {a : K | v a ≤ 1} := (rfl)

@[simp, grind =] theorem mem_valSubring_iff {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
    {a : K} : a ∈ valSubring v hv ↔ v a ≤ 1 := Iff.rfl

/-- Ring homomorphism between valuation subrings induced by an isometric field homomorphism. -/
def valSubringMap {v' : AbsoluteValue K' ℝ} {v : AbsoluteValue K ℝ}
    (hv' : IsNonarchimedean v') (hv : IsNonarchimedean v)
    (ι : K' →+* K) (hiso : ∀ x, v (ι x) = v' x) : valSubring v' hv' →+* valSubring v hv where
  toFun x := ⟨ι x, by rw [mem_valSubring_iff, hiso]; exact x.2⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' _ _ := Subtype.ext (map_add ι _ _)

@[simp] theorem coe_valSubringMap {v' : AbsoluteValue K' ℝ} {v : AbsoluteValue K ℝ}
    (hv' : IsNonarchimedean v') (hv : IsNonarchimedean v)
    (ι : K' →+* K) (hiso : ∀ x, v (ι x) = v' x) (x : valSubring v' hv') :
    ((valSubringMap hv' hv ι hiso x : valSubring v hv) : K) = ι x := (rfl)

end NonArchimedeanValuation

section GammaAdmissible

variable {N V K : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} [Field K]

/-- A pointed cone `σ ⊆ V × ℝ` is *`Γ`-admissible* with respect to an integral lattice `hi` and
absolute value `v` if `σ ⊆ V × ℝ_{\ge 0}` and `σ` is cut out inside `V × ℝ_{\ge 0}` by finitely
many inequalities `⟨m, u⟩ + γ r ≥ 0` with `m ∈ M` and `γ ∈ valGroup v`. -/
def IsGammaAdmissible (hi : IsIntegralLattice i) (v : AbsoluteValue K ℝ)
    (σ : PointedCone ℝ (V × ℝ)) : Prop :=
  (∀ p ∈ σ, 0 ≤ p.2) ∧
    ∃ S : Finset ((N →+ ℤ) × ℝ), (∀ q ∈ S, q.2 ∈ valGroup v) ∧
      (σ : Set (V × ℝ)) =
        {p : V × ℝ | 0 ≤ p.2 ∧ ∀ q ∈ S, 0 ≤ hi.realCharacter q.1 p.1 + q.2 * p.2}

/-- Definitional unfolding of `TauCeti.Toric.IsGammaAdmissible`. -/
theorem isGammaAdmissible_def (hi : IsIntegralLattice i) (v : AbsoluteValue K ℝ)
    (σ : PointedCone ℝ (V × ℝ)) :
    IsGammaAdmissible hi v σ =
      ((∀ p ∈ σ, 0 ≤ p.2) ∧
        ∃ S : Finset ((N →+ ℤ) × ℝ), (∀ q ∈ S, q.2 ∈ valGroup v) ∧
          (σ : Set (V × ℝ)) =
            {p : V × ℝ | 0 ≤ p.2 ∧ ∀ q ∈ S, 0 ≤ hi.realCharacter q.1 p.1 + q.2 * p.2}) := (rfl)

@[grind =] theorem isGammaAdmissible_iff (hi : IsIntegralLattice i) (v : AbsoluteValue K ℝ)
    (σ : PointedCone ℝ (V × ℝ)) :
    IsGammaAdmissible hi v σ ↔
      (∀ p ∈ σ, 0 ≤ p.2) ∧
        ∃ S : Finset ((N →+ ℤ) × ℝ), (∀ q ∈ S, q.2 ∈ valGroup v) ∧
          (σ : Set (V × ℝ)) =
            {p : V × ℝ | 0 ≤ p.2 ∧ ∀ q ∈ S, 0 ≤ hi.realCharacter q.1 p.1 + q.2 * p.2} := Iff.rfl

/-- Every point of a `Γ`-admissible cone lies in `V × ℝ_{\ge 0}`. -/
theorem IsGammaAdmissible.snd_nonneg {hi : IsIntegralLattice i} {v : AbsoluteValue K ℝ}
    {σ : PointedCone ℝ (V × ℝ)} (hΓ : IsGammaAdmissible hi v σ) : ∀ p ∈ σ, 0 ≤ p.2 :=
  ((isGammaAdmissible_iff hi v σ).1 hΓ).1

/-- `Γ`-admissibility is monotone under enlarging the value group. -/
theorem IsGammaAdmissible.mono_valGroup {K' : Type*} [Field K'] {v' : AbsoluteValue K' ℝ}
    {v : AbsoluteValue K ℝ} {hi : IsIntegralLattice i} {σ : PointedCone ℝ (V × ℝ)}
    (hΓ : IsGammaAdmissible hi v' σ) (hsub : valGroup v' ⊆ valGroup v) :
    IsGammaAdmissible hi v σ := by
  obtain ⟨hσ, S, hS, hEq⟩ := (isGammaAdmissible_iff hi v' σ).1 hΓ
  exact (isGammaAdmissible_iff hi v σ).2 ⟨hσ, S, fun q hq ↦ hsub (hS q hq), hEq⟩

/-- The intersection of two `Γ`-admissible cones is `Γ`-admissible. -/
theorem IsGammaAdmissible.inf {hi : IsIntegralLattice i} {v : AbsoluteValue K ℝ}
    {σ₁ σ₂ : PointedCone ℝ (V × ℝ)}
    (h₁ : IsGammaAdmissible hi v σ₁) (h₂ : IsGammaAdmissible hi v σ₂) :
    IsGammaAdmissible hi v (σ₁ ⊓ σ₂) := by
  classical
  obtain ⟨hσ₁, S₁, hS₁, hEq₁⟩ := (isGammaAdmissible_iff hi v σ₁).1 h₁
  obtain ⟨_, S₂, hS₂, hEq₂⟩ := (isGammaAdmissible_iff hi v σ₂).1 h₂
  refine (isGammaAdmissible_iff hi v (σ₁ ⊓ σ₂)).2 ⟨fun p hp ↦ hσ₁ p hp.1, S₁ ∪ S₂,
    fun q hq ↦ (Finset.mem_union.1 hq).elim (hS₁ q) (hS₂ q), ?_⟩
  ext p; change p ∈ (σ₁ : Set (V × ℝ)) ∧ p ∈ (σ₂ : Set (V × ℝ)) ↔ _
  rw [hEq₁, hEq₂]; simp only [Set.mem_ofPred_eq, Finset.mem_union]
  exact ⟨fun ⟨⟨hp2, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hp2, fun q hq ↦ hq.elim (h1 q) (h2 q)⟩,
    fun ⟨hp2, h⟩ ↦ ⟨⟨hp2, fun q hq ↦ h q (Or.inl hq)⟩, ⟨hp2, fun q hq ↦ h q (Or.inr hq)⟩⟩⟩

/-- The `Γ`-admissible affine toric `K°`-algebra
`K[M]^σ = { ∑ α_m χ^m ∈ K[M] | ∀ m ∈ supp(f), ∀ (u, r) ∈ σ, ⟨m, u⟩ + addVal v (α_m) * r ≥ 0 }`. -/
noncomputable def gammaAdmissibleAlgebra (hi : IsIntegralLattice i)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    Subalgebra (valSubring v hv) (AddMonoidAlgebra K (N →+ ℤ)) where
  carrier :=
    {f : AddMonoidAlgebra K (N →+ ℤ) |
      ∀ m ∈ f.coeff.support, ∀ p ∈ σ, 0 ≤ hi.realCharacter m p.1 + addVal v (f.coeff m) * p.2}
  mul_mem' {f g} hf hg m hm p hp := by
    classical
    have hcoeff : (f * g).coeff m ≠ 0 := Finsupp.mem_support_iff.1 hm
    rw [coeff_mul_eq_sum] at hcoeff
    obtain ⟨ab, hab, hprod_ne, hle⟩ := nonarchimedean_finset_sum_le_exists hv
      ((f.coeff.support ×ˢ g.coeff.support).filter (fun ab ↦ ab.1 + ab.2 = m))
      (fun x ↦ f.coeff x.1 * g.coeff x.2) hcoeff
    have ha_ne := left_ne_zero_of_mul hprod_ne
    have hb_ne := right_ne_zero_of_mul hprod_ne
    have hfa := hf ab.1 (Finsupp.mem_support_iff.2 ha_ne) p hp
    have hgb := hg ab.2 (Finsupp.mem_support_iff.2 hb_ne) p hp
    have hval_le : addVal v (f.coeff ab.1 * g.coeff ab.2) ≤ addVal v ((f * g).coeff m) := by
      rw [addVal_le_addVal_iff v hprod_ne (Finsupp.mem_support_iff.1 hm), coeff_mul_eq_sum]
      exact hle
    have hchar : hi.realCharacter m p.1 =
        hi.realCharacter ab.1 p.1 + hi.realCharacter ab.2 p.1 := by
      rw [← (Finset.mem_filter.1 hab).2, map_add, LinearMap.add_apply]
    have hmul_val := addVal_mul v ha_ne hb_ne; have hr := hσ p hp; nlinarith
  one_mem' m hm p _ := by
    have hm0 : m = 0 := by simpa using AddMonoidAlgebra.support_coeff_one_subset hm
    subst hm0
    have h1 : (1 : AddMonoidAlgebra K (N →+ ℤ)).coeff 0 = 1 := by simp
    rw [h1, map_zero, LinearMap.zero_apply, addVal_one, zero_mul, add_zero]
  add_mem' {f g} hf hg m hm p hp := by
    have hsum_ne : f.coeff m + g.coeff m ≠ 0 := by simpa using Finsupp.mem_support_iff.1 hm
    by_cases hfm : f.coeff m = 0
    · simpa [hfm] using hg m (Finsupp.mem_support_iff.2 (by simpa [hfm] using hsum_ne)) p hp
    · by_cases hgm : g.coeff m = 0
      · simpa [hgm] using hf m (Finsupp.mem_support_iff.2 hfm) p hp
      · have hfa := hf m (Finsupp.mem_support_iff.2 hfm) p hp
        have hgb := hg m (Finsupp.mem_support_iff.2 hgm) p hp
        have hmin := min_addVal_le_addVal_add hv hfm hgm hsum_ne
        have hr := hσ p hp
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rcases min_cases (addVal v (f.coeff m)) (addVal v (g.coeff m)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          (rw [heq] at hmin; nlinarith)
  zero_mem' m hm := by simp at hm
  algebraMap_mem' r m hm p hp := by
    change m ∈ (AddMonoidAlgebra.single (0 : N →+ ℤ) (r : K)).coeff.support at hm
    have hm0 : m = 0 := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    subst hm0
    have hr_ne : (r : K) ≠ 0 := by simpa using Finsupp.mem_support_iff.1 hm
    change 0 ≤ hi.realCharacter 0 p.1 +
      addVal v ((AddMonoidAlgebra.single (0 : N →+ ℤ) (r : K)).coeff 0) * p.2
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_zero, LinearMap.zero_apply,
      zero_add]
    exact mul_nonneg ((addVal_nonneg_iff v hr_ne).2 r.2) (hσ p hp)

/-- Definitional carrier characterization of `gammaAdmissibleAlgebra`. -/
theorem gammaAdmissibleAlgebra_def (hi : IsIntegralLattice i)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    (gammaAdmissibleAlgebra hi v hv σ hσ : Set (AddMonoidAlgebra K (N →+ ℤ))) =
      {f : AddMonoidAlgebra K (N →+ ℤ) |
        ∀ m ∈ f.coeff.support, ∀ p ∈ σ,
          0 ≤ hi.realCharacter m p.1 + addVal v (f.coeff m) * p.2} := (rfl)

@[simp, grind =] theorem mem_gammaAdmissibleAlgebra_iff {hi : IsIntegralLattice i}
    {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
    {σ : PointedCone ℝ (V × ℝ)} {hσ : ∀ p ∈ σ, 0 ≤ p.2} {f : AddMonoidAlgebra K (N →+ ℤ)} :
    f ∈ gammaAdmissibleAlgebra hi v hv σ hσ ↔
      ∀ m ∈ f.coeff.support, ∀ p ∈ σ,
        0 ≤ hi.realCharacter m p.1 + addVal v (f.coeff m) * p.2 := Iff.rfl

/-- A nonzero monomial `α χ^m` belongs to `K[M]^σ` iff `⟨m, u⟩ + addVal v α * r ≥ 0` on `σ`. -/
theorem single_mem_gammaAdmissibleAlgebra_iff {hi : IsIntegralLattice i}
    {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
    {σ : PointedCone ℝ (V × ℝ)} {hσ : ∀ p ∈ σ, 0 ≤ p.2}
    {m : N →+ ℤ} {α : K} (hα : α ≠ 0) :
    AddMonoidAlgebra.single m α ∈ gammaAdmissibleAlgebra hi v hv σ hσ ↔
      ∀ p ∈ σ, 0 ≤ hi.realCharacter m p.1 + addVal v α * p.2 := by
  rw [mem_gammaAdmissibleAlgebra_iff]
  refine ⟨fun h p hp ↦ by simpa using h m (by simp [hα]) p hp, fun h m' hm' p hp ↦ ?_⟩
  have hm_eq : m' = m := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
  subst hm_eq; simpa using h p hp

/-- Every monomial term of an element `f ∈ K[M]^σ` also belongs to `K[M]^σ`. -/
theorem single_coeff_mem_gammaAdmissibleAlgebra {hi : IsIntegralLattice i}
    {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
    {σ : PointedCone ℝ (V × ℝ)} {hσ : ∀ p ∈ σ, 0 ≤ p.2}
    {f : AddMonoidAlgebra K (N →+ ℤ)} (hf : f ∈ gammaAdmissibleAlgebra hi v hv σ hσ)
    (m : N →+ ℤ) :
    AddMonoidAlgebra.single m (f.coeff m) ∈ gammaAdmissibleAlgebra hi v hv σ hσ := by
  by_cases h0 : f.coeff m = 0
  · rw [h0, AddMonoidAlgebra.single_zero]; exact zero_mem _
  · exact (single_mem_gammaAdmissibleAlgebra_iff h0).2 (hf m (Finsupp.mem_support_iff.2 h0))

end GammaAdmissible

/-! ### Functoriality and Base Change of Valuation-Ring Affine Toric Algebras -/

section ValModelMaps

variable {N N₁ N₂ N₃ V V₁ V₂ V₃ K : Type*}
  [AddCommGroup N] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module ℝ V] [Module ℝ V₁] [Module ℝ V₂] [Module ℝ V₃]
  {i : N →+ V} {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} {i₃ : N₃ →+ V₃} [Field K]
  (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

/-- Contravariant `K°`-algebra pullback `K[M₂]^{σ₂} → K[M₁]^{σ₁}` induced by a compatible
lattice homomorphism `f : N₁ →+ N₂` whose real extension `g × id` maps `σ₁` into `σ₂`. -/
noncomputable def gammaAdmissibleMap (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂) (hfg : ∀ n, g (i₁ n) = i₂ (f n))
    {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂) :
    gammaAdmissibleAlgebra hi₂ v hv σ₂ hσ₂ →ₐ[valSubring v hv]
      gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁ :=
  ((AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f)).comp
    (gammaAdmissibleAlgebra hi₂ v hv σ₂ hσ₂).val).codRestrict
      (gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁) fun x ↦ by
    classical
    intro m₁ hm₁ p hp
    let F := (AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f)).comp
      (gammaAdmissibleAlgebra hi₂ v hv σ₂ hσ₂).val
    have hmap : (F x).coeff m₁ =
        ∑ m₂ ∈ x.1.coeff.support.filter (fun m₂ ↦ m₂.comp f = m₁), x.1.coeff m₂ := by
      change (Finsupp.mapDomain (AddMonoidHom.compHom' f) x.1.coeff) m₁ = _
      rw [coeff_mapDomain_eq_sum]; rfl
    have hcoeff_ne : (F x).coeff m₁ ≠ 0 := Finsupp.mem_support_iff.1 hm₁
    rw [hmap] at hcoeff_ne
    obtain ⟨m₂, hm₂_filt, hx_ne, hle⟩ := nonarchimedean_finset_sum_le_exists hv
      (x.1.coeff.support.filter (fun m₂ ↦ m₂.comp f = m₁)) (fun m₂ ↦ x.1.coeff m₂) hcoeff_ne
    have hbase := x.2 m₂ (Finset.mem_filter.1 hm₂_filt).1 (g p.1, p.2) (hστ hp)
    have hchar : hi₁.realCharacter m₁ p.1 = hi₂.realCharacter m₂ (g p.1) := by
      rw [← (Finset.mem_filter.1 hm₂_filt).2, hi₁.realCharacter_comp hi₂ f g hfg m₂,
        LinearMap.comp_apply]
    have hval_le : addVal v (x.1.coeff m₂) ≤ addVal v ((F x).coeff m₁) := by
      rw [addVal_le_addVal_iff v hx_ne (Finsupp.mem_support_iff.1 hm₁), hmap]; exact hle
    have hr := hσ₁ p hp; nlinarith

@[simp] theorem coe_gammaAdmissibleMap (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂) (hfg : ∀ n, g (i₁ n) = i₂ (f n))
    {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂)
    (x : gammaAdmissibleAlgebra hi₂ v hv σ₂ hσ₂) :
    ((gammaAdmissibleMap v hv hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ x :
        gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁) : AddMonoidAlgebra K (N₁ →+ ℤ)) =
      AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f) x.1 := (rfl)

theorem coe_gammaAdmissibleMap_single (hi₁ : IsIntegralLattice i₁)
    (hi₂ : IsIntegralLattice i₂) (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂) (m : N₂ →+ ℤ) (α : K)
    (hm : AddMonoidAlgebra.single m α ∈ gammaAdmissibleAlgebra hi₂ v hv σ₂ hσ₂) :
    ((gammaAdmissibleMap v hv hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ ⟨AddMonoidAlgebra.single m α, hm⟩ :
        gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁) : AddMonoidAlgebra K (N₁ →+ ℤ)) =
      AddMonoidAlgebra.single (m.comp f) α := by
  rw [coe_gammaAdmissibleMap, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]; rfl

@[simp] theorem gammaAdmissibleMap_id (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    gammaAdmissibleMap v hv hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl) hσ hσ
        (fun _ hp ↦ hp) =
      AlgHom.id (valSubring v hv) (gammaAdmissibleAlgebra hi v hv σ hσ) := by
  apply AlgHom.ext; intro x; apply Subtype.ext
  have hid : AddMonoidHom.compHom' (AddMonoidHom.id N) = AddMonoidHom.id (N →+ ℤ) := by
    ext k n; rfl
  change AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K
    (AddMonoidHom.compHom' (AddMonoidHom.id N)) x.1 = x.1
  rw [hid, AddMonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_apply]

/-- `gammaAdmissibleMap` is contravariantly functorial in compatible lattice cone maps. -/
theorem gammaAdmissibleMap_comp (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (hi₃ : IsIntegralLattice i₃) (f : N₁ →+ N₂) (f' : N₂ →+ N₃)
    (g : V₁ →ₗ[ℝ] V₂) (g' : V₂ →ₗ[ℝ] V₃)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) (hf'g' : ∀ n, g' (i₂ n) = i₃ (f' n))
    {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)} {σ₃ : PointedCone ℝ (V₃ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2) (hσ₃ : ∀ p ∈ σ₃, 0 ≤ p.2)
    (h₁₂ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂)
    (h₂₃ : Set.MapsTo (fun p : V₂ × ℝ ↦ (g' p.1, p.2)) σ₂ σ₃) :
    (gammaAdmissibleMap v hv hi₁ hi₂ f g hfg hσ₁ hσ₂ h₁₂).comp
        (gammaAdmissibleMap v hv hi₂ hi₃ f' g' hf'g' hσ₂ hσ₃ h₂₃) =
      gammaAdmissibleMap v hv hi₁ hi₃ (f'.comp f) (g'.comp g)
        (fun n ↦ by simp [hfg, hf'g']) hσ₁ hσ₃ (fun p hp ↦ h₂₃ (h₁₂ hp)) := by
  apply AlgHom.ext; intro x; apply Subtype.ext
  have hcomp : (AddMonoidHom.compHom' (f'.comp f) : (N₃ →+ ℤ) →+ (N₁ →+ ℤ)) =
      (AddMonoidHom.compHom' f).comp (AddMonoidHom.compHom' f') := by ext m n; rfl
  change AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f)
      (AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f') x.1) =
    AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' (f'.comp f)) x.1
  rw [hcomp, AddMonoidAlgebra.mapDomainAlgHom_comp (R := valSubring v hv) (A := K),
    AlgHom.comp_apply]

end ValModelMaps

section ValModelBaseChange

variable {N N₁ N₂ V V₁ V₂ K' K : Type*}
  [AddCommGroup N] [AddCommGroup N₁] [AddCommGroup N₂]
  [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂]
  [Module ℝ V] [Module ℝ V₁] [Module ℝ V₂]
  {i : N →+ V} {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} [Field K'] [Field K]
  {v' : AbsoluteValue K' ℝ} {v : AbsoluteValue K ℝ}
  (hv' : IsNonarchimedean v') (hv : IsNonarchimedean v)
  (ι : K' →+* K) (hiso : ∀ x, v (ι x) = v' x)

/-- Ring homomorphism `K'[M]^σ →+* K[M]^σ` induced by an isometric field homomorphism
`ι : K' →+* K`. -/
noncomputable def gammaAdmissibleLift (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    gammaAdmissibleAlgebra hi v' hv' σ hσ →+* gammaAdmissibleAlgebra hi v hv σ hσ where
  toFun f :=
    ⟨AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι f.1, fun m hm p hp ↦ by
      have hne : ι (f.1.coeff m) ≠ 0 := by simpa [Finsupp.mem_support_iff] using hm
      have hfne : f.1.coeff m ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
      have hval : addVal v (ι (f.1.coeff m)) = addVal v' (f.1.coeff m) := by
        rw [addVal_def, addVal_def, hiso]
      simpa [hval] using f.2 m (Finsupp.mem_support_iff.2 hfne) p hp⟩
  map_one' := Subtype.ext (map_one (AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι))
  map_mul' _ _ := Subtype.ext (map_mul (AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι) _ _)
  map_zero' := Subtype.ext (map_zero (AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι))
  map_add' _ _ := Subtype.ext (map_add (AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι) _ _)

@[simp] theorem coe_gammaAdmissibleLift (hi : IsIntegralLattice i) (σ : PointedCone ℝ (V × ℝ))
    (hσ : ∀ p ∈ σ, 0 ≤ p.2) (f : gammaAdmissibleAlgebra hi v' hv' σ hσ) :
    ((gammaAdmissibleLift hv' hv ι hiso hi σ hσ f :
        gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)) =
      AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι f.1 := (rfl)

variable [Algebra (valSubring v' hv') (valSubring v hv)]
  (hAlg : ∀ x : valSubring v' hv',
    ((algebraMap (valSubring v' hv') (valSubring v hv) x : valSubring v hv) : K) = ι x)

/-- Canonical `K°`-algebra homomorphism `K° ⊗_{K'°} K'[M]^σ → K[M]^σ` comparing the base change
of a valuation-ring affine toric algebra with the target valuation-ring affine toric algebra. -/
noncomputable def gammaAdmissibleBaseChangeHom (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    (valSubring v hv ⊗[valSubring v' hv'] gammaAdmissibleAlgebra hi v' hv' σ hσ) →ₐ[valSubring v hv]
      gammaAdmissibleAlgebra hi v hv σ hσ := by
  let _ : Algebra (valSubring v' hv') (gammaAdmissibleAlgebra hi v hv σ hσ) :=
    Algebra.compHom (gammaAdmissibleAlgebra hi v hv σ hσ)
      (algebraMap (valSubring v' hv') (valSubring v hv))
  have _ : IsScalarTower (valSubring v' hv') (valSubring v hv)
      (gammaAdmissibleAlgebra hi v hv σ hσ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let liftAlg : gammaAdmissibleAlgebra hi v' hv' σ hσ →ₐ[valSubring v' hv']
      gammaAdmissibleAlgebra hi v hv σ hσ :=
    { __ := gammaAdmissibleLift hv' hv ι hiso hi σ hσ
      commutes' := fun r ↦ by
        apply Subtype.ext; ext m
        change (AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι
          (AddMonoidAlgebra.single (0 : N →+ ℤ) (r : K'))).coeff m =
          (AddMonoidAlgebra.single (0 : N →+ ℤ)
            ((algebraMap (valSubring v' hv') (valSubring v hv) r : valSubring v hv) : K)).coeff m
        rw [hAlg r, AddMonoidAlgebra.mapRingHom_single] }
  exact Algebra.TensorProduct.lift
    (Algebra.ofId (valSubring v hv) (gammaAdmissibleAlgebra hi v hv σ hσ))
    liftAlg (fun _ _ ↦ Commute.all _ _)

@[simp] theorem gammaAdmissibleBaseChangeHom_tmul (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2)
    (a : valSubring v hv) (f : gammaAdmissibleAlgebra hi v' hv' σ hσ) :
    ((gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ (a ⊗ₜ[valSubring v' hv'] f) :
        gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)) =
      (a : K) • AddMonoidAlgebra.mapRingHom (N →+ ℤ) ι f.1 := by
  change ((algebraMap (valSubring v hv) (gammaAdmissibleAlgebra hi v hv σ hσ) a *
    gammaAdmissibleLift hv' hv ι hiso hi σ hσ f :
      gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)) = _
  rw [Subalgebra.coe_mul, coe_gammaAdmissibleLift]
  change algebraMap (valSubring v hv) (AddMonoidAlgebra K (N →+ ℤ)) a * _ = _
  rw [← Algebra.smul_def]; rfl

theorem gammaAdmissibleBaseChangeHom_one_tmul_single (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) (m : N →+ ℤ) (α : K')
    (hm : AddMonoidAlgebra.single m α ∈ gammaAdmissibleAlgebra hi v' hv' σ hσ) :
    ((gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ
        (1 ⊗ₜ[valSubring v' hv'] ⟨AddMonoidAlgebra.single m α, hm⟩) :
        gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)) =
      AddMonoidAlgebra.single m (ι α) := by
  rw [gammaAdmissibleBaseChangeHom_tmul, OneMemClass.coe_one, one_smul,
    AddMonoidAlgebra.mapRingHom_single]

private theorem exists_fin_sum_tmul {R A B : Type*} [CommSemiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Module R A] [Module R B] (x : A ⊗[R] B) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B), x = ∑ j : Fin n, a j ⊗ₜ[R] b j := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
  | add x y hx hy =>
    obtain ⟨n₁, a₁, b₁, rfl⟩ := hx; obtain ⟨n₂, a₂, b₂, rfl⟩ := hy
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_left, Fin.append_right]

private theorem gammaAdmissibleBaseChangeHom_sum_coeff (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) {n : ℕ}
    (a : Fin n → valSubring v hv) (b : Fin n → gammaAdmissibleAlgebra hi v' hv' σ hσ)
    (m : N →+ ℤ) :
    ((gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ
        (∑ j : Fin n, a j ⊗ₜ[valSubring v' hv'] b j) :
          gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)).coeff m =
      ∑ j : Fin n, (a j : K) * ι ((b j).1.coeff m) := by
  rw [map_sum]; change ((gammaAdmissibleAlgebra hi v hv σ hσ).val _).coeff m = _
  rw [map_sum, AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ
    (a j ⊗ₜ[valSubring v' hv'] b j) : gammaAdmissibleAlgebra hi v hv σ hσ) :
      AddMonoidAlgebra K (N →+ ℤ)).coeff m = _
  rw [gammaAdmissibleBaseChangeHom_tmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, AddMonoidAlgebra.coeff_mapRingHom]

/-- The canonical valuation-ring base-change homomorphism
`K° ⊗_{K'°} K'[M]^σ → K[M]^σ` is injective. -/
theorem gammaAdmissibleBaseChangeHom_injective (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    Function.Injective (gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ) := by
  classical
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨n, a, b, rfl⟩ := exists_fin_sum_tmul x
  let F : Finset (N →+ ℤ) := Finset.univ.biUnion (fun j : Fin n ↦ (b j).1.coeff.support)
  let term : (N →+ ℤ) → Fin n → gammaAdmissibleAlgebra hi v' hv' σ hσ := fun m j ↦
    ⟨AddMonoidAlgebra.single m ((b j).1.coeff m), single_coeff_mem_gammaAdmissibleAlgebra (b j).2 m⟩
  have hb_eq : ∀ j : Fin n, b j = ∑ m ∈ F, term m j := fun j ↦ by
    apply Subtype.ext
    change (b j).1 = (gammaAdmissibleAlgebra hi v' hv' σ hσ).val (∑ m ∈ F, term m j)
    rw [map_sum]; ext m; rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    simp only [term, Subalgebra.coe_val, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.2 hne⟩)
  rw [(Finset.sum_congr rfl fun j _ ↦ by rw [hb_eq j, TensorProduct.tmul_sum]).trans
    Finset.sum_comm]
  apply Finset.sum_eq_zero; intro m _
  by_cases hall : ∀ j : Fin n, (b j).1.coeff m = 0
  · exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(Subtype.ext (by simp [term, hall j]) : term m j = 0), TensorProduct.tmul_zero]
  · push Not at hall; obtain ⟨j₁, hj₁⟩ := hall
    obtain ⟨j₀, _, hmax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
      (fun j ↦ v' ((b j).1.coeff m)) ⟨j₁, Finset.mem_univ j₁⟩
    have hj₀ : (b j₀).1.coeff m ≠ 0 := fun h0 ↦
      (v'.pos hj₁).not_ge (by simpa [h0] using hmax j₁ (Finset.mem_univ j₁))
    let c : Fin n → valSubring v' hv' := fun j ↦
      ⟨(b j).1.coeff m / (b j₀).1.coeff m, by
        rw [mem_valSubring_iff, map_div₀]
        exact (div_le_one (v'.pos hj₀)).2 (hmax j (Finset.mem_univ j))⟩
    have hterm_smul : ∀ j : Fin n, term m j = c j • term m j₀ := fun j ↦ by
      apply Subtype.ext; ext m'
      change (AddMonoidAlgebra.single m ((b j).1.coeff m)).coeff m' =
        ((c j : K') • AddMonoidAlgebra.single m ((b j₀).1.coeff m)).coeff m'
      simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply, mul_ite, mul_zero]
      split_ifs
      · exact (div_mul_cancel₀ _ hj₀).symm
      · rfl
    have hsum_eq : ∑ j : Fin n, a j ⊗ₜ[valSubring v' hv'] term m j =
        (∑ j : Fin n, a j * algebraMap (valSubring v' hv') (valSubring v hv) (c j)) ⊗ₜ
          term m j₀ := by
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hterm_smul j, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    have hcoeff_sum : (∑ j : Fin n, (a j : K) * ι ((b j).1.coeff m)) = 0 := by
      rw [← gammaAdmissibleBaseChangeHom_sum_coeff hv' hv ι hiso hAlg hi σ hσ a b m, hx]; simp
    have hsum_K : (∑ j : Fin n, (a j : K) * ι (c j : K')) * ι ((b j₀).1.coeff m) = 0 := by
      rw [Finset.sum_mul, ← hcoeff_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, ← map_mul]; congr 2; exact div_mul_cancel₀ _ hj₀
    have hfactor : ∑ j : Fin n, (a j : K) * ι (c j : K') = 0 :=
      (mul_eq_zero.1 hsum_K).resolve_right ((map_ne_zero ι).2 hj₀)
    have hsum_val :
        ∑ j : Fin n, a j * algebraMap (valSubring v' hv') (valSubring v hv) (c j) = 0 := by
      apply Subtype.ext; change (valSubring v hv).subtype _ = (0 : K)
      rw [map_sum, ← hfactor]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul]; exact congrArg ((a j : K) * ·) (hAlg (c j))
    rw [hsum_eq, hsum_val, TensorProduct.zero_tmul]

/-- Functoriality of valuation-ring base change under compatible lattice homomorphisms. -/
theorem gammaAdmissibleBaseChangeHom_comp_map (hi₁ : IsIntegralLattice i₁)
    (hi₂ : IsIntegralLattice i₂) (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂) :
    (gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi₁ σ₁ hσ₁).comp
        (Algebra.TensorProduct.map (AlgHom.id (valSubring v hv) _)
          (gammaAdmissibleMap v' hv' hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ)) =
      (gammaAdmissibleMap v hv hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ).comp
        (gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi₂ σ₂ hσ₂) := by
  let _ : Algebra (valSubring v' hv') (gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁) :=
    Algebra.compHom (gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁)
      (algebraMap (valSubring v' hv') (valSubring v hv))
  have _ : IsScalarTower (valSubring v' hv') (valSubring v hv)
      (gammaAdmissibleAlgebra hi₁ v hv σ₁ hσ₁) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply Algebra.TensorProduct.ext'; intro a x; apply Subtype.ext
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    coe_gammaAdmissibleMap, gammaAdmissibleBaseChangeHom_tmul]
  have hcomm : AddMonoidAlgebra.mapRingHom (N₁ →+ ℤ) ι
      (AddMonoidAlgebra.mapDomainAlgHom (valSubring v' hv') K' (AddMonoidHom.compHom' f) x.1) =
      AddMonoidAlgebra.mapDomainAlgHom (valSubring v hv) K (AddMonoidHom.compHom' f)
        (AddMonoidAlgebra.mapRingHom (N₂ →+ ℤ) ι x.1) := by
    induction x.1 using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | single m r =>
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapRingHom_single,
        AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomain_single]
  rw [hcomm]; ext m'; simp [AddMonoidAlgebra.mapDomainAlgHom_apply]

/-- A local toric divisor equation `a χ^m` (`a ∈ K'ˣ`) pulls back under `1 ⊗ ·` to `(ι a) χ^m`
with the identical piecewise-affine evaluation on `V × ℝ`. -/
theorem gammaAdmissibleBaseChangeHom_divisor_equation (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) (a : K'ˣ) (m : N →+ ℤ)
    (hm : AddMonoidAlgebra.single m (a : K') ∈ gammaAdmissibleAlgebra hi v' hv' σ hσ) :
    ((gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ
        (1 ⊗ₜ[valSubring v' hv'] ⟨AddMonoidAlgebra.single m (a : K'), hm⟩) :
        gammaAdmissibleAlgebra hi v hv σ hσ) : AddMonoidAlgebra K (N →+ ℤ)) =
      AddMonoidAlgebra.single m (ι a) ∧
    ∀ p : V × ℝ, hi.realCharacter m p.1 + addVal v (ι a) * p.2 =
      hi.realCharacter m p.1 + addVal v' (a : K') * p.2 :=
  ⟨gammaAdmissibleBaseChangeHom_one_tmul_single hv' hv ι hiso hAlg hi σ hσ m a hm,
    fun _ ↦ by rw [addVal_def, addVal_def, hiso]⟩

end ValModelBaseChange

section ValModelSpec

variable {V V₁ V₂ : Type*} [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂]
  [Module ℝ V] [Module ℝ V₁] [Module ℝ V₂]
  {N N₁ N₂ : Type u} [AddCommGroup N] [AddCommGroup N₁] [AddCommGroup N₂]
  {i : N →+ V} {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} {K' K : Type u} [Field K'] [Field K]

/-- The affine toric scheme `Spec (K[M]^σ)` over `Spec K°`. -/
noncomputable abbrev gammaAdmissibleSpec (hi : IsIntegralLattice i) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) : Scheme.{u} :=
  Spec (.of (gammaAdmissibleAlgebra hi v hv σ hσ))

/-- Scheme morphism `Spec (K[M₁]^{σ₁}) ⟶ Spec (K[M₂]^{σ₂})` induced by a compatible map of
lattices and cones. -/
noncomputable def gammaAdmissibleSpecMap (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂) :
    gammaAdmissibleSpec hi₁ v hv σ₁ hσ₁ ⟶ gammaAdmissibleSpec hi₂ v hv σ₂ hσ₂ :=
  Spec.map (CommRingCat.ofHom (gammaAdmissibleMap v hv hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ).toRingHom)

variable {v' : AbsoluteValue K' ℝ} {v : AbsoluteValue K ℝ}
  (hv' : IsNonarchimedean v') (hv : IsNonarchimedean v)
  (ι : K' →+* K) (hiso : ∀ x, v (ι x) = v' x)
  [Algebra (valSubring v' hv') (valSubring v hv)]
  (hAlg : ∀ x : valSubring v' hv',
    ((algebraMap (valSubring v' hv') (valSubring v hv) x : valSubring v hv) : K) = ι x)

/-- Contravariant scheme morphism `Spec (K[M]^σ) ⟶ Spec (K° ⊗_{K'°} K'[M]^σ)` induced by
`gammaAdmissibleBaseChangeHom`. -/
noncomputable def gammaAdmissibleBaseChangeSpecMap (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ (V × ℝ)) (hσ : ∀ p ∈ σ, 0 ≤ p.2) :
    gammaAdmissibleSpec hi v hv σ hσ ⟶
      Spec (.of (valSubring v hv ⊗[valSubring v' hv'] gammaAdmissibleAlgebra hi v' hv' σ hσ)) :=
  Spec.map (CommRingCat.ofHom
    (gammaAdmissibleBaseChangeHom hv' hv ι hiso hAlg hi σ hσ).toRingHom)

/-- Commutativity of the contravariant `Spec` base-change square for a compatible map of lattices
and cones. -/
theorem gammaAdmissibleSpecMap_comp_baseChangeSpecMap (hi₁ : IsIntegralLattice i₁)
    (hi₂ : IsIntegralLattice i₂) (f : N₁ →+ N₂) (g : V₁ →ₗ[ℝ] V₂)
    (hfg : ∀ n, g (i₁ n) = i₂ (f n)) {σ₁ : PointedCone ℝ (V₁ × ℝ)} {σ₂ : PointedCone ℝ (V₂ × ℝ)}
    (hσ₁ : ∀ p ∈ σ₁, 0 ≤ p.2) (hσ₂ : ∀ p ∈ σ₂, 0 ≤ p.2)
    (hστ : Set.MapsTo (fun p : V₁ × ℝ ↦ (g p.1, p.2)) σ₁ σ₂) :
    gammaAdmissibleSpecMap hi₁ hi₂ v hv f g hfg hσ₁ hσ₂ hστ ≫
        gammaAdmissibleBaseChangeSpecMap hv' hv ι hiso hAlg hi₂ σ₂ hσ₂ =
      gammaAdmissibleBaseChangeSpecMap hv' hv ι hiso hAlg hi₁ σ₁ hσ₁ ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id (valSubring v hv) _)
            (gammaAdmissibleMap v' hv' hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ)).toRingHom) := by
  rw [gammaAdmissibleSpecMap, gammaAdmissibleBaseChangeSpecMap, gammaAdmissibleBaseChangeSpecMap,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact congrArg AlgHom.toRingHom
    (gammaAdmissibleBaseChangeHom_comp_map hv' hv ι hiso hAlg hi₁ hi₂ f g hfg hσ₁ hσ₂ hστ).symm

end ValModelSpec

/-! ### Inclusion-Refinement Equivalence -/

section InclusionRefinement

variable {N V K : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} [Field K]
  {hi : IsIntegralLattice i} {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}

/-- Enlarging a cone shrinks its valuation-ring toric algebra. -/
theorem gammaAdmissibleAlgebra_anti {σ σ' : PointedCone ℝ (V × ℝ)}
    {hσ : ∀ p ∈ σ, 0 ≤ p.2} {hσ' : ∀ p ∈ σ', 0 ≤ p.2} (h : σ ≤ σ') :
    gammaAdmissibleAlgebra hi v hv σ' hσ' ≤ gammaAdmissibleAlgebra hi v hv σ hσ :=
  fun _ hf m hm p hp ↦ hf m hm p (h hp)

/-- **Cone inclusion vs. algebra inclusion for `Γ`-admissible cones**: for two `Γ`-admissible cones
`σ, σ' ⊆ V × ℝ_{\ge 0}`, one has `K[M]^{σ'} ≤ K[M]^σ` inside `K[M]` if and only if `σ ≤ σ'`. -/
theorem gammaAdmissibleAlgebra_le_iff {σ σ' : PointedCone ℝ (V × ℝ)}
    (hΓ : IsGammaAdmissible hi v σ) (hΓ' : IsGammaAdmissible hi v σ') :
    gammaAdmissibleAlgebra hi v hv σ' hΓ'.snd_nonneg ≤
      gammaAdmissibleAlgebra hi v hv σ hΓ.snd_nonneg ↔ σ ≤ σ' := by
  refine ⟨fun hsub p hp ↦ ?_, gammaAdmissibleAlgebra_anti⟩
  obtain ⟨_, S', hS', hEq'⟩ := (isGammaAdmissible_iff hi v σ').1 hΓ'
  change p ∈ (σ' : Set (V × ℝ)); rw [hEq']
  refine ⟨hΓ.snd_nonneg p hp, fun q hq ↦ ?_⟩
  obtain ⟨α, hα, hγ⟩ := hS' q hq
  have hmem' :
      AddMonoidAlgebra.single q.1 α ∈ gammaAdmissibleAlgebra hi v hv σ' hΓ'.snd_nonneg := by
    rw [single_mem_gammaAdmissibleAlgebra_iff hα]
    intro x hx; have hx' : x ∈ (σ' : Set (V × ℝ)) := hx; rw [hEq'] at hx'
    simpa [hγ] using hx'.2 q hq
  have hmem := hsub hmem'
  rw [single_mem_gammaAdmissibleAlgebra_iff hα] at hmem
  simpa [hγ] using hmem p hp

/-- Two `Γ`-admissible cones have the same valuation-ring toric algebra iff they are equal. -/
theorem gammaAdmissibleAlgebra_eq_iff {σ σ' : PointedCone ℝ (V × ℝ)}
    (hΓ : IsGammaAdmissible hi v σ) (hΓ' : IsGammaAdmissible hi v σ') :
    gammaAdmissibleAlgebra hi v hv σ hΓ.snd_nonneg =
      gammaAdmissibleAlgebra hi v hv σ' hΓ'.snd_nonneg ↔ σ = σ' := by
  rw [le_antisymm_iff, le_antisymm_iff, gammaAdmissibleAlgebra_le_iff hΓ' hΓ,
    gammaAdmissibleAlgebra_le_iff hΓ hΓ', and_comm]

/-- **Refinement criterion for collections of `Γ`-admissible cones**: `Φ₂` refines `Φ₁` iff every
chart algebra of `Φ₂` contains some chart algebra of `Φ₁` inside `K[M]`. -/
theorem refines_iff_forall_exists_gammaAdmissibleAlgebra_le {Φ₁ Φ₂ : Set (PointedCone ℝ (V × ℝ))}
    (hΦ₁ : ∀ σ ∈ Φ₁, IsGammaAdmissible hi v σ) (hΦ₂ : ∀ σ' ∈ Φ₂, IsGammaAdmissible hi v σ') :
    (∀ σ' ∈ Φ₂, ∃ σ ∈ Φ₁, σ' ≤ σ) ↔
      (∀ σ' (hσ' : σ' ∈ Φ₂), ∃ σ, ∃ hσ : σ ∈ Φ₁,
        gammaAdmissibleAlgebra hi v hv σ (hΦ₁ σ hσ).snd_nonneg ≤
          gammaAdmissibleAlgebra hi v hv σ' (hΦ₂ σ' hσ').snd_nonneg) :=
  ⟨fun h σ' hσ' ↦ let ⟨σ, hσ, hle⟩ := h σ' hσ'
      ⟨σ, hσ, (gammaAdmissibleAlgebra_le_iff (hΦ₂ σ' hσ') (hΦ₁ σ hσ)).2 hle⟩,
    fun h σ' hσ' ↦ let ⟨σ, hσ, hle⟩ := h σ' hσ'
      ⟨σ, hσ, (gammaAdmissibleAlgebra_le_iff (hΦ₂ σ' hσ') (hΦ₁ σ hσ)).1 hle⟩⟩

end InclusionRefinement

/-! ### Non-Archimedean Toric Gauss Seminorm Domination -/

section ToricGaussSeminorm

variable {K M : Type*}

/-- The toric Gauss seminorm on `AddMonoidAlgebra K M` attached to `v : AbsoluteValue K ℝ` and
a monomial weight function `w : M → ℝ`: `f ↦ max_{m ∈ supp(f)} v (f.coeff m) * w m`. -/
noncomputable def toricGaussSeminorm [Semiring K] (v : AbsoluteValue K ℝ) (w : M → ℝ)
    (f : AddMonoidAlgebra K M) : ℝ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.sup' h (fun m ↦ v (f.coeff m) * w m) else 0

/-- Definitional unfolding of `TauCeti.Toric.toricGaussSeminorm`. -/
theorem toricGaussSeminorm_def [Semiring K] (v : AbsoluteValue K ℝ) (w : M → ℝ)
    (f : AddMonoidAlgebra K M) :
    toricGaussSeminorm v w f =
      if h : f.coeff.support.Nonempty then
        f.coeff.support.sup' h (fun m ↦ v (f.coeff m) * w m)
      else 0 := (rfl)

@[simp] theorem toricGaussSeminorm_zero [Semiring K] (v : AbsoluteValue K ℝ) (w : M → ℝ) :
    toricGaussSeminorm v w (0 : AddMonoidAlgebra K M) = 0 := by simp [toricGaussSeminorm_def]

/-- When `w ≥ 0`, `toricGaussSeminorm v w f ≥ 0`. -/
theorem toricGaussSeminorm_nonneg [Semiring K] (v : AbsoluteValue K ℝ) {w : M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (f : AddMonoidAlgebra K M) : 0 ≤ toricGaussSeminorm v w f := by
  rw [toricGaussSeminorm_def]; split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (mul_nonneg (v.nonneg _) (hw m)).trans (Finset.le_sup' (fun k ↦ v (f.coeff k) * w k) hm)
  · exact le_rfl

/-- Every term `v (f.coeff m) * w m` is bounded above by `toricGaussSeminorm v w f`. -/
theorem mul_le_toricGaussSeminorm [Semiring K] (v : AbsoluteValue K ℝ) {w : M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (f : AddMonoidAlgebra K M) (m : M) :
    v (f.coeff m) * w m ≤ toricGaussSeminorm v w f := by
  by_cases hm : m ∈ f.coeff.support
  · rw [toricGaussSeminorm_def, dite_eq_left ⟨m, hm⟩]
    exact Finset.le_sup' (fun k ↦ v (f.coeff k) * w k) hm
  · rw [Finsupp.notMem_support_iff.1 hm, map_zero, zero_mul]
    exact toricGaussSeminorm_nonneg v hw f

/-- Upper-bound characterization for `toricGaussSeminorm v w f`. -/
theorem toricGaussSeminorm_le_iff [Semiring K] (v : AbsoluteValue K ℝ) {w : M → ℝ}
    {f : AddMonoidAlgebra K M} {c : ℝ} (hc : 0 ≤ c) :
    toricGaussSeminorm v w f ≤ c ↔ ∀ m ∈ f.coeff.support, v (f.coeff m) * w m ≤ c := by
  rw [toricGaussSeminorm_def]; split_ifs with h
  · exact ⟨fun hle m hm ↦ (Finset.le_sup' (fun k ↦ v (f.coeff k) * w k) hm).trans hle,
      fun hle ↦ Finset.sup'_le h _ hle⟩
  · exact ⟨fun _ m hm ↦ absurd ⟨m, hm⟩ h, fun _ ↦ hc⟩

@[simp] theorem toricGaussSeminorm_single [Semiring K] (v : AbsoluteValue K ℝ) (w : M → ℝ)
    (m : M) (a : K) : toricGaussSeminorm v w (AddMonoidAlgebra.single m a) = v a * w m := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (AddMonoidAlgebra.single m a).coeff.support = {m} := by
      simp [Finsupp.support_single, ha]
    have hne : (AddMonoidAlgebra.single m a).coeff.support.Nonempty := by
      rw [hsupp]; exact Finset.singleton_nonempty m
    rw [toricGaussSeminorm_def, dite_eq_left hne]
    refine le_antisymm (Finset.sup'_le hne _ fun k hk ↦ ?_) ?_
    · rw [hsupp, Finset.mem_singleton] at hk; subst hk; simp
    · exact (by simp : v a * w m = v ((AddMonoidAlgebra.single m a).coeff m) * w m).le.trans
        (Finset.le_sup' (fun k ↦ v ((AddMonoidAlgebra.single m a).coeff k) * w k)
          (by rw [hsupp]; exact Finset.mem_singleton_self m))

/-- If `w 0 = 1` over a nontrivial semiring, the toric Gauss seminorm of `1` is `1`. -/
theorem toricGaussSeminorm_one [Semiring K] [Nontrivial K] [Zero M]
    (v : AbsoluteValue K ℝ) {w : M → ℝ} (hw0 : w 0 = 1) :
    toricGaussSeminorm v w (1 : AddMonoidAlgebra K M) = 1 := by
  change toricGaussSeminorm v w (AddMonoidAlgebra.single 0 1) = 1
  rw [toricGaussSeminorm_single, v.map_one, hw0, mul_one]

/-- When `v` is non-Archimedean and `w ≥ 0`, `toricGaussSeminorm v w` is non-Archimedean. -/
theorem toricGaussSeminorm_add_le [Semiring K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (f g : AddMonoidAlgebra K M) :
    toricGaussSeminorm v w (f + g) ≤ max (toricGaussSeminorm v w f) (toricGaussSeminorm v w g) := by
  rw [toricGaussSeminorm_le_iff v (le_max_of_le_left (toricGaussSeminorm_nonneg v hw f))]
  intro m _; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h1 := mul_le_mul_of_nonneg_right (hv (f.coeff m) (g.coeff m)) (hw m)
  rw [max_mul_of_nonneg _ _ (hw m)] at h1
  exact h1.trans (max_le_max (mul_le_toricGaussSeminorm v hw f m)
    (mul_le_toricGaussSeminorm v hw g m))

/-- When `v` is non-Archimedean and `w` is submultiplicative and nonnegative,
`toricGaussSeminorm v w` is submultiplicative. -/
theorem toricGaussSeminorm_mul_le [Semiring K] [AddCommMonoid M] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {w : M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hw_add : ∀ m₁ m₂, w (m₁ + m₂) ≤ w m₁ * w m₂) (f g : AddMonoidAlgebra K M) :
    toricGaussSeminorm v w (f * g) ≤ toricGaussSeminorm v w f * toricGaussSeminorm v w g := by
  classical
  rw [toricGaussSeminorm_le_iff v
    (mul_nonneg (toricGaussSeminorm_nonneg v hw f) (toricGaussSeminorm_nonneg v hw g))]
  intro m hm
  have hcoeff : (f * g).coeff m ≠ 0 := Finsupp.mem_support_iff.1 hm
  rw [coeff_mul_eq_sum] at hcoeff
  obtain ⟨ab, hab, _, hvle⟩ := nonarchimedean_finset_sum_le_exists hv
    ((f.coeff.support ×ˢ g.coeff.support).filter (fun ab ↦ ab.1 + ab.2 = m))
    (fun x ↦ f.coeff x.1 * g.coeff x.2) hcoeff
  have hvle' : v ((f * g).coeff m) ≤ v (f.coeff ab.1) * v (g.coeff ab.2) := by
    rw [coeff_mul_eq_sum, ← map_mul]; exact hvle
  calc v ((f * g).coeff m) * w m
      ≤ (v (f.coeff ab.1) * v (g.coeff ab.2)) * (w ab.1 * w ab.2) := by
        refine mul_le_mul hvle' ?_ (hw m) (mul_nonneg (v.nonneg _) (v.nonneg _))
        rw [← (Finset.mem_filter.1 hab).2]; exact hw_add ab.1 ab.2
    _ = (v (f.coeff ab.1) * w ab.1) * (v (g.coeff ab.2) * w ab.2) := by ring
    _ ≤ toricGaussSeminorm v w f * toricGaussSeminorm v w g :=
        mul_le_mul (mul_le_toricGaussSeminorm v hw f ab.1)
          (mul_le_toricGaussSeminorm v hw g ab.2)
          (mul_nonneg (v.nonneg _) (hw ab.2)) (toricGaussSeminorm_nonneg v hw f)

/-- **Toric Gauss seminorm domination**: every non-Archimedean function `q` on
`AddMonoidAlgebra K M` vanishing at `0` and bounded by `v a * w m` on monomials `single m a` is
bounded everywhere by `toricGaussSeminorm v w`. -/
theorem le_toricGaussSeminorm_of_isNonarchimedean [Semiring K]
    (v : AbsoluteValue K ℝ) {w : M → ℝ} (hw : ∀ m, 0 ≤ w m)
    {q : AddMonoidAlgebra K M → ℝ} (hq0 : q 0 = 0) (hq_na : IsNonarchimedean q)
    (hq_single : ∀ m a, q (AddMonoidAlgebra.single m a) ≤ v a * w m)
    (f : AddMonoidAlgebra K M) : q f ≤ toricGaussSeminorm v w f := by
  have hf_sum : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) := by
    classical
    ext m; rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact Finsupp.notMem_support_iff.1 hm
  conv_lhs => rw [hf_sum]
  exact nonarchimedean_finset_sum_le_const hq0 hq_na f.coeff.support
    (fun m ↦ AddMonoidAlgebra.single m (f.coeff m)) (toricGaussSeminorm_nonneg v hw f)
    fun m _ ↦ (hq_single m (f.coeff m)).trans (mul_le_toricGaussSeminorm v hw f m)

/-- **Gauss seminorm domination for `MulRingSeminorm`**: every non-Archimedean multiplicative ring
seminorm `q` on `AddMonoidAlgebra K M` agreeing with `v a * w m` on monomials is dominated by
`toricGaussSeminorm v w`, with equality on every monomial. -/
theorem mulRingSeminorm_le_toricGaussSeminorm [CommRing K] [AddCommMonoid M]
    (v : AbsoluteValue K ℝ) {w : M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (q : MulRingSeminorm (AddMonoidAlgebra K M)) (hq_na : IsNonarchimedean q)
    (hq_single : ∀ m a, q (AddMonoidAlgebra.single m a) = v a * w m) :
    (∀ f, q f ≤ toricGaussSeminorm v w f) ∧
    (∀ m a, q (AddMonoidAlgebra.single m a) =
      toricGaussSeminorm v w (AddMonoidAlgebra.single m a)) :=
  ⟨fun f ↦ le_toricGaussSeminorm_of_isNonarchimedean v hw (map_zero q) hq_na
      (fun m a ↦ (hq_single m a).le) f,
    fun m a ↦ by rw [hq_single, toricGaussSeminorm_single]⟩

/-- Specialization of `mulRingSeminorm_le_toricGaussSeminorm` to any non-Archimedean
`MulRingSeminorm` extending `v` on scalar constants `single 0 a`. -/
theorem mulRingSeminorm_le_toricGaussSeminorm_of_algebraMap [CommRing K] [AddCommMonoid M]
    (v : AbsoluteValue K ℝ) (q : MulRingSeminorm (AddMonoidAlgebra K M))
    (hq_na : IsNonarchimedean q) (hq_const : ∀ a : K, q (AddMonoidAlgebra.single 0 a) = v a) :
    (∀ f, q f ≤ toricGaussSeminorm v (fun m ↦ q (AddMonoidAlgebra.single m 1)) f) ∧
    (∀ m a, q (AddMonoidAlgebra.single m a) =
      toricGaussSeminorm v (fun k ↦ q (AddMonoidAlgebra.single k 1))
        (AddMonoidAlgebra.single m a)) := by
  refine mulRingSeminorm_le_toricGaussSeminorm v (fun m ↦ apply_nonneg q _) q hq_na fun m a ↦ ?_
  have hmul : AddMonoidAlgebra.single m a =
      AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single m 1 := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hmul, map_mul, hq_const]

end ToricGaussSeminorm

/-! ### Nontrivial Witnesses and Strict-Inclusion Counterexample -/

section Witnesses

/-- The canonical 1-dimensional integral lattice `ℤ ↪ ℝ`. -/
theorem intCastLattice : IsIntegralLattice (Int.castAddHom ℝ) :=
  isIntegralLattice_of_basis (Module.Basis.singleton Unit ℤ) (Module.Basis.singleton Unit ℝ)
    fun _ ↦ by simp

private theorem intCastLattice_realCharacter_id (u : ℝ) :
    intCastLattice.realCharacter (AddMonoidHom.id ℤ) u = u := by
  have hEq := (intCastLattice.eq_realCharacter (m := AddMonoidHom.id ℤ) (φ := LinearMap.id)
    (fun _ ↦ rfl)).symm
  rw [hEq, LinearMap.id_apply]

private theorem intCastLattice_realCharacter_neg2 (u : ℝ) :
    intCastLattice.realCharacter (-(2 • AddMonoidHom.id ℤ)) u = -2 * u := by
  rw [map_neg, map_nsmul, LinearMap.neg_apply, LinearMap.smul_apply,
    intCastLattice_realCharacter_id, nsmul_eq_mul]; ring

private noncomputable def expAbsValFun {K : Type*} [Zero K] (w : K → ℤ) (x : K) : ℝ := by
  classical exact if x = 0 then 0 else Real.exp (w x : ℝ)

private theorem expAbsValFun_apply_ne_zero {K : Type*} [Zero K] (w : K → ℤ) {x : K}
    (hx : x ≠ 0) : expAbsValFun w x = Real.exp (w x : ℝ) := by
  classical exact ite_eq_right hx

private theorem expAbsValFun_nonneg {K : Type*} [Zero K] (w : K → ℤ) (x : K) :
    0 ≤ expAbsValFun w x := by
  classical dsimp [expAbsValFun]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private theorem isNonarchimedean_expAbsValFun {K : Type*} [Field K] {w : K → ℤ}
    (hadd : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → w (a + b) ≤ max (w a) (w b)) :
    IsNonarchimedean (expAbsValFun w) := fun x y ↦ by
  classical dsimp [expAbsValFun]
  by_cases hxy : x + y = 0
  · rw [ite_eq_left hxy]; exact le_max_of_le_left (expAbsValFun_nonneg w x)
  · rw [ite_eq_right hxy]
    by_cases hx : x = 0
    · rw [hx, zero_add] at hxy ⊢; exact le_max_of_le_right (by rw [ite_eq_right hxy])
    · by_cases hy : y = 0
      · rw [hy, add_zero] at hxy ⊢; exact le_max_of_le_left (by rw [ite_eq_right hxy])
      · rw [ite_eq_right hx, ite_eq_right hy]
        rcases le_max_iff.1 (hadd hx hy hxy) with h | h
        · exact le_max_of_le_left (Real.exp_le_exp.2 (by exact_mod_cast h))
        · exact le_max_of_le_right (Real.exp_le_exp.2 (by exact_mod_cast h))

private noncomputable def expAbsValOfInt {K : Type*} [Field K] (w : K → ℤ)
    (hmul : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → w (a * b) = w a + w b)
    (hadd : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → w (a + b) ≤ max (w a) (w b)) :
    AbsoluteValue K ℝ where
  toFun := expAbsValFun w
  map_mul' a b := by
    classical dsimp [expAbsValFun]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
          hmul ha hb, Int.cast_add, Real.exp_add]
  nonneg' := expAbsValFun_nonneg w
  eq_zero' x := by
    classical dsimp [expAbsValFun]; split_ifs with h <;> simp [h, (Real.exp_pos _).ne']
  add_le' _ _ :=
    IsNonarchimedean.add_le (expAbsValFun_nonneg w) (isNonarchimedean_expAbsValFun hadd)

private theorem neg_padicValRat_add_le (p : ℕ) [Fact p.Prime] {a b : ℚ} (hab : a + b ≠ 0) :
    -padicValRat p (a + b) ≤ max (-padicValRat p a) (-padicValRat p b) := by
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hab
  rcases le_total (padicValRat p a) (padicValRat p b) with h | h
  · exact le_max_of_le_left (neg_le_neg ((min_eq_left h).symm.trans_le hmin))
  · exact le_max_of_le_right (neg_le_neg ((min_eq_right h).symm.trans_le hmin))

/-- The `e`-normalized `p`-adic absolute value on `ℚ`, `q ↦ exp(-v_p(q))` for `q ≠ 0`,
whose additive valuation is `padicValRat p` with value group `ℤ`. -/
noncomputable def expPadicAbsVal (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ ℝ :=
  expAbsValOfInt (fun q ↦ -padicValRat p q) (fun ha hb ↦ by rw [padicValRat.mul ha hb, neg_add])
    (fun _ _ hab ↦ neg_padicValRat_add_le p hab)

/-- `expPadicAbsVal p` is non-Archimedean. -/
theorem isNonarchimedean_expPadicAbsVal (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (expPadicAbsVal p) :=
  isNonarchimedean_expAbsValFun fun _ _ hab ↦ neg_padicValRat_add_le p hab

/-- On nonzero rationals, `addVal (expPadicAbsVal p)` equals `padicValRat p`. -/
theorem addVal_expPadicAbsVal (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    addVal (expPadicAbsVal p) q = (padicValRat p q : ℝ) := by
  change -Real.log (expAbsValFun (fun r ↦ -padicValRat p r) q) = _
  rw [expAbsValFun_apply_ne_zero _ hq, Real.log_exp]; push_cast; ring

/-- The additive value group of `expPadicAbsVal p` on `ℚ` is `ℤ ⊆ ℝ`. -/
theorem valGroup_expPadicAbsVal (p : ℕ) [Fact p.Prime] :
    valGroup (expPadicAbsVal p) = Set.range ((↑) : ℤ → ℝ) := by
  ext γ; refine ⟨fun ⟨q, hq, h⟩ ↦ ⟨padicValRat p q, h ▸ (addVal_expPadicAbsVal p hq).symm⟩, ?_⟩
  rintro ⟨k, rfl⟩
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ) ^ k, zpow_ne_zero k hp, ?_⟩
  rw [addVal_expPadicAbsVal p (zpow_ne_zero k hp), padicValRat.zpow (p : ℚ),
    padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]

/-- Positive `Γ`-admissible witness cone `σ = cone{(1, 2), (0, 1)} ⊆ ℝ × ℝ`. -/
noncomputable def sigmaTwo : PointedCone ℝ (ℝ × ℝ) :=
  PointedCone.hull ℝ ({((1 : ℝ), (2 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))

/-- The cone `cone{(1, 2), (0, 1)}` is `Γ`-admissible for `ℤ ⊆ ℝ` and `expPadicAbsVal 2`. -/
theorem isGammaAdmissible_sigmaTwo :
    IsGammaAdmissible intCastLattice (expPadicAbsVal 2) sigmaTwo := by
  classical
  have hEq : (sigmaTwo : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ -2 * p.1 + p.2} := by
    ext ⟨u, r⟩; constructor
    · intro h
      let C : PointedCone ℝ (ℝ × ℝ) :=
        { carrier := {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ -2 * p.1 + p.2}
          add_mem' := fun {a b} ha hb ↦ ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, by
            change 0 ≤ -2 * (a.1 + b.1) + (a.2 + b.2); linarith [ha.2.2, hb.2.2]⟩
          zero_mem' := ⟨le_rfl, le_rfl, by norm_num⟩
          smul_mem' := fun c a ha ↦ ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2.1, by
            have h3 := mul_nonneg c.2 ha.2.2
            change 0 ≤ -2 * ((c : ℝ) * a.1) + (c : ℝ) * a.2; linarith⟩ }
      exact (Submodule.span_le.2 (by rintro x (rfl | rfl) <;> norm_num [C]) : sigmaTwo ≤ C) h
    · rintro ⟨_, hu, h2⟩
      have hcomb : (⟨u, hu⟩ : NNReal) • ((1 : ℝ), (2 : ℝ)) +
          (⟨r - 2 * u, by linarith⟩ : NNReal) • ((0 : ℝ), (1 : ℝ)) ∈ sigmaTwo :=
        add_mem (Submodule.smul_mem sigmaTwo _ (PointedCone.subset_hull (by simp)))
          (Submodule.smul_mem sigmaTwo _ (PointedCone.subset_hull (by simp)))
      have heq_pt : (⟨u, hu⟩ : NNReal) • ((1 : ℝ), (2 : ℝ)) +
          (⟨r - 2 * u, by linarith⟩ : NNReal) • ((0 : ℝ), (1 : ℝ)) = (u, r) := by
        ext <;> simp; ring
      rwa [heq_pt] at hcomb
  refine (isGammaAdmissible_iff intCastLattice (expPadicAbsVal 2) sigmaTwo).2
    ⟨fun p hp ↦ by have hp' : p ∈ (sigmaTwo : Set (ℝ × ℝ)) := hp; rw [hEq] at hp'; exact hp'.1,
      {(AddMonoidHom.id ℤ, (0 : ℝ)), (-(2 • AddMonoidHom.id ℤ), (1 : ℝ))}, ?_, ?_⟩
  · intro q hq; rw [valGroup_expPadicAbsVal 2]
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨0, by simp⟩
    · rw [Finset.mem_singleton.1 hq]; exact ⟨1, by simp⟩
  · rw [hEq]; ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, intCastLattice_realCharacter_id, intCastLattice_realCharacter_neg2,
      zero_mul, add_zero, one_mul]

/-- Negative witness cone `cone{(0, -1)} ⊆ ℝ × ℝ`, violating `p.2 ≥ 0`. -/
noncomputable def sigmaNeg : PointedCone ℝ (ℝ × ℝ) :=
  PointedCone.hull ℝ ({((0 : ℝ), (-1 : ℝ))} : Set (ℝ × ℝ))

/-- The cone `cone{(0, -1)}` is not `Γ`-admissible for `expPadicAbsVal 2`. -/
theorem not_isGammaAdmissible_sigmaNeg :
    ¬ IsGammaAdmissible intCastLattice (expPadicAbsVal 2) sigmaNeg := fun hΓ ↦ by
  have hnonneg : (0 : ℝ) ≤ -1 :=
    hΓ.snd_nonneg ((0 : ℝ), (-1 : ℝ)) (PointedCone.subset_hull (by simp))
  norm_num at hnonneg

/-- The `e`-normalized degree-at-infinity absolute value on `ℚ(X)`,
`x ↦ exp(intDegree x)` for `x ≠ 0`, with additive value group `ℤ`. -/
noncomputable def expInftyAbsVal : AbsoluteValue (RatFunc ℚ) ℝ :=
  expAbsValOfInt (fun x ↦ x.intDegree) (fun ha hb ↦ RatFunc.intDegree_mul ha hb)
    (fun _ _ hxy ↦ RatFunc.intDegree_add_le hxy)

/-- `expInftyAbsVal` on `ℚ(X)` is non-Archimedean. -/
theorem isNonarchimedean_expInftyAbsVal : IsNonarchimedean expInftyAbsVal :=
  isNonarchimedean_expAbsValFun fun _ _ hxy ↦ RatFunc.intDegree_add_le hxy

private theorem expInftyAbsVal_apply_ne_zero {x : RatFunc ℚ} (hx : x ≠ 0) :
    expInftyAbsVal x = Real.exp (x.intDegree : ℝ) := expAbsValFun_apply_ne_zero _ hx

private theorem comp_X_sq_injective :
    Function.Injective ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.compRingHom (Polynomial.X ^ 2))) := by
  refine (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp ?_
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
  change p.comp (Polynomial.X ^ 2) = 0 at hp
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hp hp0
    rw [Polynomial.C_comp] at hp; exact hp0 hp
  · have hnd : (p.comp (Polynomial.X ^ 2)).natDegree = p.natDegree * 2 := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    rw [hp, Polynomial.natDegree_zero] at hnd; omega

/-- The field endomorphism `ℚ(X) →+* ℚ(X)` sending `X ↦ X^2`. -/
noncomputable def ratFuncSqSubst : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift comp_X_sq_injective

private theorem intDegree_ratFuncSqSubst {x : RatFunc ℚ} (hx : x ≠ 0) :
    (ratFuncSqSubst x).intDegree = 2 * x.intDegree := by
  have hnd := RatFunc.num_div_denom x
  have hnum0 : x.num ≠ 0 := fun h0 ↦ hx (by rw [← hnd, h0, map_zero, zero_div])
  have halg_inj := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have hmap : ∀ p : Polynomial ℚ,
      ratFuncSqSubst (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.comp (Polynomial.X ^ 2)) :=
    IsFractionRing.lift_algebraMap comp_X_sq_injective
  have hsq : ratFuncSqSubst x =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.num.comp (Polynomial.X ^ 2)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.denom.comp (Polynomial.X ^ 2)) := by
    conv_lhs => rw [← hnd]
    rw [map_div₀, hmap, hmap]
  have hnum_c : x.num.comp (Polynomial.X ^ 2) ≠ 0 := fun h0 ↦
    hnum0 (comp_X_sq_injective (a₁ := x.num) (a₂ := 0) (by simp [h0]))
  have hden_c : x.denom.comp (Polynomial.X ^ 2) ≠ 0 := fun h0 ↦
    RatFunc.denom_ne_zero x (comp_X_sq_injective (a₁ := x.denom) (a₂ := 0) (by simp [h0]))
  have hx_deg : x.intDegree = (x.num.natDegree : ℤ) - (x.denom.natDegree : ℤ) := by
    conv_lhs => rw [← hnd]
    rw [RatFunc.intDegree_div ((map_ne_zero_iff _ halg_inj).2 hnum0)
      ((map_ne_zero_iff _ halg_inj).2 (RatFunc.denom_ne_zero x)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  rw [hsq, RatFunc.intDegree_div ((map_ne_zero_iff _ halg_inj).2 hnum_c)
    ((map_ne_zero_iff _ halg_inj).2 hden_c), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_comp, Polynomial.natDegree_comp,
    Polynomial.natDegree_X_pow, hx_deg]; push_cast; ring

/-- The pulled-back absolute value `x ↦ expInftyAbsVal (ratFuncSqSubst x)` on `ℚ(X)` with
additive value group `2ℤ ⊊ ℤ`. -/
noncomputable def expInftySqAbsVal : AbsoluteValue (RatFunc ℚ) ℝ where
  toFun x := expInftyAbsVal (ratFuncSqSubst x)
  map_mul' _ _ := by rw [map_mul, map_mul]
  nonneg' _ := expInftyAbsVal.nonneg _
  eq_zero' _ := by rw [expInftyAbsVal.eq_zero, map_eq_zero]
  add_le' _ _ := by rw [map_add]; exact expInftyAbsVal.add_le _ _

@[simp] theorem expInftySqAbsVal_apply (x : RatFunc ℚ) :
    expInftySqAbsVal x = expInftyAbsVal (ratFuncSqSubst x) := (rfl)

/-- `expInftySqAbsVal` is non-Archimedean. -/
theorem isNonarchimedean_expInftySqAbsVal : IsNonarchimedean expInftySqAbsVal := fun _ _ ↦ by
  rw [expInftySqAbsVal_apply, expInftySqAbsVal_apply, expInftySqAbsVal_apply, map_add]
  exact isNonarchimedean_expInftyAbsVal _ _

/-- **Strict-inclusion witness for valuation-ring base change**: over the isometric embedding
`ratFuncSqSubst : ℚ(X) →+* ℚ(X)` (`X ↦ X^2`, value groups `2ℤ ⊊ ℤ`) and the `2ℤ`-admissible cone
`σ = {(u, r) | 0 ≤ r ∧ 0 ≤ -u + r}`, the canonical base-change homomorphism
`K° ⊗_{K'°} K'[M]^σ → K[M]^σ` is injective but **not** surjective (`X⁻¹ χ^{-1}` does not lie in
its image). -/
theorem not_surjective_gammaAdmissibleBaseChangeHom_ratFunc :
    let σ : PointedCone ℝ (ℝ × ℝ) :=
      { carrier := {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ -p.1 + p.2}
        add_mem' := fun {a b} ha hb ↦ ⟨add_nonneg ha.1 hb.1, by
          change 0 ≤ -(a.1 + b.1) + (a.2 + b.2); linarith [ha.2, hb.2]⟩
        zero_mem' := ⟨le_rfl, by norm_num⟩
        smul_mem' := fun c a ha ↦ ⟨mul_nonneg c.2 ha.1, by
          have h2 := mul_nonneg c.2 ha.2
          change 0 ≤ -((c : ℝ) * a.1) + (c : ℝ) * a.2; linarith⟩ }
    let hiso : ∀ x, expInftyAbsVal (ratFuncSqSubst x) = expInftySqAbsVal x :=
      fun x ↦ (expInftySqAbsVal_apply x).symm
    let _ : Algebra (valSubring expInftySqAbsVal isNonarchimedean_expInftySqAbsVal)
        (valSubring expInftyAbsVal isNonarchimedean_expInftyAbsVal) :=
      (valSubringMap isNonarchimedean_expInftySqAbsVal isNonarchimedean_expInftyAbsVal
        ratFuncSqSubst hiso).toAlgebra
    IsGammaAdmissible intCastLattice expInftySqAbsVal σ ∧
    ¬ Function.Surjective
      (gammaAdmissibleBaseChangeHom
        isNonarchimedean_expInftySqAbsVal isNonarchimedean_expInftyAbsVal
        ratFuncSqSubst hiso
        (fun x ↦ coe_valSubringMap isNonarchimedean_expInftySqAbsVal
          isNonarchimedean_expInftyAbsVal ratFuncSqSubst hiso x)
        intCastLattice σ (fun _ hp ↦ hp.1)) := by
  intro σ hiso instAlg
  let hAlg := fun x ↦ coe_valSubringMap isNonarchimedean_expInftySqAbsVal
    isNonarchimedean_expInftyAbsVal ratFuncSqSubst hiso x
  have hXinv_ne : (RatFunc.X⁻¹ : RatFunc ℚ) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  have hXinv_deg : (RatFunc.X⁻¹ : RatFunc ℚ).intDegree = -1 := by
    rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]
  have hXinv_abs : expInftyAbsVal (RatFunc.X⁻¹ : RatFunc ℚ) = Real.exp (-1) := by
    rw [expInftyAbsVal_apply_ne_zero hXinv_ne, hXinv_deg]; norm_num
  have hXinv_val : addVal expInftyAbsVal (RatFunc.X⁻¹ : RatFunc ℚ) = 1 := by
    rw [addVal_def, hXinv_abs, Real.log_exp]; norm_num
  have hXinv_sq_val : addVal expInftySqAbsVal (RatFunc.X⁻¹ : RatFunc ℚ) = 2 := by
    rw [addVal_def, expInftySqAbsVal_apply, expInftyAbsVal_apply_ne_zero
      ((map_ne_zero ratFuncSqSubst).2 hXinv_ne), intDegree_ratFuncSqSubst hXinv_ne, hXinv_deg,
      Real.log_exp]; norm_num
  refine ⟨(isGammaAdmissible_iff intCastLattice expInftySqAbsVal σ).2
    ⟨fun _ hp ↦ hp.1, {(-(2 • AddMonoidHom.id ℤ), (2 : ℝ))},
    fun q hq ↦ by rw [Finset.mem_singleton.1 hq]; exact ⟨RatFunc.X⁻¹, hXinv_ne, hXinv_sq_val⟩,
    by ext p; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
         intCastLattice_realCharacter_neg2]
       change (0 ≤ p.2 ∧ 0 ≤ -p.1 + p.2) ↔ (0 ≤ p.2 ∧ 0 ≤ -2 * p.1 + 2 * p.2)
       exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩⟩, fun hsurj ↦ ?_⟩
  let m0 : ℤ →+ ℤ := -(AddMonoidHom.id ℤ)
  have htarget_mem : AddMonoidAlgebra.single m0 (RatFunc.X⁻¹ : RatFunc ℚ) ∈
      gammaAdmissibleAlgebra intCastLattice expInftyAbsVal
        isNonarchimedean_expInftyAbsVal σ (fun _ hp ↦ hp.1) := by
    rw [single_mem_gammaAdmissibleAlgebra_iff hXinv_ne]; intro p hp
    have hchar : intCastLattice.realCharacter m0 p.1 = -p.1 := by
      simp [m0, intCastLattice_realCharacter_id]
    rw [hchar, hXinv_val, one_mul]; exact hp.2
  obtain ⟨x, hx⟩ := hsurj ⟨AddMonoidAlgebra.single m0 (RatFunc.X⁻¹ : RatFunc ℚ), htarget_mem⟩
  obtain ⟨n, a, b, rfl⟩ := exists_fin_sum_tmul x
  have hcoeff_eq :
      (∑ j : Fin n, (a j : RatFunc ℚ) * ratFuncSqSubst ((b j).1.coeff m0)) = RatFunc.X⁻¹ := by
    rw [← gammaAdmissibleBaseChangeHom_sum_coeff isNonarchimedean_expInftySqAbsVal
      isNonarchimedean_expInftyAbsVal ratFuncSqSubst hiso hAlg intCastLattice σ
      (fun _ hp ↦ hp.1) a b m0, hx]; simp
  have hbound (j : Fin n) :
      expInftyAbsVal ((a j : RatFunc ℚ) * ratFuncSqSubst ((b j).1.coeff m0)) ≤ Real.exp (-2) := by
    by_cases h0 : (b j).1.coeff m0 = 0
    · rw [h0, map_zero, mul_zero, map_zero]; exact (Real.exp_pos _).le
    · have hineq := (b j).2 m0 (Finsupp.mem_support_iff.2 h0) (1, 1) ⟨by norm_num, by norm_num⟩
      have hchar : intCastLattice.realCharacter m0 1 = -1 := by
        simp [m0, intCastLattice_realCharacter_id]
      rw [hchar, mul_one, addVal_def, expInftySqAbsVal_apply, expInftyAbsVal_apply_ne_zero
        ((map_ne_zero ratFuncSqSubst).2 h0), intDegree_ratFuncSqSubst h0, Real.log_exp] at hineq
      have hv_sq : expInftyAbsVal (ratFuncSqSubst ((b j).1.coeff m0)) ≤ Real.exp (-2) := by
        rw [expInftyAbsVal_apply_ne_zero ((map_ne_zero ratFuncSqSubst).2 h0),
          intDegree_ratFuncSqSubst h0]
        have hint : (1 : ℤ) ≤ -(2 * ((b j).1.coeff m0).intDegree) := by
          exact_mod_cast (by linarith : (1 : ℝ) ≤ (-(2 * ((b j).1.coeff m0).intDegree : ℤ) : ℝ))
        exact Real.exp_le_exp.2
          (by exact_mod_cast (by omega : 2 * ((b j).1.coeff m0).intDegree ≤ -2))
      rw [map_mul]
      exact (mul_le_mul (a j).2 hv_sq (expInftyAbsVal.nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum_le : expInftyAbsVal (RatFunc.X⁻¹ : RatFunc ℚ) ≤ Real.exp (-2) := by
    rw [← hcoeff_eq]
    exact nonarchimedean_finset_sum_le_const expInftyAbsVal.map_zero isNonarchimedean_expInftyAbsVal
      Finset.univ _ (Real.exp_pos _).le fun j _ ↦ hbound j
  rw [hXinv_abs] at hsum_le; linarith [Real.exp_le_exp.1 hsum_le]

end Witnesses
end TauCeti.Toric
