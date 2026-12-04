/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Characters of the N-Torus and Unitary Z^N-Representations

This module develops characters of `ℤ^N`, normalized Haar orthogonality on the `N`-torus
`PaperLib.TorusChar N`, unitary `ℤ^N`-representations `PaperLib.UnitaryZNRep N H`, character
eigenspaces, and orthogonal projections onto character eigenspaces.

## Main definitions

* `PaperLib.TorusChar`: the character group of `ℤ^N`, realized as `Fin N → Circle`.
* `PaperLib.TorusChar.eval`: character evaluation `χ.eval a = ∏ i, χ i ^ a i`.
* `PaperLib.TorusChar.equivMonoidHom` and `PaperLib.TorusChar.equivPontryaginDual`: group and
  topological group isomorphisms identifying `PaperLib.TorusChar N` with
  `Multiplicative (Fin N → ℤ) →* Circle` and `PontryaginDual (Multiplicative (Fin N → ℤ))`.
* `PaperLib.TorusChar.haar`: normalized Haar probability measure on `PaperLib.TorusChar N`.
* `PaperLib.UnitaryZNRep` and `PaperLib.IsUnitaryZNRep`: bundled and unbundled unitary
  `ℤ^N`-representations on a complex normed space, with `PaperLib.UnitaryZNRep.trivial`,
  `PaperLib.UnitaryZNRep.comap`, `PaperLib.UnitaryZNRep.twist`, and
  `PaperLib.UnitaryZNRep.ofIsUnitaryZNRep`.
* `PaperLib.UnitaryZNRep.charEigenspace` and `PaperLib.UnitaryZNRep.charEigenspaceProj`: character
  eigenspaces and their orthogonal projections via `Submodule.starProjection`.

## Main results

* `PaperLib.TorusChar.exists_eval_eq_neg_one_of_ne_zero` and
  `PaperLib.TorusChar.integral_eval_haar`: character separation and normalized Haar orthogonality.
* `PaperLib.isUnitaryZNRep_iff` and `PaperLib.isUnitaryZNRep_iff_inner`: operator-family and
  inner-product characterizations of unitary `ℤ^N`-representations.
* `PaperLib.UnitaryZNRep.isClosed_charEigenspace`,
  `PaperLib.UnitaryZNRep.charEigenspace_twist_one`, and
  `PaperLib.UnitaryZNRep.inner_eq_zero_of_mem_charEigenspace_of_ne`: closedness, twist shifts,
  and mutual orthogonality of character eigenspaces.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton, FL,
  2015, doi:10.1201/b19172.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990,
  doi:10.1002/9781118165621.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics, Vol. I: Functional Analysis*,
  Academic Press, New York, 1972, doi:10.1016/b978-0-12-585001-8.x5001-6.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace PaperLib

/-! ### Torus Characters and Pontryagin Duality -/

/-- The character group of `ℤ^N`, realized concretely as the `N`-torus `Fin N → Circle`
with pointwise multiplication and the product topology. -/
abbrev TorusChar (N : ℕ) : Type := Fin N → Circle

namespace TorusChar

section Eval

variable {N : ℕ}

/-- Evaluation of a torus character `χ : TorusChar N` at an integer vector `a : Fin N → ℤ`. -/
def eval (χ : TorusChar N) (a : Fin N → ℤ) : Circle :=
  ∏ i, χ i ^ a i

/-- Definitional formula for character evaluation on `TorusChar N`. -/
theorem eval_def (χ : TorusChar N) (a : Fin N → ℤ) : χ.eval a = ∏ i, χ i ^ a i := by rfl

@[simp, grind =]
theorem eval_zero (χ : TorusChar N) : χ.eval 0 = 1 := by simp [eval_def]

@[simp, grind =]
theorem eval_add (χ : TorusChar N) (a b : Fin N → ℤ) :
    χ.eval (a + b) = χ.eval a * χ.eval b := by
  simp [eval_def, zpow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem eval_neg (χ : TorusChar N) (a : Fin N → ℤ) : χ.eval (-a) = (χ.eval a)⁻¹ := by
  simp [eval_def, zpow_neg, Finset.prod_inv_distrib]

@[simp, grind =]
theorem eval_sub (χ : TorusChar N) (a b : Fin N → ℤ) :
    χ.eval (a - b) = χ.eval a / χ.eval b := by
  simp [eval_def, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

@[grind =]
theorem eval_zsmul (χ : TorusChar N) (k : ℤ) (a : Fin N → ℤ) :
    χ.eval (k • a) = χ.eval a ^ k := by
  simp [eval_def, mul_comm k, zpow_mul, Finset.prod_zpow]

@[simp, grind =]
theorem one_eval (a : Fin N → ℤ) : (1 : TorusChar N).eval a = 1 := by simp [eval_def]

@[simp, grind =]
theorem mul_eval (χ ψ : TorusChar N) (a : Fin N → ℤ) :
    (χ * ψ).eval a = χ.eval a * ψ.eval a := by
  simp [eval_def, mul_zpow, Finset.prod_mul_distrib]

@[simp, grind =]
theorem inv_eval (χ : TorusChar N) (a : Fin N → ℤ) : χ⁻¹.eval a = (χ.eval a)⁻¹ := by
  simp [eval_def, Finset.prod_inv_distrib]

@[simp, grind =]
theorem pow_eval (χ : TorusChar N) (n : ℕ) (a : Fin N → ℤ) :
    (χ ^ n).eval a = χ.eval a ^ n := by
  rw [eval_def, eval_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.pow_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

@[simp, grind =]
theorem zpow_eval (χ : TorusChar N) (k : ℤ) (a : Fin N → ℤ) :
    (χ ^ k).eval a = χ.eval a ^ k := by
  rw [eval_def, eval_def, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (χ i ^ k) ^ a i = (χ i ^ a i) ^ k
  rw [← zpow_mul, mul_comm, zpow_mul]

@[simp, grind =]
theorem eval_single (χ : TorusChar N) (i : Fin N) (k : ℤ) :
    χ.eval (Pi.single i k) = χ i ^ k := by
  rw [eval_def]
  refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans
    ?_
  · rw [Pi.single_eq_of_ne hj, zpow_zero]
  · rw [Pi.single_eq_same]

/-- Evaluating `χ` at the `i`-th standard basis vector recovers the `i`-th coordinate `χ i`. -/
@[grind =]
theorem eval_single_one (χ : TorusChar N) (i : Fin N) : χ.eval (Pi.single i 1) = χ i := by simp

/-- Two torus characters are equal if they agree on all integer vectors in `Fin N → ℤ`. -/
theorem ext_eval {χ₁ χ₂ : TorusChar N} (h : ∀ a : Fin N → ℤ, χ₁.eval a = χ₂.eval a) :
    χ₁ = χ₂ := by
  funext i
  simpa [eval_single_one] using h (Pi.single i 1)

/-- The evaluation map `TorusChar N → (Fin N → ℤ) → Circle` is injective. -/
theorem eval_injective : Function.Injective (eval (N := N)) :=
  fun _ _ h ↦ ext_eval (congrFun h)

/-- Evaluation at a fixed integer vector `a` is continuous on `TorusChar N`. -/
@[continuity, fun_prop]
theorem continuous_eval (a : Fin N → ℤ) : Continuous fun χ : TorusChar N ↦ χ.eval a :=
  continuous_finsetProd Finset.univ fun i _ ↦ (continuous_apply i).zpow (a i)

/-- Complex-valued character evaluation at a fixed integer vector is continuous on `TorusChar N`. -/
@[continuity, fun_prop]
theorem continuous_coe_eval (a : Fin N → ℤ) :
    Continuous fun χ : TorusChar N ↦ (χ.eval a : ℂ) :=
  continuous_subtype_val.comp (continuous_eval a)

end Eval

section Pontryagin

variable {N : ℕ}

/-- Interpret a torus character `χ : TorusChar N` as a group homomorphism
`Multiplicative (Fin N → ℤ) →* Circle`. -/
@[expose] def toMonoidHom (χ : TorusChar N) : Multiplicative (Fin N → ℤ) →* Circle where
  toFun a := χ.eval a.toAdd
  map_one' := χ.eval_zero
  map_mul' a b := χ.eval_add a.toAdd b.toAdd

@[simp, grind =]
theorem toMonoidHom_apply (χ : TorusChar N) (a : Multiplicative (Fin N → ℤ)) :
    χ.toMonoidHom a = χ.eval a.toAdd := by rfl

/-- Group isomorphism between `TorusChar N` and the character group
`Multiplicative (Fin N → ℤ) →* Circle`. -/
@[expose, simps]
def equivMonoidHom : TorusChar N ≃* (Multiplicative (Fin N → ℤ) →* Circle) where
  toFun := toMonoidHom
  invFun φ i := φ (Multiplicative.ofAdd (Pi.single i 1))
  left_inv χ := by ext i; simp
  right_inv φ := by
    refine MonoidHom.ext fun a ↦ ?_
    calc
      toMonoidHom (fun i ↦ φ (Multiplicative.ofAdd (Pi.single i 1))) a
          = ∏ i : Fin N, φ (Multiplicative.ofAdd (Pi.single i 1)) ^ a.toAdd i := rfl
      _ = ∏ i : Fin N, φ (Multiplicative.ofAdd (Pi.single i (a.toAdd i))) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← map_zpow, ← ofAdd_zsmul]
            congr 2
            ext j
            simp [Pi.single_apply]
      _ = φ (∏ i : Fin N, Multiplicative.ofAdd (Pi.single i (a.toAdd i))) :=
            (map_prod φ _ Finset.univ).symm
      _ = φ (Multiplicative.ofAdd (∑ i : Fin N, Pi.single i (a.toAdd i))) := by rw [ofAdd_sum]
      _ = φ a := by rw [Finset.univ_sum_single, ofAdd_toAdd]
  map_mul' χ ψ := by refine MonoidHom.ext fun a ↦ ?_; simp

/-- Topological group isomorphism identifying `TorusChar N` with the Pontryagin dual
`PontryaginDual (Multiplicative (Fin N → ℤ))`. -/
def equivPontryaginDual :
    TorusChar N ≃ₜ* PontryaginDual (Multiplicative (Fin N → ℤ)) where
  toFun χ := ⟨χ.toMonoidHom, continuous_of_discreteTopology⟩
  invFun φ := equivMonoidHom.symm φ.toMonoidHom
  left_inv χ := equivMonoidHom.left_inv χ
  right_inv φ := PontryaginDual.ext fun a ↦
    DFunLike.congr_fun (equivMonoidHom.right_inv φ.toMonoidHom) a
  map_mul' χ ψ := PontryaginDual.ext fun a ↦ χ.mul_eval ψ a.toAdd
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_prod_of_discrete_right.mpr fun a ↦ continuous_eval a.toAdd
  continuous_invFun := continuous_pi fun i ↦
    continuous_eval_const (F := Multiplicative (Fin N → ℤ) →ₜ* Circle)
      (Multiplicative.ofAdd (Pi.single i 1))

@[simp, grind =]
theorem equivPontryaginDual_apply_apply (χ : TorusChar N) (a : Multiplicative (Fin N → ℤ)) :
    equivPontryaginDual χ a = χ.eval a.toAdd := by rfl

@[simp, grind =]
theorem equivPontryaginDual_symm_apply
    (φ : PontryaginDual (Multiplicative (Fin N → ℤ))) (i : Fin N) :
    (equivPontryaginDual.symm φ) i = φ (Multiplicative.ofAdd (Pi.single i 1)) := by rfl

end Pontryagin

section Haar

/-- Normalized Haar probability measure on the compact torus `TorusChar N`. -/
def haar (N : ℕ) : Measure (TorusChar N) := TauCeti.haarProb (TorusChar N)

/-- Definitional formula for `TorusChar.haar N`. -/
theorem haar_def (N : ℕ) : haar N = TauCeti.haarProb (TorusChar N) := by rfl

/-- `TorusChar.haar N` is a probability measure. -/
instance instIsProbabilityMeasureHaar (N : ℕ) : IsProbabilityMeasure (haar N) :=
  TauCeti.isProbabilityMeasure_haarProb (TorusChar N)

/-- `TorusChar.haar N` is a Haar measure. -/
instance instIsHaarMeasureHaar (N : ℕ) : (haar N).IsHaarMeasure :=
  TauCeti.isHaarMeasure_haarProb (TorusChar N)

/-- `TorusChar.haar N` is right-translation invariant. -/
instance instIsMulRightInvariantHaar (N : ℕ) : (haar N).IsMulRightInvariant :=
  TauCeti.isMulRightInvariant_haarProb (TorusChar N)

/-- `TorusChar.haar N` is inversion invariant. -/
instance instIsInvInvariantHaar (N : ℕ) : (haar N).IsInvInvariant :=
  TauCeti.isInvInvariant_haarProb (TorusChar N)

/-- Character evaluation is integrable against every finite measure on `TorusChar N`. -/
theorem integrable_coe_eval {N : ℕ} (a : Fin N → ℤ) (μ : Measure (TorusChar N))
    [IsFiniteMeasure μ] :
    Integrable (fun χ : TorusChar N ↦ (χ.eval a : ℂ)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_coe_eval a).aestronglyMeasurable
    (.of_forall fun χ ↦ by simp)

/-- Every nonzero integer vector `a : Fin N → ℤ` admits a torus character evaluating to `-1`. -/
theorem exists_eval_eq_neg_one_of_ne_zero {N : ℕ} {a : Fin N → ℤ} (ha : a ≠ 0) :
    ∃ χ : TorusChar N, χ.eval a = -1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin N, a i ≠ 0 := Function.ne_iff.mp ha
  refine ⟨Pi.mulSingle i (Circle.exp (Real.pi / (a i : ℝ))), ?_⟩
  rw [eval_def]
  have hprod :
      (∏ j : Fin N, Pi.mulSingle i (Circle.exp (Real.pi / (a i : ℝ))) j ^ a j) =
        Circle.exp (Real.pi / (a i : ℝ)) ^ a i := by
    refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_)
      (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)).trans ?_
    · rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
    · rw [Pi.mulSingle_eq_same]
  rw [hprod, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hi)]
  exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- **Character orthogonality on `TorusChar N`**: integrating `χ.eval a` against the normalized
Haar probability measure yields `1` when `a = 0` and `0` otherwise. -/
theorem integral_eval_haar {N : ℕ} (a : Fin N → ℤ) :
    ∫ χ : TorusChar N, (χ.eval a : ℂ) ∂(haar N) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · obtain ⟨χ₀, hχ₀⟩ := exists_eval_eq_neg_one_of_ne_zero ha
    simp only [ha, ↓reduceIte]
    refine MeasureTheory.integral_eq_zero_of_mul_left_eq_neg (g := χ₀) fun χ ↦ ?_
    rw [mul_eval, Circle.coe_mul, hχ₀, Circle.coe_neg, Circle.coe_one, neg_one_mul]

end Haar

end TorusChar

/-! ### Unitary Z^N-Representations -/

/-- A unitary `ℤ^N`-representation on a complex normed space `H`, bundled as a group
homomorphism from `Multiplicative (Fin N → ℤ)` to linear isometric automorphisms `H ≃ₗᵢ[ℂ] H`. -/
@[ext]
structure UnitaryZNRep (N : ℕ) (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℂ H] where
  /-- The underlying group homomorphism from `Multiplicative (Fin N → ℤ)` to `H ≃ₗᵢ[ℂ] H`. -/
  toMonoidHom : Multiplicative (Fin N → ℤ) →* (H ≃ₗᵢ[ℂ] H)

section UnitaryRepDef

variable {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

namespace UnitaryZNRep

/-- Apply a unitary `ℤ^N`-representation at an additive vector `a : Fin N → ℤ`. -/
@[expose] def apply (π : UnitaryZNRep N H) (a : Fin N → ℤ) : H ≃ₗᵢ[ℂ] H :=
  π.toMonoidHom (Multiplicative.ofAdd a)

/-- Coercion of `UnitaryZNRep N H` to a family `(Fin N → ℤ) → (H ≃ₗᵢ[ℂ] H)` of unitary
operators. -/
@[macro_inline]
instance instFunLike : FunLike (UnitaryZNRep N H) (Fin N → ℤ) (H ≃ₗᵢ[ℂ] H) where
  coe π := π.apply
  coe_injective _ _ h := UnitaryZNRep.ext (MonoidHom.ext fun a ↦ congrFun h a.toAdd)

/-- Definitional expansion of `π a` in terms of `π.toMonoidHom`. -/
theorem apply_def (π : UnitaryZNRep N H) (a : Fin N → ℤ) :
    π a = π.toMonoidHom (Multiplicative.ofAdd a) := by rfl

@[simp, grind =]
theorem apply_eq_coe (π : UnitaryZNRep N H) (a : Fin N → ℤ) : π.apply a = π a := by rfl

@[simp, grind =]
theorem toMonoidHom_apply (π : UnitaryZNRep N H) (a : Multiplicative (Fin N → ℤ)) :
    π.toMonoidHom a = π a.toAdd := by rfl

/-- Pointwise extensionality on `Fin N → ℤ` for unitary `ℤ^N`-representations. -/
theorem ext_apply {π₁ π₂ : UnitaryZNRep N H} (h : ∀ a : Fin N → ℤ, π₁ a = π₂ a) :
    π₁ = π₂ :=
  DFunLike.ext π₁ π₂ h

@[simp, grind =]
theorem apply_zero (π : UnitaryZNRep N H) : π 0 = 1 := π.toMonoidHom.map_one

@[simp, grind =]
theorem apply_add (π : UnitaryZNRep N H) (a b : Fin N → ℤ) : π (a + b) = π a * π b :=
  π.toMonoidHom.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

/-- Negation in `ℤ^N` acts by the inverse unitary operator. -/
theorem apply_neg (π : UnitaryZNRep N H) (a : Fin N → ℤ) : π (-a) = (π a)⁻¹ :=
  π.toMonoidHom.map_inv (Multiplicative.ofAdd a)

@[simp, grind =]
theorem apply_neg_apply (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v : H) :
    π (-a) v = (π a).symm v :=
  DFunLike.congr_fun (π.apply_neg a) v

@[simp, grind =]
theorem apply_sub (π : UnitaryZNRep N H) (a b : Fin N → ℤ) :
    π (a - b) = π a * (π b)⁻¹ := by
  rw [sub_eq_add_neg, π.apply_add, π.apply_neg]

@[grind =]
theorem apply_zsmul (π : UnitaryZNRep N H) (k : ℤ) (a : Fin N → ℤ) :
    π (k • a) = π a ^ k :=
  π.toMonoidHom.map_zpow (Multiplicative.ofAdd a) k

/-- Every action operator of `UnitaryZNRep` preserves norms. -/
@[grind =]
theorem norm_apply (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v : H) : ‖π a v‖ = ‖v‖ :=
  (π a).norm_map v

variable (N H) in
/-- The trivial unitary `ℤ^N`-representation acting as the identity on `H`. -/
def trivial : UnitaryZNRep N H where
  toMonoidHom := 1

@[simp, grind =]
theorem trivial_apply (a : Fin N → ℤ) : trivial N H a = 1 := by rfl

/-- Pull back a unitary `ℤ^N`-representation along an additive homomorphism
`φ : (Fin M → ℤ) →+ (Fin N → ℤ)`. -/
def comap {M : ℕ} (π : UnitaryZNRep N H) (φ : (Fin M → ℤ) →+ (Fin N → ℤ)) :
    UnitaryZNRep M H where
  toMonoidHom := π.toMonoidHom.comp φ.toMultiplicative

@[simp, grind =]
theorem comap_apply {M : ℕ} (π : UnitaryZNRep N H) (φ : (Fin M → ℤ) →+ (Fin N → ℤ))
    (a : Fin M → ℤ) :
    π.comap φ a = π (φ a) := by rfl

@[simp]
theorem comap_id (π : UnitaryZNRep N H) : π.comap (AddMonoidHom.id _) = π :=
  ext_apply fun _ ↦ rfl

/-- Composition law for pulling back a unitary representation along additive homomorphisms. -/
theorem comap_comp {K M : ℕ} (π : UnitaryZNRep N H) (φ : (Fin M → ℤ) →+ (Fin N → ℤ))
    (ψ : (Fin K → ℤ) →+ (Fin M → ℤ)) :
    π.comap (φ.comp ψ) = (π.comap φ).comap ψ :=
  ext_apply fun _ ↦ rfl

/-- Twist a unitary `ℤ^N`-representation `π` by a torus character `χ : TorusChar N`, acting as
`(π.twist χ) a v = (χ.eval a : ℂ) • π a v`. -/
def twist (π : UnitaryZNRep N H) (χ : TorusChar N) : UnitaryZNRep N H where
  toMonoidHom :=
    { toFun := fun a ↦
        { toFun := fun v ↦ (χ.eval a.toAdd : ℂ) • π.toMonoidHom a v
          map_add' := fun u v ↦ by rw [map_add, smul_add]
          map_smul' := fun c v ↦ by rw [map_smul, RingHom.id_apply, smul_comm]
          invFun := fun v ↦ (π.toMonoidHom a).symm (((χ.eval a.toAdd : ℂ)⁻¹) • v)
          left_inv := fun v ↦ by
            dsimp only
            simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
            rw [inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
          right_inv := fun v ↦ by
            dsimp only
            rw [LinearIsometryEquiv.apply_symm_apply, smul_smul,
              mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]
          norm_map' := fun v ↦ by simp [norm_smul] }
      map_one' := LinearIsometryEquiv.ext fun v ↦ by simp [toAdd_one]
      map_mul' := fun a b ↦ LinearIsometryEquiv.ext fun v ↦ by
        change (χ.eval (a * b).toAdd : ℂ) • π.toMonoidHom (a * b) v =
          (χ.eval a.toAdd : ℂ) • π.toMonoidHom a ((χ.eval b.toAdd : ℂ) • π.toMonoidHom b v)
        rw [toAdd_mul, TorusChar.eval_add, Circle.coe_mul, map_mul,
          LinearIsometryEquiv.coe_mul, Function.comp_apply, map_smul, smul_smul] }

@[simp, grind =]
theorem twist_apply (π : UnitaryZNRep N H) (χ : TorusChar N) (a : Fin N → ℤ) (v : H) :
    π.twist χ a v = (χ.eval a : ℂ) • π a v := by rfl

@[simp]
theorem twist_one (π : UnitaryZNRep N H) : π.twist 1 = π :=
  ext_apply fun a ↦ LinearIsometryEquiv.ext fun v ↦ by
    simp only [twist_apply, TorusChar.one_eval, Circle.coe_one, one_smul]

/-- Twisting twice by torus characters multiplies the characters. -/
theorem twist_twist (π : UnitaryZNRep N H) (χ ψ : TorusChar N) :
    (π.twist χ).twist ψ = π.twist (χ * ψ) :=
  ext_apply fun a ↦ LinearIsometryEquiv.ext fun v ↦ by
    simp only [twist_apply, TorusChar.mul_eval, Circle.coe_mul, smul_smul,
      mul_comm (ψ.eval a : ℂ)]

/-- The underlying continuous linear operators of a `UnitaryZNRep`. -/
def toContinuousLinearMap (π : UnitaryZNRep N H) (a : Fin N → ℤ) : H →L[ℂ] H :=
  (π a).toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem toContinuousLinearMap_apply (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v : H) :
    π.toContinuousLinearMap a v = π a v := by rfl

end UnitaryZNRep

/-- Unbundled predicate characterizing when a family of continuous linear operators
`f : (Fin N → ℤ) → (H →L[ℂ] H)` defines a unitary `ℤ^N`-representation. -/
def IsUnitaryZNRep (f : (Fin N → ℤ) → (H →L[ℂ] H)) : Prop :=
  f 0 = 1 ∧ (∀ a b : Fin N → ℤ, f (a + b) = f a * f b) ∧ ∀ a v, ‖f a v‖ = ‖v‖

/-- Definitional expansion of `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep_def (f : (Fin N → ℤ) → (H →L[ℂ] H)) :
    IsUnitaryZNRep f =
      (f 0 = 1 ∧ (∀ a b : Fin N → ℤ, f (a + b) = f a * f b) ∧ ∀ a v, ‖f a v‖ = ‖v‖) := by rfl

@[grind =]
theorem isUnitaryZNRep_iff (f : (Fin N → ℤ) → (H →L[ℂ] H)) :
    IsUnitaryZNRep f ↔
      f 0 = 1 ∧ (∀ a b : Fin N → ℤ, f (a + b) = f a * f b) ∧ ∀ a v, ‖f a v‖ = ‖v‖ := Iff.rfl

/-- Elementwise characterization of `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep_iff_apply (f : (Fin N → ℤ) → (H →L[ℂ] H)) :
    IsUnitaryZNRep f ↔
      (∀ v, f 0 v = v) ∧ (∀ a b v, f (a + b) v = f a (f b v)) ∧ ∀ a v, ‖f a v‖ = ‖v‖ := by
  simp only [isUnitaryZNRep_iff, ContinuousLinearMap.ext_iff, one_apply_eq_self,
    mul_apply_eq_comp]

namespace UnitaryZNRep

/-- Every bundled `UnitaryZNRep` induces an operator family satisfying `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep (π : UnitaryZNRep N H) : IsUnitaryZNRep π.toContinuousLinearMap :=
  ⟨by ext; simp, fun _ _ ↦ by ext; simp, fun a v ↦ π.norm_apply a v⟩

/-- Bundle an operator family satisfying `IsUnitaryZNRep` into a `UnitaryZNRep N H`. -/
def ofIsUnitaryZNRep {f : (Fin N → ℤ) → (H →L[ℂ] H)} (hf : IsUnitaryZNRep f) :
    UnitaryZNRep N H where
  toMonoidHom :=
    { toFun := fun a ↦
        { toLinearMap := (f a.toAdd : H →ₗ[ℂ] H)
          invFun := f (-a.toAdd)
          left_inv := fun v ↦ by
            have h := DFunLike.congr_fun (hf.2.1 (-a.toAdd) a.toAdd) v
            rw [neg_add_cancel, hf.1] at h
            exact h.symm
          right_inv := fun v ↦ by
            have h := DFunLike.congr_fun (hf.2.1 a.toAdd (-a.toAdd)) v
            rw [add_neg_cancel, hf.1] at h
            exact h.symm
          norm_map' := hf.2.2 a.toAdd }
      map_one' := by ext v; exact DFunLike.congr_fun hf.1 v
      map_mul' := fun a b ↦ by ext v; exact DFunLike.congr_fun (hf.2.1 a.toAdd b.toAdd) v }

@[simp, grind =]
theorem ofIsUnitaryZNRep_apply {f : (Fin N → ℤ) → (H →L[ℂ] H)} (hf : IsUnitaryZNRep f)
    (a : Fin N → ℤ) (v : H) :
    ofIsUnitaryZNRep hf a v = f a v := by rfl

/-- Recover the original operator family from `ofIsUnitaryZNRep`. -/
@[simp]
theorem toContinuousLinearMap_ofIsUnitaryZNRep {f : (Fin N → ℤ) → (H →L[ℂ] H)}
    (hf : IsUnitaryZNRep f) :
    (ofIsUnitaryZNRep hf).toContinuousLinearMap = f := by
  ext a v
  simp [toContinuousLinearMap_apply]

end UnitaryZNRep

end UnitaryRepDef

/-! ### Inner Product Identities and Character Eigenspaces -/

namespace UnitaryZNRep

section Eigenspace

variable {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- The character eigenspace `ℋ_χ = { v ∈ H | ∀ a, π a v = χ(a) • v }` of a unitary
`ℤ^N`-representation `π` at a character `χ : TorusChar N`. -/
def charEigenspace (π : UnitaryZNRep N H) (χ : TorusChar N) : Submodule ℂ H where
  carrier := {v : H | ∀ a : Fin N → ℤ, π a v = (χ.eval a : ℂ) • v}
  zero_mem' a := by simp
  add_mem' {u v} hu hv a := by simp [map_add, hu a, hv a, smul_add]
  smul_mem' c {v} hv a := by simp [map_smul, hv a, smul_comm c (χ.eval a : ℂ) v]

@[grind =]
theorem mem_charEigenspace_iff (π : UnitaryZNRep N H) (χ : TorusChar N) (v : H) :
    v ∈ π.charEigenspace χ ↔ ∀ a : Fin N → ℤ, π a v = (χ.eval a : ℂ) • v := Iff.rfl

/-- Character eigenspaces of a twisted representation `π.twist χ` are shifted eigenspaces
of `π`. -/
theorem charEigenspace_twist (π : UnitaryZNRep N H) (χ ψ : TorusChar N) :
    (π.twist χ).charEigenspace ψ = π.charEigenspace (χ⁻¹ * ψ) := by
  ext v
  simp only [mem_charEigenspace_iff, twist_apply, TorusChar.mul_eval, TorusChar.inv_eval,
    Circle.coe_mul, Circle.coe_inv]
  constructor <;> intro h a
  · have ha := congrArg (fun x : H ↦ ((χ.eval a : ℂ)⁻¹) • x) (h a)
    rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul, smul_smul] at ha
    exact ha
  · rw [h a, smul_smul, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- The invariant subspace of `π.twist χ` is the `χ⁻¹`-eigenspace of `π`. -/
theorem charEigenspace_twist_one (π : UnitaryZNRep N H) (χ : TorusChar N) :
    (π.twist χ).charEigenspace 1 = π.charEigenspace χ⁻¹ := by
  simpa using charEigenspace_twist π χ 1

/-- The invariant subspace of `π.twist χ⁻¹` is the `χ`-eigenspace of `π`. -/
theorem charEigenspace_twist_inv_one (π : UnitaryZNRep N H) (χ : TorusChar N) :
    (π.twist χ⁻¹).charEigenspace 1 = π.charEigenspace χ := by
  simpa using charEigenspace_twist_one π χ⁻¹

/-- Every vector lies in the `1`-eigenspace of the trivial representation. -/
@[simp]
theorem charEigenspace_trivial_one : (trivial N H).charEigenspace 1 = ⊤ := by
  ext; simp [mem_charEigenspace_iff]

/-- A character eigenspace of `π` is closed when `H` is Hausdorff. -/
theorem isClosed_charEigenspace [T2Space H] (π : UnitaryZNRep N H) (χ : TorusChar N) :
    IsClosed (π.charEigenspace χ : Set H) := by
  have hset : (π.charEigenspace χ : Set H) =
      ⋂ a : Fin N → ℤ, {v : H | π a v = (χ.eval a : ℂ) • v} := by
    ext; simp [mem_charEigenspace_iff]
  rw [hset]
  exact isClosed_iInter fun a ↦
    isClosed_eq (π a).continuous (continuous_const_smul (χ.eval a : ℂ))

end Eigenspace

section InnerProduct

variable {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every action operator of `UnitaryZNRep` preserves the inner product. -/
@[grind =]
theorem inner_apply (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v w : H) :
    ⟪π a v, π a w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (π a).inner_map_map v w

/-- Moving `π a` from the first inner-product slot to the second replaces `a` with `-a`. -/
theorem inner_apply_left (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v w : H) :
    ⟪π a v, w⟫_ℂ = ⟪v, π (-a) w⟫_ℂ := by
  have h := π.inner_apply a v (π (-a) w)
  have hinv : π a (π (-a) w) = w := by
    change (π a * π (-a)) w = w
    rw [← π.apply_add, add_neg_cancel, π.apply_zero, LinearIsometryEquiv.coe_one, id_eq]
  rwa [hinv] at h

/-- Moving `π a` from the second inner-product slot to the first replaces `a` with `-a`. -/
theorem inner_apply_right (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v w : H) :
    ⟪v, π a w⟫_ℂ = ⟪π (-a) v, w⟫_ℂ := by
  have h := π.inner_apply_left (-a) v w
  rw [neg_neg] at h
  exact h.symm

/-- **Eigenspace orthogonality**: vectors belonging to eigenspaces of distinct torus characters
`χ₁ ≠ χ₂` are orthogonal. -/
theorem inner_eq_zero_of_mem_charEigenspace_of_ne {π : UnitaryZNRep N H}
    {χ₁ χ₂ : TorusChar N} (hne : χ₁ ≠ χ₂) {v₁ v₂ : H}
    (hv₁ : v₁ ∈ π.charEigenspace χ₁) (hv₂ : v₂ ∈ π.charEigenspace χ₂) :
    ⟪v₁, v₂⟫_ℂ = 0 := by
  have hne_eval : ∃ a : Fin N → ℤ, χ₁.eval a ≠ χ₂.eval a := by
    by_contra h
    push Not at h
    exact hne (TorusChar.ext_eval h)
  obtain ⟨a, ha⟩ := hne_eval
  have hinner : (χ₁.eval a : ℂ) * ⟪v₁, v₂⟫_ℂ = (χ₂.eval a : ℂ) * ⟪v₁, v₂⟫_ℂ := by
    calc
      (χ₁.eval a : ℂ) * ⟪v₁, v₂⟫_ℂ
          = (χ₁.eval a : ℂ) * ⟪π a v₁, π a v₂⟫_ℂ := by rw [π.inner_apply]
      _ = ((χ₁.eval a : ℂ) * starRingEnd ℂ (χ₁.eval a : ℂ)) *
            ((χ₂.eval a : ℂ) * ⟪v₁, v₂⟫_ℂ) := by
            rw [hv₁ a, hv₂ a, inner_smul_left, inner_smul_right, mul_assoc, ← mul_assoc]
      _ = (χ₂.eval a : ℂ) * ⟪v₁, v₂⟫_ℂ := by
            rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]
  have hsub : ((χ₁.eval a : ℂ) - (χ₂.eval a : ℂ)) * ⟪v₁, v₂⟫_ℂ = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact hinner
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (mt Circle.coe_inj.mp ha))

end InnerProduct

section Projection

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Distinct character eigenspaces are orthogonal submodules. -/
theorem isOrtho_charEigenspace_of_ne {π : UnitaryZNRep N H} {χ₁ χ₂ : TorusChar N}
    (hne : χ₁ ≠ χ₂) :
    π.charEigenspace χ₁ ⟂ π.charEigenspace χ₂ :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ hv₁ _ hv₂ ↦
    inner_eq_zero_of_mem_charEigenspace_of_ne hne hv₁ hv₂

variable [CompleteSpace H]

/-- Every character eigenspace of a unitary `ℤ^N`-representation on a Hilbert space admits
an orthogonal projection. -/
instance instHasOrthogonalProjectionCharEigenspace
    (π : UnitaryZNRep N H) (χ : TorusChar N) :
    (π.charEigenspace χ).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ (π.charEigenspace χ)
    (isClosed_charEigenspace π χ).completeSpace_coe

/-- The orthogonal projection onto the character eigenspace `π.charEigenspace χ`, implemented
via `Submodule.starProjection`. -/
def charEigenspaceProj (π : UnitaryZNRep N H) (χ : TorusChar N) : H →L[ℂ] H :=
  (π.charEigenspace χ).starProjection

/-- Definitional expansion of `charEigenspaceProj` as `Submodule.starProjection`. -/
theorem charEigenspaceProj_def (π : UnitaryZNRep N H) (χ : TorusChar N) :
    π.charEigenspaceProj χ = (π.charEigenspace χ).starProjection := by rfl

/-- The image of `charEigenspaceProj χ` lies in `π.charEigenspace χ`. -/
theorem charEigenspaceProj_mem (π : UnitaryZNRep N H) (χ : TorusChar N) (v : H) :
    π.charEigenspaceProj χ v ∈ π.charEigenspace χ :=
  Submodule.starProjection_apply_mem _ v

/-- A vector is fixed by `charEigenspaceProj χ` if and only if it belongs to
`π.charEigenspace χ`. -/
theorem charEigenspaceProj_eq_self_iff (π : UnitaryZNRep N H) (χ : TorusChar N) {v : H} :
    π.charEigenspaceProj χ v = v ↔ v ∈ π.charEigenspace χ :=
  Submodule.starProjection_eq_self_iff

/-- Subtracting `charEigenspaceProj χ v` leaves a vector orthogonal to `π.charEigenspace χ`. -/
theorem sub_charEigenspaceProj_mem_orthogonal (π : UnitaryZNRep N H) (χ : TorusChar N)
    (v : H) :
    v - π.charEigenspaceProj χ v ∈ (π.charEigenspace χ)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal v

/-- Every unitary operator `π a` commutes with the orthogonal projection `charEigenspaceProj χ`. -/
theorem charEigenspaceProj_comm (π : UnitaryZNRep N H) (χ : TorusChar N) (a : Fin N → ℤ)
    (v : H) :
    π a (π.charEigenspaceProj χ v) = π.charEigenspaceProj χ (π a v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_).symm
  · rw [(π.charEigenspaceProj_mem χ v) a]
    exact (π.charEigenspace χ).smul_mem _ (π.charEigenspaceProj_mem χ v)
  · rw [← (π a).map_sub, π.inner_apply_left, hu (-a)]
    exact Submodule.starProjection_inner_eq_zero v _ ((π.charEigenspace χ).smul_mem _ hu)

/-- Projections onto eigenspaces of distinct characters compose to zero. -/
theorem charEigenspaceProj_comp_eq_zero_of_ne (π : UnitaryZNRep N H)
    {χ₁ χ₂ : TorusChar N} (hne : χ₁ ≠ χ₂) :
    (π.charEigenspaceProj χ₁).comp (π.charEigenspaceProj χ₂) = 0 := by
  ext v
  have h0 : ⟪π.charEigenspaceProj χ₂ v,
      π.charEigenspaceProj χ₁ (π.charEigenspaceProj χ₂ v)⟫_ℂ = 0 :=
    inner_eq_zero_of_mem_charEigenspace_of_ne hne.symm
      (π.charEigenspaceProj_mem χ₂ v) (π.charEigenspaceProj_mem χ₁ _)
  have h1 : ⟪π.charEigenspaceProj χ₂ v - π.charEigenspaceProj χ₁ (π.charEigenspaceProj χ₂ v),
      π.charEigenspaceProj χ₁ (π.charEigenspaceProj χ₂ v)⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (π.charEigenspaceProj_mem χ₁ _)
  rw [inner_sub_left, h0, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
  exact h1

end Projection

end UnitaryZNRep

/-- Inner-product characterization of `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep_iff_inner {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : (Fin N → ℤ) → (H →L[ℂ] H)) :
    IsUnitaryZNRep f ↔
      f 0 = 1 ∧ (∀ a b : Fin N → ℤ, f (a + b) = f a * f b) ∧
        ∀ a v w, ⟪f a v, f a w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp only [isUnitaryZNRep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  exact LinearMap.norm_map_iff_inner_map_map (f a)

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

/-- Positive witness: the constant identity family on `H` satisfies `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep_id (N : ℕ) (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℂ H] :
    IsUnitaryZNRep (fun _ : Fin N → ℤ ↦ ContinuousLinearMap.id ℂ H) :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Positive witness on `ℂ`: every twist of the trivial representation yields an operator family
satisfying `IsUnitaryZNRep`. -/
theorem isUnitaryZNRep_twist_trivial (N : ℕ) (χ : TorusChar N) :
    IsUnitaryZNRep ((UnitaryZNRep.trivial N ℂ).twist χ).toContinuousLinearMap :=
  ((UnitaryZNRep.trivial N ℂ).twist χ).isUnitaryZNRep

/-- Negative witness: doubling the identity on any nontrivial normed space violates
`IsUnitaryZNRep`. -/
theorem not_isUnitaryZNRep_two_smul (N : ℕ) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H] :
    ¬ IsUnitaryZNRep (fun _ : Fin N → ℤ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ H) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm := h.2.2 0 v
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_ofNat] at hnorm
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

/-- Negative homomorphism witness: for `N ≥ 1`, `a ↦ (2 ^ a 0) • id` is an additive-to-operator
group homomorphism yet fails `IsUnitaryZNRep` by violating norm preservation. -/
theorem not_isUnitaryZNRep_two_zpow (N : ℕ) [NeZero N] (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H] :
    ¬ IsUnitaryZNRep
      (fun a : Fin N → ℤ ↦ ((2 : ℂ) ^ a 0) • ContinuousLinearMap.id ℂ H) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm := h.2.2 (Pi.single 0 1) v
  simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.single_eq_same, zpow_one, norm_smul,
    Complex.norm_ofNat] at hnorm
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

/-- Separation witness for torus characters: whenever `N ≥ 1`, `TorusChar N` contains a
nontrivial character. -/
theorem exists_torusChar_ne_one (N : ℕ) [NeZero N] : ∃ χ : TorusChar N, χ ≠ 1 := by
  refine ⟨Pi.mulSingle 0 (-1 : Circle), fun h ↦ ?_⟩
  have h0 := congrArg (fun χ : TorusChar N ↦ (χ 0 : ℂ)) h
  simp only [Pi.mulSingle_eq_same, Circle.coe_neg, Circle.coe_one, Pi.one_apply] at h0
  norm_num at h0

/-- Separation witness on `ℂ`: twisting `UnitaryZNRep.trivial N ℂ` by a nontrivial character `χ`
produces a representation distinct from `trivial N ℂ` whose `1`-eigenspace collapses to `⊥`,
whereas `(trivial N ℂ).charEigenspace 1 = ⊤`. -/
theorem exists_twist_trivial_ne_trivial (N : ℕ) [NeZero N] :
    ∃ χ : TorusChar N,
      (UnitaryZNRep.trivial N ℂ).twist χ ≠ UnitaryZNRep.trivial N ℂ ∧
      ((UnitaryZNRep.trivial N ℂ).twist χ).charEigenspace 1 = ⊥ ∧
      (UnitaryZNRep.trivial N ℂ).charEigenspace 1 = ⊤ := by
  obtain ⟨χ, hχ⟩ := exists_torusChar_ne_one N
  have hne_eval : ∃ a : Fin N → ℤ, χ.eval a ≠ 1 := by
    by_contra ha
    push Not at ha
    exact hχ (TorusChar.ext_eval fun a ↦ by simp [ha a])
  obtain ⟨a, ha⟩ := hne_eval
  refine ⟨χ, ?_, ?_, UnitaryZNRep.charEigenspace_trivial_one⟩
  · intro h
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun h a) (1 : ℂ)
    simp only [UnitaryZNRep.twist_apply, UnitaryZNRep.trivial_apply,
      LinearIsometryEquiv.coe_one, id_eq, smul_eq_mul, mul_one] at h1
    exact ha (Circle.coe_eq_one.mp h1)
  · ext v
    simp only [UnitaryZNRep.mem_charEigenspace_iff, UnitaryZNRep.twist_apply,
      UnitaryZNRep.trivial_apply, LinearIsometryEquiv.coe_one, id_eq, TorusChar.one_eval,
      Circle.coe_one, smul_eq_mul, Submodule.mem_bot]
    refine ⟨fun hv ↦ ?_, fun hv b ↦ by simp [hv]⟩
    have hsub : ((χ.eval a : ℂ) - 1) * v = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact (hv a).trans (one_mul v)
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (mt Circle.coe_eq_one.mp ha))

/-- Separation witness for eigenspace orthogonality: for `N ≥ 1`, there exists a nontrivial
complex Hilbert space with two nonzero orthogonal eigenvectors belonging to distinct character
eigenspaces. -/
theorem exists_nontrivial_orthogonal_charEigenspace (N : ℕ) [NeZero N] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : Nontrivial H)
      (π : UnitaryZNRep N H) (χ₁ χ₂ : TorusChar N) (v₁ v₂ : H),
      χ₁ ≠ χ₂ ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      v₁ ∈ π.charEigenspace χ₁ ∧ v₂ ∈ π.charEigenspace χ₂ ∧ ⟪v₁, v₂⟫_ℂ = 0 := by
  obtain ⟨χ, hχ⟩ := exists_torusChar_ne_one N
  let H := WithLp 2 (ℂ × ℂ)
  let scale : Circle → H ≃ₗᵢ[ℂ] H := fun z ↦
    { toFun := fun x ↦ WithLp.toLp 2 (x.fst, (z : ℂ) * x.snd)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (mul_add _ _ _))
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (mul_left_comm _ _ _))
      invFun := fun x ↦ WithLp.toLp 2 (x.fst, (z⁻¹ : ℂ) * x.snd)
      left_inv := fun x ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by
        change (z⁻¹ : ℂ) * ((z : ℂ) * x.snd) = x.snd
        rw [← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero z), one_mul]))
      right_inv := fun x ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by
        change (z : ℂ) * ((z⁻¹ : ℂ) * x.snd) = x.snd
        rw [← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero z), one_mul]))
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp }
  let π : UnitaryZNRep N H :=
    { toMonoidHom :=
        { toFun := fun a ↦ scale (χ.eval a.toAdd)
          map_one' := LinearIsometryEquiv.ext fun x ↦ WithLp.ofLp_injective 2
            (Prod.ext rfl (by simp [scale]))
          map_mul' := fun a b ↦ LinearIsometryEquiv.ext fun x ↦ WithLp.ofLp_injective 2
            (Prod.ext rfl (by simp [scale, mul_assoc])) } }
  let v₁ : H := WithLp.toLp 2 (1, 0)
  let v₂ : H := WithLp.toLp 2 (0, 1)
  have hπ_apply : ∀ a (x : H), π a x = WithLp.toLp 2 (x.fst, (χ.eval a : ℂ) * x.snd) :=
    fun _ _ ↦ rfl
  have hv₁mem : v₁ ∈ π.charEigenspace 1 := fun a ↦
    WithLp.ofLp_injective 2 (Prod.ext (by simp [hπ_apply, v₁]) (by simp [hπ_apply, v₁]))
  have hv₂mem : v₂ ∈ π.charEigenspace χ := fun a ↦
    WithLp.ofLp_injective 2 (Prod.ext
      (by change (0 : ℂ) = (χ.eval a : ℂ) * 0; rw [mul_zero])
      (by change (χ.eval a : ℂ) * 1 = (χ.eval a : ℂ) * 1; rfl))
  refine ⟨H, inferInstance, inferInstance, inferInstance, π, 1, χ, v₁, v₂, hχ.symm,
    fun h ↦ one_ne_zero (congrArg (fun x : H ↦ x.fst) h),
    fun h ↦ one_ne_zero (congrArg (fun x : H ↦ x.snd) h),
    hv₁mem, hv₂mem, UnitaryZNRep.inner_eq_zero_of_mem_charEigenspace_of_ne hχ.symm hv₁mem hv₂mem⟩

end Witnesses

end PaperLib

end
