module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lawvere Calculus of Intensive and Extensive Quantities

Following Lawvere's algebraic calculus of intensive and extensive quantities, functions
`f ∈ A ⊆ (X → R)` represent intensive quantities (densities, potentials, observables), whereas
`R`-linear functionals `μ : A →ₗ[R] R` and `M`-valued linear maps `Φ : A →ₗ[R] M` represent
extensive quantities (masses, charges, distributions) pairing bilinearly with intensive quantities.

This module (`PaperLib.Algebra.VectorLattice.ExtensiveQuantity`) develops Dirac evaluations,
finitely supported extensive quantities with indicator separation, positivity characterizations, and
finite-domain duality without `DecidableEq` assumptions, strict positivity of linear and positive
linear maps, the intensive density action, functorial pushforwards and Lawvere–Frobenius
reciprocity, and algebraic Radon–Nikodym density uniqueness with nontrivial sharpness witnesses on
`Fin 2 → ℝ`.

## Main definitions

- `PaperLib.Submodule.diracLinearMap`, `PaperLib.Submodule.diracPositiveLinearMap`,
  `PaperLib.Subalgebra.diracAlgHom`: Dirac point-evaluation extensive quantities.
- `PaperLib.Submodule.finsuppExtensive`, `PaperLib.Finsupp.toExtensive`,
  `PaperLib.Finsupp.toPositiveExtensive`, `PaperLib.Finsupp.toExtensiveLinearEquiv`:
  finitely supported extensive functionals and finite-domain duality.
- `PaperLib.LinearMap.IsStrictlyPositive`, `PaperLib.PositiveLinearMap.IsStrictlyPositive`:
  strict positivity of linear and positive linear maps.
- `PaperLib.LinearMap.densitySMul`, `PaperLib.LinearMap.densityEndAlgHom`,
  `PaperLib.PositiveLinearMap.densitySMul`: intensive density action on extensive quantities.
- `PaperLib.AlgHom.pushforwardExtensive`, `PaperLib.Function.pushforwardExtensive`,
  `PaperLib.Function.pushforwardPositiveExtensive`: functorial pushforwards of extensive quantities.
- `PaperLib.LinearMap.finTwoSumExtensive`, `PaperLib.PositiveLinearMap.finTwoSumExtensive`,
  `PaperLib.PositiveLinearMap.finTwoDiracZero`: nontrivial witnesses on `Fin 2 → ℝ`.

## Main results

- `PaperLib.Submodule.finsuppExtensive_injective`, `PaperLib.Finsupp.toExtensive_injective`,
  `PaperLib.Submodule.nonneg_finsuppExtensive_iff`, `PaperLib.Finsupp.nonneg_toExtensive_iff`:
  indicator separation and positivity characterizations.
- `PaperLib.Subalgebra.densitySMul_diracAlgHom`, `PaperLib.AlgHom.pushforwardExtensive_densitySMul`,
  `PaperLib.Function.pushforwardExtensive_densitySMul`: Dirac eigenlaw and Lawvere–Frobenius
  reciprocity.
- `PaperLib.LinearMap.eq_of_densitySMul_eq_of_isStrictlyPositive`,
  `PaperLib.LinearMap.eq_of_densitySMul_eq_of_isStrictlyPositive_pi`,
  `PaperLib.PositiveLinearMap.eq_of_densitySMul_eq_of_isStrictlyPositive`:
  algebraic Radon–Nikodym density uniqueness.
- `PaperLib.LinearMap.exists_ne_and_densitySMul_eq_on_finTwo`: sharpness of strict positivity.

## References

- F. William Lawvere, *Categories of Space and of Quantity*, in *The Space of Mathematics*,
  De Gruyter, 1992, pp. 14–30, DOI: 10.1515/9783110870299.14.
- Laurent Schwartz, *Théorie des distributions à valeurs vectorielles. I*,
  Annales de l'Institut Fourier 7 (1957), 1–141, DOI: 10.5802/aif.68.
- Charalambos D. Aliprantis and Owen Burkinshaw, *Positive Operators*,
  Springer Netherlands, 2006, DOI: 10.1007/978-1-4020-5008-4, ISBN: 9781402050077.
- John B. Conway, *A Course in Functional Analysis*, 2nd ed., Graduate Texts in Mathematics,
  vol. 96, Springer-Verlag, New York, 1990, ISBN: 0-387-97245-5.
-/

public section

namespace PaperLib

/-! ### Dirac Evaluations and Finitely Supported Extensive Quantities -/

namespace Submodule

section Dirac

variable {R X : Type*} [Semiring R]

/-- The Dirac point-evaluation extensive quantity `δ_x^A : A →ₗ[R] R` on an `R`-submodule
`A ⊆ (X → R)` of intensive quantities, sending `f` to `f x`. -/
@[expose] def diracLinearMap (A : Submodule R (X → R)) (x : X) : Module.Dual R A where
  toFun f := (f : X → R) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `PaperLib.Submodule.diracLinearMap` equals the composition of coordinate projection with
inclusion. -/
lemma diracLinearMap_def (A : Submodule R (X → R)) (x : X) :
    diracLinearMap A x = (LinearMap.proj x).comp A.subtype := rfl

/-- Evaluating `diracLinearMap A x` at `f` returns `(f : X → R) x`. -/
@[simp, grind =] lemma diracLinearMap_apply (A : Submodule R (X → R)) (x : X) (f : A) :
    diracLinearMap A x f = (f : X → R) x := rfl

variable [PartialOrder R]

/-- When `R` is partially ordered, the Dirac evaluation on `A ⊆ (X → R)` is a positive `R`-linear
functional `A →ₚ[R] R`. -/
@[expose] def diracPositiveLinearMap (A : Submodule R (X → R)) (x : X) : A →ₚ[R] R where
  toLinearMap := diracLinearMap A x
  monotone' _ _ h := h x

/-- Definitional unfolding of `PaperLib.Submodule.diracPositiveLinearMap`. -/
lemma diracPositiveLinearMap_def (A : Submodule R (X → R)) (x : X) :
    diracPositiveLinearMap A x =
      { toLinearMap := diracLinearMap A x, monotone' := fun _ _ h ↦ h x } := rfl

/-- Evaluating `diracPositiveLinearMap A x` at `f` returns `(f : X → R) x`. -/
@[simp, grind =] lemma diracPositiveLinearMap_apply (A : Submodule R (X → R)) (x : X) (f : A) :
    diracPositiveLinearMap A x f = (f : X → R) x := rfl

/-- The underlying linear map of `diracPositiveLinearMap A x` is `diracLinearMap A x`. -/
@[simp] lemma toLinearMap_diracPositiveLinearMap (A : Submodule R (X → R)) (x : X) :
    (diracPositiveLinearMap A x).toLinearMap = diracLinearMap A x := rfl

end Dirac

end Submodule

namespace Finsupp

section Extensive

variable {R X : Type*} [CommSemiring R]

/-- The canonical `R`-linear embedding `w ↦ (f ↦ ∑_{x ∈ supp(w)} w(x) f(x))` of finitely supported
weights `X →₀ R` into the algebraic dual `Module.Dual R (X → R)` of all intensive quantities. -/
@[expose] def toExtensive : (X →₀ R) →ₗ[R] Module.Dual R (X → R) where
  toFun w :=
    { toFun := fun f ↦ w.sum fun x r ↦ r * f x
      map_add' := fun f g ↦ by simp [mul_add, Finsupp.sum_add]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum]
        congr 1; ext x r; exact mul_left_comm r c (f x) }
  map_add' w₁ w₂ := by
    ext f
    exact Finsupp.sum_add_index' (h := fun x r ↦ r * f x)
      (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' c w := by
    ext f
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.mul_sum]
    refine (Finsupp.sum_smul_index' (g := w) (b := c)
      (h := fun x r ↦ r * f x) (fun _ ↦ zero_mul _)).trans ?_
    congr 1; ext x r; exact mul_assoc c r (f x)

/-- Function coercion formula for `PaperLib.Finsupp.toExtensive w`. -/
lemma toExtensive_def (w : X →₀ R) :
    ⇑(Finsupp.toExtensive w) = fun f : X → R ↦ w.sum fun x r ↦ r * f x := rfl

/-- Evaluating `Finsupp.toExtensive w` at `f` sums `w x * f x` over the support of `w`. -/
@[simp, grind =] lemma toExtensive_apply (w : X →₀ R) (f : X → R) :
    Finsupp.toExtensive w f = w.sum fun x r ↦ r * f x := rfl

end Extensive

end Finsupp

namespace Submodule

section FinsuppExtensive

variable {R X : Type*} [CommSemiring R]

/-- The `R`-linear map sending each finitely supported weight `w : X →₀ R` to the extensive
functional `f ↦ ∑_{x ∈ supp(w)} w(x) f(x)` on an `R`-submodule `A ⊆ (X → R)`. -/
@[expose] def finsuppExtensive (A : Submodule R (X → R)) : (X →₀ R) →ₗ[R] Module.Dual R A where
  toFun w := (Finsupp.toExtensive w).comp A.subtype
  map_add' w₁ w₂ := by ext f; exact LinearMap.congr_fun (Finsupp.toExtensive.map_add w₁ w₂) f
  map_smul' c w := by ext f; exact LinearMap.congr_fun (Finsupp.toExtensive.map_smul c w) f

/-- Function coercion formula for `finsuppExtensive A w`. -/
lemma finsuppExtensive_def (A : Submodule R (X → R)) (w : X →₀ R) :
    ⇑(finsuppExtensive A w) = fun f : A ↦ w.sum fun x r ↦ r * (f : X → R) x := rfl

/-- Evaluating `finsuppExtensive A w` at `f` sums `w x * (f : X → R) x` over the support of `w`. -/
@[simp, grind =] lemma finsuppExtensive_apply (A : Submodule R (X → R)) (w : X →₀ R) (f : A) :
    finsuppExtensive A w f = w.sum fun x r ↦ r * (f : X → R) x := rfl

/-- Restricting `Finsupp.toExtensive w` along `A.subtype` yields `finsuppExtensive A w`. -/
@[simp] theorem comp_subtype_toExtensive (A : Submodule R (X → R)) (w : X →₀ R) :
    (Finsupp.toExtensive w).comp A.subtype = finsuppExtensive A w := rfl

/-- A single-point weight `Finsupp.single x r` maps under `PaperLib.Submodule.finsuppExtensive` to
`r` times the Dirac functional at `x`. -/
@[simp] theorem finsuppExtensive_single (A : Submodule R (X → R)) (x : X) (r : R) :
    finsuppExtensive A (Finsupp.single x r) = r • diracLinearMap A x := by
  ext f; simp [Finsupp.sum_single_index]

/-- The standard basis weight `Finsupp.single x 1` maps under
`PaperLib.Submodule.finsuppExtensive` to `diracLinearMap A x`. -/
theorem finsuppExtensive_single_one (A : Submodule R (X → R)) (x : X) :
    finsuppExtensive A (Finsupp.single x 1) = diracLinearMap A x := by simp

/-- When `1 ∈ A`, `finsuppExtensive A w` evaluates on `1` to the total mass
`w.sum fun _ r ↦ r`. -/
theorem finsuppExtensive_one (A : Submodule R (X → R)) (w : X →₀ R) (h1 : (1 : X → R) ∈ A) :
    finsuppExtensive A w ⟨1, h1⟩ = w.sum fun _ r ↦ r := by simp

/-- Evaluating `finsuppExtensive A w` on an indicator-like element `f ∈ A` equal to `1` at `x` and
vanishing away from `x` recovers the weight `w x`. -/
theorem finsuppExtensive_apply_indicator (A : Submodule R (X → R)) (w : X →₀ R) {x : X} {f : A}
    (hfx : (f : X → R) x = 1) (hf0 : ∀ y, y ≠ x → (f : X → R) y = 0) :
    finsuppExtensive A w f = w x := by
  rw [finsuppExtensive_apply, Finsupp.sum]
  refine (Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun hx ↦ ?_)).trans ?_
  · rw [hf0 y hyx, mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  · rw [hfx, mul_one]

/-- If `A ⊆ (X → R)` contains a single-point indicator function at every point `x : X`, then
`finsuppExtensive A` is injective. -/
theorem finsuppExtensive_injective {A : Submodule R (X → R)}
    (hA : ∀ x : X, ∃ f : A, (f : X → R) x = 1 ∧ ∀ y, y ≠ x → (f : X → R) y = 0) :
    Function.Injective (finsuppExtensive A) := by
  intro w₁ w₂ hw; ext x; obtain ⟨f, hfx, hf0⟩ := hA x
  rw [← finsuppExtensive_apply_indicator A w₁ hfx hf0,
    ← finsuppExtensive_apply_indicator A w₂ hfx hf0, hw]

variable [PartialOrder R] [IsOrderedRing R]

/-- Over an ordered commutative semiring `R`, if `A ⊆ (X → R)` contains a single-point indicator at
every point of `X`, then `finsuppExtensive A w` is nonnegative on nonnegative elements of `A` if
and only if `0 ≤ w x` for every `x : X`. -/
theorem nonneg_finsuppExtensive_iff {A : Submodule R (X → R)}
    (hA : ∀ x : X, ∃ f : A, (f : X → R) x = 1 ∧ ∀ y, y ≠ x → (f : X → R) y = 0)
    {w : X →₀ R} :
    (∀ f : A, 0 ≤ f → 0 ≤ finsuppExtensive A w f) ↔ ∀ x : X, 0 ≤ w x := by
  refine ⟨fun h x ↦ ?_, fun hw f hf ↦ ?_⟩
  · obtain ⟨f, hfx, hf0⟩ := hA x
    have hf_nonneg : (0 : A) ≤ f := fun y ↦ by
      classical
      by_cases hyx : y = x
      · rw [hyx]; exact hfx.symm ▸ zero_le_one
      · exact (hf0 y hyx).symm ▸ le_rfl
    rw [← finsuppExtensive_apply_indicator A w hfx hf0]; exact h f hf_nonneg
  · rw [finsuppExtensive_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (hf x)

end FinsuppExtensive

end Submodule

namespace Finsupp

section Extensive

variable {R X : Type*} [CommSemiring R]

/-- A single-point weight `Finsupp.single x r` maps under `PaperLib.Finsupp.toExtensive` to `r`
times `LinearMap.proj x`. -/
@[simp] theorem toExtensive_single (x : X) (r : R) :
    Finsupp.toExtensive (Finsupp.single x r) = r • LinearMap.proj x := by
  ext f; simp [Finsupp.sum_single_index]

/-- The basis weight `Finsupp.single x 1` maps under `PaperLib.Finsupp.toExtensive` to
`LinearMap.proj x`. -/
theorem toExtensive_single_one (x : X) :
    Finsupp.toExtensive (Finsupp.single x (1 : R)) = LinearMap.proj x := by simp

/-- Evaluating `Finsupp.toExtensive w` at `1` gives the total mass `w.sum fun _ r ↦ r`. -/
theorem toExtensive_apply_one (w : X →₀ R) :
    Finsupp.toExtensive w 1 = w.sum fun _ r ↦ r := by simp

/-- Evaluating `Finsupp.toExtensive w` on `⇑(Finsupp.single x r)` gives `w x * r`. -/
theorem toExtensive_apply_single (w : X →₀ R) (x : X) (r : R) :
    Finsupp.toExtensive w ⇑(Finsupp.single x r) = w x * r := by
  rw [toExtensive_apply, Finsupp.sum]
  refine (Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun hx ↦ ?_)).trans ?_
  · rw [Finsupp.single_eq_of_ne hyx, mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  · rw [Finsupp.single_eq_same]

/-- Evaluating `Finsupp.toExtensive w` on `⇑(Finsupp.single x 1)` recovers `w x`. -/
theorem toExtensive_apply_single_one (w : X →₀ R) (x : X) :
    Finsupp.toExtensive w ⇑(Finsupp.single x 1) = w x := by
  rw [toExtensive_apply_single, mul_one]

/-- `PaperLib.Finsupp.toExtensive` is unconditionally injective for every commutative semiring `R`
and carrier type `X`. -/
theorem toExtensive_injective : Function.Injective (Finsupp.toExtensive (R := R) (X := X)) := by
  intro w₁ w₂ hw; ext x
  have h := DFunLike.congr_fun hw ⇑(Finsupp.single x (1 : R))
  rwa [toExtensive_apply_single_one, toExtensive_apply_single_one] at h

variable [PartialOrder R] [IsOrderedRing R]

/-- A pointwise nonnegative finitely supported weight `w : X →₀ R` defines a bundled positive
`R`-linear extensive functional `(X → R) →ₚ[R] R`. -/
@[expose] def toPositiveExtensive (w : X →₀ R) (hw : ∀ x, 0 ≤ w x) : (X → R) →ₚ[R] R where
  toLinearMap := Finsupp.toExtensive w
  monotone' f₁ f₂ hf := by
    change w.sum (fun x r ↦ r * f₁ x) ≤ w.sum (fun x r ↦ r * f₂ x)
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (hw x)

/-- Function coercion formula for `PaperLib.Finsupp.toPositiveExtensive`. -/
lemma toPositiveExtensive_def (w : X →₀ R) (hw : ∀ x, 0 ≤ w x) :
    ⇑(toPositiveExtensive w hw) = ⇑(Finsupp.toExtensive w) := rfl

/-- Evaluating `toPositiveExtensive w hw` at `f` sums `w x * f x` over the support of `w`. -/
@[simp, grind =] lemma toPositiveExtensive_apply (w : X →₀ R) (hw : ∀ x, 0 ≤ w x) (f : X → R) :
    toPositiveExtensive w hw f = w.sum fun x r ↦ r * f x := rfl

/-- The underlying linear map of `toPositiveExtensive w hw` is `Finsupp.toExtensive w`. -/
@[simp] lemma toLinearMap_toPositiveExtensive (w : X →₀ R) (hw : ∀ x, 0 ≤ w x) :
    (toPositiveExtensive w hw).toLinearMap = Finsupp.toExtensive w := rfl

/-- Over an ordered commutative semiring `R`, `Finsupp.toExtensive w` maps nonnegative functions on
`X` to nonnegative scalars in `R` if and only if `0 ≤ w x` for every `x : X`. -/
theorem nonneg_toExtensive_iff {w : X →₀ R} :
    (∀ f : X → R, 0 ≤ f → 0 ≤ Finsupp.toExtensive w f) ↔ ∀ x : X, 0 ≤ w x := by
  refine ⟨fun h x ↦ ?_, fun hw f hf ↦ ?_⟩
  · have hf0 : (0 : X → R) ≤ ⇑(Finsupp.single x (1 : R)) := by
      intro y; classical
      rw [Pi.zero_apply, Finsupp.single_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    rw [← toExtensive_apply_single_one w x]; exact h ⇑(Finsupp.single x 1) hf0
  · rw [toExtensive_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (hf x)

end Extensive

section FiniteDuality

/-- When `X` is finite, `Finsupp.toExtensive` upgrades to an `R`-linear equivalence
`(X →₀ R) ≃ₗ[R] Module.Dual R (X → R)` whose inverse evaluates any functional `μ` at the
single-point indicators `Finsupp.single x 1`, requiring no `DecidableEq X` instance. -/
@[expose] noncomputable def toExtensiveLinearEquiv (R X : Type*) [CommSemiring R] [Fintype X] :
    (X →₀ R) ≃ₗ[R] Module.Dual R (X → R) where
  __ := Finsupp.toExtensive
  invFun μ := Finsupp.equivFunOnFinite.symm fun x ↦ μ ⇑(Finsupp.single x 1)
  left_inv w := by ext x; exact toExtensive_apply_single_one w x
  right_inv μ := by
    ext f
    have hf : (∑ x : X, f x • (⇑(Finsupp.single x (1 : R)) : X → R)) = f := by
      ext y; rw [Finset.sum_apply, Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [Finsupp.single_eq_of_ne' hxy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    calc
      Finsupp.toExtensive (Finsupp.equivFunOnFinite.symm fun x ↦ μ ⇑(Finsupp.single x 1)) f
        = ∑ x : X, μ ⇑(Finsupp.single x 1) * f x := by
            rw [toExtensive_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]; rfl
      _ = ∑ x : X, f x • μ ⇑(Finsupp.single x 1) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, mul_comm]
      _ = μ (∑ x : X, f x • (⇑(Finsupp.single x (1 : R)) : X → R)) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (μ.map_smul _ _).symm
      _ = μ f := by rw [hf]

variable {R X : Type*} [CommSemiring R] [Fintype X]

/-- Forward evaluation of `PaperLib.Finsupp.toExtensiveLinearEquiv` agrees with
`PaperLib.Finsupp.toExtensive`. -/
@[simp] theorem toExtensiveLinearEquiv_apply (w : X →₀ R) :
    Finsupp.toExtensiveLinearEquiv R X w = Finsupp.toExtensive w := rfl

/-- The underlying linear map of `PaperLib.Finsupp.toExtensiveLinearEquiv` is
`PaperLib.Finsupp.toExtensive`. -/
@[simp] theorem toLinearMap_toExtensiveLinearEquiv :
    (Finsupp.toExtensiveLinearEquiv R X).toLinearMap = Finsupp.toExtensive := rfl

/-- The inverse of `PaperLib.Finsupp.toExtensiveLinearEquiv` evaluates `μ` at
`Finsupp.single x 1`. -/
@[simp] theorem toExtensiveLinearEquiv_symm_apply (μ : Module.Dual R (X → R)) (x : X) :
    (Finsupp.toExtensiveLinearEquiv R X).symm μ x = μ ⇑(Finsupp.single x 1) := rfl

end FiniteDuality

end Finsupp

/-! ### Strict Positivity, Intensive Density Action, and Radon–Nikodym Uniqueness -/

namespace LinearMap

section StrictPositivity

variable {R E F : Type*} [Semiring R]
  [AddCommMonoid E] [PartialOrder E] [Module R E]
  [AddCommMonoid F] [PartialOrder F] [Module R F]

/-- An `R`-linear map `μ : E →ₗ[R] F` between partially ordered `R`-modules is *strictly positive*
if it maps nonnegative elements to nonnegative elements and has trivial nonnegative kernel
(`0 ≤ x` and `μ x = 0` imply `x = 0`). -/
@[expose] def IsStrictlyPositive (μ : E →ₗ[R] F) : Prop :=
  (∀ x : E, 0 ≤ x → 0 ≤ μ x) ∧ ∀ x : E, 0 ≤ x → μ x = 0 → x = 0

/-- Characterization unfolding `PaperLib.LinearMap.IsStrictlyPositive`. -/
@[grind =] lemma isStrictlyPositive_iff {μ : E →ₗ[R] F} :
    IsStrictlyPositive μ ↔ (∀ x : E, 0 ≤ x → 0 ≤ μ x) ∧ ∀ x : E, 0 ≤ x → μ x = 0 → x = 0 :=
  Iff.rfl

/-- A strictly positive linear map preserves nonnegativity. -/
theorem IsStrictlyPositive.map_nonneg {μ : E →ₗ[R] F} (hμ : IsStrictlyPositive μ) {x : E}
    (hx : 0 ≤ x) : 0 ≤ μ x := hμ.1 x hx

/-- Under a strictly positive linear map, a nonnegative element mapped to `0` must be `0`. -/
theorem IsStrictlyPositive.eq_zero_of_map_eq_zero {μ : E →ₗ[R] F} (hμ : IsStrictlyPositive μ)
    {x : E} (hx : 0 ≤ x) (h0 : μ x = 0) : x = 0 := hμ.2 x hx h0

/-- A strictly positive linear map sends strictly positive elements (`0 < x`) to strictly positive
elements (`0 < μ x`). -/
theorem IsStrictlyPositive.map_pos_of_pos {μ : E →ₗ[R] F} (hμ : IsStrictlyPositive μ) {x : E}
    (hx : 0 < x) : 0 < μ x :=
  lt_of_le_of_ne (hμ.map_nonneg hx.le) fun h0 ↦ hx.ne' (hμ.eq_zero_of_map_eq_zero hx.le h0.symm)

end StrictPositivity

section DensitySemiring

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- The intensive density action `(g • Φ)(f) = Φ(g * f)` weighting an `M`-valued extensive quantity
`Φ : A →ₗ[R] M` by an intensive element `g : A`. -/
@[expose] def densitySMul (g : A) (Φ : A →ₗ[R] M) : A →ₗ[R] M where
  toFun f := Φ (g * f)
  map_add' f₁ f₂ := by rw [mul_add, map_add]
  map_smul' r f := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

/-- Function coercion formula for `PaperLib.LinearMap.densitySMul g Φ`. -/
lemma densitySMul_def (g : A) (Φ : A →ₗ[R] M) :
    ⇑(densitySMul g Φ) = fun f : A ↦ Φ (g * f) := rfl

/-- Evaluating `PaperLib.LinearMap.densitySMul g Φ` at `f` returns `Φ (g * f)`. -/
@[simp, grind =] lemma densitySMul_apply (g : A) (Φ : A →ₗ[R] M) (f : A) :
    densitySMul g Φ f = Φ (g * f) := rfl

/-- Weighting an extensive quantity `Φ` by the unit intensive density `1` acts as the identity. -/
@[simp] theorem one_densitySMul (Φ : A →ₗ[R] M) : densitySMul (1 : A) Φ = Φ := by ext f; simp

/-- Weighting an extensive quantity `Φ` by `0 : A` yields `0`. -/
@[simp] theorem zero_densitySMul (Φ : A →ₗ[R] M) : densitySMul (0 : A) Φ = 0 := by ext f; simp

/-- Weighting the zero extensive quantity by any `g : A` yields `0`. -/
@[simp] theorem densitySMul_zero (g : A) : densitySMul g (0 : A →ₗ[R] M) = 0 := by ext; simp

/-- Additivity of `PaperLib.LinearMap.densitySMul` in the intensive density `g`. -/
theorem add_densitySMul (g₁ g₂ : A) (Φ : A →ₗ[R] M) :
    densitySMul (g₁ + g₂) Φ = densitySMul g₁ Φ + densitySMul g₂ Φ := by ext f; simp [add_mul]

/-- Additivity of `PaperLib.LinearMap.densitySMul` in the extensive quantity `Φ`. -/
theorem densitySMul_add (g : A) (Φ₁ Φ₂ : A →ₗ[R] M) :
    densitySMul g (Φ₁ + Φ₂) = densitySMul g Φ₁ + densitySMul g Φ₂ := by ext f; simp

/-- Scalar homogeneity of `PaperLib.LinearMap.densitySMul` in the intensive density `g`. -/
theorem smul_densitySMul (r : R) (g : A) (Φ : A →ₗ[R] M) :
    densitySMul (r • g) Φ = r • densitySMul g Φ := by ext f; simp

/-- Scalar homogeneity of `PaperLib.LinearMap.densitySMul` in the extensive quantity `Φ`. -/
theorem densitySMul_smul (r : R) (g : A) (Φ : A →ₗ[R] M) :
    densitySMul g (r • Φ) = r • densitySMul g Φ := by ext f; simp

/-- Weighting by `algebraMap R A r` agrees with scalar multiplication by `r : R`. -/
theorem algebraMap_densitySMul (r : R) (Φ : A →ₗ[R] M) :
    densitySMul (algebraMap R A r) Φ = r • Φ := by
  rw [Algebra.algebraMap_eq_smul_one, smul_densitySMul, one_densitySMul]

/-- Evaluating `PaperLib.LinearMap.densitySMul g Φ` at the unit `1 : A` recovers `Φ g`. -/
theorem densitySMul_apply_one (g : A) (Φ : A →ₗ[R] M) : densitySMul g Φ 1 = Φ g := by simp

end DensitySemiring

section DensityCommSemiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Multiplicative associativity `(g₁ * g₂) • Φ = g₁ • (g₂ • Φ)` of the intensive density action
over a commutative `R`-algebra `A`. -/
theorem mul_densitySMul (g₁ g₂ : A) (Φ : A →ₗ[R] M) :
    densitySMul (g₁ * g₂) Φ = densitySMul g₁ (densitySMul g₂ Φ) := by
  ext f; simp [mul_assoc, mul_left_comm]

/-- The intensive density action packaged as an `R`-algebra homomorphism
`A →ₐ[R] Module.End R (A →ₗ[R] M)`. -/
@[expose] def densityEndAlgHom : A →ₐ[R] Module.End R (A →ₗ[R] M) where
  toFun g :=
    { toFun := fun Φ ↦ densitySMul g Φ
      map_add' := densitySMul_add g
      map_smul' := fun r Φ ↦ densitySMul_smul r g Φ }
  map_one' := by ext Φ f; simp
  map_mul' g₁ g₂ := by ext Φ f; simp [mul_assoc, mul_left_comm]
  map_zero' := by ext Φ f; simp
  map_add' g₁ g₂ := by ext Φ f; simp [add_mul]
  commutes' r := by ext Φ f; simp [Algebra.algebraMap_eq_smul_one]

/-- Function coercion of `PaperLib.LinearMap.densityEndAlgHom g` is `densitySMul g`. -/
lemma densityEndAlgHom_def (g : A) :
    ⇑(densityEndAlgHom (R := R) (M := M) g) = densitySMul g := rfl

/-- Evaluating `PaperLib.LinearMap.densityEndAlgHom g` at `Φ` yields `densitySMul g Φ`. -/
@[simp, grind =] lemma densityEndAlgHom_apply (g : A) (Φ : A →ₗ[R] M) :
    densityEndAlgHom g Φ = densitySMul g Φ := rfl

end DensityCommSemiring

section RadonNikodym

variable {R A G : Type*} [CommRing R] [CommRing A] [PartialOrder A] [Algebra R A] [IsReduced A]
  [AddCommGroup G] [PartialOrder G] [Module R G]

/-- **Algebraic Radon–Nikodym density uniqueness**: over a reduced commutative `R`-algebra `A`
whose squares are nonnegative (`∀ a : A, 0 ≤ a ^ 2`), if `μ₀ : A →ₗ[R] G` is strictly positive and
`g₁, g₂ : A` induce identical weighted extensive maps `g₁ • μ₀ = g₂ • μ₀`, then `g₁ = g₂`. -/
theorem eq_of_densitySMul_eq_of_isStrictlyPositive (hsq : ∀ a : A, 0 ≤ a ^ 2)
    {μ₀ : A →ₗ[R] G} (hμ₀ : IsStrictlyPositive μ₀) {g₁ g₂ : A}
    (h : LinearMap.densitySMul g₁ μ₀ = LinearMap.densitySMul g₂ μ₀) :
    g₁ = g₂ := by
  have hd_eval : μ₀ (g₁ * (g₁ - g₂)) = μ₀ (g₂ * (g₁ - g₂)) := by
    simpa [densitySMul_apply] using DFunLike.congr_fun h (g₁ - g₂)
  have hd_sq_map : μ₀ ((g₁ - g₂) ^ 2) = 0 := by
    rw [sq, sub_mul, map_sub, sub_eq_zero]; exact hd_eval
  have hd_sq : (g₁ - g₂) ^ 2 = 0 := hμ₀.eq_zero_of_map_eq_zero (hsq (g₁ - g₂)) hd_sq_map
  exact sub_eq_zero.mp (IsReduced.eq_zero (g₁ - g₂) ⟨2, hd_sq⟩)

end RadonNikodym

section RadonNikodymPi

variable {R X G : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup G] [PartialOrder G] [Module R G]

/-- Algebraic Radon–Nikodym density uniqueness on `X → R` over a strictly ordered commutative ring
`R`: if `μ₀ : (X → R) →ₗ[R] G` is strictly positive and `g₁ • μ₀ = g₂ • μ₀`, then `g₁ = g₂`. -/
theorem eq_of_densitySMul_eq_of_isStrictlyPositive_pi {μ₀ : (X → R) →ₗ[R] G}
    (hμ₀ : IsStrictlyPositive μ₀) {g₁ g₂ : X → R}
    (h : LinearMap.densitySMul g₁ μ₀ = LinearMap.densitySMul g₂ μ₀) :
    g₁ = g₂ := by
  have : IsReduced (X → R) :=
    ⟨fun f ⟨n, hn⟩ ↦ funext fun x ↦ eq_zero_of_pow_eq_zero (congr_fun hn x)⟩
  exact eq_of_densitySMul_eq_of_isStrictlyPositive (fun f x ↦ sq_nonneg (f x)) hμ₀ h

end RadonNikodymPi

/-- The two-point sum extensive functional `μ_sum(f) = f 0 + f 1` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def finTwoSumExtensive : Module.Dual ℝ (Fin 2 → ℝ) where
  toFun f := f 0 + f 1
  map_add' f g := by simp only [Pi.add_apply]; abel
  map_smul' r f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]

/-- Evaluating `PaperLib.LinearMap.finTwoSumExtensive` at `f` gives `f 0 + f 1`. -/
@[simp, grind =]
lemma finTwoSumExtensive_apply (f : Fin 2 → ℝ) : finTwoSumExtensive f = f 0 + f 1 := rfl

/-- On the nontrivial algebra `Fin 2 → ℝ`, `PaperLib.LinearMap.finTwoSumExtensive`
(`f ↦ f 0 + f 1`) is strictly positive. -/
theorem isStrictlyPositive_finTwoSumExtensive : IsStrictlyPositive finTwoSumExtensive := by
  refine ⟨fun f hf ↦ add_nonneg (hf 0) (hf 1), fun f hf h0 ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · exact le_antisymm ((le_add_of_nonneg_right (hf 1)).trans_eq h0) (hf 0)
  · exact le_antisymm ((le_add_of_nonneg_left (hf 0)).trans_eq h0) (hf 1)

/-- Nontrivial positive witness: `Fin 2 → ℝ` admits a strictly positive `ℝ`-linear functional. -/
theorem exists_nontrivial_isStrictlyPositive :
    ∃ μ : Module.Dual ℝ (Fin 2 → ℝ), IsStrictlyPositive μ :=
  ⟨finTwoSumExtensive, isStrictlyPositive_finTwoSumExtensive⟩

/-- First-coordinate Dirac evaluation `f ↦ f 0` on `Fin 2 → ℝ` is not strictly positive. -/
theorem not_isStrictlyPositive_proj_finTwo_zero :
    ¬ IsStrictlyPositive (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := by
  intro h
  have hf_nonneg : (0 : Fin 2 → ℝ) ≤ ⇑(Finsupp.single (1 : Fin 2) (1 : ℝ)) := by
    intro i; fin_cases i <;> simp
  have hf_zero :
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
        (⇑(Finsupp.single (1 : Fin 2) (1 : ℝ))) = 0 := by simp
  have hf_eq := h.eq_zero_of_map_eq_zero hf_nonneg hf_zero
  have h1 : (⇑(Finsupp.single (1 : Fin 2) (1 : ℝ)) : Fin 2 → ℝ) 1 = 0 := congr_fun hf_eq 1
  simp at h1

/-- Sharpness of strict positivity in algebraic Radon–Nikodym uniqueness: on `Fin 2 → ℝ`, distinct
densities `g₁ ≠ g₂` satisfy `g₁ • δ_0 = g₂ • δ_0` for `δ_0(f) = f 0`. -/
theorem exists_ne_and_densitySMul_eq_on_finTwo :
    ∃ g₁ g₂ : Fin 2 → ℝ, g₁ ≠ g₂ ∧
      LinearMap.densitySMul g₁ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) =
        LinearMap.densitySMul g₂ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := by
  refine ⟨⇑(Finsupp.single (0 : Fin 2) (1 : ℝ)), 1, ?_, ?_⟩
  · intro h; have h1 := congr_fun h 1; simp at h1
  · ext f; simp

end LinearMap

namespace Subalgebra

section Dirac

variable {R X : Type*} [CommSemiring R]

/-- On an `R`-subalgebra `A ⊆ (X → R)`, point evaluation at `x : X` is an `R`-algebra homomorphism
`A →ₐ[R] R`. -/
@[expose] def diracAlgHom (A : Subalgebra R (X → R)) (x : X) : A →ₐ[R] R :=
  (Pi.evalAlgHom R (fun _ : X ↦ R) x).comp A.val

/-- `PaperLib.Subalgebra.diracAlgHom` equals the composition of `Pi.evalAlgHom` with subalgebra
inclusion. -/
lemma diracAlgHom_def (A : Subalgebra R (X → R)) (x : X) :
    diracAlgHom A x = (Pi.evalAlgHom R (fun _ : X ↦ R) x).comp A.val := rfl

/-- Evaluating `diracAlgHom A x` at `f` returns `(f : X → R) x`. -/
@[simp, grind =] lemma diracAlgHom_apply (A : Subalgebra R (X → R)) (x : X) (f : A) :
    diracAlgHom A x f = (f : X → R) x := rfl

/-- The underlying linear map of `diracAlgHom A x` is
`Submodule.diracLinearMap (Subalgebra.toSubmodule A) x`. -/
@[simp] lemma toLinearMap_diracAlgHom (A : Subalgebra R (X → R)) (x : X) :
    (diracAlgHom A x).toLinearMap = Submodule.diracLinearMap (Subalgebra.toSubmodule A) x := rfl

/-- Dirac eigenlaw: weighting `(diracAlgHom A x).toLinearMap` by `g ∈ A` multiplies the Dirac
evaluation by `(g : X → R) x`. -/
theorem densitySMul_diracAlgHom (A : Subalgebra R (X → R)) (g : A) (x : X) :
    LinearMap.densitySMul g (diracAlgHom A x).toLinearMap =
      (g : X → R) x • (diracAlgHom A x).toLinearMap := by
  ext f; exact (smul_eq_mul ((g : X → R) x) ((f : X → R) x)).symm

end Dirac

end Subalgebra

namespace PositiveLinearMap

section StrictPositivity

variable {R E F G : Type*} [Semiring R]
  [AddCommMonoid E] [PartialOrder E] [Module R E]
  [AddCommMonoid F] [PartialOrder F] [Module R F]
  [AddCommMonoid G] [PartialOrder G] [Module R G]

/-- A bundled positive `R`-linear map `μ : E →ₚ[R] F` is *strictly positive* if every nonnegative
element `x ≥ 0` satisfying `μ x = 0` is zero. -/
@[expose] def IsStrictlyPositive (μ : E →ₚ[R] F) : Prop :=
  ∀ x : E, 0 ≤ x → μ x = 0 → x = 0

/-- Characterization unfolding `PaperLib.PositiveLinearMap.IsStrictlyPositive`. -/
@[grind =] lemma isStrictlyPositive_iff {μ : E →ₚ[R] F} :
    IsStrictlyPositive μ ↔ ∀ x : E, 0 ≤ x → μ x = 0 → x = 0 := Iff.rfl

/-- Bridge characterizing `PaperLib.LinearMap.IsStrictlyPositive` on the underlying `LinearMap` of
a `PositiveLinearMap`. -/
theorem isStrictlyPositive_toLinearMap_iff (μ : E →ₚ[R] F) :
    LinearMap.IsStrictlyPositive μ.toLinearMap ↔ IsStrictlyPositive μ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ hx ↦ μ.map_nonneg hx, h⟩⟩

/-- Upgrading `PaperLib.PositiveLinearMap.IsStrictlyPositive` to
`PaperLib.LinearMap.IsStrictlyPositive`. -/
theorem IsStrictlyPositive.toLinearMap {μ : E →ₚ[R] F} (hμ : IsStrictlyPositive μ) :
    LinearMap.IsStrictlyPositive μ.toLinearMap :=
  (isStrictlyPositive_toLinearMap_iff μ).mpr hμ

/-- A strictly positive `PositiveLinearMap` maps strictly positive elements to strictly positive
elements. -/
theorem IsStrictlyPositive.map_pos_of_pos {μ : E →ₚ[R] F} (hμ : IsStrictlyPositive μ) {x : E}
    (hx : 0 < x) : 0 < μ x := hμ.toLinearMap.map_pos_of_pos hx

/-- Strict positivity of `PositiveLinearMap`s is closed under composition. -/
theorem IsStrictlyPositive.comp {ν : F →ₚ[R] G} {μ : E →ₚ[R] F} (hν : IsStrictlyPositive ν)
    (hμ : IsStrictlyPositive μ) : IsStrictlyPositive (ν.comp μ) :=
  fun x hx h0 ↦ hμ x hx (hν (μ x) (μ.map_nonneg hx) h0)

end StrictPositivity

section DensityAction

variable {R A M : Type*} [CommSemiring R] [Semiring A] [PartialOrder A] [PosMulMono A]
  [Algebra R A] [AddCommMonoid M] [PartialOrder M] [Module R M]

/-- Weighting a positive `R`-linear map `Φ : A →ₚ[R] M` by a nonnegative intensive density
`0 ≤ g` produces a positive `R`-linear map `A →ₚ[R] M`. -/
@[expose] def densitySMul (g : A) (hg : 0 ≤ g) (Φ : A →ₚ[R] M) : A →ₚ[R] M where
  toLinearMap := LinearMap.densitySMul g Φ.toLinearMap
  monotone' _ _ hf := OrderHomClass.mono Φ (mul_le_mul_of_nonneg_left hf hg)

/-- Function coercion formula for `PaperLib.PositiveLinearMap.densitySMul g hg Φ`. -/
lemma densitySMul_def (g : A) (hg : 0 ≤ g) (Φ : A →ₚ[R] M) :
    ⇑(densitySMul g hg Φ) = fun f : A ↦ Φ (g * f) := rfl

/-- Evaluating `PaperLib.PositiveLinearMap.densitySMul g hg Φ` at `f` returns `Φ (g * f)`. -/
@[simp, grind =] lemma densitySMul_apply (g : A) (hg : 0 ≤ g) (Φ : A →ₚ[R] M) (f : A) :
    densitySMul g hg Φ f = Φ (g * f) := rfl

/-- The underlying linear map of `PaperLib.PositiveLinearMap.densitySMul g hg Φ` is
`PaperLib.LinearMap.densitySMul g Φ.toLinearMap`. -/
@[simp] lemma toLinearMap_densitySMul (g : A) (hg : 0 ≤ g) (Φ : A →ₚ[R] M) :
    (densitySMul g hg Φ).toLinearMap = LinearMap.densitySMul g Φ.toLinearMap := rfl

/-- Weighting a positive extensive map `Φ` by `0 : A` yields `0`. -/
@[simp]
theorem zero_densitySMul (Φ : A →ₚ[R] M) : densitySMul (0 : A) le_rfl Φ = 0 := by ext f; simp

end DensityAction

section RadonNikodym

variable {R A G : Type*} [CommRing R] [CommRing A] [PartialOrder A] [Algebra R A] [IsReduced A]
  [AddCommGroup G] [PartialOrder G] [Module R G]

/-- Algebraic Radon–Nikodym density uniqueness for a strictly positive `μ₀ : A →ₚ[R] G`. -/
theorem eq_of_densitySMul_eq_of_isStrictlyPositive (hsq : ∀ a : A, 0 ≤ a ^ 2)
    {μ₀ : A →ₚ[R] G} (hμ₀ : IsStrictlyPositive μ₀) {g₁ g₂ : A}
    (h : LinearMap.densitySMul g₁ μ₀.toLinearMap = LinearMap.densitySMul g₂ μ₀.toLinearMap) :
    g₁ = g₂ :=
  LinearMap.eq_of_densitySMul_eq_of_isStrictlyPositive hsq hμ₀.toLinearMap h

end RadonNikodym

/-- Bundled positive `ℝ`-linear functional `μ_sum(f) = f 0 + f 1` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def finTwoSumExtensive : (Fin 2 → ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := LinearMap.finTwoSumExtensive
  monotone' _ _ hf := add_le_add (hf 0) (hf 1)

/-- Evaluating `PaperLib.PositiveLinearMap.finTwoSumExtensive` at `f` gives `f 0 + f 1`. -/
@[simp, grind =]
lemma finTwoSumExtensive_apply (f : Fin 2 → ℝ) : finTwoSumExtensive f = f 0 + f 1 := rfl

/-- The underlying linear map of `PaperLib.PositiveLinearMap.finTwoSumExtensive` is
`PaperLib.LinearMap.finTwoSumExtensive`. -/
@[simp] lemma toLinearMap_finTwoSumExtensive :
    finTwoSumExtensive.toLinearMap = LinearMap.finTwoSumExtensive := rfl

/-- `PaperLib.PositiveLinearMap.finTwoSumExtensive` is strictly positive on `Fin 2 → ℝ`. -/
theorem isStrictlyPositive_finTwoSumExtensive : IsStrictlyPositive finTwoSumExtensive :=
  (isStrictlyPositive_toLinearMap_iff finTwoSumExtensive).mp
    LinearMap.isStrictlyPositive_finTwoSumExtensive

/-- Bundled positive `ℝ`-linear Dirac functional `δ_0(f) = f 0` on `Fin 2 → ℝ`. -/
@[expose] def finTwoDiracZero : (Fin 2 → ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := LinearMap.proj 0
  monotone' _ _ hf := hf 0

/-- Evaluating `PaperLib.PositiveLinearMap.finTwoDiracZero` at `f` returns `f 0`. -/
@[simp, grind =] lemma finTwoDiracZero_apply (f : Fin 2 → ℝ) : finTwoDiracZero f = f 0 := rfl

/-- The underlying linear map of `PaperLib.PositiveLinearMap.finTwoDiracZero` is
`LinearMap.proj 0`. -/
@[simp] lemma toLinearMap_finTwoDiracZero : finTwoDiracZero.toLinearMap = LinearMap.proj 0 := rfl

/-- The positive functional `δ_0 : (Fin 2 → ℝ) →ₚ[ℝ] ℝ` is not strictly positive. -/
theorem not_isStrictlyPositive_finTwoDiracZero : ¬ IsStrictlyPositive finTwoDiracZero := by
  rw [← isStrictlyPositive_toLinearMap_iff, toLinearMap_finTwoDiracZero]
  exact LinearMap.not_isStrictlyPositive_proj_finTwo_zero

/-- Nontrivial negative witness: there exists a positive `ℝ`-linear functional on `Fin 2 → ℝ` that
is not strictly positive. -/
theorem exists_nontrivial_not_isStrictlyPositive :
    ∃ μ : (Fin 2 → ℝ) →ₚ[ℝ] ℝ, ¬ IsStrictlyPositive μ :=
  ⟨finTwoDiracZero, not_isStrictlyPositive_finTwoDiracZero⟩

end PositiveLinearMap

/-! ### Functorial Pushforward and Lawvere–Frobenius Reciprocity -/

namespace AlgHom

section Pushforward

variable {R A B C M : Type*} [CommSemiring R]
  [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [AddCommMonoid M] [Module R M]

/-- Extensive pushforward `α_* : (A →ₗ[R] M) →ₗ[R] (B →ₗ[R] M)` along an `R`-algebra homomorphism
`α : B →ₐ[R] A`, defined by precomposing `Φ` with `α`. -/
@[expose] def pushforwardExtensive (α : B →ₐ[R] A) : (A →ₗ[R] M) →ₗ[R] (B →ₗ[R] M) where
  toFun Φ := Φ.comp α.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.AlgHom.pushforwardExtensive` as precomposition with
`α.toLinearMap`. -/
lemma pushforwardExtensive_def (α : B →ₐ[R] A) (Φ : A →ₗ[R] M) :
    pushforwardExtensive α Φ = Φ.comp α.toLinearMap := rfl

/-- Evaluating `pushforwardExtensive α Φ` at `b` gives `Φ (α b)`. -/
@[simp, grind =] lemma pushforwardExtensive_apply (α : B →ₐ[R] A) (Φ : A →ₗ[R] M) (b : B) :
    pushforwardExtensive α Φ b = Φ (α b) := rfl

/-- Extensive pushforward along `AlgHom.id R A` is the identity linear map. -/
@[simp] theorem pushforwardExtensive_id :
    pushforwardExtensive (M := M) (AlgHom.id R A) = LinearMap.id := rfl

/-- Contravariance on intensive algebras induces functorial composition `(α ∘ β)_* = β_* ∘ α_*` on
extensive quantities. -/
theorem pushforwardExtensive_comp (α : B →ₐ[R] A) (β : C →ₐ[R] B) :
    pushforwardExtensive (M := M) (α.comp β) =
      (pushforwardExtensive β).comp (pushforwardExtensive α) := rfl

/-- Extensive pushforward preserves total mass: `(α_* Φ)(1) = Φ(1)`. -/
theorem pushforwardExtensive_apply_one (α : B →ₐ[R] A) (Φ : A →ₗ[R] M) :
    pushforwardExtensive α Φ 1 = Φ 1 := by simp

/-- **Lawvere–Frobenius reciprocity** (projection formula): pushing forward an extensive quantity
weighted by a pulled-back intensive density `α b` agrees with weighting `α_* Φ` by `b`. -/
theorem pushforwardExtensive_densitySMul (α : B →ₐ[R] A) (b : B) (Φ : A →ₗ[R] M) :
    pushforwardExtensive α (LinearMap.densitySMul (α b) Φ) =
      LinearMap.densitySMul b (pushforwardExtensive α Φ) := by
  ext b'; simp [← map_mul]

end Pushforward

end AlgHom

namespace Function

section Pushforward

variable {X Y Z : Type*}

/-- Covariant spatial pushforward `φ_* : ((X → R) →ₗ[R] M) →ₗ[R] ((Y → R) →ₗ[R] M)` of `M`-valued
extensive quantities along a map `φ : X → Y`, sending `Φ` to `h ↦ Φ (h ∘ φ)`. -/
@[expose] def pushforwardExtensive (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    (φ : X → Y) : ((X → R) →ₗ[R] M) →ₗ[R] ((Y → R) →ₗ[R] M) :=
  AlgHom.pushforwardExtensive
    { toFun := fun h ↦ h ∘ φ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

section LinearAPI

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Function coercion formula for `PaperLib.Function.pushforwardExtensive R M φ Φ`. -/
lemma pushforwardExtensive_def (φ : X → Y) (Φ : (X → R) →ₗ[R] M) :
    ⇑(Function.pushforwardExtensive R M φ Φ) = fun h : Y → R ↦ Φ (h ∘ φ) := rfl

/-- Evaluating `PaperLib.Function.pushforwardExtensive R M φ Φ` at `h` gives `Φ (h ∘ φ)`. -/
@[simp, grind =] lemma pushforwardExtensive_apply (φ : X → Y) (Φ : (X → R) →ₗ[R] M) (h : Y → R) :
    Function.pushforwardExtensive R M φ Φ h = Φ (h ∘ φ) := rfl

/-- Spatial extensive pushforward along `id : X → X` is the identity linear map. -/
@[simp] theorem pushforwardExtensive_id :
    Function.pushforwardExtensive R M (id : X → X) = LinearMap.id := rfl

/-- Covariant functoriality `(ψ ∘ φ)_* = ψ_* ∘ φ_*` for
`PaperLib.Function.pushforwardExtensive`. -/
theorem pushforwardExtensive_comp (ψ : Y → Z) (φ : X → Y) :
    Function.pushforwardExtensive R M (ψ ∘ φ) =
      (Function.pushforwardExtensive R M ψ).comp (Function.pushforwardExtensive R M φ) := rfl

/-- Spatial pushforward preserves total mass: `(φ_* Φ)(1) = Φ(1)`. -/
theorem pushforwardExtensive_apply_one (φ : X → Y) (Φ : (X → R) →ₗ[R] M) :
    Function.pushforwardExtensive R M φ Φ 1 = Φ 1 := rfl

/-- Spatial Lawvere–Frobenius reciprocity: `φ_*((h ∘ φ) • Φ) = h • φ_*(Φ)`. -/
theorem pushforwardExtensive_densitySMul (φ : X → Y) (h : Y → R) (Φ : (X → R) →ₗ[R] M) :
    Function.pushforwardExtensive R M φ (LinearMap.densitySMul (h ∘ φ) Φ) =
      LinearMap.densitySMul h (Function.pushforwardExtensive R M φ Φ) := by ext h'; rfl

/-- Pushing forward the Dirac coordinate evaluation `LinearMap.proj x` along `φ : X → Y` yields
`LinearMap.proj (φ x)`. -/
@[simp] theorem pushforwardExtensive_dirac (φ : X → Y) (x : X) :
    Function.pushforwardExtensive R R φ (LinearMap.proj x) = LinearMap.proj (φ x) := rfl

/-- Pushing forward `Finsupp.toExtensive (Finsupp.single x r)` along `φ : X → Y` yields
`Finsupp.toExtensive (Finsupp.single (φ x) r)`. -/
theorem pushforwardExtensive_toExtensive_single (φ : X → Y) (x : X) (r : R) :
    Function.pushforwardExtensive R R φ (Finsupp.toExtensive (Finsupp.single x r)) =
      Finsupp.toExtensive (Finsupp.single (φ x) r) := by
  simp [Finsupp.toExtensive_single]

end LinearAPI

section PositivePushforward

/-- Covariant spatial pushforward of positive `R`-linear extensive maps `(X → R) →ₚ[R] M` along
`φ : X → Y`. -/
@[expose] def pushforwardPositiveExtensive (R M : Type*) [CommSemiring R] [PartialOrder R]
    [AddCommMonoid M] [PartialOrder M] [Module R M] (φ : X → Y)
    (Φ : (X → R) →ₚ[R] M) : (Y → R) →ₚ[R] M where
  toLinearMap := Function.pushforwardExtensive R M φ Φ.toLinearMap
  monotone' _ _ hh := OrderHomClass.mono Φ fun x ↦ hh (φ x)

variable {R M : Type*} [CommSemiring R] [PartialOrder R]
  [AddCommMonoid M] [PartialOrder M] [Module R M]

/-- Function coercion formula for `PaperLib.Function.pushforwardPositiveExtensive R M φ Φ`. -/
lemma pushforwardPositiveExtensive_def (φ : X → Y) (Φ : (X → R) →ₚ[R] M) :
    ⇑(Function.pushforwardPositiveExtensive R M φ Φ) = fun h : Y → R ↦ Φ (h ∘ φ) := rfl

/-- Evaluating `PaperLib.Function.pushforwardPositiveExtensive R M φ Φ` at `h` gives
`Φ (h ∘ φ)`. -/
@[simp, grind =]
lemma pushforwardPositiveExtensive_apply (φ : X → Y) (Φ : (X → R) →ₚ[R] M) (h : Y → R) :
    Function.pushforwardPositiveExtensive R M φ Φ h = Φ (h ∘ φ) := rfl

/-- The underlying linear map of `PaperLib.Function.pushforwardPositiveExtensive R M φ Φ` is
`PaperLib.Function.pushforwardExtensive R M φ Φ.toLinearMap`. -/
@[simp] lemma toLinearMap_pushforwardPositiveExtensive (φ : X → Y) (Φ : (X → R) →ₚ[R] M) :
    (Function.pushforwardPositiveExtensive R M φ Φ).toLinearMap =
      Function.pushforwardExtensive R M φ Φ.toLinearMap := rfl

/-- Positive spatial pushforward along `id : X → X` acts as the identity. -/
@[simp] theorem pushforwardPositiveExtensive_id (Φ : (X → R) →ₚ[R] M) :
    Function.pushforwardPositiveExtensive R M (id : X → X) Φ = Φ := rfl

/-- Covariant composition law for `PaperLib.Function.pushforwardPositiveExtensive`. -/
theorem pushforwardPositiveExtensive_comp (ψ : Y → Z) (φ : X → Y) (Φ : (X → R) →ₚ[R] M) :
    Function.pushforwardPositiveExtensive R M (ψ ∘ φ) Φ =
      Function.pushforwardPositiveExtensive R M ψ
        (Function.pushforwardPositiveExtensive R M φ Φ) := rfl

end PositivePushforward

end Pushforward

end Function

end PaperLib

end
