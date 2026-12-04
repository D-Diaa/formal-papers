module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# Sesquilinear and finitely supported expansions of bilinear maps

Extending `TauCeti.LinearAlgebra.BilinearMap.Sum`, this file establishes double-sum expansion
identities for general `(σ₁, σ₂)`-sesquilinear maps and `R`-bilinear maps evaluated on finite
sums, finite linear combinations, `Finsupp.sum` combinations, and `Finsupp.linearCombination`s.

## Main declarations

- `LinearMap.apply_sum_smul_sum_smulₛₗ`: expansion of a `(σ₁, σ₂)`-sesquilinear map on two finite
  linear combinations.
- `LinearMap.apply_sum_smul_sum_smul_mul`: expansion of an `R`-bilinear map over a commutative
  semiring with product scalar coefficients `(c i * d j) • B (v i) (w j)`.
- `LinearMap.apply_sum_sum`: expansion of a `(σ₁, σ₂)`-sesquilinear map on two unscaled finite sums.
- `LinearMap.apply_finsuppSum_smul_finsuppSum_smulₛₗ`: expansion of a `(σ₁, σ₂)`-sesquilinear map
  on two finitely supported sums.
- `LinearMap.apply_finsuppSum_smul_finsuppSum_smul`: `R`-bilinear specialization for finitely
  supported sums.
- `LinearMap.apply_linearCombination_linearCombinationₛₗ`: expansion of a `(σ₁, σ₂)`-sesquilinear
  map on two `Finsupp.linearCombination`s.
- `LinearMap.apply_linearCombination_linearCombination`: `R`-bilinear specialization for
  `Finsupp.linearCombination`s.
-/

public section

namespace LinearMap

section Sesquilinear

variable {R₁ R₂ S₁ S₂ M₁ M₂ P : Type*}
  [Semiring R₁] [Semiring R₂] [Semiring S₁] [Semiring S₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid P]
  [Module R₁ M₁] [Module R₂ M₂] [Module S₁ P] [Module S₂ P] [SMulCommClass S₂ S₁ P]
  {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

section Finset

variable {ι κ : Type*}

/-- A `(σ₁, σ₂)`-sesquilinear map evaluated on two finite linear combinations expands as the double
sum of `σ₁ (c i) • σ₂ (d j) • B (v i) (w j)`. -/
theorem apply_sum_smul_sum_smulₛₗ (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P) (s : Finset ι) (t : Finset κ)
    (c : ι → R₁) (v : ι → M₁) (d : κ → R₂) (w : κ → M₂) :
    B (∑ i ∈ s, c i • v i) (∑ j ∈ t, d j • w j) =
      ∑ i ∈ s, ∑ j ∈ t, σ₁ (c i) • σ₂ (d j) • B (v i) (w j) := by
  rw [map_sum₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ₂, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ congr_arg (σ₁ (c i) • ·) ((B (v i)).map_smulₛₗ _ _)

/-- A `(σ₁, σ₂)`-sesquilinear map evaluated on two finite sums expands as the double sum over the
product index sets. -/
theorem apply_sum_sum (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P) (s : Finset ι) (t : Finset κ)
    (v : ι → M₁) (w : κ → M₂) :
    B (∑ i ∈ s, v i) (∑ j ∈ t, w j) = ∑ i ∈ s, ∑ j ∈ t, B (v i) (w j) := by
  rw [map_sum₂]
  exact Finset.sum_congr rfl fun i _ ↦ map_sum (B (v i)) w t

end Finset

section Finsupp

variable {α β : Type*}

/-- A `(σ₁, σ₂)`-sesquilinear map evaluated on two finitely supported linear combinations written
via `Finsupp.sum` expands as a double `Finsupp.sum`. -/
theorem apply_finsuppSum_smul_finsuppSum_smulₛₗ (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P)
    (f : α →₀ R₁) (v : α → M₁) (g : β →₀ R₂) (w : β → M₂) :
    B (f.sum fun a c ↦ c • v a) (g.sum fun b d ↦ d • w b) =
      f.sum fun a c ↦ g.sum fun b d ↦ σ₁ c • σ₂ d • B (v a) (w b) := by
  simp_rw [Finsupp.sum]
  exact apply_sum_smul_sum_smulₛₗ B f.support g.support f v g w

/-- A `(σ₁, σ₂)`-sesquilinear map evaluated on two `Finsupp.linearCombination`s expands as a double
`Finsupp.sum` over their supports. -/
theorem apply_linearCombination_linearCombinationₛₗ (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P)
    (v : α → M₁) (f : α →₀ R₁) (w : β → M₂) (g : β →₀ R₂) :
    B (Finsupp.linearCombination R₁ v f) (Finsupp.linearCombination R₂ w g) =
      f.sum fun a c ↦ g.sum fun b d ↦ σ₁ c • σ₂ d • B (v a) (w b) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact apply_finsuppSum_smul_finsuppSum_smulₛₗ B f v g w

end Finsupp

end Sesquilinear

section CommSemiring

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

section Finset

variable {ι κ : Type*}

/-- Over a commutative semiring `R`, an `R`-bilinear map evaluated on two finite linear
combinations expands with product scalar weights `(c i * d j) • B (v i) (w j)`. -/
theorem apply_sum_smul_sum_smul_mul (B : M →ₗ[R] N →ₗ[R] P) (s : Finset ι) (t : Finset κ)
    (c : ι → R) (v : ι → M) (d : κ → R) (w : κ → N) :
    B (∑ i ∈ s, c i • v i) (∑ j ∈ t, d j • w j) =
      ∑ i ∈ s, ∑ j ∈ t, (c i * d j) • B (v i) (w j) := by
  rw [apply_sum_smul_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm

end Finset

section Finsupp

variable {α β : Type*}

/-- Over a commutative semiring `R`, an `R`-bilinear map evaluated on two finitely supported linear
combinations written via `Finsupp.sum` expands as a double `Finsupp.sum` with product weights. -/
theorem apply_finsuppSum_smul_finsuppSum_smul (B : M →ₗ[R] N →ₗ[R] P)
    (f : α →₀ R) (v : α → M) (g : β →₀ R) (w : β → N) :
    B (f.sum fun a c ↦ c • v a) (g.sum fun b d ↦ d • w b) =
      f.sum fun a c ↦ g.sum fun b d ↦ (c * d) • B (v a) (w b) := by
  simp_rw [Finsupp.sum]
  exact apply_sum_smul_sum_smul_mul B f.support g.support f v g w

/-- Over a commutative semiring `R`, an `R`-bilinear map evaluated on two
`Finsupp.linearCombination`s expands as a double `Finsupp.sum` with product weights. -/
theorem apply_linearCombination_linearCombination (B : M →ₗ[R] N →ₗ[R] P)
    (v : α → M) (f : α →₀ R) (w : β → N) (g : β →₀ R) :
    B (Finsupp.linearCombination R v f) (Finsupp.linearCombination R w g) =
      f.sum fun a c ↦ g.sum fun b d ↦ (c * d) • B (v a) (w b) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact apply_finsuppSum_smul_finsuppSum_smul B f v g w

end Finsupp

end CommSemiring

end LinearMap
