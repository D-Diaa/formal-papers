module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.AlgebraicTopology.Duality.LefschetzDuality
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Singular.Point
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Graded Symmetry of Intersection Forms, Half-Lives-Half-Dies, and Trilinear Cup Pairings

Koszul graded symmetry, symplectic Betti and Euler parity, Lagrangian half-lives-half-dies rank
laws, Lefschetz–UCT boundary torsion vanishing, homology spheres, and symmetric trilinear
polarization laws of singular cohomological intersection forms.

## Main declarations

- `TopCat.singularIntersectionPairing_swap`, `TopCat.singularIntersectionPairing_mid_swap`,
  `TopCat.isSymm_singularIntersectionPairing_even`, `TopCat.singularIntersectionPairing_odd_swap`,
  `TopCat.two_nsmul_singularIntersectionPairing_odd_self`,
  `TopCat.isAlt_singularIntersectionPairing_odd`,
  `TopCat.isAlt_singularIntersectionPairing_odd_of_two_ne_zero`: Koszul graded symmetry, even
  symmetry, and odd skew-symmetry and alternativity of `TopCat.singularIntersectionPairing`.
- `TopologicalSpace.IsPoincareDualitySpace.even_bettiNumber_middle_of_four_mul_add_two`,
  `TopologicalSpace.IsPoincareDualitySpace.even_truncatedEulerChar_four_mul_add_two`,
  `TopologicalSpace.IsPoincareDualitySpace.even_bettiNumber_middle_of_finiteCWType`,
  `TopologicalSpace.IsPoincareDualitySpace.even_eulerChar_four_mul_add_two`,
  `AlgebraicTopology.stabilizedEulerChar`: $(4r + 2)$-dimensional Betti/Euler parity and
  connected-sum Euler stabilization.
- `LinearMap.BilinForm.IsLagrangian.finrank_range_eq_finrank_ker`,
  `LinearMap.BilinForm.IsLagrangian.two_mul_finrank_range`,
  `LinearMap.BilinForm.IsIsotropic.isLagrangian_ker_and_two_mul_finrank_range`,
  `LinearMap.BilinForm.cotangentPlane`: algebraic half-lives-half-dies and cotangent plane witness.
- `TopPair.IsLefschetzDualityPair.extToRelHomology`,
  `TopPair.IsLefschetzDualityPair.extToRelHomology_injective`,
  `TopPair.IsLefschetzDualityPair.isTorsionFree_ext_of_isTorsionFree_relHomology_one`,
  `TopPair.IsLefschetzDualityPair.subsingleton_ext_of_torsion_of_isTorsionFree_relHomology_one`,
  `TopPair.IsLefschetzDualityPair.subsingleton_ext_int_of_isAddTorsion_of_relHomology_one`,
  `TopPair.IsLefschetzDualityPair.subsingleton_ext_of_isZero_relHomology_zero`,
  `TopologicalSpace.IsHomologySphere`: Lefschetz–UCT boundary torsion vanishing and homology
  spheres.
- `TopCat.singularTrilinearCupPairing`, `LinearMap.IsSymmetricTrilinear`,
  `LinearMap.trilinearCubicEval`, `LinearMap.sphereQuatProjTrilinear`,
  `LinearMap.asymmetricRankTwoTrilinear`: trilinear cup-intersection forms, $6$-fold polarization,
  and rank-$2$ witnesses.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology Abelian
universe w

/-! ### 1. Koszul Graded Symmetry of Singular Intersection Pairings -/

namespace TopCat
section KoszulSymmetry
variable (X : TopCat.{w}) (R : Type w) [CommRing R]

private lemma braiding_comp_leftUnitor_tensorUnit :
    (β_ (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{w} R))).hom = (λ_ (𝟙_ (ModuleCat.{w} R))).hom := by
  rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id,
    Category.comp_id]

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℤ) ^ (m * m) = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [(hm.mul_left m).neg_one_pow, hm.neg_one_pow]
  · rw [(hm.mul hm).neg_one_pow, hm.neg_one_pow]

/-- **Koszul graded symmetry of the singular cohomological intersection pairing**: for $p + q = n$
and $\mu \in H_n(X; R)$, swapping the cohomology arguments multiplies the pairing by $(-1)^{pq}$. -/
theorem singularIntersectionPairing_swap (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R q p n h' μ β α =
      ((-1 : ℤ) ^ (p * q)) • X.singularIntersectionPairing R p q n h μ α β := by
  have hcup : X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom q p n h' β α =
      ((-1 : ℤ) ^ (p * q)) • X.singularCup R (λ_ (ModuleCat.of R R)).inv
        (λ_ (ModuleCat.of R R)).hom p q n h α β :=
    X.singularCup_gradedComm_tensorUnit R (braiding_comp_leftUnitor_tensorUnit R) h α β
  simp only [singularIntersectionPairing_apply, hcup, map_zsmul]; rfl

/-- **Middle-degree Koszul symmetry**: when $m + m = n$, swapping the arguments of the middle
singular intersection pairing multiplies the value by $(-1)^m$. -/
theorem singularIntersectionPairing_mid_swap (m n : ℕ) (h : m + m = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m) :
    X.singularIntersectionPairing R m m n h μ β α =
      ((-1 : ℤ) ^ m) • X.singularIntersectionPairing R m m n h μ α β := by
  rw [X.singularIntersectionPairing_swap R m m n h h μ α β, neg_one_pow_mul_self]

/-- **Symmetry in even half-dimension**: in degree $m = 2r$ with $2r + 2r = n$, the singular
intersection pairing on $H^{2r}(X; R)$ satisfies `LinearMap.IsSymm`. -/
theorem isSymm_singularIntersectionPairing_even (r n : ℕ) (h : (2 * r) + (2 * r) = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    LinearMap.IsSymm (X.singularIntersectionPairing R (2 * r) (2 * r) n h μ) :=
  ⟨fun α β ↦ by
    simp only [RingHom.id_apply]
    rw [X.singularIntersectionPairing_mid_swap R (2 * r) n h μ β α,
      (even_two_mul r).neg_one_pow, one_zsmul]⟩

/-- **Skew-symmetry in odd half-dimension**: in odd degree $m = 2r + 1$ with
$(2r + 1) + (2r + 1) = n$, swapping the arguments negates the singular intersection pairing. -/
theorem singularIntersectionPairing_odd_swap (r n : ℕ) (h : (2 * r + 1) + (2 * r + 1) = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (2 * r + 1)) :
    X.singularIntersectionPairing R (2 * r + 1) (2 * r + 1) n h μ β α =
      -X.singularIntersectionPairing R (2 * r + 1) (2 * r + 1) n h μ α β := by
  rw [X.singularIntersectionPairing_mid_swap R (2 * r + 1) n h μ α β,
    (odd_two_mul_add_one r).neg_one_pow, neg_one_zsmul]

/-- **Diagonal $2$-torsion vanishing in odd half-dimension**: for $\alpha \in H^{2r+1}(X; R)$ with
$(2r + 1) + (2r + 1) = n$, $2 \cdot \mathcal{I}_\mu(\alpha, \alpha) = 0$. -/
theorem two_nsmul_singularIntersectionPairing_odd_self (r n : ℕ)
    (h : (2 * r + 1) + (2 * r + 1) = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (2 * r + 1)) :
    (2 : ℕ) • X.singularIntersectionPairing R (2 * r + 1) (2 * r + 1) n h μ α α = 0 :=
by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr (X.singularIntersectionPairing_odd_swap R r n h μ α α)

/-- **Alternating property in odd half-dimension (`NoZeroSMulDivisors ℕ R`)**: when $R$ has no
non-zero $\mathbb{N}$-torsion, the degree-$(2r + 1)$ pairing is `LinearMap.BilinForm.IsAlt`. -/
theorem isAlt_singularIntersectionPairing_odd [NoZeroSMulDivisors ℕ R] (r n : ℕ)
    (h : (2 * r + 1) + (2 * r + 1) = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    LinearMap.BilinForm.IsAlt
      (X.singularIntersectionPairing R (2 * r + 1) (2 * r + 1) n h μ) := fun α ↦
  (smul_eq_zero.mp
    (X.two_nsmul_singularIntersectionPairing_odd_self R r n h μ α)).resolve_left (by decide)

/-- **Alternating property in odd half-dimension (`IsCancelMulZero R`, $(2 : R) \neq 0$)**: over a
commutative ring with `IsCancelMulZero` and $2 \neq 0$, the degree-$(2r + 1)$ pairing is `IsAlt`. -/
theorem isAlt_singularIntersectionPairing_odd_of_two_ne_zero [IsCancelMulZero R] (h2 : (2 : R) ≠ 0)
    (r n : ℕ) (h : (2 * r + 1) + (2 * r + 1) = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    LinearMap.BilinForm.IsAlt
      (X.singularIntersectionPairing R (2 * r + 1) (2 * r + 1) n h μ) := fun α ↦
  (mul_eq_zero.mp (by
    rw [two_mul, ← two_nsmul]
    exact X.two_nsmul_singularIntersectionPairing_odd_self R r n h μ α)).resolve_left h2

end KoszulSymmetry
end TopCat

/-! ### 2. Symplectic Betti & Euler Parity in Dimension $4r + 2$ and Euler Stabilization -/

namespace TopologicalSpace.IsPoincareDualitySpace
section SymplecticParity
variable (K : Type w) [Field K] (r : ℕ) (M : Type w) [TopologicalSpace M]

/-- **Symplectic middle Betti parity in formal dimension $4r + 2$**: on a $K$-oriented Poincaré
duality space $M$ of formal dimension $4r + 2$ over a field $K$ with $(2 : K) \neq 0$ and
finite-dimensional $H_{2r + 1}(M; K)$, the middle Betti number $b_{2r + 1}(M; K)$ is even. -/
theorem even_bettiNumber_middle_of_four_mul_add_two (h2 : (2 : K) ≠ 0)
    [IsPoincareDualitySpace K (4 * r + 2) M]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (2 * r + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of M))] :
    Even (TauCeti.bettiNumber K M (2 * r + 1)) := by
  have hm : (2 * r + 1) + (2 * r + 1) = 4 * r + 2 := by omega
  let eCap := poincareCapEquiv K (4 * r + 2) M hm
  have hperf := isPerfPair_singularIntersectionPairing K (4 * r + 2) M hm
  have halt := (TopCat.of M).isAlt_singularIntersectionPairing_odd_of_two_ne_zero K h2 r
    (4 * r + 2) hm (fundamentalClass K (4 * r + 2) M)
  have := Module.Finite.equiv eCap.symm
  rw [TauCeti.bettiNumber_def, ← eCap.finrank_eq]
  exact halt.even_finrank hperf.nondegenerate

/-- **Truncated Euler characteristic parity in formal dimension $4r + 2$**: on a $K$-oriented
Poincaré duality space $M$ of formal dimension $4r + 2$ over a field $K$ with $(2 : K) \neq 0$ and
finite-dimensional $H_{2r + 1}(M; K)$, `AlgebraicTopology.truncatedEulerChar K (4 * r + 2) M` is
even. -/
theorem even_truncatedEulerChar_four_mul_add_two (h2 : (2 : K) ≠ 0)
    [h : IsPoincareDualitySpace K (4 * r + 2) M]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (2 * r + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of M))] :
    Even (AlgebraicTopology.truncatedEulerChar K (4 * r + 2) M) := by
  obtain ⟨k, hk⟩ := even_bettiNumber_middle_of_four_mul_add_two K r M h2
  have hdim : 4 * r + 2 = 2 * (2 * r + 1) := by omega
  have hPD : IsPoincareDualitySpace K (2 * (2 * r + 1)) M := hdim ▸ h
  have hmod := truncatedEulerChar_two_mul_emod_two K (2 * r + 1) M
  rw [← hdim, hk] at hmod; exact Int.even_iff.mpr (by omega)

/-- **Middle Betti parity on finite-CW-type $(4r + 2)$-dimensional Poincaré duality spaces**: for
`[TauCeti.FiniteCWType M]` and $(2 : K) \neq 0$, $b_{2r + 1}(M; K)$ is even. -/
theorem even_bettiNumber_middle_of_finiteCWType (h2 : (2 : K) ≠ 0)
    [TauCeti.FiniteCWType M] [IsPoincareDualitySpace K (4 * r + 2) M] :
    Even (TauCeti.bettiNumber K M (2 * r + 1)) :=
  have := TauCeti.finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) (2 * r + 1)
  even_bettiNumber_middle_of_four_mul_add_two K r M h2

/-- **Topological Euler characteristic parity in formal dimension $4r + 2$**: any finite-CW-type
$K$-oriented Poincaré duality space $M$ of formal dimension $4r + 2$ over a field $K$ with
$(2 : K) \neq 0$ has even `TauCeti.eulerChar M`. -/
theorem even_eulerChar_four_mul_add_two (h2 : (2 : K) ≠ 0)
    [TauCeti.FiniteCWType M] [IsPoincareDualitySpace K (4 * r + 2) M] :
    Even (TauCeti.eulerChar M) := by
  have := TauCeti.finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) (2 * r + 1)
  rw [eulerChar_eq_truncatedEulerChar K (4 * r + 2) M]
  exact even_truncatedEulerChar_four_mul_add_two K r M h2

end SymplecticParity
end TopologicalSpace.IsPoincareDualitySpace

namespace AlgebraicTopology
section StabilizedEulerChar

/-- **Stabilized Euler characteristic** $\chi + 2(-1)^m g \in \mathbb{Z}$ of the $g$-fold connected
sum $W \# g(S^m \times S^m)$ of a $2m$-dimensional manifold $W$ of Euler characteristic $\chi$. -/
def stabilizedEulerChar (m : ℕ) (χ : ℤ) (g : ℕ) : ℤ := χ + 2 * (-1 : ℤ) ^ m * (g : ℤ)

/-- Definitional unfolding of `AlgebraicTopology.stabilizedEulerChar`. -/
theorem stabilizedEulerChar_def (m : ℕ) (χ : ℤ) (g : ℕ) :
    stabilizedEulerChar m χ g = χ + 2 * (-1 : ℤ) ^ m * (g : ℤ) := rfl

/-- Stabilizing with genus $0$ leaves the Euler characteristic unchanged. -/
@[simp, grind =] theorem stabilizedEulerChar_zero (m : ℕ) (χ : ℤ) :
    stabilizedEulerChar m χ 0 = χ := by simp [stabilizedEulerChar]

/-- Additivity of `AlgebraicTopology.stabilizedEulerChar` in the stabilization genus. -/
@[simp, grind =] theorem stabilizedEulerChar_add (m : ℕ) (χ : ℤ) (g₁ g₂ : ℕ) :
    stabilizedEulerChar m (stabilizedEulerChar m χ g₁) g₂ =
      stabilizedEulerChar m χ (g₁ + g₂) := by simp only [stabilizedEulerChar, Nat.cast_add]; ring

/-- **Signed stabilization identity**: multiplying `stabilizedEulerChar m χ g` by $(-1)^m$ shifts
$(-1)^m \chi$ positively by $2g$. -/
@[simp, grind =] theorem neg_one_pow_mul_stabilizedEulerChar (m : ℕ) (χ : ℤ) (g : ℕ) :
    (-1 : ℤ) ^ m * stabilizedEulerChar m χ g = (-1 : ℤ) ^ m * χ + 2 * (g : ℤ) := by
  rcases Nat.even_or_odd m with hm | hm <;>
    simp only [stabilizedEulerChar, hm.neg_one_pow] <;> ring

/-- Injectivity of `stabilizedEulerChar m · g` in the initial Euler characteristic $\chi$. -/
theorem stabilizedEulerChar_injective_left (m g : ℕ) :
    Function.Injective (fun χ : ℤ ↦ stabilizedEulerChar m χ g) := by
  intro χ₁ χ₂ h; dsimp only [stabilizedEulerChar] at h; omega

/-- Injectivity of `stabilizedEulerChar m χ` in the stabilization genus $g$. -/
theorem stabilizedEulerChar_injective_right (m : ℕ) (χ : ℤ) :
    Function.Injective (stabilizedEulerChar m χ) := fun g₁ g₂ h ↦ by
  have h' := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ m * x) h
  rw [neg_one_pow_mul_stabilizedEulerChar, neg_one_pow_mul_stabilizedEulerChar] at h'; omega

/-- Connected-sum stabilization preserves the Euler characteristic modulo $2$. -/
theorem stabilizedEulerChar_modEq_two (m : ℕ) (χ : ℤ) (g : ℕ) :
    stabilizedEulerChar m χ g ≡ χ [ZMOD 2] :=
  Int.modEq_iff_dvd.mpr ⟨-((-1 : ℤ) ^ m * (g : ℤ)), by simp only [stabilizedEulerChar]; ring⟩

/-- Connected-sum stabilization preserves `Even` on the Euler characteristic. -/
@[simp, grind =] theorem even_stabilizedEulerChar_iff (m : ℕ) (χ : ℤ) (g : ℕ) :
    Even (stabilizedEulerChar m χ g) ↔ Even χ := by
  simp [stabilizedEulerChar, mul_assoc, Int.even_add]

/-- **Stable genus recovery**: if stabilizing $\chi$ by $h$ copies agrees with stabilizing $\chi_0$
by $h + g$ copies, then $(-1)^m \chi = (-1)^m \chi_0 + 2g$ and $g = (-1)^m (\chi - \chi_0) / 2$. -/
theorem stabilizedEulerChar_genus_eq {m h g : ℕ} {χ χ₀ : ℤ}
    (heq : stabilizedEulerChar m χ h = stabilizedEulerChar m χ₀ (h + g)) :
    (-1 : ℤ) ^ m * χ = (-1 : ℤ) ^ m * χ₀ + 2 * (g : ℤ) ∧
      (g : ℤ) = (-1 : ℤ) ^ m * (χ - χ₀) / 2 := by
  have hmul := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ m * x) heq
  rw [neg_one_pow_mul_stabilizedEulerChar, neg_one_pow_mul_stabilizedEulerChar,
    Nat.cast_add] at hmul
  have hsub : (-1 : ℤ) ^ m * (χ - χ₀) = 2 * (g : ℤ) := by rw [mul_sub]; omega
  exact ⟨by omega, by rw [hsub, Int.mul_ediv_cancel_left _ (by decide)]⟩

private lemma stability_range_iff_of_signed_euler_eq {m g : ℕ} {χ χ₀ : ℤ} (i : ℤ)
    (hχ : (-1 : ℤ) ^ m * χ = (-1 : ℤ) ^ m * χ₀ + 2 * (g : ℤ)) :
    2 * i + 3 ≤ (g : ℤ) ↔ 4 * i + (6 + (-1 : ℤ) ^ m * χ₀) ≤ (-1 : ℤ) ^ m * χ := by omega

/-- **Homological stability range under stable Euler equivalence**: when
`stabilizedEulerChar m χ h = stabilizedEulerChar m χ₀ (h + g)`, $2i + 3 \le g$ holds if and only if
$4i + (6 + (-1)^m \chi_0) \le (-1)^m \chi$. -/
theorem stability_range_iff_of_stabilizedEulerChar_eq {m h g : ℕ} {χ χ₀ : ℤ} (i : ℤ)
    (heq : stabilizedEulerChar m χ h = stabilizedEulerChar m χ₀ (h + g)) :
    2 * i + 3 ≤ (g : ℤ) ↔ 4 * i + (6 + (-1 : ℤ) ^ m * χ₀) ≤ (-1 : ℤ) ^ m * χ :=
  stability_range_iff_of_signed_euler_eq i (stabilizedEulerChar_genus_eq heq).1

end StabilizedEulerChar
end AlgebraicTopology

/-! ### 3. Lagrangian Half-Lives-Half-Dies, Boundary Torsion Vanishing, and Homology Spheres -/

namespace LinearMap.BilinForm
section HalfLivesHalfDies
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- **Half-lives-half-dies (range equals kernel dimension)**: if $B$ is nondegenerate on
finite-dimensional $V$ and $\ker f$ is $B$-Lagrangian, then $\dim_K \mathrm{im}\,f = \dim_K \ker f$.
-/
theorem IsLagrangian.finrank_range_eq_finrank_ker {B : LinearMap.BilinForm K V} {f : V →ₗ[K] W}
    (hL : PaperLib.LinearMap.BilinForm.IsLagrangian B (LinearMap.ker f))
    (hnd : B.Nondegenerate) :
    Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.ker f) := by
  have h2 := hL.two_mul_finrank hnd; have hrn := LinearMap.finrank_range_add_finrank_ker f; omega

/-- **Half-lives-half-dies (half-dimensional image)**: if $B$ is nondegenerate on
finite-dimensional $V$ and $\ker f$ is $B$-Lagrangian, then $2 \dim_K \mathrm{im}\,f = \dim_K V$. -/
theorem IsLagrangian.two_mul_finrank_range {B : LinearMap.BilinForm K V} {f : V →ₗ[K] W}
    (hL : PaperLib.LinearMap.BilinForm.IsLagrangian B (LinearMap.ker f))
    (hnd : B.Nondegenerate) :
    2 * Module.finrank K (LinearMap.range f) = Module.finrank K V :=
  (IsLagrangian.finrank_range_eq_finrank_ker hL hnd).symm ▸ hL.two_mul_finrank hnd

/-- **Converse half-lives-half-dies**: if $B$ is nondegenerate on finite-dimensional $V$, $\ker f$
is $B$-isotropic, and $2 \dim_K \mathrm{im}\,f \le \dim_K V$, then $\ker f$ is $B$-Lagrangian and
$2 \dim_K \mathrm{im}\,f = \dim_K V$. -/
theorem IsIsotropic.isLagrangian_ker_and_two_mul_finrank_range {B : LinearMap.BilinForm K V}
    {f : V →ₗ[K] W}
    (hiso : PaperLib.LinearMap.BilinForm.IsIsotropic B (LinearMap.ker f))
    (hnd : B.Nondegenerate)
    (hle : 2 * Module.finrank K (LinearMap.range f) ≤ Module.finrank K V) :
    PaperLib.LinearMap.BilinForm.IsLagrangian B (LinearMap.ker f) ∧
      2 * Module.finrank K (LinearMap.range f) = Module.finrank K V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hmono := Submodule.finrank_mono hiso
  rw [B.finrank_orthogonal hnd (LinearMap.ker f)] at hmono
  exact ⟨hiso.isLagrangian_of_two_mul_finrank_eq hnd (by omega), by omega⟩

end HalfLivesHalfDies

section CotangentPlaneWitness
variable (K : Type*) [Field K]

/-- Canonical cotangent alternating form `LinearMap.BilinForm.cotangent K K` transported along
$K \times K^* \simeq_K K \times K$ to $K \times K$, sending $((x_1, x_2), (y_1, y_2))$ to
$y_2 x_1 - x_2 y_1$. -/
def cotangentPlane : LinearMap.BilinForm K (K × K) :=
  LinearMap.BilinForm.congr
    ((LinearEquiv.refl K K).prodCongr (LinearMap.ringLmapEquivSelf K K K))
    (PaperLib.LinearMap.BilinForm.cotangent K K)

/-- Definitional unfolding of `LinearMap.BilinForm.cotangentPlane`. -/
theorem cotangentPlane_def : cotangentPlane K = LinearMap.BilinForm.congr
    ((LinearEquiv.refl K K).prodCongr (LinearMap.ringLmapEquivSelf K K K))
    (PaperLib.LinearMap.BilinForm.cotangent K K) := rfl

/-- Coordinate evaluation of `LinearMap.BilinForm.cotangentPlane K`. -/
@[simp, grind =] theorem cotangentPlane_apply (x y : K × K) :
    cotangentPlane K x y = y.2 * x.1 - x.2 * y.1 := by simp [cotangentPlane, mul_comm]

/-- `LinearMap.BilinForm.cotangentPlane K` is an alternating bilinear form. -/
theorem isAlt_cotangentPlane : (cotangentPlane K).IsAlt := fun _ ↦ by simp [mul_comm]

/-- `LinearMap.BilinForm.cotangentPlane K` is nondegenerate. -/
theorem nondegenerate_cotangentPlane : (cotangentPlane K).Nondegenerate := by
  rw [cotangentPlane, LinearMap.BilinForm.nondegenerate_congr_iff]
  exact ⟨fun x hx ↦ Prod.ext (by simpa using hx (0, LinearMap.id))
      (LinearMap.ext fun m ↦ by simpa [neg_eq_zero] using hx (m, 0)),
    fun y hy ↦ Prod.ext (by simpa [neg_eq_zero] using hy (0, LinearMap.id))
      (LinearMap.ext fun m ↦ by simpa using hy (m, 0))⟩

/-- Active witness on $K \times K$: $\ker(\mathrm{fst} : K \times K \to K)$ is Lagrangian for
`LinearMap.BilinForm.cotangentPlane K`. -/
theorem isLagrangian_ker_fst_cotangentPlane :
    PaperLib.LinearMap.BilinForm.IsLagrangian (cotangentPlane K)
      (LinearMap.ker (LinearMap.fst K K K)) := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]; ext ⟨a, b⟩
  simp only [mem_orthogonal_iff, LinearMap.mem_ker, LinearMap.fst_apply, cotangentPlane_apply]
  exact ⟨fun h ↦ by simpa using h (0, 1) rfl, fun ha y hy ↦ by simp [ha, hy]⟩

/-- Non-vacuous rank witness for half-lives-half-dies on $K \times K$ with
`LinearMap.BilinForm.cotangentPlane K` and `LinearMap.fst K K K`. -/
theorem finrank_range_fst_eq_finrank_ker_fst :
    Module.finrank K (LinearMap.range (LinearMap.fst K K K)) =
        Module.finrank K (LinearMap.ker (LinearMap.fst K K K)) ∧
      2 * Module.finrank K (LinearMap.range (LinearMap.fst K K K)) =
        Module.finrank K (K × K) ∧
      Module.finrank K (LinearMap.range (LinearMap.fst K K K)) = 1 := by
  have hLag := isLagrangian_ker_fst_cotangentPlane K
  have hnd := nondegenerate_cotangentPlane K
  have h2 := IsLagrangian.two_mul_finrank_range hLag hnd
  have hdim : Module.finrank K (K × K) = 2 := by simp
  exact ⟨IsLagrangian.finrank_range_eq_finrank_ker hLag hnd, h2, by omega⟩

end CotangentPlaneWitness
end LinearMap.BilinForm

namespace TopPair.IsLefschetzDualityPair
section BoundaryTorsion
variable (R : Type w) [CommRing R] [∀ V : ModuleCat.{w} R, HasProjectiveDimensionLE V 1]

/-- **Composite Lefschetz–UCT homomorphism**
$\mathrm{Ext}^1_R(H_p(X; R), R) \to_R H_q(X, A; R)$ for $(p + 1) + q = d$ on an $R$-oriented
Poincaré–Lefschetz duality pair $P = (X, A)$ over a hereditary commutative ring $R$. -/
def extToRelHomology {d p q : ℕ} {P : TopPair.{w}}
    (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + q = d) :
    Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1 →ₗ[R]
      P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q :=
  have : Module.Projective R (𝟙_ (ModuleCat.{w} R)) := inferInstanceAs (Module.Projective R R)
  (hP.capAbsToRelEquiv h).toLinearMap.comp
    (P.fst.singularExtToCohomology (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) p)

/-- Definitional unfolding of `TopPair.IsLefschetzDualityPair.extToRelHomology`. -/
theorem extToRelHomology_def {d p q : ℕ} {P : TopPair.{w}}
    (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + q = d) :
    hP.extToRelHomology R h = (hP.capAbsToRelEquiv h).toLinearMap.comp
      (@TopCat.singularExtToCohomology R _ _ P.fst (𝟙_ (ModuleCat.{w} R))
        (𝟙_ (ModuleCat.{w} R)) (inferInstanceAs (Module.Projective R R)) p) := rfl

/-- Pointwise evaluation of `TopPair.IsLefschetzDualityPair.extToRelHomology`. -/
@[simp, grind =] theorem extToRelHomology_apply {d p q : ℕ} {P : TopPair.{w}}
    (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + q = d)
    (e : Abelian.Ext.{w}
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1) :
    hP.extToRelHomology R h e = hP.capAbsToRelEquiv h
      (@TopCat.singularExtToCohomology R _ _ P.fst (𝟙_ (ModuleCat.{w} R))
        (𝟙_ (ModuleCat.{w} R)) (inferInstanceAs (Module.Projective R R)) p e) := rfl

/-- **Injectivity of the Lefschetz–UCT map**: over any hereditary commutative ring $R$ (such as
$\mathbb{Z}$ or any PID via `ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`),
`hP.extToRelHomology R h` is injective whenever $(p + 1) + q = d$. -/
theorem extToRelHomology_injective {d p q : ℕ} {P : TopPair.{w}}
    (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + q = d) :
    Function.Injective (hP.extToRelHomology R h) :=
  have : Module.Projective R (𝟙_ (ModuleCat.{w} R)) := inferInstanceAs (Module.Projective R R)
  (hP.capAbsToRelEquiv h).injective.comp
    (P.fst.singularExtToCohomology_injective (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) p)

/-- **Codimension-$2$ `Ext¹` torsion-freeness**: over a hereditary integral domain $R$, if
$(p + 1) + 1 = d$ and $H_1(X, A; R)$ is $R$-torsion-free, then $\mathrm{Ext}^1_R(H_p(X; R), R)$ is
$R$-torsion-free. -/
theorem isTorsionFree_ext_of_isTorsionFree_relHomology_one [IsDomain R] {d p : ℕ}
    {P : TopPair.{w}} (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + 1 = d)
    [Module.IsTorsionFree R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) 1)] :
    Module.IsTorsionFree R
      (Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]; intro r x hrx
  have hfx : r • hP.extToRelHomology R h x = 0 := by rw [← map_smul, hrx, map_zero]
  exact (smul_eq_zero.mp hfx).imp_right fun h0 ↦
    hP.extToRelHomology_injective R h (h0.trans (map_zero _).symm)

/-- **Codimension-$2$ `Ext¹` vanishing for torsion modules**: if $H_1(X, A; R)$ is $R$-torsion-free,
$(p + 1) + 1 = d$, and every element of $\mathrm{Ext}^1_R(H_p(X; R), R)$ is annihilated by a
non-zero scalar in $R$, then $\mathrm{Ext}^1_R(H_p(X; R), R)$ is a subsingleton. -/
theorem subsingleton_ext_of_torsion_of_isTorsionFree_relHomology_one [IsDomain R] {d p : ℕ}
    {P : TopPair.{w}} (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + 1 = d)
    [Module.IsTorsionFree R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) 1)]
    (htor : ∀ e : Abelian.Ext.{w}
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1, ∃ r : R, r ≠ 0 ∧ r • e = 0) :
    Subsingleton
      (Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1) := by
  have htf := hP.isTorsionFree_ext_of_isTorsionFree_relHomology_one R h
  refine Subsingleton.intro fun x y ↦ sub_eq_zero.mp ?_
  obtain ⟨r, hr, hsub⟩ := htor (x - y)
  exact ((Module.isTorsionFree_iff_smul_eq_zero.mp htf) r (x - y) hsub).resolve_left hr

/-- **Additive-torsion `Ext¹` vanishing in characteristic zero**: over a characteristic-zero
hereditary integral domain $R$, if $H_1(X, A; R)$ is $R$-torsion-free, $(p + 1) + 1 = d$, and
$\mathrm{Ext}^1_R(H_p(X; R), R)$ satisfies `IsAddTorsion`, then it is a subsingleton. -/
theorem subsingleton_ext_of_isAddTorsion_of_relHomology_one [IsDomain R] [CharZero R] {d p : ℕ}
    {P : TopPair.{w}} (hP : TopPair.IsLefschetzDualityPair R d P) (h : (p + 1) + 1 = d)
    [Module.IsTorsionFree R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) 1)]
    (htor : IsAddTorsion
      (Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1)) :
    Subsingleton
      (Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1) :=
  hP.subsingleton_ext_of_torsion_of_isTorsionFree_relHomology_one R h fun e ↦
    let ⟨k, hk, hke⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor e)
    ⟨(k : R), Nat.cast_ne_zero.mpr hk.ne', by rwa [Nat.cast_smul_eq_nsmul]⟩

/-- **Top-codimension `Ext¹` vanishing from relative $H_0$ vanishing**: over a hereditary
commutative ring $R$, if $p + 1 = d$ and `IsZero (P.singularHomology (𝟙_ _) 0)`, then
$\mathrm{Ext}^1_R(H_p(X; R), R)$ is a subsingleton. -/
theorem subsingleton_ext_of_isZero_relHomology_zero {d p : ℕ} {P : TopPair.{w}}
    (hP : TopPair.IsLefschetzDualityPair R d P) (hp : p + 1 = d)
    (hz : IsZero (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) 0)) :
    Subsingleton
      (Abelian.Ext.{w} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) p).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst) (𝟙_ (ModuleCat.{w} R)) 1) :=
  have := ModuleCat.subsingleton_of_isZero hz
  (hP.extToRelHomology_injective R (q := 0) (by omega)).subsingleton

end BoundaryTorsion

/-- **Integral codimension-$2$ torsion vanishing (`R = ℤ`)**: for a $\mathbb{Z}$-oriented
Poincaré–Lefschetz duality pair $P = (X, A)$ of formal dimension $d = (p + 1) + 1$ with
torsion-free $H_1(X, A; \mathbb{Z})$, if $\mathrm{Ext}^1_{\mathbb{Z}}(H_p(X; \mathbb{Z}),
\mathbb{Z})$ satisfies `IsAddTorsion`, then it is a subsingleton. -/
theorem subsingleton_ext_int_of_isAddTorsion_of_relHomology_one {d p : ℕ} {P : TopPair.{0}}
    (hP : TopPair.IsLefschetzDualityPair ℤ d P) (h : (p + 1) + 1 = d)
    [Module.IsTorsionFree ℤ (P.singularHomology (C := ModuleCat.{0} ℤ) (𝟙_ (ModuleCat.{0} ℤ)) 1)]
    (htor : IsAddTorsion
      (Abelian.Ext.{0} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
          (𝟙_ (ModuleCat.{0} ℤ))).obj P.fst) (𝟙_ (ModuleCat.{0} ℤ)) 1)) :
    Subsingleton
      (Abelian.Ext.{0} (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
          (𝟙_ (ModuleCat.{0} ℤ))).obj P.fst) (𝟙_ (ModuleCat.{0} ℤ)) 1) :=
  have : ∀ V : ModuleCat.{0} ℤ, HasProjectiveDimensionLE V 1 :=
    ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing
  hP.subsingleton_ext_of_isAddTorsion_of_relHomology_one ℤ h htor

end TopPair.IsLefschetzDualityPair

namespace TopologicalSpace

/-- **$R$-homology $d$-sphere**: a topological space $X$ whose singular homology module $H_k(X; R)$
is $R$-linearly isomorphic to $H_k(S^d; R)$ (`TopCat.sphere d`) in every degree $k \in \mathbb{N}$.
-/
class IsHomologySphere (R : Type w) [CommRing R] (d : ℕ) (X : Type w) [TopologicalSpace X] :
    Prop where
  /-- Degreewise existence of an $R$-linear isomorphism $H_k(X; R) \simeq_R H_k(S^d; R)$. -/
  nonempty_linearEquiv : ∀ k : ℕ, Nonempty
    ((((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X))
      ≃ₗ[R]
    (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj
      (TopCat.sphere.{w} d)))

/-- Unfolding characterization of `TopologicalSpace.IsHomologySphere`. -/
@[simp, grind =] theorem isHomologySphere_iff (R : Type w) [CommRing R] (d : ℕ)
    (X : Type w) [TopologicalSpace X] : IsHomologySphere R d X ↔ ∀ k : ℕ, Nonempty
      ((((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X))
        ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.sphere.{w} d))) :=
  ⟨fun h ↦ h.nonempty_linearEquiv, fun h ↦ ⟨h⟩⟩

/-- Weak homotopy equivalences preserve and reflect $R$-homology $d$-spheres. -/
theorem _root_.ContinuousMap.IsWeakHomotopyEquivalence.isHomologySphere_iff
    (R : Type w) [CommRing R] (d : ℕ) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    IsHomologySphere R d X ↔ IsHomologySphere R d Y := by
  have iso (k : ℕ) :=
    have := hf.isIso_singularHomologyMap (ModuleCat.of R R) k
    (asIso (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom f))).toLinearEquiv
  exact ⟨fun ⟨h⟩ ↦ ⟨fun k ↦ ⟨(iso k).symm.trans (h k).some⟩⟩,
    fun ⟨h⟩ ↦ ⟨fun k ↦ ⟨(iso k).trans (h k).some⟩⟩⟩

/-- Homeomorphic spaces are $R$-homology $d$-spheres simultaneously. -/
theorem Homeomorph.isHomologySphere_iff (R : Type w) [CommRing R] (d : ℕ)
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsHomologySphere R d X ↔ IsHomologySphere R d Y :=
  e.toHomotopyEquiv.isWeakHomotopyEquivalence.isHomologySphere_iff R d

/-- **Betti numbers of a $K$-homology $d$-sphere** over a field $K$:
$b_k(X; K) = [k = d] + [k = 0]$. -/
theorem IsHomologySphere.bettiNumber_eq (K : Type w) [Field K] (d : ℕ)
    (X : Type w) [TopologicalSpace X] [h : IsHomologySphere K d X] (k : ℕ) :
    TauCeti.bettiNumber K X k = (if k = d then 1 else 0) + if k = 0 then 1 else 0 := by
  obtain ⟨ek⟩ := h.nonempty_linearEquiv k
  rw [TauCeti.bettiNumber_def, ek.finrank_eq,
    ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) d k]; simp

/-- **Truncated Euler characteristic of a positive-dimensional homology sphere**: for $d \ge 1$ and
any field $K$, every $K$-homology $d$-sphere $X$ satisfies $\chi_d(X; K) = 1 + (-1)^d$. -/
theorem IsHomologySphere.truncatedEulerChar_eq_of_pos (K : Type w) [Field K] {d : ℕ}
    (hd : 1 ≤ d) (X : Type w) [TopologicalSpace X] [IsHomologySphere K d X] :
    AlgebraicTopology.truncatedEulerChar K d X = 1 + (-1 : ℤ) ^ d := by
  rw [AlgebraicTopology.truncatedEulerChar_def]
  have hsum : (∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (TauCeti.bettiNumber K X k : ℤ)) =
      ∑ k ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ k * (if k = d then (1 : ℤ) else 0) +
          (-1 : ℤ) ^ k * (if k = 0 then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [IsHomologySphere.bettiNumber_eq K d X k]; push_cast; ring
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  rw [hsum, Finset.sum_add_distrib,
    Finset.sum_eq_single d (fun k _ hk ↦ by simp [hk]) (by simp),
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h h0).elim)]
  simp [add_comm]

/-- **Topological Euler characteristic of a finite-CW-type homology sphere**: for $d \ge 1$ and
any field $K$, a finite-CW-type $K$-homology $d$-sphere $X$ has $\chi(X) = 1 + (-1)^d$. -/
theorem IsHomologySphere.eulerChar_eq_of_pos (K : Type w) [Field K] {d : ℕ} (hd : 1 ≤ d)
    (X : Type w) [TopologicalSpace X] [TauCeti.FiniteCWType X] [IsHomologySphere K d X] :
    TauCeti.eulerChar X = 1 + (-1 : ℤ) ^ d := by
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularHomology X K]
  have hsupp : Function.support (fun i : ℕ ↦
      (-1 : ℤ) ^ i * (Module.finrank K
        (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of X)) : ℤ)) ⊆ ↑(Finset.range (d + 1)) := by
    intro i hi; simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hi ⊢
    by_contra! hle
    have hb : TauCeti.bettiNumber K X i = 0 := by
      rw [IsHomologySphere.bettiNumber_eq K d X i]; split_ifs <;> omega
    rw [TauCeti.bettiNumber_def] at hb; exact hi (by simp [hb])
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    ← IsHomologySphere.truncatedEulerChar_eq_of_pos K hd X,
    AlgebraicTopology.truncatedEulerChar_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.bettiNumber_def]

/-- Positive witness: `TopCat.sphere d` is an $R$-homology $d$-sphere over every commutative ring
$R$ and in every dimension $d \in \mathbb{N}$. -/
instance isHomologySphere_sphere (R : Type w) [CommRing R] (d : ℕ) :
    IsHomologySphere R d (TopCat.sphere.{w} d) := ⟨fun _ ↦ ⟨LinearEquiv.refl R _⟩⟩

/-- Negative `[Nontrivial R]` witness: `PUnit` is not an $R$-homology $d$-sphere for any
$d \in \mathbb{N}$ over any nontrivial commutative ring $R$. -/
theorem not_isHomologySphere_punit (R : Type w) [CommRing R] [Nontrivial R] (d : ℕ) :
    ¬ IsHomologySphere R d PUnit.{w + 1} := by
  rintro ⟨h⟩
  by_cases hd : d = 0
  · subst hd; obtain ⟨e0⟩ := h 0
    have h1 := ModuleCat.finrank_singularHomology_of_contractibleSpace
      (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) 0
    have h2 := ModuleCat.finrank_singularHomology_sphere (ModuleCat.of R R) 0 0
    simp only [Module.finrank_self, ↓reduceIte] at h1 h2
    have heq := e0.finrank_eq; omega
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    obtain ⟨em⟩ := h (m + 1)
    have hsub := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) (n := m + 1) (by omega))
    have hsubS := em.symm.toEquiv.subsingleton
    let eR := (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) m).app
        (TopCat.sphere.{w} (m + 1))).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso
        (ModuleCat.of R R) (m + 1)).symm.toLinearEquiv
    exact not_subsingleton R eR.toEquiv.subsingleton

end TopologicalSpace

/-! ### 4. Symmetric Trilinear Cup-Intersection Forms & Polarization -/

namespace LinearMap
section SymmetricTrilinear
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Totally symmetric trilinear map**: an $R$-trilinear map $T : M \to_R M \to_R M \to_R N$
invariant under both adjacent transpositions $(x, y, z) \mapsto (y, x, z)$ and
$(x, y, z) \mapsto (x, z, y)$. -/
def IsSymmetricTrilinear (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) : Prop :=
  ∀ x y z : M, T x y z = T y x z ∧ T x y z = T x z y

/-- Unfolding characterization of `LinearMap.IsSymmetricTrilinear`. -/
@[simp, grind =] theorem isSymmetricTrilinear_iff {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} :
    IsSymmetricTrilinear T ↔ ∀ x y z : M, T x y z = T y x z ∧ T x y z = T x z y := Iff.rfl

namespace IsSymmetricTrilinear

/-- Swapping the first two arguments of a symmetric trilinear map. -/
theorem swap_left {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) (x y z : M) :
    T x y z = T y x z := (hT x y z).1

/-- Swapping the last two arguments of a symmetric trilinear map. -/
theorem swap_right {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) (x y z : M) :
    T x y z = T x z y := (hT x y z).2

/-- Cyclic left rotation $(x, y, z) \mapsto (y, z, x)$ of a symmetric trilinear map. -/
theorem rotate_left {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) (x y z : M) :
    T x y z = T y z x := (hT.swap_left x y z).trans (hT.swap_right y x z)

/-- Cyclic right rotation $(x, y, z) \mapsto (z, x, y)$ of a symmetric trilinear map. -/
theorem rotate_right {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) (x y z : M) :
    T x y z = T z x y := (hT.rotate_left z x y).symm

/-- Swapping the first and third arguments of a symmetric trilinear map. -/
theorem swap_outer {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) (x y z : M) :
    T x y z = T z y x := (hT.rotate_left x y z).trans (hT.swap_left y z x)

/-- The zero trilinear map is symmetric. -/
theorem zero : IsSymmetricTrilinear (0 : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) := fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- The sum of two symmetric trilinear maps is symmetric. -/
theorem add {T₁ T₂ : M →ₗ[R] M →ₗ[R] M →ₗ[R] N}
    (h₁ : IsSymmetricTrilinear T₁) (h₂ : IsSymmetricTrilinear T₂) :
    IsSymmetricTrilinear (T₁ + T₂) := fun x y z ↦
  ⟨by simp [h₁.swap_left x y z, h₂.swap_left x y z],
    by simp [h₁.swap_right x y z, h₂.swap_right x y z]⟩

/-- The negation of a symmetric trilinear map is symmetric. -/
theorem neg {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) :
    IsSymmetricTrilinear (-T) := fun x y z ↦
  ⟨by simp [hT.swap_left x y z], by simp [hT.swap_right x y z]⟩

/-- The difference of two symmetric trilinear maps is symmetric. -/
theorem sub {T₁ T₂ : M →ₗ[R] M →ₗ[R] M →ₗ[R] N}
    (h₁ : IsSymmetricTrilinear T₁) (h₂ : IsSymmetricTrilinear T₂) :
    IsSymmetricTrilinear (T₁ - T₂) := fun x y z ↦
  ⟨by simp [h₁.swap_left x y z, h₂.swap_left x y z],
    by simp [h₁.swap_right x y z, h₂.swap_right x y z]⟩

/-- A scalar multiple of a symmetric trilinear map is symmetric. -/
theorem smul (r : R) {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N} (hT : IsSymmetricTrilinear T) :
    IsSymmetricTrilinear (r • T) := fun x y z ↦
  ⟨by simp [hT.swap_left x y z], by simp [hT.swap_right x y z]⟩

end IsSymmetricTrilinear

/-- **Cubic diagonal evaluation** $q_3(T)(x) := T(x, x, x) \in N$ of a trilinear map
$T : M \to_R M \to_R M \to_R N$. -/
def trilinearCubicEval (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) (x : M) : N := T x x x

/-- Definitional unfolding of `LinearMap.trilinearCubicEval`. -/
theorem trilinearCubicEval_def (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) :
    trilinearCubicEval T = fun x ↦ T x x x := rfl

/-- Pointwise evaluation of `LinearMap.trilinearCubicEval`. -/
@[simp, grind =] theorem trilinearCubicEval_apply (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) (x : M) :
    trilinearCubicEval T x = T x x x := rfl

/-- `LinearMap.trilinearCubicEval` vanishes at $0$. -/
@[grind =] theorem trilinearCubicEval_zero (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) :
    trilinearCubicEval T 0 = 0 := by simp [trilinearCubicEval]

/-- `LinearMap.trilinearCubicEval` is odd under negation. -/
@[grind =] theorem trilinearCubicEval_neg (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) (x : M) :
    trilinearCubicEval T (-x) = -trilinearCubicEval T x := by simp [trilinearCubicEval]

/-- Cubic homogeneity of `LinearMap.trilinearCubicEval` under scalar multiplication. -/
@[grind =] theorem trilinearCubicEval_smul (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N) (r : R) (x : M) :
    trilinearCubicEval T (r • x) = (r ^ 3) • trilinearCubicEval T x := by
  simp only [trilinearCubicEval_apply, map_smul, LinearMap.smul_apply, smul_smul]; congr 1; ring

/-- **Binomial expansion of the cubic form** of a symmetric trilinear map:
$T(x + y, x + y, x + y) = T(x, x, x) + 3 T(x, x, y) + 3 T(x, y, y) + T(y, y, y)$. -/
theorem IsSymmetricTrilinear.trilinearCubicEval_add {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N}
    (hT : IsSymmetricTrilinear T) (x y : M) :
    trilinearCubicEval T (x + y) =
      trilinearCubicEval T x + (3 : R) • T x x y + (3 : R) • T x y y +
        trilinearCubicEval T y := by
  simp only [trilinearCubicEval_apply, map_add, LinearMap.add_apply]
  rw [(hT.rotate_right x x y).symm, hT.swap_right x y x, hT.swap_left y x y, hT.swap_outer y y x]
  have h3 (v : N) : (3 : R) • v = v + v + v := by
    rw [show (3 : R) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
  rw [h3 (T x x y), h3 (T x y y)]; abel

/-- **$6$-fold polarization identity** for symmetric trilinear maps: the alternating sum of cubic
evaluations on subsums of $(x, y, z)$ recovers $(6 : R) \cdot T(x, y, z)$. -/
theorem IsSymmetricTrilinear.six_smul_eq_polarize {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] N}
    (hT : IsSymmetricTrilinear T) (x y z : M) :
    trilinearCubicEval T (x + y + z) - trilinearCubicEval T (x + y) -
        trilinearCubicEval T (x + z) - trilinearCubicEval T (y + z) +
        trilinearCubicEval T x + trilinearCubicEval T y + trilinearCubicEval T z =
      (6 : R) • T x y z := by
  rw [hT.trilinearCubicEval_add (x + y) z, hT.trilinearCubicEval_add x y,
    hT.trilinearCubicEval_add x z, hT.trilinearCubicEval_add y z]
  simp only [map_add, LinearMap.add_apply, smul_add]; rw [hT.swap_left y x z]
  have h6 : (6 : R) • T x y z = (3 : R) • T x y z + (3 : R) • T x y z := by
    rw [← add_smul]; congr 1; ring
  rw [h6]; abel

end SymmetricTrilinear
end LinearMap

namespace TopCat
section TrilinearCupPairing
variable (X : TopCat.{w}) (R : Type w) [CommRing R]

/-- **Singular trilinear cup-intersection pairing**: for $p + q = pq$, $pq + r = n$, and
$\mu \in H_n(X; R)$, `X.singularTrilinearCupPairing R p q r pq n hpq hn μ` sends
$(\alpha, \beta, \gamma)$ to $\langle (\alpha \smile \beta) \smile \gamma, \mu \rangle$. -/
def singularTrilinearCupPairing (p q r pq n : ℕ) (hpq : p + q = pq) (hn : pq + r = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p →ₗ[R]
      X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q →ₗ[R]
        X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r →ₗ[R] R :=
  LinearMap.compr₂
    (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q pq hpq)
    (X.singularIntersectionPairing R pq r n hn μ)

/-- Definitional unfolding of `TopCat.singularTrilinearCupPairing`. -/
theorem singularTrilinearCupPairing_def (p q r pq n : ℕ) (hpq : p + q = pq) (hn : pq + r = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularTrilinearCupPairing R p q r pq n hpq hn μ =
      LinearMap.compr₂
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q pq hpq)
        (X.singularIntersectionPairing R pq r n hn μ) := rfl

/-- Pointwise evaluation of `TopCat.singularTrilinearCupPairing` via `singularKronecker` and
`singularCup`. -/
@[simp, grind =] theorem singularTrilinearCupPairing_apply (p q r pq n : ℕ) (hpq : p + q = pq)
    (hn : pq + r = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q)
    (γ : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r) :
    X.singularTrilinearCupPairing R p q r pq n hpq hn μ α β γ =
      X.singularKronecker R n
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom pq r n hn
          (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
            p q pq hpq α β) γ) μ := rfl

/-- **Cup-associativity equality**:
$\langle (\alpha \smile \beta) \smile \gamma, \mu \rangle =
\langle \alpha \smile (\beta \smile \gamma), \mu \rangle$. -/
theorem singularTrilinearCupPairing_eq_right_assoc {p q r pq qr n : ℕ}
    (hpq : p + q = pq) (hn : pq + r = n) (hqr : q + r = qr) (hn' : p + qr = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q)
    (γ : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r) :
    X.singularTrilinearCupPairing R p q r pq n hpq hn μ α β γ =
      X.singularIntersectionPairing R p qr n hn' μ α
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          q r qr hqr β γ) := by
  simp only [singularTrilinearCupPairing_apply, singularIntersectionPairing_apply]
  have hassoc :
      X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom pq r n hn
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q pq hpq α β) γ =
      X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p qr n hn' α
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom q r qr hqr β γ) :=
    X.singularCup_assoc R (R₁ := 𝟙_ (ModuleCat.{w} R)) (R₂ := 𝟙_ (ModuleCat.{w} R))
      (R₃ := 𝟙_ (ModuleCat.{w} R)) (T₁₂ := 𝟙_ (ModuleCat.{w} R)) (T₂₃ := 𝟙_ (ModuleCat.{w} R))
      (T := 𝟙_ (ModuleCat.{w} R)) (M₁ := 𝟙_ (ModuleCat.{w} R)) (M₂ := 𝟙_ (ModuleCat.{w} R))
      (M₃ := 𝟙_ (ModuleCat.{w} R)) (M₁₂ := 𝟙_ (ModuleCat.{w} R)) (M₂₃ := 𝟙_ (ModuleCat.{w} R))
      (P := 𝟙_ (ModuleCat.{w} R)) (by monoidal) (by monoidal) hpq hn hqr hn' α β γ
  rw [hassoc]

/-- **First adjacent transposition invariance in even degree**: when `Even p`,
$\langle (\alpha \smile \beta) \smile \gamma, \mu \rangle =
\langle (\beta \smile \alpha) \smile \gamma, \mu \rangle$. -/
theorem singularTrilinearCupPairing_swap_left_of_even {p pq n : ℕ} (hp : Even p)
    (hpq : p + p = pq) (hn : pq + p = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α β γ : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    X.singularTrilinearCupPairing R p p p pq n hpq hn μ α β γ =
      X.singularTrilinearCupPairing R p p p pq n hpq hn μ β α γ := by
  have hcup : X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
      p p pq hpq β α =
      ((-1 : ℤ) ^ (p * p)) • X.singularCup R (λ_ (ModuleCat.of R R)).inv
        (λ_ (ModuleCat.of R R)).hom p p pq hpq α β :=
    X.singularCup_gradedComm_tensorUnit R (braiding_comp_leftUnitor_tensorUnit R) hpq α β
  rw [(hp.mul_left p).neg_one_pow, one_zsmul] at hcup
  simp only [singularTrilinearCupPairing_apply, hcup]

/-- **Second adjacent transposition invariance in even degree**: when `Even p`, cup associativity
and graded commutativity yield
$\langle (\alpha \smile \beta) \smile \gamma, \mu \rangle =
\langle (\alpha \smile \gamma) \smile \beta, \mu \rangle$. -/
theorem singularTrilinearCupPairing_swap_right_of_even {p pq n : ℕ} (hp : Even p)
    (hpq : p + p = pq) (hn : pq + p = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α β γ : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    X.singularTrilinearCupPairing R p p p pq n hpq hn μ α β γ =
      X.singularTrilinearCupPairing R p p p pq n hpq hn μ α γ β := by
  have hn' : p + pq = n := by omega
  rw [X.singularTrilinearCupPairing_eq_right_assoc R hpq hn hpq hn' μ α β γ,
    X.singularTrilinearCupPairing_eq_right_assoc R hpq hn hpq hn' μ α γ β]
  have hcup : X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
      p p pq hpq γ β =
      ((-1 : ℤ) ^ (p * p)) • X.singularCup R (λ_ (ModuleCat.of R R)).inv
        (λ_ (ModuleCat.of R R)).hom p p pq hpq β γ :=
    X.singularCup_gradedComm_tensorUnit R (braiding_comp_leftUnitor_tensorUnit R) hpq β γ
  rw [(hp.mul_left p).neg_one_pow, one_zsmul] at hcup; rw [hcup]

/-- **Total $\mathfrak{S}_3$-symmetry in degree $p = 2k$ ($n = 6k$)**: for $p = 2k$, $pq = 4k$, and
$n = 6k$, `X.singularTrilinearCupPairing` on $H^{2k}(X; R)$ satisfies
`LinearMap.IsSymmetricTrilinear`. -/
theorem isSymmetricTrilinear_singularTrilinearCupPairing_two_mul (k : ℕ)
    {pq n : ℕ} (hpq : 2 * k + 2 * k = pq) (hn : pq + 2 * k = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    LinearMap.IsSymmetricTrilinear
      (X.singularTrilinearCupPairing R (2 * k) (2 * k) (2 * k) pq n hpq hn μ) := fun α β γ ↦
  ⟨X.singularTrilinearCupPairing_swap_left_of_even R (even_two_mul k) hpq hn μ α β γ,
    X.singularTrilinearCupPairing_swap_right_of_even R (even_two_mul k) hpq hn μ α β γ⟩

end TrilinearCupPairing
end TopCat

namespace LinearMap
section TrilinearWitnesses
variable (R : Type*) [CommRing R]

/-- **Rank-$2$ non-diagonal symmetric trilinear form** ($S^4 \times \mathbb{H}P^2$ degree-$4$ cup
intersection model) on $R \times R$, sending $(x, y, z)$ to
$x_1 (y_1 z_2 + y_2 z_1) + x_2 y_1 z_1$. -/
def sphereQuatProjTrilinear : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y ↦ (LinearMap.lsmul R R (x.1 * y.1)).comp (LinearMap.snd R R R) +
      (LinearMap.lsmul R R (x.1 * y.2 + x.2 * y.1)).comp (LinearMap.fst R R R))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)

/-- Definitional unfolding of `LinearMap.sphereQuatProjTrilinear`. -/
theorem sphereQuatProjTrilinear_def (x y z : R × R) :
    sphereQuatProjTrilinear R x y z = (x.1 * y.1) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 := rfl

/-- Expanded coordinate formula for `LinearMap.sphereQuatProjTrilinear`. -/
@[simp, grind =] theorem sphereQuatProjTrilinear_apply (x y z : R × R) :
    sphereQuatProjTrilinear R x y z = x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * y.1 * z.1 := by
  rw [sphereQuatProjTrilinear_def]; ring

/-- `LinearMap.sphereQuatProjTrilinear R` is totally symmetric (`IsSymmetricTrilinear`) over every
commutative ring $R$. -/
theorem isSymmetricTrilinear_sphereQuatProjTrilinear :
    IsSymmetricTrilinear (sphereQuatProjTrilinear R) := fun x y z ↦
  ⟨by simp only [sphereQuatProjTrilinear_apply]; ring,
    by simp only [sphereQuatProjTrilinear_apply]; ring⟩

/-- The cubic diagonal form of `LinearMap.sphereQuatProjTrilinear R` evaluates to $3 x_1^2 x_2$. -/
theorem trilinearCubicEval_sphereQuatProjTrilinear (x : R × R) :
    trilinearCubicEval (sphereQuatProjTrilinear R) x = 3 * x.1 ^ 2 * x.2 := by
  simp only [trilinearCubicEval_apply, sphereQuatProjTrilinear_apply]; ring

/-- The cubic form of `sphereQuatProjTrilinear R` vanishes on the first basis vector $(1, 0)$. -/
@[grind =] theorem trilinearCubicEval_sphereQuatProjTrilinear_inl :
    trilinearCubicEval (sphereQuatProjTrilinear R) (1, 0) = 0 := by
  rw [trilinearCubicEval_sphereQuatProjTrilinear]; ring

/-- The cubic form of `sphereQuatProjTrilinear R` vanishes on the second basis vector $(0, 1)$. -/
@[grind =] theorem trilinearCubicEval_sphereQuatProjTrilinear_inr :
    trilinearCubicEval (sphereQuatProjTrilinear R) (0, 1) = 0 := by
  rw [trilinearCubicEval_sphereQuatProjTrilinear]; ring

/-- Mixed basis evaluation of `sphereQuatProjTrilinear R` equals $1$. -/
@[grind =] theorem sphereQuatProjTrilinear_mixed_basis_eq_one :
    sphereQuatProjTrilinear R (1, 0) (1, 0) (0, 1) = 1 := by simp

/-- **Strict non-diagonality over $\mathbb{Z}$**: `LinearMap.sphereQuatProjTrilinear ℤ` cannot be
represented as $a x_1 y_1 z_1 + b x_2 y_2 z_2$ for any $a, b \in \mathbb{Z}$. -/
theorem not_exists_diagonal_eq_sphereQuatProjTrilinear_int :
    ¬ ∃ a b : ℤ, ∀ x y z : ℤ × ℤ,
      sphereQuatProjTrilinear ℤ x y z = a * x.1 * y.1 * z.1 + b * x.2 * y.2 * z.2 := by
  rintro ⟨a, b, h⟩; have hm := h (1, 0) (1, 0) (0, 1); simp at hm

/-- **Asymmetric rank-$2$ trilinear map** $(x, y, z) \mapsto x_1 y_1 z_2$ on $R \times R$. -/
def asymmetricRankTwoTrilinear : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y ↦ (LinearMap.lsmul R R (x.1 * y.1)).comp (LinearMap.snd R R R))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring)

/-- Definitional unfolding of `LinearMap.asymmetricRankTwoTrilinear`. -/
theorem asymmetricRankTwoTrilinear_def (x y z : R × R) :
    asymmetricRankTwoTrilinear R x y z = (x.1 * y.1) * z.2 := rfl

/-- Coordinate evaluation of `LinearMap.asymmetricRankTwoTrilinear`. -/
@[simp, grind =] theorem asymmetricRankTwoTrilinear_apply (x y z : R × R) :
    asymmetricRankTwoTrilinear R x y z = x.1 * y.1 * z.2 := rfl

/-- Negative `[Nontrivial R]` witness: over every nontrivial commutative ring $R$,
`LinearMap.asymmetricRankTwoTrilinear R` fails `LinearMap.IsSymmetricTrilinear`. -/
theorem not_isSymmetricTrilinear_asymmetricRankTwoTrilinear [Nontrivial R] :
    ¬ IsSymmetricTrilinear (asymmetricRankTwoTrilinear R) := by
  rw [isSymmetricTrilinear_iff]; intro h
  have hr := (h (1, 0) (1, 0) (0, 1)).2; simp at hr

end TrilinearWitnesses
end LinearMap

end
