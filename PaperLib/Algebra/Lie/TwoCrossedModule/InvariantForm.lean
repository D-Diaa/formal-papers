module

public import PaperLib.Algebra.Lie.TwoCrossedModule.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.Sl2.Killing

import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Invariant Bilinear Forms and Adjoint Operators on 2-Crossed Modules of Lie Algebras

This module develops the theory of **invariant bilinear forms** on 2-crossed modules of Lie
algebras over arbitrary commutative rings, establishes the Heisenberg obstruction and Euclidean
sharpness theorem separating `G`-invariance of `formL` from `ad`-invariance on `L`, constructs
Wang's six adjoint operators `sigma`, `kappa`, `eta₁`, `eta₂`, `alphaStar`, and `betaStar` over
finite-dimensional Lie algebras over a field, and proves their Killing-form specialization:

1. **Invariant forms (`LieAlgebra.TwoCrossedModule.InvariantForm`)**: bundles symmetric bilinear
   forms `(formG, formH, formL)` with `ad`-invariant `formG` and `G`-skew `actH` and `actL`,
   descent of `ad`-invariance to `H` under `IsCrossedBase`
   (`lieInvariant_formH_of_isCrossedBase`), and descent to `L` under skew-symmetry of `inducedAct`
   (`lieInvariant_formL_of_inducedAct_skew`, `lieInvariant_formL_of_peifferLift_eq_zero`,
   `lieInvariant_formL_of_β_eq_zero`).
2. **Heisenberg obstruction and Euclidean sharpness**: over any `[CommRing R]`, every symmetric
   `ad`-invariant bilinear form on `TauCeti.heisenberg R` annihilates `heisenbergZ R`, ruling out
   nondegenerate symmetric `ad`-invariant forms over `[Nontrivial R]` and `[Field K]`, whereas
   `heisenbergEuclideanForm` on `heisenbergTwoCrossed ℝ` has all three component forms
   nondegenerate and positive-definite on `H` and `L`, satisfies `IsCrossedBase`, and has
   `¬ formL.lieInvariant (TauCeti.heisenberg ℝ)`.
3. **Adjoint operators and Killing-form specialization**: over `[Field K]` under
   finite-dimensionality and nondegeneracy, constructs `sigma`, `kappa`, `eta₁`, `eta₂`,
   `alphaStar`, and `betaStar`, proves antisymmetry, `G`-equivariance, and dual complex identities,
   and proves `sigma y y' = ⁅y, y'⁆` and `kappa z z' = ⁅z, z'⁆` for `killingForm K G` under
   `[LieAlgebra.IsKilling K G]` on `selfId K G` (witnessed on `LieAlgebra.SpecialLinear.sl (Fin 2)
   ℚ`).

## Main declarations

* `LieAlgebra.TwoCrossedModule.InvariantForm`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.lieInvariant_formH_of_isCrossedBase`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.lieInvariant_formL_of_inducedAct_skew`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.lieInvariant_formL_of_peifferLift_eq_zero`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.lieInvariant_formL_of_β_eq_zero`.
* `LieAlgebra.TwoCrossedModule.apply_heisenbergZ_left_eq_zero_of_isSymm_of_lieInvariant`,
  `LieAlgebra.TwoCrossedModule.not_nondegenerate_of_isSymm_of_lieInvariant_heisenberg`,
  `LieAlgebra.TwoCrossedModule.not_exists_nondegenerate_symm_lieInvariant_heisenberg`,
  `LieAlgebra.TwoCrossedModule.heisenbergInvariantForm`,
  `LieAlgebra.TwoCrossedModule.heisenbergEuclideanForm`,
  `LieAlgebra.TwoCrossedModule.heisenbergEuclideanForm_sharpness`.
* `LieAlgebra.TwoCrossedModule.InvariantForm.sigma`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.sigma_swap`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.kappa`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.kappa_swap`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.eta₁`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.eta₂`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.alphaStar`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.betaStar`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.betaStar_comp_alphaStar`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.sigma_β_left`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.eta₁_β_add_eta₂_β`.
* `LieAlgebra.TwoCrossedModule.InvariantForm.sigma_eq_lie_of_actH_eq_ad`,
  `LieAlgebra.TwoCrossedModule.InvariantForm.kappa_eq_lie_of_actL_eq_ad`,
  `LieAlgebra.TwoCrossedModule.killingInvariantFormOfAdjoint`,
  `LieAlgebra.TwoCrossedModule.selfIdKillingForm`,
  `LieAlgebra.TwoCrossedModule.selfIdKillingForm_sigma_apply`,
  `LieAlgebra.TwoCrossedModule.selfIdKillingForm_kappa_apply`,
  `LieAlgebra.TwoCrossedModule.selfIdKillingForm_sigma_sl2_ne_zero`.
-/

@[expose] public section

namespace LieAlgebra.TwoCrossedModule

/-! ### 1. Invariant bilinear forms and descent of `ad`-invariance -/

/-- An **invariant bilinear form** on a 2-crossed module `T : TwoCrossedModule R L H G` consists of
symmetric `R`-bilinear forms `(formG, formH, formL)` on `(G, H, L)` such that `formG` is
`ad`-invariant on `G`, each `T.actH x` is skew-symmetric with respect to `formH`, and each
`T.actL x` is skew-symmetric with respect to `formL`. -/
@[ext]
structure InvariantForm {R L H G : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H] [LieRing G] [LieAlgebra R G]
    (T : TwoCrossedModule R L H G) where
  /-- The symmetric bilinear form on the base Lie algebra `G`. -/
  formG : LinearMap.BilinForm R G
  /-- The symmetric bilinear form on the middle Lie algebra `H`. -/
  formH : LinearMap.BilinForm R H
  /-- The symmetric bilinear form on the top Lie algebra `L`. -/
  formL : LinearMap.BilinForm R L
  /-- Symmetry of `formG`. -/
  symmG : formG.IsSymm
  /-- Symmetry of `formH`. -/
  symmH : formH.IsSymm
  /-- Symmetry of `formL`. -/
  symmL : formL.IsSymm
  /-- `ad`-invariance of `formG`: `formG ⁅x, x'⁆ x'' = -formG x' ⁅x, x''⁆`. -/
  lieInvariant_formG : formG.lieInvariant G
  /-- `G`-skew-symmetry on `H`: `formH (x · y₁) y₂ = -formH y₁ (x · y₂)`. -/
  actH_skew : ∀ (x : G) (y₁ y₂ : H), formH (T.actH x y₁) y₂ = -formH y₁ (T.actH x y₂)
  /-- `G`-skew-symmetry on `L`: `formL (x · z₁) z₂ = -formL z₁ (x · z₂)`. -/
  actL_skew : ∀ (x : G) (z₁ z₂ : L), formL (T.actL x z₁) z₂ = -formL z₁ (T.actL x z₂)

namespace InvariantForm

section CommRing

variable {R L H G : Type*} [CommRing R]
variable [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H] [LieRing G] [LieAlgebra R G]
variable {T : TwoCrossedModule R L H G} (F : T.InvariantForm)

/-- Symmetry of `F.formG`. -/
theorem formG_comm (x x' : G) : F.formG x x' = F.formG x' x := F.symmG.eq x x'

/-- Symmetry of `F.formH`. -/
theorem formH_comm (y y' : H) : F.formH y y' = F.formH y' y := F.symmH.eq y y'

/-- Symmetry of `F.formL`. -/
theorem formL_comm (z z' : L) : F.formL z z' = F.formL z' z := F.symmL.eq z z'

/-- `ad`-skewness of `F.formG`: `F.formG ⁅x, x'⁆ x'' = -F.formG x' ⁅x, x''⁆`. -/
theorem formG_lie_left (x x' x'' : G) : F.formG ⁅x, x'⁆ x'' = -F.formG x' ⁅x, x''⁆ :=
  F.lieInvariant_formG x x' x''

/-- Right `ad`-skewness of `F.formG`: `F.formG x' ⁅x, x''⁆ = -F.formG ⁅x, x'⁆ x''`. -/
theorem formG_lie_right (x x' x'' : G) : F.formG x' ⁅x, x''⁆ = -F.formG ⁅x, x'⁆ x'' := by
  rw [F.formG_lie_left, neg_neg]

/-- Cyclic invariance of `F.formG`: `F.formG ⁅x', x''⁆ x = F.formG ⁅x, x'⁆ x''`. -/
theorem formG_lie_cyclic (x x' x'' : G) : F.formG ⁅x', x''⁆ x = F.formG ⁅x, x'⁆ x'' :=
  F.lieInvariant_formG.apply_lie_cyclic F.symmG x x' x''

/-- Swapping `y` and `y'` in `F.formH y (T.actH x y')` negates the pairing. -/
theorem formH_actH_swap (x : G) (y y' : H) :
    F.formH y (T.actH x y') = -F.formH y' (T.actH x y) := by
  rw [F.symmH.eq y (T.actH x y'), F.actH_skew x y' y]

/-- Moving `T.actH x` from the right to the left of `F.formH` negates the pairing. -/
theorem formH_actH_right (x : G) (y y' : H) :
    F.formH y (T.actH x y') = -F.formH (T.actH x y) y' := by rw [F.actH_skew x y y', neg_neg]

/-- Swapping `z` and `z'` in `F.formL z (T.actL x z')` negates the pairing. -/
theorem formL_actL_swap (x : G) (z z' : L) :
    F.formL z (T.actL x z') = -F.formL z' (T.actL x z) := by
  rw [F.symmL.eq z (T.actL x z'), F.actL_skew x z' z]

/-- Moving `T.actL x` from the right to the left of `F.formL` negates the pairing. -/
theorem formL_actL_right (x : G) (z z' : L) :
    F.formL z (T.actL x z') = -F.formL (T.actL x z) z' := by rw [F.actL_skew x z z', neg_neg]

/-- When `T` satisfies `IsCrossedBase`, `F.formH` is automatically `ad`-invariant on `H`. -/
theorem lieInvariant_formH_of_isCrossedBase (h : T.IsCrossedBase) : F.formH.lieInvariant H := by
  intro y y₁ y₂; rw [← h y y₁, ← h y y₂]; exact F.actH_skew (T.α y) y₁ y₂

/-- Whenever Ellis's induced `H`-action `T.inducedAct` is skew-symmetric with respect to `F.formL`,
`F.formL` is `ad`-invariant on `L`. -/
theorem lieInvariant_formL_of_inducedAct_skew
    (hskew : ∀ (y : H) (z₁ z₂ : L),
      F.formL (T.inducedAct y z₁) z₂ = -F.formL z₁ (T.inducedAct y z₂)) :
    F.formL.lieInvariant L := by
  intro z z₁ z₂; rw [← T.inducedAct_β z z₁, ← T.inducedAct_β z z₂]; exact hskew (T.β z) z₁ z₂

/-- If `T.peifferLift = 0`, then `F.formL` is `ad`-invariant on `L`. -/
theorem lieInvariant_formL_of_peifferLift_eq_zero (h : T.peifferLift = 0) :
    F.formL.lieInvariant L :=
  F.lieInvariant_formL_of_inducedAct_skew fun y z₁ z₂ ↦ by simp [T.inducedAct_apply, h]

/-- If `T.β = 0`, then `F.formL` is `ad`-invariant on `L`. -/
theorem lieInvariant_formL_of_β_eq_zero (h : T.β = 0) : F.formL.lieInvariant L :=
  F.lieInvariant_formL_of_inducedAct_skew fun y z₁ z₂ ↦ by simp [T.inducedAct_apply, h]

end CommRing

end InvariantForm

/-! ### 2. Heisenberg obstruction and Euclidean sharpness theorem -/

section HeisenbergSharpness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over **any** commutative ring `R`, every `ad`-invariant bilinear form `B` on
`TauCeti.heisenberg R` annihilates `TauCeti.heisenbergZ R` on the right. -/
theorem apply_heisenbergZ_right_eq_zero_of_lieInvariant {R : Type*} [CommRing R]
    {B : LinearMap.BilinForm R (TauCeti.heisenberg R)}
    (hB : B.lieInvariant (TauCeti.heisenberg R)) (A : TauCeti.heisenberg R) :
    B A (TauCeti.heisenbergZ R) = 0 := by
  have hx : B (TauCeti.heisenbergX R) (TauCeti.heisenbergZ R) = 0 := by
    have h := hB (TauCeti.heisenbergX R) (TauCeti.heisenbergX R) (TauCeti.heisenbergY R)
    rwa [lie_self, map_zero, LinearMap.zero_apply, TauCeti.lie_heisenbergX_heisenbergY,
      eq_comm, neg_eq_zero] at h
  have hy : B (TauCeti.heisenbergY R) (TauCeti.heisenbergZ R) = 0 := by
    have h := hB (TauCeti.heisenbergY R) (TauCeti.heisenbergY R) (TauCeti.heisenbergX R)
    rw [lie_self, map_zero, LinearMap.zero_apply, TauCeti.lie_heisenbergY_heisenbergX,
      map_neg, neg_neg] at h
    exact h.symm
  have hz : B (TauCeti.heisenbergZ R) (TauCeti.heisenbergZ R) = 0 := by
    have h := hB (TauCeti.heisenbergX R) (TauCeti.heisenbergY R) (TauCeti.heisenbergZ R)
    rwa [TauCeti.lie_heisenbergX_heisenbergY, TauCeti.lie_heisenbergZ, map_zero, neg_zero] at h
  rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  simp [hx, hy, hz]

/-- Over **any** commutative ring `R`, every symmetric `ad`-invariant bilinear form `B` on
`TauCeti.heisenberg R` vanishes identically on `TauCeti.heisenbergZ R`. -/
theorem apply_heisenbergZ_left_eq_zero_of_isSymm_of_lieInvariant {R : Type*} [CommRing R]
    {B : LinearMap.BilinForm R (TauCeti.heisenberg R)} (hBs : B.IsSymm)
    (hB : B.lieInvariant (TauCeti.heisenberg R)) (A : TauCeti.heisenberg R) :
    B (TauCeti.heisenbergZ R) A = 0 := by
  rw [hBs.eq]; exact apply_heisenbergZ_right_eq_zero_of_lieInvariant hB A

/-- `TauCeti.heisenbergZ R` lies in the kernel of every symmetric `ad`-invariant bilinear form on
`TauCeti.heisenberg R`. -/
theorem heisenbergZ_mem_ker_of_isSymm_of_lieInvariant {R : Type*} [CommRing R]
    {B : LinearMap.BilinForm R (TauCeti.heisenberg R)} (hBs : B.IsSymm)
    (hB : B.lieInvariant (TauCeti.heisenberg R)) : TauCeti.heisenbergZ R ∈ LinearMap.ker B := by
  rw [LinearMap.mem_ker]; ext A
  exact apply_heisenbergZ_left_eq_zero_of_isSymm_of_lieInvariant hBs hB A

/-- Over any nontrivial commutative ring `R`, no symmetric `ad`-invariant bilinear form on
`TauCeti.heisenberg R` is nondegenerate. -/
theorem not_nondegenerate_of_isSymm_of_lieInvariant_heisenberg {R : Type*} [CommRing R]
    [Nontrivial R] {B : LinearMap.BilinForm R (TauCeti.heisenberg R)} (hBs : B.IsSymm)
    (hB : B.lieInvariant (TauCeti.heisenberg R)) : ¬ B.Nondegenerate :=
  fun hnd ↦ TauCeti.heisenbergZ_ne_zero
    (hnd.1 (TauCeti.heisenbergZ R)
      (apply_heisenbergZ_left_eq_zero_of_isSymm_of_lieInvariant hBs hB))

/-- Over any field `K`, no nondegenerate symmetric `ad`-invariant bilinear form exists on
`TauCeti.heisenberg K`. -/
theorem not_exists_nondegenerate_symm_lieInvariant_heisenberg (K : Type*) [Field K] :
    ¬ ∃ B : LinearMap.BilinForm K (TauCeti.heisenberg K),
      B.IsSymm ∧ B.lieInvariant (TauCeti.heisenberg K) ∧ B.Nondegenerate :=
  fun ⟨_, hBs, hB, hnd⟩ ↦ not_nondegenerate_of_isSymm_of_lieInvariant_heisenberg hBs hB hnd

/-- Standard coordinate dot-product bilinear form on `AbelianLie (R × R)`. -/
def abelianPairDotForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (AbelianLie (R × R)) :=
  LinearMap.mk₂ R (fun u v ↦ u.val.1 * v.val.1 + u.val.2 * v.val.2)
    (fun u₁ u₂ v ↦ by simp only [AbelianLie.val_add, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by
      simp only [AbelianLie.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [AbelianLie.val_add, Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by
      simp only [AbelianLie.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional evaluation of `abelianPairDotForm`. -/
theorem abelianPairDotForm_def (R : Type*) [CommRing R] (u v : AbelianLie (R × R)) :
    abelianPairDotForm R u v = u.val.1 * v.val.1 + u.val.2 * v.val.2 := rfl

@[simp, grind =] theorem abelianPairDotForm_apply (R : Type*) [CommRing R]
    (u v : AbelianLie (R × R)) :
    abelianPairDotForm R u v = u.val.1 * v.val.1 + u.val.2 * v.val.2 := rfl

/-- `abelianPairDotForm R` is symmetric over every commutative ring `R`. -/
theorem isSymm_abelianPairDotForm (R : Type*) [CommRing R] : (abelianPairDotForm R).IsSymm :=
  ⟨fun u v ↦ by simp only [abelianPairDotForm_apply]; ring⟩

/-- `abelianPairDotForm R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_abelianPairDotForm (R : Type*) [CommRing R] :
    (abelianPairDotForm R).Nondegenerate := by
  refine (isSymm_abelianPairDotForm R).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
  have h1 : u.val.1 = 0 := by simpa using hu ⟨(1, 0)⟩
  have h2 : u.val.2 = 0 := by simpa using hu ⟨(0, 1)⟩
  exact AbelianLie.ext (Prod.ext h1 h2)

/-- Standard coordinate dot-product bilinear form on `TauCeti.heisenberg R` in the basis
`(x, y, z)`. -/
def heisenbergDotForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (TauCeti.heisenberg R) :=
  LinearMap.mk₂ R
    (fun A B ↦
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1 +
        (A : Matrix (Fin 3) (Fin 3) R) 1 2 * (B : Matrix (Fin 3) (Fin 3) R) 1 2 +
        (A : Matrix (Fin 3) (Fin 3) R) 0 2 * (B : Matrix (Fin 3) (Fin 3) R) 0 2)
    (fun A₁ A₂ B ↦ by simp only [AddMemClass.coe_add, Matrix.add_apply]; ring)
    (fun c A B ↦ by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)
    (fun A B₁ B₂ ↦ by simp only [AddMemClass.coe_add, Matrix.add_apply]; ring)
    (fun c A B ↦ by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)

/-- Definitional evaluation of `heisenbergDotForm`. -/
theorem heisenbergDotForm_def (R : Type*) [CommRing R] (A B : TauCeti.heisenberg R) :
    heisenbergDotForm R A B =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1 +
        (A : Matrix (Fin 3) (Fin 3) R) 1 2 * (B : Matrix (Fin 3) (Fin 3) R) 1 2 +
        (A : Matrix (Fin 3) (Fin 3) R) 0 2 * (B : Matrix (Fin 3) (Fin 3) R) 0 2 := rfl

@[simp, grind =] theorem heisenbergDotForm_apply (R : Type*) [CommRing R]
    (A B : TauCeti.heisenberg R) :
    heisenbergDotForm R A B =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1 +
        (A : Matrix (Fin 3) (Fin 3) R) 1 2 * (B : Matrix (Fin 3) (Fin 3) R) 1 2 +
        (A : Matrix (Fin 3) (Fin 3) R) 0 2 * (B : Matrix (Fin 3) (Fin 3) R) 0 2 := rfl

/-- `heisenbergDotForm R` is symmetric over every commutative ring `R`. -/
theorem isSymm_heisenbergDotForm (R : Type*) [CommRing R] : (heisenbergDotForm R).IsSymm :=
  ⟨fun A B ↦ by simp only [heisenbergDotForm_apply]; ring⟩

/-- `heisenbergDotForm R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_heisenbergDotForm (R : Type*) [CommRing R] :
    (heisenbergDotForm R).Nondegenerate := by
  refine (isSymm_heisenbergDotForm R).isRefl.nondegenerate_iff_separatingLeft.mpr fun A hA ↦ ?_
  have hx : (A : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by simpa using hA (TauCeti.heisenbergX R)
  have hy : (A : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by simpa using hA (TauCeti.heisenbergY R)
  have hz : (A : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 := by simpa using hA (TauCeti.heisenbergZ R)
  rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A, hx, hy, hz]; simp

/-- Standard coordinate dot-product `InvariantForm` on `heisenbergTwoCrossed R`. -/
def heisenbergInvariantForm (R : Type*) [CommRing R] :
    (heisenbergTwoCrossed R).InvariantForm where
  formG := 0; formH := abelianPairDotForm R; formL := heisenbergDotForm R
  symmG := LinearMap.BilinForm.isSymm_zero
  symmH := isSymm_abelianPairDotForm R; symmL := isSymm_heisenbergDotForm R
  lieInvariant_formG _ _ _ := by simp
  actH_skew _ _ _ := by simp
  actL_skew _ _ _ := by simp

@[simp, grind =] theorem heisenbergInvariantForm_formG (R : Type*) [CommRing R] :
    (heisenbergInvariantForm R).formG = 0 := rfl

@[simp, grind =] theorem heisenbergInvariantForm_formH (R : Type*) [CommRing R] :
    (heisenbergInvariantForm R).formH = abelianPairDotForm R := rfl

@[simp, grind =] theorem heisenbergInvariantForm_formL (R : Type*) [CommRing R] :
    (heisenbergInvariantForm R).formL = heisenbergDotForm R := rfl

/-- Over any nontrivial commutative ring `R`, `(heisenbergInvariantForm R).formL` is NOT
`ad`-invariant on `TauCeti.heisenberg R`. -/
theorem not_lieInvariant_formL_heisenbergInvariantForm (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (heisenbergInvariantForm R).formL.lieInvariant (TauCeti.heisenberg R) := by
  intro hinv
  have hzero := apply_heisenbergZ_right_eq_zero_of_lieInvariant hinv (TauCeti.heisenbergZ R)
  rw [heisenbergInvariantForm_formL, heisenbergDotForm_apply] at hzero
  simp at hzero

/-- The standard **Euclidean positive-definite invariant form** on `heisenbergTwoCrossed ℝ`. -/
noncomputable abbrev heisenbergEuclideanForm : (heisenbergTwoCrossed ℝ).InvariantForm :=
  heisenbergInvariantForm ℝ

/-- `heisenbergEuclideanForm.formG` is nondegenerate on `PUnit`. -/
theorem nondegenerate_formG_heisenbergEuclideanForm :
    heisenbergEuclideanForm.formG.Nondegenerate :=
  ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩

/-- `heisenbergEuclideanForm.formH` is nondegenerate on `AbelianLie (ℝ × ℝ)`. -/
theorem nondegenerate_formH_heisenbergEuclideanForm :
    heisenbergEuclideanForm.formH.Nondegenerate := nondegenerate_abelianPairDotForm ℝ

/-- `heisenbergEuclideanForm.formL` is nondegenerate on `TauCeti.heisenberg ℝ`. -/
theorem nondegenerate_formL_heisenbergEuclideanForm :
    heisenbergEuclideanForm.formL.Nondegenerate := nondegenerate_heisenbergDotForm ℝ

/-- Nonnegativity of `heisenbergEuclideanForm.formH` on the diagonal. -/
theorem formH_self_nonneg_heisenbergEuclideanForm (u : AbelianLie (ℝ × ℝ)) :
    0 ≤ heisenbergEuclideanForm.formH u u := by
  rw [heisenbergInvariantForm_formH, abelianPairDotForm_apply]
  exact add_nonneg (mul_self_nonneg u.val.1) (mul_self_nonneg u.val.2)

/-- Strict positive-definiteness of `heisenbergEuclideanForm.formH` on nonzero elements. -/
theorem formH_self_pos_heisenbergEuclideanForm {u : AbelianLie (ℝ × ℝ)} (hu : u ≠ 0) :
    0 < heisenbergEuclideanForm.formH u u := by
  refine lt_of_le_of_ne (formH_self_nonneg_heisenbergEuclideanForm u) fun h0 ↦ hu ?_
  rw [heisenbergInvariantForm_formH, abelianPairDotForm_apply] at h0
  have h1 : u.val.1 * u.val.1 = 0 :=
    le_antisymm (by linarith [mul_self_nonneg u.val.2]) (mul_self_nonneg u.val.1)
  have h2 : u.val.2 * u.val.2 = 0 :=
    le_antisymm (by linarith [mul_self_nonneg u.val.1]) (mul_self_nonneg u.val.2)
  exact AbelianLie.ext (Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2))

/-- Nonnegativity of `heisenbergEuclideanForm.formL` on the diagonal. -/
theorem formL_self_nonneg_heisenbergEuclideanForm (A : TauCeti.heisenberg ℝ) :
    0 ≤ heisenbergEuclideanForm.formL A A := by
  rw [heisenbergInvariantForm_formL, heisenbergDotForm_apply]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Strict positive-definiteness of `heisenbergEuclideanForm.formL` on nonzero elements. -/
theorem formL_self_pos_heisenbergEuclideanForm {A : TauCeti.heisenberg ℝ} (hA : A ≠ 0) :
    0 < heisenbergEuclideanForm.formL A A := by
  refine lt_of_le_of_ne (formL_self_nonneg_heisenbergEuclideanForm A) fun h0 ↦ hA ?_
  rw [heisenbergInvariantForm_formL, heisenbergDotForm_apply] at h0
  have ha0 := mul_self_nonneg ((A : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
  have hb0 := mul_self_nonneg ((A : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
  have hc0 := mul_self_nonneg ((A : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
  have ha := mul_self_eq_zero.mp (le_antisymm (by linarith) ha0)
  have hb := mul_self_eq_zero.mp (le_antisymm (by linarith) hb0)
  have hc := mul_self_eq_zero.mp (le_antisymm (by linarith) hc0)
  rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A, ha, hb, hc]; simp

/-- `heisenbergEuclideanForm.formL` is NOT `ad`-invariant on `TauCeti.heisenberg ℝ`. -/
theorem not_lieInvariant_formL_heisenbergEuclideanForm :
    ¬ heisenbergEuclideanForm.formL.lieInvariant (TauCeti.heisenberg ℝ) :=
  not_lieInvariant_formL_heisenbergInvariantForm ℝ

/-- **Sharpness witness**: `heisenbergEuclideanForm` on `heisenbergTwoCrossed ℝ` has all three
component forms nondegenerate and satisfies `IsCrossedBase`, yet `formL` fails to be
`ad`-invariant on `TauCeti.heisenberg ℝ`. -/
theorem heisenbergEuclideanForm_sharpness :
    heisenbergEuclideanForm.formG.Nondegenerate ∧
      heisenbergEuclideanForm.formH.Nondegenerate ∧
      heisenbergEuclideanForm.formL.Nondegenerate ∧
      (heisenbergTwoCrossed ℝ).IsCrossedBase ∧
      ¬ heisenbergEuclideanForm.formL.lieInvariant (TauCeti.heisenberg ℝ) :=
  ⟨nondegenerate_formG_heisenbergEuclideanForm, nondegenerate_formH_heisenbergEuclideanForm,
    nondegenerate_formL_heisenbergEuclideanForm, isCrossedBase_heisenbergTwoCrossed ℝ,
    not_lieInvariant_formL_heisenbergEuclideanForm⟩

end HeisenbergSharpness

/-! ### 3. Adjoint operators `sigma`, `kappa`, `eta₁`, `eta₂`, `alphaStar`, `betaStar` -/

namespace InvariantForm

section AdjointG

variable {K L H G : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L] [LieRing H] [LieAlgebra K H] [LieRing G] [LieAlgebra K G]
variable [FiniteDimensional K G]
variable {T : TwoCrossedModule K L H G} (F : T.InvariantForm)

/-- The adjoint bilinear operator `sigma : H →ₗ[K] H →ₗ[K] G` characterized uniquely by
`F.formG (F.sigma hG y y') x = -F.formH y (T.actH x y')`. -/
noncomputable def sigma (hG : F.formG.Nondegenerate) : H →ₗ[K] H →ₗ[K] G :=
  (LinearMap.mk₂ K
    (fun y y' ↦
      ({ toFun := fun x ↦ -F.formH y (T.actH x y')
         map_add' := fun x₁ x₂ ↦ by simp only [map_add, LieDerivation.add_apply]; abel
         map_smul' := fun c x ↦ by simp } : Module.Dual K G))
    (fun y₁ y₂ y' ↦ by
      ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c y y' ↦ by ext x; simp)
    (fun y y₁' y₂' ↦ by
      ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c y y' ↦ by ext x; simp)).compr₂ (F.formG.toDual hG).symm.toLinearMap

/-- Definitional characterization of `sigma` via `F.formG.toDual`. -/
theorem sigma_def (hG : F.formG.Nondegenerate) (y y' : H) :
    F.sigma hG y y' =
      (F.formG.toDual hG).symm
        { toFun := fun x ↦ -F.formH y (T.actH x y')
          map_add' := fun x₁ x₂ ↦ by simp only [map_add, LieDerivation.add_apply]; abel
          map_smul' := fun c x ↦ by simp } := rfl

@[simp, grind =] theorem formG_sigma_left (hG : F.formG.Nondegenerate) (y y' : H) (x : G) :
    F.formG (F.sigma hG y y') x = -F.formH y (T.actH x y') :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hG) _ x

@[simp, grind =] theorem formG_sigma_right (hG : F.formG.Nondegenerate) (x : G) (y y' : H) :
    F.formG x (F.sigma hG y y') = -F.formH y (T.actH x y') := by
  rw [F.symmG.eq, F.formG_sigma_left]

/-- Uniqueness characterization of `F.sigma hG y y'`. -/
theorem eq_sigma_iff (hG : F.formG.Nondegenerate) (y y' : H) (u : G) :
    u = F.sigma hG y y' ↔ ∀ x : G, F.formG u x = -F.formH y (T.actH x y') := by
  refine ⟨fun h x ↦ h ▸ F.formG_sigma_left hG y y' x, fun h ↦ sub_eq_zero.mp (hG.1 _ fun x ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, h x, F.formG_sigma_left, sub_self]

/-- Antisymmetry of `sigma`: `F.sigma hG y' y = -F.sigma hG y y'`. -/
theorem sigma_swap (hG : F.formG.Nondegenerate) (y y' : H) :
    F.sigma hG y' y = -F.sigma hG y y' := by
  symm; rw [F.eq_sigma_iff]; intro x
  rw [map_neg, LinearMap.neg_apply, F.formG_sigma_left, neg_neg, F.formH_actH_swap]

/-- `G`-equivariance of `sigma`:
`⁅g, F.sigma hG y y'⁆ = F.sigma hG (T.actH g y) y' + F.sigma hG y (T.actH g y')`. -/
theorem lie_sigma (hG : F.formG.Nondegenerate) (g : G) (y y' : H) :
    ⁅g, F.sigma hG y y'⁆ = F.sigma hG (T.actH g y) y' + F.sigma hG y (T.actH g y') := by
  refine sub_eq_zero.mp (hG.1 _ fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, F.formG_lie_left,
    F.formG_sigma_left, F.formG_sigma_left, F.formG_sigma_left, neg_neg, T.actH_lie_left,
    map_sub, F.formH_actH_right g y (T.actH x y')]; abel

/-- The adjoint bilinear operator `kappa : L →ₗ[K] L →ₗ[K] G` characterized uniquely by
`F.formG (F.kappa hG z z') x = -F.formL z (T.actL x z')`. -/
noncomputable def kappa (hG : F.formG.Nondegenerate) : L →ₗ[K] L →ₗ[K] G :=
  (LinearMap.mk₂ K
    (fun z z' ↦
      ({ toFun := fun x ↦ -F.formL z (T.actL x z')
         map_add' := fun x₁ x₂ ↦ by simp only [map_add, LieDerivation.add_apply]; abel
         map_smul' := fun c x ↦ by simp } : Module.Dual K G))
    (fun z₁ z₂ z' ↦ by
      ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z z' ↦ by ext x; simp)
    (fun z z₁' z₂' ↦ by
      ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z z' ↦ by ext x; simp)).compr₂ (F.formG.toDual hG).symm.toLinearMap

/-- Definitional characterization of `kappa` via `F.formG.toDual`. -/
theorem kappa_def (hG : F.formG.Nondegenerate) (z z' : L) :
    F.kappa hG z z' =
      (F.formG.toDual hG).symm
        { toFun := fun x ↦ -F.formL z (T.actL x z')
          map_add' := fun x₁ x₂ ↦ by simp only [map_add, LieDerivation.add_apply]; abel
          map_smul' := fun c x ↦ by simp } := rfl

@[simp, grind =] theorem formG_kappa_left (hG : F.formG.Nondegenerate) (z z' : L) (x : G) :
    F.formG (F.kappa hG z z') x = -F.formL z (T.actL x z') :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hG) _ x

@[simp, grind =] theorem formG_kappa_right (hG : F.formG.Nondegenerate) (x : G) (z z' : L) :
    F.formG x (F.kappa hG z z') = -F.formL z (T.actL x z') := by
  rw [F.symmG.eq, F.formG_kappa_left]

/-- Uniqueness characterization of `F.kappa hG z z'`. -/
theorem eq_kappa_iff (hG : F.formG.Nondegenerate) (z z' : L) (u : G) :
    u = F.kappa hG z z' ↔ ∀ x : G, F.formG u x = -F.formL z (T.actL x z') := by
  refine ⟨fun h x ↦ h ▸ F.formG_kappa_left hG z z' x, fun h ↦ sub_eq_zero.mp (hG.1 _ fun x ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, h x, F.formG_kappa_left, sub_self]

/-- Antisymmetry of `kappa`: `F.kappa hG z' z = -F.kappa hG z z'`. -/
theorem kappa_swap (hG : F.formG.Nondegenerate) (z z' : L) :
    F.kappa hG z' z = -F.kappa hG z z' := by
  symm; rw [F.eq_kappa_iff]; intro x
  rw [map_neg, LinearMap.neg_apply, F.formG_kappa_left, neg_neg, F.formL_actL_swap]

/-- `G`-equivariance of `kappa`:
`⁅g, F.kappa hG z z'⁆ = F.kappa hG (T.actL g z) z' + F.kappa hG z (T.actL g z')`. -/
theorem lie_kappa (hG : F.formG.Nondegenerate) (g : G) (z z' : L) :
    ⁅g, F.kappa hG z z'⁆ = F.kappa hG (T.actL g z) z' + F.kappa hG z (T.actL g z') := by
  refine sub_eq_zero.mp (hG.1 _ fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, F.formG_lie_left,
    F.formG_kappa_left, F.formG_kappa_left, F.formG_kappa_left, neg_neg, T.actL_lie_left,
    map_sub, F.formL_actL_right g z (T.actL x z')]; abel

end AdjointG

section AdjointH

variable {K L H G : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L] [LieRing H] [LieAlgebra K H] [LieRing G] [LieAlgebra K G]
variable [FiniteDimensional K H]
variable {T : TwoCrossedModule K L H G} (F : T.InvariantForm)

/-- The first Peiffer-adjoint bilinear operator `eta₁ : L →ₗ[K] H →ₗ[K] H` characterized uniquely
by `F.formH y' (F.eta₁ hH z y) = -F.formL (T.peifferLift y y') z`. -/
noncomputable def eta₁ (hH : F.formH.Nondegenerate) : L →ₗ[K] H →ₗ[K] H :=
  (LinearMap.mk₂ K
    (fun z y ↦
      ({ toFun := fun y' ↦ -F.formL (T.peifferLift y y') z
         map_add' := fun y₁' y₂' ↦ by simp only [map_add, LinearMap.add_apply]; abel
         map_smul' := fun c y' ↦ by simp } : Module.Dual K H))
    (fun z₁ z₂ y ↦ by
      ext y'; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z y ↦ by ext y'; simp)
    (fun z y₁ y₂ ↦ by
      ext y'; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z y ↦ by ext y'; simp)).compr₂ (F.formH.toDual hH).symm.toLinearMap

/-- Definitional characterization of `eta₁` via `F.formH.toDual`. -/
theorem eta₁_def (hH : F.formH.Nondegenerate) (z : L) (y : H) :
    F.eta₁ hH z y =
      (F.formH.toDual hH).symm
        { toFun := fun y' ↦ -F.formL (T.peifferLift y y') z
          map_add' := fun y₁' y₂' ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun c y' ↦ by simp } := rfl

@[simp, grind =] theorem formH_eta₁_left (hH : F.formH.Nondegenerate) (z : L) (y y' : H) :
    F.formH (F.eta₁ hH z y) y' = -F.formL (T.peifferLift y y') z :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hH) _ y'

@[simp, grind =] theorem formH_eta₁_right (hH : F.formH.Nondegenerate) (y' : H) (z : L) (y : H) :
    F.formH y' (F.eta₁ hH z y) = -F.formL (T.peifferLift y y') z := by
  rw [F.symmH.eq, F.formH_eta₁_left]

/-- Uniqueness characterization of `F.eta₁ hH z y`. -/
theorem eq_eta₁_iff (hH : F.formH.Nondegenerate) (z : L) (y u : H) :
    u = F.eta₁ hH z y ↔ ∀ y' : H, F.formH y' u = -F.formL (T.peifferLift y y') z := by
  refine ⟨fun h y' ↦ h ▸ F.formH_eta₁_right hH y' z y,
    fun h ↦ sub_eq_zero.mp (hH.1 _ fun y' ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, F.symmH.eq u y', h y', F.formH_eta₁_left, sub_self]

/-- The second Peiffer-adjoint bilinear operator `eta₂ : L →ₗ[K] H →ₗ[K] H` characterized uniquely
by `F.formH y (F.eta₂ hH z y') = -F.formL (T.peifferLift y y') z`. -/
noncomputable def eta₂ (hH : F.formH.Nondegenerate) : L →ₗ[K] H →ₗ[K] H :=
  (LinearMap.mk₂ K
    (fun z y' ↦
      ({ toFun := fun y ↦ -F.formL (T.peifferLift y y') z
         map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
         map_smul' := fun c y ↦ by simp } : Module.Dual K H))
    (fun z₁ z₂ y' ↦ by
      ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z y' ↦ by ext y; simp)
    (fun z y₁' y₂' ↦ by
      ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun c z y' ↦ by ext y; simp)).compr₂ (F.formH.toDual hH).symm.toLinearMap

/-- Definitional characterization of `eta₂` via `F.formH.toDual`. -/
theorem eta₂_def (hH : F.formH.Nondegenerate) (z : L) (y' : H) :
    F.eta₂ hH z y' =
      (F.formH.toDual hH).symm
        { toFun := fun y ↦ -F.formL (T.peifferLift y y') z
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun c y ↦ by simp } := rfl

@[simp, grind =] theorem formH_eta₂_left (hH : F.formH.Nondegenerate) (z : L) (y' y : H) :
    F.formH (F.eta₂ hH z y') y = -F.formL (T.peifferLift y y') z :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hH) _ y

@[simp, grind =] theorem formH_eta₂_right (hH : F.formH.Nondegenerate) (y : H) (z : L) (y' : H) :
    F.formH y (F.eta₂ hH z y') = -F.formL (T.peifferLift y y') z := by
  rw [F.symmH.eq, F.formH_eta₂_left]

/-- Uniqueness characterization of `F.eta₂ hH z y'`. -/
theorem eq_eta₂_iff (hH : F.formH.Nondegenerate) (z : L) (y' u : H) :
    u = F.eta₂ hH z y' ↔ ∀ y : H, F.formH y u = -F.formL (T.peifferLift y y') z := by
  refine ⟨fun h y ↦ h ▸ F.formH_eta₂_right hH y z y',
    fun h ↦ sub_eq_zero.mp (hH.1 _ fun y ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, F.symmH.eq u y, h y, F.formH_eta₂_left, sub_self]

/-- Mutual adjointness of `eta₁ z` and `eta₂ z` with respect to `F.formH`. -/
theorem formH_eta₁_eq_formH_eta₂ (hH : F.formH.Nondegenerate) (z : L) (y y' : H) :
    F.formH y' (F.eta₁ hH z y) = F.formH y (F.eta₂ hH z y') := by
  rw [F.formH_eta₁_right, F.formH_eta₂_right]

/-- `G`-equivariance of `eta₁`:
`T.actH x (F.eta₁ hH z y) = F.eta₁ hH (T.actL x z) y + F.eta₁ hH z (T.actH x y)`. -/
theorem actH_eta₁ (hH : F.formH.Nondegenerate) (x : G) (z : L) (y : H) :
    T.actH x (F.eta₁ hH z y) = F.eta₁ hH (T.actL x z) y + F.eta₁ hH z (T.actH x y) := by
  refine sub_eq_zero.mp (hH.2 _ fun y' ↦ ?_)
  rw [map_sub, map_add, F.formH_actH_right, F.formH_eta₁_right, neg_neg,
    F.formH_eta₁_right, F.formH_eta₁_right]
  have hpeif := congrArg (fun w ↦ F.formL w z) (T.actL_peifferLift x y y')
  simp only [map_add, LinearMap.add_apply, F.actL_skew] at hpeif
  rw [hpeif]; ring

/-- `G`-equivariance of `eta₂`:
`T.actH x (F.eta₂ hH z y') = F.eta₂ hH (T.actL x z) y' + F.eta₂ hH z (T.actH x y')`. -/
theorem actH_eta₂ (hH : F.formH.Nondegenerate) (x : G) (z : L) (y' : H) :
    T.actH x (F.eta₂ hH z y') = F.eta₂ hH (T.actL x z) y' + F.eta₂ hH z (T.actH x y') := by
  refine sub_eq_zero.mp (hH.2 _ fun y ↦ ?_)
  rw [map_sub, map_add, F.formH_actH_right, F.formH_eta₂_right, neg_neg,
    F.formH_eta₂_right, F.formH_eta₂_right]
  have hpeif := congrArg (fun w ↦ F.formL w z) (T.actL_peifferLift x y y')
  simp only [map_add, LinearMap.add_apply, F.actL_skew] at hpeif
  rw [hpeif]; ring

/-- The adjoint linear map `alphaStar : G →ₗ[K] H` of `T.α : H →ₗ⁅K⁆ G`, characterized uniquely by
`F.formH y (F.alphaStar hH x) = F.formG (T.α y) x`. -/
noncomputable def alphaStar (hH : F.formH.Nondegenerate) : G →ₗ[K] H :=
  (F.formH.toDual hH).symm.toLinearMap ∘ₗ (F.formG.flip.compl₁₂ LinearMap.id T.α.toLinearMap)

/-- Definitional characterization of `alphaStar`. -/
theorem alphaStar_def (hH : F.formH.Nondegenerate) (x : G) :
    F.alphaStar hH x = (F.formH.toDual hH).symm (F.formG.flip x ∘ₗ T.α.toLinearMap) := rfl

@[simp, grind =] theorem formH_alphaStar_left (hH : F.formH.Nondegenerate) (x : G) (y : H) :
    F.formH (F.alphaStar hH x) y = F.formG (T.α y) x :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hH) _ y

@[simp, grind =] theorem formH_alphaStar_right (hH : F.formH.Nondegenerate) (y : H) (x : G) :
    F.formH y (F.alphaStar hH x) = F.formG (T.α y) x := by
  rw [F.symmH.eq, F.formH_alphaStar_left]

/-- Uniqueness characterization of `F.alphaStar hH x`. -/
theorem eq_alphaStar_iff (hH : F.formH.Nondegenerate) (x : G) (u : H) :
    u = F.alphaStar hH x ↔ ∀ y : H, F.formH y u = F.formG (T.α y) x := by
  refine ⟨fun h y ↦ h ▸ F.formH_alphaStar_right hH y x,
    fun h ↦ sub_eq_zero.mp (hH.1 _ fun y ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, F.symmH.eq u y, h y, F.formH_alphaStar_left, sub_self]

/-- `G`-equivariance of `alphaStar`: `T.actH g (F.alphaStar hH x) = F.alphaStar hH ⁅g, x⁆`. -/
theorem actH_alphaStar (hH : F.formH.Nondegenerate) (g x : G) :
    T.actH g (F.alphaStar hH x) = F.alphaStar hH ⁅g, x⁆ := by
  rw [F.eq_alphaStar_iff]; intro y
  rw [F.formH_actH_right, F.formH_alphaStar_right, T.α_actH, F.formG_lie_left, neg_neg]

end AdjointH

section AdjointL

variable {K L H G : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L] [LieRing H] [LieAlgebra K H] [LieRing G] [LieAlgebra K G]
variable [FiniteDimensional K L]
variable {T : TwoCrossedModule K L H G} (F : T.InvariantForm)

/-- The adjoint linear map `betaStar : H →ₗ[K] L` of `T.β : L →ₗ⁅K⁆ H`, characterized uniquely by
`F.formL z (F.betaStar hL y) = F.formH (T.β z) y`. -/
noncomputable def betaStar (hL : F.formL.Nondegenerate) : H →ₗ[K] L :=
  (F.formL.toDual hL).symm.toLinearMap ∘ₗ (F.formH.flip.compl₁₂ LinearMap.id T.β.toLinearMap)

/-- Definitional characterization of `betaStar`. -/
theorem betaStar_def (hL : F.formL.Nondegenerate) (y : H) :
    F.betaStar hL y = (F.formL.toDual hL).symm (F.formH.flip y ∘ₗ T.β.toLinearMap) := rfl

@[simp, grind =] theorem formL_betaStar_left (hL : F.formL.Nondegenerate) (y : H) (z : L) :
    F.formL (F.betaStar hL y) z = F.formH (T.β z) y :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hL) _ z

@[simp, grind =] theorem formL_betaStar_right (hL : F.formL.Nondegenerate) (z : L) (y : H) :
    F.formL z (F.betaStar hL y) = F.formH (T.β z) y := by
  rw [F.symmL.eq, F.formL_betaStar_left]

/-- Uniqueness characterization of `F.betaStar hL y`. -/
theorem eq_betaStar_iff (hL : F.formL.Nondegenerate) (y : H) (u : L) :
    u = F.betaStar hL y ↔ ∀ z : L, F.formL z u = F.formH (T.β z) y := by
  refine ⟨fun h z ↦ h ▸ F.formL_betaStar_right hL z y,
    fun h ↦ sub_eq_zero.mp (hL.1 _ fun z ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, F.symmL.eq u z, h z, F.formL_betaStar_left, sub_self]

/-- `G`-equivariance of `betaStar`: `T.actL g (F.betaStar hL y) = F.betaStar hL (T.actH g y)`. -/
theorem actL_betaStar (hL : F.formL.Nondegenerate) (g : G) (y : H) :
    T.actL g (F.betaStar hL y) = F.betaStar hL (T.actH g y) := by
  rw [F.eq_betaStar_iff]; intro z
  rw [F.formL_actL_right, F.formL_betaStar_right, T.β_actL, F.actH_skew, neg_neg]

end AdjointL

section DualIdentities

variable {K L H G : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L] [LieRing H] [LieAlgebra K H] [LieRing G] [LieAlgebra K G]
variable {T : TwoCrossedModule K L H G} (F : T.InvariantForm)

/-- Dual chain-complex vanishing: `betaStar (alphaStar x) = 0`, dual to `α (β z) = 0`. -/
@[simp, grind =] theorem betaStar_alphaStar [FiniteDimensional K H] [FiniteDimensional K L]
    (hH : F.formH.Nondegenerate) (hL : F.formL.Nondegenerate) (x : G) :
    F.betaStar hL (F.alphaStar hH x) = 0 := by
  symm; rw [F.eq_betaStar_iff]; intro z
  rw [map_zero, F.formH_alphaStar_right, T.α_β, map_zero, LinearMap.zero_apply]

/-- Operator-level dual chain-complex vanishing `(F.betaStar hL).comp (F.alphaStar hH) = 0`. -/
@[simp, grind =] theorem betaStar_comp_alphaStar [FiniteDimensional K H] [FiniteDimensional K L]
    (hH : F.formH.Nondegenerate) (hL : F.formL.Nondegenerate) :
    (F.betaStar hL).comp (F.alphaStar hH) = 0 := by
  ext x; exact F.betaStar_alphaStar hH hL x

/-- Intertwining identity `F.sigma hG (T.β z) y = F.kappa hG z (F.betaStar hL y)`. -/
theorem sigma_β_left [FiniteDimensional K G] [FiniteDimensional K L]
    (hG : F.formG.Nondegenerate) (hL : F.formL.Nondegenerate) (z : L) (y : H) :
    F.sigma hG (T.β z) y = F.kappa hG z (F.betaStar hL y) := by
  rw [F.eq_kappa_iff]; intro x
  rw [F.formG_sigma_left, F.formH_actH_right, neg_neg, ← T.β_actL, ← F.formL_betaStar_right hL,
    F.actL_skew]

/-- Right intertwining identity `F.sigma hG y (T.β z) = F.kappa hG (F.betaStar hL y) z`. -/
theorem sigma_β_right [FiniteDimensional K G] [FiniteDimensional K L]
    (hG : F.formG.Nondegenerate) (hL : F.formL.Nondegenerate) (y : H) (z : L) :
    F.sigma hG y (T.β z) = F.kappa hG (F.betaStar hL y) z := by
  rw [F.sigma_swap, F.sigma_β_left hG hL, F.kappa_swap, neg_neg]

/-- Under `T.IsCrossedBase`, `F.alphaStar hH (F.sigma hG y₁ y₂) = ⁅y₁, y₂⁆`. -/
theorem alphaStar_sigma_of_isCrossedBase [FiniteDimensional K G] [FiniteDimensional K H]
    (hG : F.formG.Nondegenerate) (hH : F.formH.Nondegenerate) (hbase : T.IsCrossedBase)
    (y₁ y₂ : H) : F.alphaStar hH (F.sigma hG y₁ y₂) = ⁅y₁, y₂⁆ := by
  symm; rw [F.eq_alphaStar_iff]; intro y
  have hinv := F.lieInvariant_formH_of_isCrossedBase hbase
  rw [F.formG_sigma_right, hbase y y₂, ← hinv y y₁ y₂,
    ← hinv.apply_lie_cyclic F.symmH y y₁ y₂, F.symmH.eq]

/-- Dual Peiffer-sum identity:
`F.eta₁ hH z (T.β z') + F.eta₂ hH z (T.β z') = -F.alphaStar hH (F.kappa hG z z')`. -/
theorem eta₁_β_add_eta₂_β [FiniteDimensional K G] [FiniteDimensional K H]
    (hG : F.formG.Nondegenerate) (hH : F.formH.Nondegenerate) (z z' : L) :
    F.eta₁ hH z (T.β z') + F.eta₂ hH z (T.β z') = -F.alphaStar hH (F.kappa hG z z') := by
  refine sub_eq_zero.mp (hH.1 _ fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
    F.formH_eta₁_left, F.formH_eta₂_left, F.formH_alphaStar_left]
  have hadd := congrArg (fun w ↦ F.formL w z) (T.peifferLift_β_add z' y)
  simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, F.actL_skew,
    neg_neg] at hadd
  have hkap : F.formG (T.α y) (F.kappa hG z z') = F.formL z' (T.actL (T.α y) z) := by
    rw [F.kappa_swap, map_neg, F.formG_kappa_right, neg_neg]
  calc
    -F.formL (T.peifferLift (T.β z') y) z + -F.formL (T.peifferLift y (T.β z')) z -
        -F.formG (T.α y) (F.kappa hG z z')
        = -(F.formL (T.peifferLift (T.β z') y) z + F.formL (T.peifferLift y (T.β z')) z) +
            F.formG (T.α y) (F.kappa hG z z') := by ring
    _ = -F.formL z' (T.actL (T.α y) z) + F.formL z' (T.actL (T.α y) z) := by rw [hadd, hkap]
    _ = 0 := by ring

end DualIdentities

/-! ### 4. Killing-form specialization -/

section AdjointLieSpecialization

variable {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G] [FiniteDimensional K G]

/-- On any `T : TwoCrossedModule K G G G` with `T.actH = ad` and `F.formH = F.formG`,
`F.sigma hG y y' = ⁅y, y'⁆`. -/
theorem sigma_eq_lie_of_actH_eq_ad {T : TwoCrossedModule K G G G} (F : T.InvariantForm)
    (hG : F.formG.Nondegenerate) (hactH : T.actH = LieDerivation.ad K G)
    (hformH : F.formH = F.formG) (y y' : G) : F.sigma hG y y' = ⁅y, y'⁆ := by
  symm; rw [F.eq_sigma_iff]; intro x
  rw [hactH, hformH, LieDerivation.ad_apply_apply,
    ← F.lieInvariant_formG.apply_lie_cyclic F.symmG y y' x, F.symmG.eq ⁅y', x⁆ y,
    ← lie_skew x y', map_neg, neg_neg]

/-- On any `T : TwoCrossedModule K G G G` with `T.actL = ad` and `F.formL = F.formG`,
`F.kappa hG z z' = ⁅z, z'⁆`. -/
theorem kappa_eq_lie_of_actL_eq_ad {T : TwoCrossedModule K G G G} (F : T.InvariantForm)
    (hG : F.formG.Nondegenerate) (hactL : T.actL = LieDerivation.ad K G)
    (hformL : F.formL = F.formG) (z z' : G) : F.kappa hG z z' = ⁅z, z'⁆ := by
  symm; rw [F.eq_kappa_iff]; intro x
  rw [hactL, hformL, LieDerivation.ad_apply_apply,
    ← F.lieInvariant_formG.apply_lie_cyclic F.symmG z z' x, F.symmG.eq ⁅z', x⁆ z,
    ← lie_skew x z', map_neg, neg_neg]

end AdjointLieSpecialization

end InvariantForm

section KillingForm

/-- Construct an `InvariantForm` `(B, B, B)` on any `T : TwoCrossedModule R G G G` with
`T.actH = ad`, `T.actL = ad` from a symmetric `ad`-invariant bilinear form `B` on `G`. -/
def ofAdjointBilinForm {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (T : TwoCrossedModule R G G G) (hactH : T.actH = LieDerivation.ad R G)
    (hactL : T.actL = LieDerivation.ad R G) (B : LinearMap.BilinForm R G)
    (hBs : B.IsSymm) (hBinv : B.lieInvariant G) : T.InvariantForm where
  formG := B; formH := B; formL := B
  symmG := hBs; symmH := hBs; symmL := hBs
  lieInvariant_formG := hBinv
  actH_skew x y₁ y₂ := by simp only [hactH, LieDerivation.ad_apply_apply]; exact hBinv x y₁ y₂
  actL_skew x z₁ z₂ := by simp only [hactL, LieDerivation.ad_apply_apply]; exact hBinv x z₁ z₂

@[simp, grind =] theorem ofAdjointBilinForm_formG {R G : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (T : TwoCrossedModule R G G G) (hactH : T.actH = LieDerivation.ad R G)
    (hactL : T.actL = LieDerivation.ad R G) (B : LinearMap.BilinForm R G) (hBs : B.IsSymm)
    (hBinv : B.lieInvariant G) : (ofAdjointBilinForm T hactH hactL B hBs hBinv).formG = B := rfl

@[simp, grind =] theorem ofAdjointBilinForm_formH {R G : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (T : TwoCrossedModule R G G G) (hactH : T.actH = LieDerivation.ad R G)
    (hactL : T.actL = LieDerivation.ad R G) (B : LinearMap.BilinForm R G) (hBs : B.IsSymm)
    (hBinv : B.lieInvariant G) : (ofAdjointBilinForm T hactH hactL B hBs hBinv).formH = B := rfl

@[simp, grind =] theorem ofAdjointBilinForm_formL {R G : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (T : TwoCrossedModule R G G G) (hactH : T.actH = LieDerivation.ad R G)
    (hactL : T.actL = LieDerivation.ad R G) (B : LinearMap.BilinForm R G) (hBs : B.IsSymm)
    (hBinv : B.lieInvariant G) : (ofAdjointBilinForm T hactH hactL B hBs hBinv).formL = B := rfl

/-- The Killing-form `InvariantForm` `(killingForm R G, killingForm R G, killingForm R G)` on any
`T : TwoCrossedModule R G G G` with `T.actH = ad` and `T.actL = ad`. -/
noncomputable def killingInvariantFormOfAdjoint {R G : Type*} [CommRing R]
    [LieRing G] [LieAlgebra R G] (T : TwoCrossedModule R G G G)
    (hactH : T.actH = LieDerivation.ad R G) (hactL : T.actL = LieDerivation.ad R G) :
    T.InvariantForm :=
  ofAdjointBilinForm T hactH hactL (killingForm R G)
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm R G G))
    (LieModule.traceForm_lieInvariant R G G)

@[simp, grind =] theorem killingInvariantFormOfAdjoint_formG {R G : Type*} [CommRing R]
    [LieRing G] [LieAlgebra R G] (T : TwoCrossedModule R G G G)
    (hactH : T.actH = LieDerivation.ad R G) (hactL : T.actL = LieDerivation.ad R G) :
    (killingInvariantFormOfAdjoint T hactH hactL).formG = killingForm R G := rfl

@[simp, grind =] theorem killingInvariantFormOfAdjoint_formH {R G : Type*} [CommRing R]
    [LieRing G] [LieAlgebra R G] (T : TwoCrossedModule R G G G)
    (hactH : T.actH = LieDerivation.ad R G) (hactL : T.actL = LieDerivation.ad R G) :
    (killingInvariantFormOfAdjoint T hactH hactL).formH = killingForm R G := rfl

@[simp, grind =] theorem killingInvariantFormOfAdjoint_formL {R G : Type*} [CommRing R]
    [LieRing G] [LieAlgebra R G] (T : TwoCrossedModule R G G G)
    (hactH : T.actH = LieDerivation.ad R G) (hactL : T.actL = LieDerivation.ad R G) :
    (killingInvariantFormOfAdjoint T hactH hactL).formL = killingForm R G := rfl

/-- **Killing-form specialization for `sigma`** on any `T : TwoCrossedModule K G G G` with
`T.actH = ad`, `T.actL = ad` over a finite-dimensional Killing Lie algebra `G`. -/
theorem sigma_killingForm_of_actH_eq_ad {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    [FiniteDimensional K G] [LieAlgebra.IsKilling K G] (T : TwoCrossedModule K G G G)
    (hactH : T.actH = LieDerivation.ad K G) (hactL : T.actL = LieDerivation.ad K G) (y y' : G) :
    (killingInvariantFormOfAdjoint T hactH hactL).sigma
      (IsKilling.killingForm_nondegenerate K G) y y' = ⁅y, y'⁆ :=
  (killingInvariantFormOfAdjoint T hactH hactL).sigma_eq_lie_of_actH_eq_ad
    (IsKilling.killingForm_nondegenerate K G) hactH rfl y y'

/-- **Killing-form specialization for `kappa`** on any `T : TwoCrossedModule K G G G` with
`T.actH = ad`, `T.actL = ad` over a finite-dimensional Killing Lie algebra `G`. -/
theorem kappa_killingForm_of_actL_eq_ad {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    [FiniteDimensional K G] [LieAlgebra.IsKilling K G] (T : TwoCrossedModule K G G G)
    (hactH : T.actH = LieDerivation.ad K G) (hactL : T.actL = LieDerivation.ad K G) (z z' : G) :
    (killingInvariantFormOfAdjoint T hactH hactL).kappa
      (IsKilling.killingForm_nondegenerate K G) z z' = ⁅z, z'⁆ :=
  (killingInvariantFormOfAdjoint T hactH hactL).kappa_eq_lie_of_actL_eq_ad
    (IsKilling.killingForm_nondegenerate K G) hactL rfl z z'

/-- Canonical Killing-form `InvariantForm` on `(selfId R G)`. -/
noncomputable def selfIdKillingForm (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G] :
    (selfId R G).InvariantForm :=
  killingInvariantFormOfAdjoint (selfId R G) (selfId_actH R G) (selfId_actL R G)

@[simp, grind =] theorem selfIdKillingForm_formG (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] : (selfIdKillingForm R G).formG = killingForm R G := rfl

@[simp, grind =] theorem selfIdKillingForm_formH (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] : (selfIdKillingForm R G).formH = killingForm R G := rfl

@[simp, grind =] theorem selfIdKillingForm_formL (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] : (selfIdKillingForm R G).formL = killingForm R G := rfl

section SelfIdKillingField

variable (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G]
variable [FiniteDimensional K G] [LieAlgebra.IsKilling K G]

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `sigma y y' = ⁅y, y'⁆`. -/
@[simp, grind =] theorem selfIdKillingForm_sigma_apply (y y' : G) :
    (selfIdKillingForm K G).sigma (IsKilling.killingForm_nondegenerate K G) y y' = ⁅y, y'⁆ :=
  sigma_killingForm_of_actH_eq_ad (selfId K G) (selfId_actH K G) (selfId_actL K G) y y'

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `kappa z z' = ⁅z, z'⁆`. -/
@[simp, grind =] theorem selfIdKillingForm_kappa_apply (z z' : G) :
    (selfIdKillingForm K G).kappa (IsKilling.killingForm_nondegenerate K G) z z' = ⁅z, z'⁆ :=
  kappa_killingForm_of_actL_eq_ad (selfId K G) (selfId_actH K G) (selfId_actL K G) z z'

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `eta₁ z y = ⁅y, z⁆`. -/
@[simp, grind =] theorem selfIdKillingForm_eta₁_apply (z y : G) :
    (selfIdKillingForm K G).eta₁ (IsKilling.killingForm_nondegenerate K G) z y = ⁅y, z⁆ := by
  symm
  refine ((selfIdKillingForm K G).eq_eta₁_iff
    (IsKilling.killingForm_nondegenerate K G) z y ⁅y, z⁆).mpr fun y' ↦ ?_
  simp only [selfIdKillingForm_formH, selfIdKillingForm_formL, selfId_peifferLift_apply]
  rw [(LieModule.traceForm_lieInvariant K G G) y y' z, neg_neg,
    LieModule.traceForm_comm K G G y' ⁅y, z⁆]

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `eta₂ z y' = ⁅z, y'⁆`. -/
@[simp, grind =] theorem selfIdKillingForm_eta₂_apply (z y' : G) :
    (selfIdKillingForm K G).eta₂ (IsKilling.killingForm_nondegenerate K G) z y' = ⁅z, y'⁆ := by
  symm
  refine ((selfIdKillingForm K G).eq_eta₂_iff
    (IsKilling.killingForm_nondegenerate K G) z y' ⁅z, y'⁆).mpr fun y ↦ ?_
  simp only [selfIdKillingForm_formH, selfIdKillingForm_formL, selfId_peifferLift_apply]
  have hcyc := (LieModule.traceForm_lieInvariant K G G).apply_lie_cyclic
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K G G)) y y' z
  rw [← hcyc, ← lie_skew z y', map_neg, LieModule.traceForm_comm K G G y ⁅y', z⁆]

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `alphaStar = 0`. -/
@[simp, grind =] theorem selfIdKillingForm_alphaStar :
    (selfIdKillingForm K G).alphaStar (IsKilling.killingForm_nondegenerate K G) = 0 := by
  ext x; symm
  exact ((selfIdKillingForm K G).eq_alphaStar_iff
    (IsKilling.killingForm_nondegenerate K G) x 0).mpr fun y ↦ by simp

/-- On `(selfId K G)` with `selfIdKillingForm K G`, `betaStar = LinearMap.id`. -/
@[simp, grind =] theorem selfIdKillingForm_betaStar :
    (selfIdKillingForm K G).betaStar (IsKilling.killingForm_nondegenerate K G) = LinearMap.id := by
  ext y; symm
  exact ((selfIdKillingForm K G).eq_betaStar_iff
    (IsKilling.killingForm_nondegenerate K G) y y).mpr fun z ↦ by simp

end SelfIdKillingField

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Concrete non-abelian Killing-form witness on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`:
`selfIdKillingForm ℚ (sl (Fin 2) ℚ)` has nonzero adjoint bracket operator `sigma`. -/
theorem selfIdKillingForm_sigma_sl2_ne_zero :
    (selfIdKillingForm ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).sigma
      (IsKilling.killingForm_nondegenerate ℚ _) ≠ 0 := by
  intro h0
  have heval :
      (selfIdKillingForm ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).sigma
        (IsKilling.killingForm_nondegenerate ℚ _)
        (TauCeti.slFinTwoBasis ℚ 0) (TauCeti.slFinTwoBasis ℚ 1) = 0 := by rw [h0]; rfl
  rw [selfIdKillingForm_sigma_apply] at heval
  have hmat := congrArg (fun X : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ ↦ X.val 0 0) heval
  simp at hmat

end KillingForm

end LieAlgebra.TwoCrossedModule
