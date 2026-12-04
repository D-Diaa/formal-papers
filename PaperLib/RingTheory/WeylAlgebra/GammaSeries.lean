/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.RingTheory.WeylAlgebra.GaleDual

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Formal and Analytic GKZ $\Gamma$-Series and Shifted Series Weyl Modules

This module constructs the formal shifted Laurent/Puiseux series module
`PaperLib.WeylAlgebra.ShiftedFormalSeries` over `WeylAlgebra R σ`, proves that the formal
Gel'fand–Kapranov–Zelevinsky (GKZ) $\Gamma$-series is a formal solution to the GKZ
$A$-hypergeometric system (`WeylAlgebra.gkzBoxOp`, `WeylAlgebra.gkzEulerOp`,
`WeylAlgebra.GKZModule`), and establishes the Gale-dual and block-form reductions for analytic
$\Gamma$-series. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.WeylAlgebra.ShiftedFormalSeries`, `PaperLib.WeylAlgebra.ShiftedFormalSeries.shiftX`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.derivD`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.toEndAlgHom`: formal shifted Laurent series
  $\sum_{u \in \mathbb{Z}^{(\sigma)}} c_u x^{u + \gamma}$ as a left `WeylAlgebra R σ`-module.
- `PaperLib.WeylAlgebra.formalGammaSeries`, `PaperLib.WeylAlgebra.galeFormalGammaSeries`,
  `PaperLib.WeylAlgebra.formalGammaSeriesGKZHom`: formal GKZ $\Gamma$-series and induced
  `WeylAlgebra`-linear map from `GKZModule ℂ A (-α)`.
- `PaperLib.WeylAlgebra.gkzLegFactor`, `PaperLib.WeylAlgebra.gammaSeriesTerm`,
  `PaperLib.WeylAlgebra.analyticGammaSeries`, `PaperLib.WeylAlgebra.galeGammaSeries`,
  `PaperLib.WeylAlgebra.blockGammaSeriesTerm`, `PaperLib.WeylAlgebra.blockGammaSeries`:
  analytic $\Gamma$-series, Gale-dual reindexing, and block-form $\Gamma$-series over
  $\mathbb{N}^q$.

## Main results

- `PaperLib.WeylAlgebra.ShiftedFormalSeries.isWeylPair_shiftX_derivD`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.coeff_X_smul`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.coeff_D_smul`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.coeff_eulerOp_smul`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.coeff_D_pow_smul`,
  `PaperLib.WeylAlgebra.ShiftedFormalSeries.coeff_noncommProd_D_pow_smul`: Weyl commutation
  relations and explicit coefficient action formulas on `ShiftedFormalSeries`.
- `PaperLib.WeylAlgebra.galeFormalGammaSeries_eq_formalGammaSeries`,
  `PaperLib.WeylAlgebra.prod_shift_mul_inv_Gamma`,
  `PaperLib.WeylAlgebra.gkzBoxOp_smul_formalGammaSeries`,
  `PaperLib.WeylAlgebra.gkzEulerOp_smul_formalGammaSeries`,
  `PaperLib.WeylAlgebra.formalGammaSeriesGKZHom_mkQ_one`: Gamma-shift identity and annihilation of
  the formal GKZ $\Gamma$-series by all GKZ box and Euler operators.
- `PaperLib.WeylAlgebra.analyticGammaSeries_eq_galeGammaSeries`,
  `PaperLib.WeylAlgebra.gammaSeriesTerm_blockGaleDual_eq_zero_of_neg`,
  `PaperLib.WeylAlgebra.gammaSeriesTerm_blockGaleDual_nat`,
  `PaperLib.WeylAlgebra.galeGammaSeries_blockGaleDual_eq_blockGammaSeries`,
  `PaperLib.WeylAlgebra.analyticGammaSeries_blockToricMatrix_eq_blockGammaSeries`: Gale-dual
  reindexing and reduction of block-form analytic $\Gamma$-series from $\mathbb{Z}^q$ to
  $\mathbb{N}^q$.
- `PaperLib.WeylAlgebra.formalGammaSeriesGKZHom_appell_ne_zero`: non-degenerate Appell-type
  non-triviality witness for `formalGammaSeriesGKZHom`.

## References

- Mutsumi Saito, Bernd Sturmfels, and Nobuki Takayama, *Gröbner Deformations of Hypergeometric
  Differential Equations*, Algorithms and Computation in Mathematics 6, Springer-Verlag, Berlin,
  2000, doi:10.1007/978-3-662-04112-3.
- Bernd Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series 8, American
  Mathematical Society, Providence, RI, 1995, doi:10.1090/ulect/008.
- I. M. Gel'fand, A. V. Zelevinsky, and M. M. Kapranov, *Hypergeometric functions and toral
  manifolds*, Functional Analysis and Its Applications **23** (1989), 94–106,
  doi:10.1007/bf01078777.
- I. M. Gel'fand, M. M. Kapranov, and A. V. Zelevinsky, *Generalized Euler integrals and
  $A$-hypergeometric functions*, Advances in Mathematics **84** (1990), 255–271,
  doi:10.1016/0001-8708(90)90048-r.

## Tags

weyl algebra, gkz hypergeometric system, gamma series, gale duality, formal laurent series
-/

public section

namespace PaperLib.WeylAlgebra

open _root_.WeylAlgebra

/-! ### Formal shifted Laurent series module over the Weyl algebra -/

section ShiftedSeries

/-- Formal shifted Laurent/Puiseux series $\sum_{u \in \mathbb{Z}^{(\sigma)}} c_u\, x^{u + \gamma}$
indexed by finitely supported integer exponent vectors `u : σ →₀ ℤ` with coefficients in `R` and
shift parameter `γ : σ → R`. -/
@[ext]
structure ShiftedFormalSeries (σ R : Type*) (γ : σ → R) where
  /-- The coefficient of $x^{u + \gamma}$ for $u \in \mathbb{Z}^{(\sigma)}$. -/
  coeff : (σ →₀ ℤ) → R

section AddCommGroupAndModule

variable {σ R : Type*}

/-- Pointwise `Inhabited` instance on `ShiftedFormalSeries σ R γ`. -/
instance instInhabitedShiftedFormalSeries [Zero R] {γ : σ → R} :
    Inhabited (ShiftedFormalSeries σ R γ) :=
  ⟨⟨0⟩⟩

/-- Pointwise `AddCommGroup` structure on `ShiftedFormalSeries σ R γ`. -/
instance instAddCommGroupShiftedFormalSeries [AddCommGroup R] {γ : σ → R} :
    AddCommGroup (ShiftedFormalSeries σ R γ) where
  zero := ⟨0⟩
  add f g := ⟨f.coeff + g.coeff⟩
  neg f := ⟨-f.coeff⟩
  sub f g := ⟨f.coeff - g.coeff⟩
  nsmul n f := ⟨n • f.coeff⟩
  zsmul n f := ⟨n • f.coeff⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n f := by ext u; exact SubNegMonoid.zsmul_succ' n (f.coeff u)
  zsmul_neg' n f := by ext u; exact SubNegMonoid.zsmul_neg' n (f.coeff u)
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- Pointwise `Module R` structure on `ShiftedFormalSeries σ R γ`. -/
instance instModuleRingShiftedFormalSeries [Ring R] {γ : σ → R} :
    Module R (ShiftedFormalSeries σ R γ) where
  smul r f := ⟨fun u ↦ r * f.coeff u⟩
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

namespace ShiftedFormalSeries

@[simp, grind =]
theorem coeff_zero [AddCommGroup R] {γ : σ → R} (u : σ →₀ ℤ) :
    (0 : ShiftedFormalSeries σ R γ).coeff u = 0 := rfl

@[simp, grind =]
theorem coeff_add [AddCommGroup R] {γ : σ → R} (f g : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (f + g).coeff u = f.coeff u + g.coeff u := rfl

@[simp, grind =]
theorem coeff_sub [AddCommGroup R] {γ : σ → R} (f g : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (f - g).coeff u = f.coeff u - g.coeff u := rfl

@[simp, grind =]
theorem coeff_neg [AddCommGroup R] {γ : σ → R} (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (-f).coeff u = -f.coeff u := rfl

@[simp, grind =]
theorem coeff_smul [Ring R] {γ : σ → R} (r : R) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (r • f).coeff u = r * f.coeff u := rfl

@[simp, grind =]
theorem coeff_sum [AddCommGroup R] {γ : σ → R} {ι : Type*} (S : Finset ι)
    (g : ι → ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (∑ i ∈ S, g i).coeff u = ∑ i ∈ S, (g i).coeff u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

end ShiftedFormalSeries

end AddCommGroupAndModule

section WeylAction

variable {σ R : Type*} [CommRing R] {γ : σ → R}

namespace ShiftedFormalSeries

/-- Multiplication operator $x_i$ on `ShiftedFormalSeries σ R γ`, shifting coefficients via
$(x_i f)_u = f_{u - e_i}$. -/
noncomputable def shiftX (i : σ) : Module.End R (ShiftedFormalSeries σ R γ) where
  toFun f := ⟨fun u ↦ f.coeff (u - Finsupp.single i 1)⟩
  map_add' _ _ := by ext u; rfl
  map_smul' _ _ := by ext u; rfl

/-- Definitional equality for `PaperLib.WeylAlgebra.ShiftedFormalSeries.shiftX`. -/
theorem shiftX_def (i : σ) (f : ShiftedFormalSeries σ R γ) :
    shiftX i f = ⟨fun u ↦ f.coeff (u - Finsupp.single i 1)⟩ := by rfl

/-- Coefficient formula for `shiftX i`. -/
@[simp, grind =]
theorem coeff_shiftX (i : σ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (shiftX i f).coeff u = f.coeff (u - Finsupp.single i 1) := by rfl

/-- Formal partial derivative $\partial_i$ on `ShiftedFormalSeries σ R γ`, acting by
$(\partial_i f)_u = (u_i + 1 + \gamma_i)\, f_{u + e_i}$. -/
noncomputable def derivD (i : σ) : Module.End R (ShiftedFormalSeries σ R γ) where
  toFun f := ⟨fun u ↦ ((u i : R) + 1 + γ i) * f.coeff (u + Finsupp.single i 1)⟩
  map_add' _ _ := by ext u; simp [mul_add]
  map_smul' r f := by ext u; simp [mul_left_comm]

/-- Definitional equality for `PaperLib.WeylAlgebra.ShiftedFormalSeries.derivD`. -/
theorem derivD_def (i : σ) (f : ShiftedFormalSeries σ R γ) :
    derivD i f = ⟨fun u ↦ ((u i : R) + 1 + γ i) * f.coeff (u + Finsupp.single i 1)⟩ := by rfl

/-- Coefficient formula for `derivD i`. -/
@[simp, grind =]
theorem coeff_derivD (i : σ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (derivD i f).coeff u = ((u i : R) + 1 + γ i) * f.coeff (u + Finsupp.single i 1) := by rfl

/-- The coordinate shift operators `shiftX` and formal partial derivatives `derivD` satisfy the
canonical Weyl commutation relations in `Module.End R (ShiftedFormalSeries σ R γ)`. -/
theorem isWeylPair_shiftX_derivD :
    IsWeylPair (shiftX (σ := σ) (R := R) (γ := γ)) (derivD (σ := σ) (R := R) (γ := γ)) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext f u
    change (shiftX i (shiftX j f)).coeff u = (shiftX j (shiftX i f)).coeff u
    simp only [coeff_shiftX, sub_right_comm]
  · ext f u
    change (derivD i (derivD j f)).coeff u = (derivD j (derivD i f)).coeff u
    simp only [coeff_derivD, Finsupp.add_apply, Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp only [hij, hij.symm, ↓reduceIte, add_zero, add_right_comm]
      ring
  · ext f u
    change (derivD i (shiftX j f)).coeff u = (shiftX j (derivD i f)).coeff u
    simp only [coeff_derivD, coeff_shiftX, Finsupp.sub_apply, Finsupp.single_apply, hij.symm,
      ↓reduceIte, sub_zero, add_sub_right_comm]
  · ext f u
    change (derivD i (shiftX i f)).coeff u = (shiftX i (derivD i f) + f).coeff u
    simp only [coeff_add, coeff_derivD, coeff_shiftX, add_sub_cancel_right, sub_add_cancel,
      Finsupp.sub_apply, Finsupp.single_eq_same, Int.cast_sub, Int.cast_one]
    ring

/-- Canonical $R$-algebra homomorphism `WeylAlgebra R σ →ₐ[R] Module.End R
(ShiftedFormalSeries σ R γ)` sending `X R i ↦ shiftX i` and `D R i ↦ derivD i`. -/
noncomputable def toEndAlgHom :
    WeylAlgebra R σ →ₐ[R] Module.End R (ShiftedFormalSeries σ R γ) :=
  WeylAlgebra.lift R
    ⟨(shiftX (σ := σ) (R := R) (γ := γ), derivD (σ := σ) (R := R) (γ := γ)),
      isWeylPair_shiftX_derivD⟩

/-- Definitional equality for `PaperLib.WeylAlgebra.ShiftedFormalSeries.toEndAlgHom`. -/
theorem toEndAlgHom_def :
    toEndAlgHom (σ := σ) (R := R) (γ := γ) =
      WeylAlgebra.lift R
        ⟨(shiftX (σ := σ) (R := R) (γ := γ), derivD (σ := σ) (R := R) (γ := γ)),
          isWeylPair_shiftX_derivD⟩ := by rfl

end ShiftedFormalSeries

/-- Canonical left `WeylAlgebra R σ`-module structure on `ShiftedFormalSeries σ R γ` induced by
`ShiftedFormalSeries.shiftX` and `ShiftedFormalSeries.derivD`. -/
noncomputable instance instModuleWeylAlgebraShiftedFormalSeries :
    Module (WeylAlgebra R σ) (ShiftedFormalSeries σ R γ) :=
  Module.compHom (ShiftedFormalSeries σ R γ)
    (ShiftedFormalSeries.toEndAlgHom (σ := σ) (R := R) (γ := γ)).toRingHom

/-- Scalar tower compatibility between `R`, `WeylAlgebra R σ`, and `ShiftedFormalSeries σ R γ`. -/
noncomputable instance instIsScalarTowerWeylAlgebraShiftedFormalSeries :
    IsScalarTower R (WeylAlgebra R σ) (ShiftedFormalSeries σ R γ) where
  smul_assoc r w f := by
    change ShiftedFormalSeries.toEndAlgHom (r • w) f = r • ShiftedFormalSeries.toEndAlgHom w f
    rw [map_smul, LinearMap.smul_apply]

namespace ShiftedFormalSeries

/-- Action of `X R i` on `ShiftedFormalSeries σ R γ`. -/
@[simp, grind =]
theorem coeff_X_smul (i : σ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (X R i • f).coeff u = f.coeff (u - Finsupp.single i 1) := by
  change (toEndAlgHom (X R i) f).coeff u = _
  rw [toEndAlgHom_def, WeylAlgebra.lift_X]
  exact coeff_shiftX i f u

/-- Action of `D R i` on `ShiftedFormalSeries σ R γ`. -/
@[simp, grind =]
theorem coeff_D_smul (i : σ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (D R i • f).coeff u = ((u i : R) + 1 + γ i) * f.coeff (u + Finsupp.single i 1) := by
  change (toEndAlgHom (D R i) f).coeff u = _
  rw [toEndAlgHom_def, WeylAlgebra.lift_D]
  exact coeff_derivD i f u

/-- Action of the Euler operator `eulerOp R i = X R i * D R i` on `ShiftedFormalSeries σ R γ`. -/
@[simp, grind =]
theorem coeff_eulerOp_smul (i : σ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (eulerOp R i • f).coeff u = ((u i : R) + γ i) * f.coeff u := by
  rw [eulerOp_def, mul_smul, coeff_X_smul, coeff_D_smul, sub_add_cancel]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same, Int.cast_sub, Int.cast_one]
  ring

/-- Action of the $k$-th differential power `D R i ^ k` on `ShiftedFormalSeries σ R γ`. -/
@[simp, grind =]
theorem coeff_D_pow_smul (i : σ) (k : ℕ) (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (D R i ^ k • f).coeff u =
      (∏ j ∈ Finset.range k, ((u i : R) + (j + 1 : ℕ) + γ i)) *
        f.coeff (u + Finsupp.single i (k : ℤ)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, ih, coeff_D_smul, Finset.prod_range_succ, mul_assoc]
    congr 1
    congr 1
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Int.cast_add, Int.cast_natCast,
        Nat.cast_add, Nat.cast_one]
      ring
    · rw [add_assoc, ← Finsupp.single_add]
      simp

/-- Action of a commuting finite product of differential powers `D R i ^ e i` on
`ShiftedFormalSeries σ R γ`. -/
theorem coeff_noncommProd_D_pow_smul (S : Finset σ) (e : σ → ℕ)
    (f : ShiftedFormalSeries σ R γ) (u : σ →₀ ℤ) :
    (S.noncommProd (fun i ↦ D R i ^ e i) (D_pow_pairwise_commute_finset R S e) • f).coeff u =
      (∏ i ∈ S, ∏ j ∈ Finset.range (e i), ((u i : R) + (j + 1 : ℕ) + γ i)) *
        f.coeff (u + ∑ i ∈ S, Finsupp.single i (e i : ℤ)) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_smul, coeff_D_pow_smul, ih,
      Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, add_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Finsupp.single_eq_of_ne hia]

end ShiftedFormalSeries

end WeylAction

end ShiftedSeries

/-! ### Formal GKZ $\Gamma$-series and formal solution theorem -/

section FormalGammaSeries

/-- The formal GKZ $\Gamma$-series associated to an additive subgroup $L \le \mathbb{Z}^N$ and
shift vector $\gamma \in \mathbb{C}^N$, with coefficient
$\prod_{p} \Gamma(u_p + \gamma_p + 1)^{-1}$ for $u \in L$ and $0$ for $u \notin L$. -/
noncomputable def formalGammaSeries {N : ℕ} (L : AddSubgroup (Fin N → ℤ))
    (γ : Fin N → ℂ) : ShiftedFormalSeries (Fin N) ℂ γ where
  coeff u :=
    Set.indicator (L : Set (Fin N → ℤ))
      (fun v ↦ ∏ p : Fin N, (Complex.Gamma ((v p : ℂ) + γ p + 1))⁻¹) (u : Fin N → ℤ)

/-- Definitional equality for `PaperLib.WeylAlgebra.formalGammaSeries`. -/
theorem formalGammaSeries_def {N : ℕ} (L : AddSubgroup (Fin N → ℤ)) (γ : Fin N → ℂ)
    (u : Fin N →₀ ℤ) :
    (formalGammaSeries L γ).coeff u =
      Set.indicator (L : Set (Fin N → ℤ))
        (fun v ↦ ∏ p : Fin N, (Complex.Gamma ((v p : ℂ) + γ p + 1))⁻¹) (u : Fin N → ℤ) := by rfl

/-- Coefficient of `formalGammaSeries L γ` at an exponent `u` belonging to `L`. -/
@[simp, grind =]
theorem coeff_formalGammaSeries_of_mem {N : ℕ} (L : AddSubgroup (Fin N → ℤ)) (γ : Fin N → ℂ)
    {u : Fin N →₀ ℤ} (hu : (u : Fin N → ℤ) ∈ L) :
    (formalGammaSeries L γ).coeff u =
      ∏ p : Fin N, (Complex.Gamma ((u p : ℂ) + γ p + 1))⁻¹ := by
  rw [formalGammaSeries_def, Set.indicator_of_mem hu]

/-- Coefficient of `formalGammaSeries L γ` vanishes outside `L`. -/
@[simp, grind =]
theorem coeff_formalGammaSeries_of_notMem {N : ℕ} (L : AddSubgroup (Fin N → ℤ)) (γ : Fin N → ℂ)
    {u : Fin N →₀ ℤ} (hu : (u : Fin N → ℤ) ∉ L) :
    (formalGammaSeries L γ).coeff u = 0 := by
  rw [formalGammaSeries_def, Set.indicator_of_notMem hu]

/-- The formal GKZ $\Gamma$-series supported on the column $\mathbb{Z}$-span of a matrix
$G \in M_{N \times q}(\mathbb{Z})$. -/
noncomputable def galeFormalGammaSeries {N q : ℕ} (G : Matrix (Fin N) (Fin q) ℤ)
    (γ : Fin N → ℂ) : ShiftedFormalSeries (Fin N) ℂ γ :=
  formalGammaSeries (LinearMap.range G.mulVecLin).toAddSubgroup γ

/-- Definitional equality for `PaperLib.WeylAlgebra.galeFormalGammaSeries`. -/
theorem galeFormalGammaSeries_def {N q : ℕ} (G : Matrix (Fin N) (Fin q) ℤ) (γ : Fin N → ℂ) :
    galeFormalGammaSeries G γ =
      formalGammaSeries (LinearMap.range G.mulVecLin).toAddSubgroup γ := by rfl

/-- When `G` is a Gale dual of `A`, `galeFormalGammaSeries G γ` coincides with
`formalGammaSeries (relationLattice A) γ`. -/
theorem galeFormalGammaSeries_eq_formalGammaSeries {n N q : ℕ}
    {A : Matrix (Fin n) (Fin N) ℤ} {G : Matrix (Fin N) (Fin q) ℤ}
    (hG : IsGaleDual A G) (γ : Fin N → ℂ) :
    galeFormalGammaSeries G γ = formalGammaSeries (relationLattice A) γ := by
  have hL : (LinearMap.range G.mulVecLin).toAddSubgroup = relationLattice A := by
    ext l
    exact (hG.mem_relationLattice_iff l).symm
  rw [galeFormalGammaSeries_def, hL]

/-- Rising-factorial reciprocal Gamma identity:
$\left(\prod_{j=0}^{k-1} (z + j + 1)\right) \Gamma(z + k + 1)^{-1} = \Gamma(z + 1)^{-1}$
for all $z \in \mathbb{C}$ and $k \in \mathbb{N}$ (unconditionally, including at poles). -/
theorem prod_shift_mul_inv_Gamma (z : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (z + (j + 1 : ℕ))) * (Complex.Gamma (z + k + 1))⁻¹ =
      (Complex.Gamma (z + 1))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep :
        (z + (k + 1 : ℕ)) * (Complex.Gamma (z + (k + 1 : ℕ) + 1))⁻¹ =
          (Complex.Gamma (z + k + 1))⁻¹ := by
      have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + k + 1)
      have harg : z + (k + 1 : ℕ) = z + k + 1 := by push_cast; ring
      rw [harg]
      exact hrec.symm
    rw [hstep, ih]

private theorem finsupp_sum_single_apply {N : ℕ} (S : Finset (Fin N)) (e : Fin N → ℤ) (p : Fin N) :
    (∑ i ∈ S, Finsupp.single i (e i)) p = if p ∈ S then e p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hpa : p = a
    · subst hpa; simp [ha]
    · simp [hpa, Ne.symm hpa]

private theorem coeff_noncommProd_D_pow_smul_formalGammaSeries {N : ℕ}
    (L : AddSubgroup (Fin N → ℤ)) (γ : Fin N → ℂ)
    (S : Finset (Fin N)) (e : Fin N → ℕ) (u : Fin N →₀ ℤ) :
    (S.noncommProd (fun i ↦ D ℂ i ^ e i) (D_pow_pairwise_commute_finset ℂ S e) •
        formalGammaSeries L γ).coeff u =
      Set.indicator (L : Set (Fin N → ℤ))
        (fun _ ↦ ∏ p : Fin N, (Complex.Gamma ((u p : ℂ) + γ p + 1))⁻¹)
        ((u + ∑ i ∈ S, Finsupp.single i (e i : ℤ) : Fin N →₀ ℤ) : Fin N → ℤ) := by
  classical
  rw [ShiftedFormalSeries.coeff_noncommProd_D_pow_smul]
  set v : Fin N →₀ ℤ := ∑ i ∈ S, Finsupp.single i (e i : ℤ)
  have hv_apply : ∀ p : Fin N, v p = if p ∈ S then (e p : ℤ) else 0 := fun p ↦
    finsupp_sum_single_apply S (fun i ↦ (e i : ℤ)) p
  by_cases hmem : ((u + v : Fin N →₀ ℤ) : Fin N → ℤ) ∈ L
  · rw [coeff_formalGammaSeries_of_mem L γ hmem, Set.indicator_of_mem hmem]
    rw [← Finset.prod_mul_prod_compl S
      (fun p ↦ (Complex.Gamma (((u + v) p : ℂ) + γ p + 1))⁻¹)]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    have hS :
        (∏ p ∈ S,
          (∏ j ∈ Finset.range (e p), ((u p : ℂ) + (j + 1 : ℕ) + γ p)) *
            (Complex.Gamma (((u + v) p : ℂ) + γ p + 1))⁻¹) =
        ∏ p ∈ S, (Complex.Gamma ((u p : ℂ) + γ p + 1))⁻¹ := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpv : ((u + v) p : ℂ) + γ p + 1 = ((u p : ℂ) + γ p) + (e p : ℕ) + 1 := by
        simp only [Finsupp.add_apply, hv_apply p, hp, ↓reduceIte, Int.cast_add, Int.cast_natCast]
        ring
      have hprod :
          (∏ j ∈ Finset.range (e p), ((u p : ℂ) + (j + 1 : ℕ) + γ p)) =
            ∏ j ∈ Finset.range (e p), (((u p : ℂ) + γ p) + (j + 1 : ℕ)) := by
        refine Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hpv, hprod]
      exact prod_shift_mul_inv_Gamma ((u p : ℂ) + γ p) (e p)
    have hSc :
        (∏ p ∈ Sᶜ, (Complex.Gamma (((u + v) p : ℂ) + γ p + 1))⁻¹) =
          ∏ p ∈ Sᶜ, (Complex.Gamma ((u p : ℂ) + γ p + 1))⁻¹ := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp' : p ∉ S := Finset.mem_compl.mp hp
      simp [Finsupp.add_apply, hv_apply p, hp']
    rw [hS, hSc, Finset.prod_mul_prod_compl S]
  · rw [coeff_formalGammaSeries_of_notMem L γ hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- **GKZ box-operator annihilation**: for every integer relation
$l \in \mathrm{relationLattice}\,A$, the GKZ box operator `gkzBoxOp ℂ l` annihilates
`formalGammaSeries (relationLattice A) γ`. -/
theorem gkzBoxOp_smul_formalGammaSeries {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (γ : Fin N → ℂ) {l : Fin N → ℤ} (hl : l ∈ relationLattice A) :
    gkzBoxOp ℂ l • formalGammaSeries (relationLattice A) γ = 0 := by
  ext u
  rw [gkzBoxOp_def, sub_smul, ShiftedFormalSeries.coeff_sub, ShiftedFormalSeries.coeff_zero,
    coeff_noncommProd_D_pow_smul_formalGammaSeries,
    coeff_noncommProd_D_pow_smul_formalGammaSeries]
  set vneg : Fin N →₀ ℤ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ l i < 0), Finsupp.single i ((-l i).toNat : ℤ)
  set vpos : Fin N →₀ ℤ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < l i), Finsupp.single i ((l i).toNat : ℤ)
  have hshift :
      ((u + vneg : Fin N →₀ ℤ) : Fin N → ℤ) + l = ((u + vpos : Fin N →₀ ℤ) : Fin N → ℤ) := by
    ext i
    simp only [Pi.add_apply, Finsupp.coe_add, vneg, vpos, finsupp_sum_single_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hiff :
      ((u + vneg : Fin N →₀ ℤ) : Fin N → ℤ) ∈ relationLattice A ↔
        ((u + vpos : Fin N →₀ ℤ) : Fin N → ℤ) ∈ relationLattice A := by
    rw [← hshift]
    exact ⟨fun h ↦ (relationLattice A).add_mem h hl, fun h ↦ by
      simpa [add_sub_cancel_right] using (relationLattice A).sub_mem h hl⟩
  by_cases hmem : ((u + vneg : Fin N →₀ ℤ) : Fin N → ℤ) ∈ relationLattice A
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), sub_self]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem), sub_self]

/-- **GKZ Euler-operator annihilation**: if $A \gamma = \alpha$ over $\mathbb{C}$, then every
GKZ Euler operator `gkzEulerOp A (-α) j` annihilates `formalGammaSeries (relationLattice A) γ`. -/
theorem gkzEulerOp_smul_formalGammaSeries {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (α : Fin n → ℂ) (γ : Fin N → ℂ)
    (hαγ : ∀ j : Fin n, ∑ p : Fin N, (A j p : ℂ) * γ p = α j) (j : Fin n) :
    gkzEulerOp A (-α) j • formalGammaSeries (relationLattice A) γ = 0 := by
  ext u
  rw [gkzEulerOp_def, add_smul, ShiftedFormalSeries.coeff_add, ShiftedFormalSeries.coeff_zero,
    Finset.sum_smul]
  have hsum :
      ((∑ i : Fin N, ((A j i : ℂ) • eulerOp ℂ i) •
          formalGammaSeries (relationLattice A) γ).coeff u) =
        (∑ i : Fin N, (A j i : ℂ) * ((u i : ℂ) + γ i)) *
          (formalGammaSeries (relationLattice A) γ).coeff u := by
    rw [ShiftedFormalSeries.coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_assoc, ShiftedFormalSeries.coeff_smul, ShiftedFormalSeries.coeff_eulerOp_smul,
      mul_assoc]
  have halg :
      (algebraMap ℂ (WeylAlgebra ℂ (Fin N)) ((-α) j) •
          formalGammaSeries (relationLattice A) γ).coeff u =
        (-α j) * (formalGammaSeries (relationLattice A) γ).coeff u := by
    rw [algebraMap_smul, Pi.neg_apply, ShiftedFormalSeries.coeff_smul]
  rw [hsum, halg, ← add_mul]
  by_cases hu : (u : Fin N → ℤ) ∈ relationLattice A
  · have huZ : ∑ p : Fin N, A j p * u p = 0 := (mem_relationLattice_iff A u).mp hu j
    have huC : ∑ p : Fin N, (A j p : ℂ) * (u p : ℂ) = 0 := by
      exact_mod_cast huZ
    have hcoeff : ∑ i : Fin N, (A j i : ℂ) * ((u i : ℂ) + γ i) + -α j = 0 := by
      simp only [mul_add, Finset.sum_add_distrib, huC, hαγ j, zero_add, add_neg_cancel]
    rw [hcoeff, zero_mul]
  · rw [coeff_formalGammaSeries_of_notMem (relationLattice A) γ hu, mul_zero]

/-- The canonical `WeylAlgebra ℂ (Fin N)`-linear morphism from the GKZ $A$-hypergeometric module
`GKZModule ℂ A (-α)` to `ShiftedFormalSeries (Fin N) ℂ γ` sending the generator $1 \bmod
H_A(-\alpha)$ to `formalGammaSeries (relationLattice A) γ`. -/
noncomputable def formalGammaSeriesGKZHom {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (α : Fin n → ℂ) (γ : Fin N → ℂ)
    (hαγ : ∀ j : Fin n, ∑ p : Fin N, (A j p : ℂ) * γ p = α j) :
    GKZModule ℂ A (-α) →ₗ[WeylAlgebra ℂ (Fin N)] ShiftedFormalSeries (Fin N) ℂ γ :=
  GKZModule.lift A (-α) (formalGammaSeries (relationLattice A) γ)
    (fun _ hl ↦ gkzBoxOp_smul_formalGammaSeries A γ hl)
    (gkzEulerOp_smul_formalGammaSeries A α γ hαγ)

/-- Definitional equality for `PaperLib.WeylAlgebra.formalGammaSeriesGKZHom`. -/
theorem formalGammaSeriesGKZHom_def {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (α : Fin n → ℂ) (γ : Fin N → ℂ)
    (hαγ : ∀ j : Fin n, ∑ p : Fin N, (A j p : ℂ) * γ p = α j) :
    formalGammaSeriesGKZHom A α γ hαγ =
      GKZModule.lift A (-α) (formalGammaSeries (relationLattice A) γ)
        (fun _ hl ↦ gkzBoxOp_smul_formalGammaSeries A γ hl)
        (gkzEulerOp_smul_formalGammaSeries A α γ hαγ) := by rfl

/-- `formalGammaSeriesGKZHom` maps the canonical cyclic generator `1 mod gkzIdeal ℂ A (-α)` to
`formalGammaSeries (relationLattice A) γ`. -/
theorem formalGammaSeriesGKZHom_mkQ_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (α : Fin n → ℂ) (γ : Fin N → ℂ)
    (hαγ : ∀ j : Fin n, ∑ p : Fin N, (A j p : ℂ) * γ p = α j) :
    formalGammaSeriesGKZHom A α γ hαγ ((gkzIdeal ℂ A (-α)).mkQ 1) =
      formalGammaSeries (relationLattice A) γ :=
  GKZModule.lift_mkQ_one A (-α) _ _ _

/-- Simp-normal form of `formalGammaSeriesGKZHom_mkQ_one` on `Submodule.Quotient.mk 1`. -/
@[simp, grind =]
theorem formalGammaSeriesGKZHom_mk_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (α : Fin n → ℂ) (γ : Fin N → ℂ)
    (hαγ : ∀ j : Fin n, ∑ p : Fin N, (A j p : ℂ) * γ p = α j) :
    formalGammaSeriesGKZHom A α γ hαγ (Submodule.Quotient.mk 1) =
      formalGammaSeries (relationLattice A) γ :=
  formalGammaSeriesGKZHom_mkQ_one A α γ hαγ

end FormalGammaSeries

/-! ### Analytic $\Gamma$-series, Gale-dual form, and block-form reduction -/

section AnalyticGammaSeries

/-- The prefactor $\prod_{l=0}^{n-1} v_l^{\alpha_l}$ (leg factor) for a block GKZ $\Gamma$-series.
-/
noncomputable def gkzLegFactor {n : ℕ} (α : Fin n → ℂ) (v : Fin n → ℂ) : ℂ :=
  ∏ l : Fin n, v l ^ α l

/-- Definitional equality for `PaperLib.WeylAlgebra.gkzLegFactor`. -/
theorem gkzLegFactor_def {n : ℕ} (α : Fin n → ℂ) (v : Fin n → ℂ) :
    gkzLegFactor α v = ∏ l : Fin n, v l ^ α l := by rfl

/-- Single summand $\prod_{s=0}^{N-1} v_s^{l_s + \gamma_s} / \Gamma(l_s + \gamma_s + 1)$ of a
GKZ $\Gamma$-series at exponent vector $l \in \mathbb{Z}^N$. -/
noncomputable def gammaSeriesTerm {N : ℕ} (γ : Fin N → ℂ) (v : Fin N → ℂ) (l : Fin N → ℤ) : ℂ :=
  ∏ s : Fin N, v s ^ ((l s : ℂ) + γ s) / Complex.Gamma ((l s : ℂ) + γ s + 1)

/-- Definitional equality for `PaperLib.WeylAlgebra.gammaSeriesTerm`. -/
theorem gammaSeriesTerm_def {N : ℕ} (γ : Fin N → ℂ) (v : Fin N → ℂ) (l : Fin N → ℤ) :
    gammaSeriesTerm γ v l =
      ∏ s : Fin N, v s ^ ((l s : ℂ) + γ s) / Complex.Gamma ((l s : ℂ) + γ s + 1) := by rfl

/-- The analytic GKZ $\Gamma$-series $\sum_{l \in L} \prod_s v_s^{l_s + \gamma_s} /
\Gamma(l_s + \gamma_s + 1)$ summed over an additive subgroup $L \le \mathbb{Z}^N$. -/
noncomputable def analyticGammaSeries {N : ℕ} (L : AddSubgroup (Fin N → ℤ))
    (γ : Fin N → ℂ) (v : Fin N → ℂ) : ℂ :=
  ∑' l : L, gammaSeriesTerm γ v l.1

/-- Definitional equality for `PaperLib.WeylAlgebra.analyticGammaSeries`. -/
theorem analyticGammaSeries_def {N : ℕ} (L : AddSubgroup (Fin N → ℤ))
    (γ : Fin N → ℂ) (v : Fin N → ℂ) :
    analyticGammaSeries L γ v = ∑' l : L, gammaSeriesTerm γ v l.1 := by rfl

/-- The Gale-dual form of the analytic $\Gamma$-series, summed over $m \in \mathbb{Z}^q$ via
$l = G m$. -/
noncomputable def galeGammaSeries {N q : ℕ} (G : Matrix (Fin N) (Fin q) ℤ)
    (γ : Fin N → ℂ) (v : Fin N → ℂ) : ℂ :=
  ∑' m : Fin q → ℤ, gammaSeriesTerm γ v (G.mulVec m)

/-- Definitional equality for `PaperLib.WeylAlgebra.galeGammaSeries`. -/
theorem galeGammaSeries_def {N q : ℕ} (G : Matrix (Fin N) (Fin q) ℤ)
    (γ : Fin N → ℂ) (v : Fin N → ℂ) :
    galeGammaSeries G γ v = ∑' m : Fin q → ℤ, gammaSeriesTerm γ v (G.mulVec m) := by rfl

/-- Reindexing an analytic $\Gamma$-series along a Gale dual `G` of `A` preserves the sum
unconditionally. -/
theorem analyticGammaSeries_eq_galeGammaSeries {n N q : ℕ}
    {A : Matrix (Fin n) (Fin N) ℤ} {G : Matrix (Fin N) (Fin q) ℤ}
    (hG : IsGaleDual A G) (γ : Fin N → ℂ) (v : Fin N → ℂ) :
    analyticGammaSeries (relationLattice A) γ v = galeGammaSeries G γ v := by
  rw [analyticGammaSeries_def, galeGammaSeries_def,
    ← Equiv.tsum_eq hG.relationEquiv.toEquiv (fun l : relationLattice A ↦
      gammaSeriesTerm γ v l.1)]
  exact tsum_congr fun m ↦ by simp [IsGaleDual.coe_relationEquiv_apply]

/-- Reduced nonnegative-orthant summand for a block-form $\Gamma$-series indexed by
$m \in \mathbb{N}^q$. -/
noncomputable def blockGammaSeriesTerm {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (α : Fin n → ℂ) (v : Fin (n + q) → ℂ) (m : Fin q → ℕ) : ℂ :=
  (∏ l : Fin n,
      v (Fin.castAdd q l) ^ (-(B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ)) /
        Complex.Gamma (α l - (B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) + 1)) *
    (∏ p : Fin q, v (Fin.natAdd n p) ^ (m p) / (m p).factorial)

/-- Definitional equality for `PaperLib.WeylAlgebra.blockGammaSeriesTerm`. -/
theorem blockGammaSeriesTerm_def {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (α : Fin n → ℂ) (v : Fin (n + q) → ℂ) (m : Fin q → ℕ) :
    blockGammaSeriesTerm B α v m =
      (∏ l : Fin n,
          v (Fin.castAdd q l) ^ (-(B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ)) /
            Complex.Gamma (α l - (B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) + 1)) *
        (∏ p : Fin q, v (Fin.natAdd n p) ^ (m p) / (m p).factorial) := by rfl

/-- The block-form analytic $\Gamma$-series factored into the leg factor
`gkzLegFactor α (fun l ↦ v (Fin.castAdd q l))` times the $\mathbb{N}^q$-indexed hypergeometric
power series. -/
noncomputable def blockGammaSeries {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (α : Fin n → ℂ) (v : Fin (n + q) → ℂ) : ℂ :=
  gkzLegFactor α (fun l ↦ v (Fin.castAdd q l)) * ∑' m : Fin q → ℕ, blockGammaSeriesTerm B α v m

/-- Definitional equality for `PaperLib.WeylAlgebra.blockGammaSeries`. -/
theorem blockGammaSeries_def {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (α : Fin n → ℂ) (v : Fin (n + q) → ℂ) :
    blockGammaSeries B α v =
      gkzLegFactor α (fun l ↦ v (Fin.castAdd q l)) *
        ∑' m : Fin q → ℕ, blockGammaSeriesTerm B α v m := by rfl

/-- Any summand of `galeGammaSeries (blockGaleDual B) (blockGammaParam α) v` with a negative
coordinate $m_p < 0$ vanishes identically due to the pole of $\Gamma$ at nonpositive integers. -/
theorem gammaSeriesTerm_blockGaleDual_eq_zero_of_neg {n q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℤ) (α : Fin n → ℂ) (v : Fin (n + q) → ℂ)
    {m : Fin q → ℤ} (hm : ∃ p : Fin q, m p < 0) :
    gammaSeriesTerm (blockGammaParam α) v ((blockGaleDual B).mulVec m) = 0 := by
  obtain ⟨p, hp⟩ := hm
  rw [gammaSeriesTerm_def]
  refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n p)) ?_
  rw [blockGaleDual_mulVec_natAdd, blockGammaParam_natAdd, add_zero]
  set k : ℕ := (-(m p + 1)).toNat
  have hk : (m p : ℂ) + 1 = -(k : ℂ) := by
    have hkZ : m p + 1 = -(k : ℤ) := by omega
    exact_mod_cast hkZ
  rw [hk, Complex.Gamma_neg_nat_eq_zero, div_zero]

/-- On the nonnegative orthant $m \in \mathbb{N}^q$, each summand of
`galeGammaSeries (blockGaleDual B) (blockGammaParam α) v` factors as the leg factor times
`blockGammaSeriesTerm B α v m` whenever the first $n$ coordinates of $v$ are nonzero. -/
theorem gammaSeriesTerm_blockGaleDual_nat {n q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℤ) (α : Fin n → ℂ) {v : Fin (n + q) → ℂ}
    (hv : ∀ l : Fin n, v (Fin.castAdd q l) ≠ 0) (m : Fin q → ℕ) :
    gammaSeriesTerm (blockGammaParam α) v ((blockGaleDual B).mulVec (fun p ↦ (m p : ℤ))) =
      gkzLegFactor α (fun l ↦ v (Fin.castAdd q l)) * blockGammaSeriesTerm B α v m := by
  rw [gammaSeriesTerm_def, Fin.prod_univ_add, gkzLegFactor_def, blockGammaSeriesTerm_def,
    ← mul_assoc]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [blockGaleDual_mulVec_castAdd, blockGammaParam_castAdd, Int.cast_neg,
      ← mul_div_assoc, ← Complex.cpow_add _ _ (hv l)]
    have hexp1 : α l + -(B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) =
        -(B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) + α l := add_comm _ _
    have hexp2 : -(B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) + α l + 1 =
        α l - (B.mulVec (fun p ↦ (m p : ℤ)) l : ℂ) + 1 := by ring
    rw [hexp1, hexp2]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [blockGaleDual_mulVec_natAdd, blockGammaParam_natAdd, add_zero, Int.cast_natCast,
      Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial]

/-- **Block-form $\Gamma$-series reduction**: whenever the first $n$ coordinates of $v$ are
nonzero, the $\mathbb{Z}^q$-indexed Gale $\Gamma$-series reduces unconditionally to the
$\mathbb{N}^q$-indexed block $\Gamma$-series `blockGammaSeries B α v`. -/
theorem galeGammaSeries_blockGaleDual_eq_blockGammaSeries {n q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℤ) (α : Fin n → ℂ) {v : Fin (n + q) → ℂ}
    (hv : ∀ l : Fin n, v (Fin.castAdd q l) ≠ 0) :
    galeGammaSeries (blockGaleDual B) (blockGammaParam α) v = blockGammaSeries B α v := by
  rw [galeGammaSeries_def, blockGammaSeries_def]
  let ι : (Fin q → ℕ) → (Fin q → ℤ) := fun m p ↦ (m p : ℤ)
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦
    funext fun p ↦ Int.ofNat.inj (congrFun h p)
  have hsupp : Function.support
      (fun m : Fin q → ℤ ↦ gammaSeriesTerm (blockGammaParam α) v ((blockGaleDual B).mulVec m)) ⊆
      Set.range ι := by
    intro m hm
    by_contra hnot
    have hneg : ∃ p : Fin q, m p < 0 := by
      by_contra hall
      push Not at hall
      exact hnot ⟨fun p ↦ (m p).toNat, funext fun p ↦ Int.toNat_of_nonneg (hall p)⟩
    exact hm (gammaSeriesTerm_blockGaleDual_eq_zero_of_neg B α v hneg)
  rw [← hι_inj.tsum_eq hsupp,
    tsum_congr (gammaSeriesTerm_blockGaleDual_nat B α hv), tsum_mul_left]

/-- Combining Gale-dual reindexing with block reduction, the analytic $\Gamma$-series of
`blockToricMatrix B` with zero-padded parameter `blockGammaParam α` equals `blockGammaSeries B α v`
whenever the first $n$ coordinates of $v$ are nonzero. -/
theorem analyticGammaSeries_blockToricMatrix_eq_blockGammaSeries {n q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℤ) (α : Fin n → ℂ) {v : Fin (n + q) → ℂ}
    (hv : ∀ l : Fin n, v (Fin.castAdd q l) ≠ 0) :
    analyticGammaSeries (relationLattice (blockToricMatrix B)) (blockGammaParam α) v =
      blockGammaSeries B α v := by
  rw [analyticGammaSeries_eq_galeGammaSeries (isGaleDual_blockToricMatrix_blockGaleDual B),
    galeGammaSeries_blockGaleDual_eq_blockGammaSeries B α hv]

end AnalyticGammaSeries

/-! ### Non-degenerate Appell-type witness -/

section Witness

/-- Concrete non-constant parameter vector $\alpha = (0, 1, 2, 3) \in \mathbb{C}^4$ for the
$4 \times 6$ Appell-type block toric configuration `appellBlockMatrix`. -/
def appellGammaAlpha : Fin 4 → ℂ := fun l ↦ ((l : ℕ) : ℂ)

/-- Definitional equality for `PaperLib.WeylAlgebra.appellGammaAlpha`. -/
theorem appellGammaAlpha_def : appellGammaAlpha = fun l : Fin 4 ↦ ((l : ℕ) : ℂ) := by rfl

/-- Non-degenerate witness: for `appellBlockMatrix` and `appellGammaAlpha`, the induced formal
$\Gamma$-series GKZ module homomorphism `formalGammaSeriesGKZHom` is nonzero (its image of the
cyclic generator has constant-term coefficient $1 / 12 \neq 0$). -/
theorem formalGammaSeriesGKZHom_appell_ne_zero :
    formalGammaSeriesGKZHom (blockToricMatrix appellBlockMatrix) appellGammaAlpha
      (blockGammaParam appellGammaAlpha)
      (blockToricMatrix_mulVec_blockGammaParam appellBlockMatrix appellGammaAlpha) ≠ 0 := by
  intro hzero
  have h1 :
      (formalGammaSeriesGKZHom (blockToricMatrix appellBlockMatrix) appellGammaAlpha
        (blockGammaParam appellGammaAlpha)
        (blockToricMatrix_mulVec_blockGammaParam appellBlockMatrix appellGammaAlpha)
        ((gkzIdeal ℂ (blockToricMatrix appellBlockMatrix) (-appellGammaAlpha)).mkQ 1)).coeff 0 =
      0 := by
    rw [hzero, LinearMap.zero_apply, ShiftedFormalSeries.coeff_zero]
  rw [formalGammaSeriesGKZHom_mkQ_one,
    coeff_formalGammaSeries_of_mem _ _ (relationLattice _).zero_mem] at h1
  have hval :
      (∏ p : Fin (4 + 2),
          (Complex.Gamma (((0 : Fin (4 + 2) →₀ ℤ) p : ℂ) +
            blockGammaParam (q := 2) appellGammaAlpha p + 1))⁻¹) = (12 : ℂ)⁻¹ := by
    rw [Fin.prod_univ_add]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero, zero_add,
      blockGammaParam_castAdd, blockGammaParam_natAdd, appellGammaAlpha_def,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_one, inv_one, Finset.prod_const_one, mul_one,
      Fin.prod_univ_four]
    norm_num [Nat.factorial]
  rw [hval] at h1
  exact inv_ne_zero (by norm_num) h1

end Witness

end PaperLib.WeylAlgebra
