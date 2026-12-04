module

public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology

import Mathlib.Data.Int.Interval
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Exact

/-!
# Differential Scaling and Cochain Conversion of Reidemeister Torsion

This module develops scalar differential rescaling for `ℤ`-graded chain and cochain complexes of
modules over a commutative ring `R`, establishes the differential scaling laws for Reidemeister
torsion of based chain complexes (with and without homology bases) over a field `F`, and builds
the regrading bridge defining Reidemeister torsion and its differential scaling law for based
cochain complexes over `F`.

For a `ℤ`-graded chain complex `C` of vector spaces over a field `F` with ordered bases
`c i : Basis (Fin (n i)) F (C.X i)` and a unit `μ : Fˣ`, rescaling every differential by `μ`
yields a complex `PaperLib.ChainComplex.scaleD C (μ : F)` canonically isomorphic to `C` via the
degreewise homothety `μ ^ i • 𝟙 (C.X i)` (`PaperLib.ChainComplex.scaleDIso`). Evaluating the
isomorphism formula `HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det_toMatrix` on this
isomorphism gives the **chain differential scaling theorem**
(`PaperLib.ChainComplex.reidemeisterTorsion_scaleD`):
$$\tau(C, \mu d, c) \;=\; \tau(C, d, c) \cdot \mu^{\sum_i (-1)^i i \dim_F C_i}.$$
More generally, for a based chain complex with homology bases `h i` of `H_i(C)`, transporting the
homology bases along `scaleDIso` multiplies the based-homology torsion by the same weighted Euler
factor (`PaperLib.ChainComplex.reidemeisterTorsionWithHomology_scaleD`), while rescaling the
transported homology bases by `μ ^ i` (corresponding to unrescaled cycle representatives)
incorporates the homology-weighted Euler exponent
(`PaperLib.ChainComplex.reidemeisterTorsionWithHomology_scaleD_homology`).

Regrading a `ℤ`-graded cochain complex `K` of `F`-vector spaces into a chain complex via
`TauCeti`'s `ChainComplex.regradeEquivalence (ModuleCat F) 0` (so that `(toChainComplex K)_i =
K^{-i}` with the same differential) defines `PaperLib.CochainComplex.reidemeisterTorsion K c`.
Under this regrading, differential scaling by `μ : Fˣ` yields the **cochain differential scaling
theorem** (`PaperLib.CochainComplex.reidemeisterTorsion_scaleD`):
$$\tau(K, \mu d, c) \;=\; \tau(K, d, c) \cdot \mu^{\sum_k (-1)^{k+1} k \dim_F K^k}.$$
For bounded cochain complexes supported in `[0, N]`, we record the finite-range scaling formula
(`PaperLib.CochainComplex.reidemeisterTorsion_scaleD_of_supported_Icc`), the index-reversal identity
expressing the weighted Euler exponent in reversed indices `N - j`
(`PaperLib.CochainComplex.weightedEulerExponent_rev`,
`PaperLib.CochainComplex.weightedEulerExponent_rev_of_eulerChar_eq_zero`), and concrete two-term
acyclic and non-acyclic witnesses over any field `F`.

## Main definitions

* `PaperLib.ChainComplex.scaleD`, `PaperLib.CochainComplex.scaleD`: differential rescaling of
  `ℤ`-graded chain and cochain complexes in `ModuleCat R`.
* `PaperLib.ChainComplex.scaleDIso`, `PaperLib.CochainComplex.scaleDIso`: canonical isomorphisms
  between a unit-scaled complex and the original complex, yielding
  `PaperLib.ChainComplex.acyclic_scaleD_iff` and `PaperLib.CochainComplex.acyclic_scaleD_iff`.
* `PaperLib.ChainComplex.reidemeisterTorsion_scaleD`,
  `PaperLib.ChainComplex.reidemeisterTorsionWithHomology_map`,
  `PaperLib.ChainComplex.reidemeisterTorsionWithHomology_scaleD`,
  `PaperLib.ChainComplex.reidemeisterTorsionWithHomology_scaleD_homology`: differential scaling laws
  for Reidemeister torsion of based chain complexes with and without homology bases.
* `PaperLib.CochainComplex.toChainComplex`, `PaperLib.CochainComplex.reidemeisterTorsion`:
  cochain-to-chain regrading via `ChainComplex.regradeEquivalence (ModuleCat F) 0` and cochain
  Reidemeister torsion.
* `PaperLib.CochainComplex.acyclic_toChainComplex_iff`,
  `PaperLib.CochainComplex.reidemeisterTorsion_eq_zero_iff`,
  `PaperLib.CochainComplex.reidemeisterTorsion_ne_zero`,
  `PaperLib.CochainComplex.reidemeisterTorsion_scaleD`,
  `PaperLib.CochainComplex.reidemeisterTorsion_scaleD_of_supported_Icc`,
  `PaperLib.CochainComplex.weightedEulerExponent_rev`,
  `PaperLib.CochainComplex.weightedEulerExponent_rev_of_eulerChar_eq_zero`: acyclicity, vanishing
  criterion, differential scaling law, finite `[0, N]` range form, and reversed-index identity for
  cochain Reidemeister torsion.
* `PaperLib.ChainComplex.twoTermScaleWitness`,
  `PaperLib.ChainComplex.reidemeisterTorsion_twoTermScaleWitness`,
  `PaperLib.ChainComplex.reidemeisterTorsion_twoTermZeroWitness`,
  `PaperLib.CochainComplex.twoTermScaleWitness`,
  `PaperLib.CochainComplex.twoTermScaleWitness_mul`,
  `PaperLib.CochainComplex.reidemeisterTorsion_twoTermScaleWitness`: concrete two-term acyclic and
  non-acyclic witnesses over any field `F`.

## References

* J. Milnor (1962), *A duality theorem for Reidemeister torsion*, Ann. of Math. 76, 137–147,
  doi:10.2307/1970268.
* J. Milnor (1966), *Whitehead torsion*, Bull. Amer. Math. Soc. 72, 358–426,
  doi:10.1090/s0002-9904-1966-11484-2.
* V. G. Turaev (1986), *Reidemeister torsion in knot theory*, Russian Math. Surveys 41, 119–182,
  doi:10.1070/rm1986v041n01abeh003204.
* J. F. Davis and P. Kirk (2001), *Lecture Notes in Algebraic Topology*, Graduate Studies in
  Mathematics 35, Amer. Math. Soc., doi:10.1090/gsm/035.
-/

public section

open CategoryTheory Module

/-! ### 1. Differential Scaling of Chain and Cochain Complexes -/

section DifferentialScaling

variable {R : Type*} [CommRing R]

private lemma units_zpow_smul_comp_id {M : ModuleCat R} (μ : Rˣ) (a b : ℤ) (hab : a + b = 0) :
    (((μ ^ a : Rˣ) : R) • 𝟙 M) ≫ (((μ ^ b : Rˣ) : R) • 𝟙 M) = 𝟙 M := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, ← Units.val_mul, ← zpow_add,
    hab, zpow_zero, Units.val_one, one_smul]

namespace PaperLib.ChainComplex

open _root_.ChainComplex

/-- Rescale every differential of a `ℤ`-graded chain complex of `R`-modules by a scalar `μ : R`,
keeping the same underlying modules in every degree. -/
@[expose, implicit_reducible]
def scaleD (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : R) :
    _root_.ChainComplex (ModuleCat R) ℤ where
  X i := C.X i
  d i j := μ • C.d i j
  shape i j hij := by rw [C.shape i j hij, smul_zero]
  d_comp_d' i j k _ _ := by
    rw [Linear.smul_comp, Linear.comp_smul, HomologicalComplex.d_comp_d, smul_zero, smul_zero]

/-- Definitional characterization of `PaperLib.ChainComplex.scaleD`. -/
theorem scaleD_def (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : R) :
    scaleD C μ =
      { X := C.X
        d := fun i j ↦ μ • C.d i j
        shape := fun i j hij ↦ by rw [C.shape i j hij, smul_zero]
        d_comp_d' := fun i j k _ _ ↦ by
          rw [Linear.smul_comp, Linear.comp_smul, HomologicalComplex.d_comp_d, smul_zero,
            smul_zero] } :=
  rfl

@[simp, grind =]
theorem scaleD_X (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : R) (i : ℤ) :
    (scaleD C μ).X i = C.X i := rfl

@[simp, grind =]
theorem scaleD_d (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : R) (i j : ℤ) :
    (scaleD C μ).d i j = μ • C.d i j := rfl

@[simp, grind =]
theorem scaleD_one (C : _root_.ChainComplex (ModuleCat R) ℤ) : scaleD C (1 : R) = C := by
  cases C; simp [scaleD]

@[simp, grind =]
theorem scaleD_mul (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ ν : R) :
    scaleD (scaleD C μ) ν = scaleD C (ν * μ) := by
  cases C; simp [scaleD, mul_smul]

/-- The canonical isomorphism `scaleD C (μ : R) ≅ C` for a unit `μ : Rˣ`, acting in degree `i` by
scalar multiplication by `μ ^ i`. -/
@[expose]
def scaleDIso (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : Rˣ) : scaleD C (μ : R) ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      { hom := ((μ ^ i : Rˣ) : R) • 𝟙 (C.X i)
        inv := ((μ ^ (-i) : Rˣ) : R) • 𝟙 (C.X i)
        hom_inv_id := by exact units_zpow_smul_comp_id μ i (-i) (add_neg_cancel i)
        inv_hom_id := by exact units_zpow_smul_comp_id μ (-i) i (neg_add_cancel i) })
    (fun i j hij ↦ by
      have hji : j + 1 = i := by simpa [ComplexShape.down_Rel] using hij
      subst hji
      change (((μ ^ (j + 1) : Rˣ) : R) • 𝟙 (C.X (j + 1))) ≫ C.d (j + 1) j =
        ((μ : R) • C.d (j + 1) j) ≫ (((μ ^ j : Rˣ) : R) • 𝟙 (C.X j))
      rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
        smul_smul]
      congr 1
      rw [show (μ ^ (j + 1) : Rˣ) = μ * μ ^ j by rw [zpow_add_one, mul_comm], Units.val_mul,
        mul_comm])

@[simp, grind =]
theorem scaleDIso_hom_f (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleDIso C μ).hom.f i = ((μ ^ i : Rˣ) : R) • 𝟙 (C.X i) := rfl

@[simp, grind =]
theorem scaleDIso_inv_f (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleDIso C μ).inv.f i = ((μ ^ (-i) : Rˣ) : R) • 𝟙 (C.X i) := rfl

/-- Rescaling the differentials of a `ℤ`-graded chain complex by a unit preserves exactness in
every degree. -/
theorem exactAt_scaleD_iff (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleD C (μ : R)).ExactAt i ↔ C.ExactAt i :=
  ⟨fun h ↦ h.of_iso (scaleDIso C μ), fun h ↦ h.of_iso (scaleDIso C μ).symm⟩

/-- Rescaling the differentials of a `ℤ`-graded chain complex by a unit preserves acyclicity. -/
theorem acyclic_scaleD_iff (C : _root_.ChainComplex (ModuleCat R) ℤ) (μ : Rˣ) :
    (scaleD C (μ : R)).Acyclic ↔ C.Acyclic :=
  forall_congr' fun i ↦ exactAt_scaleD_iff C μ i

end PaperLib.ChainComplex

namespace PaperLib.CochainComplex

open _root_.CochainComplex

/-- Rescale every differential of a `ℤ`-graded cochain complex of `R`-modules by a scalar `μ : R`,
keeping the same underlying modules in every degree. -/
@[expose, implicit_reducible]
def scaleD (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : R) :
    _root_.CochainComplex (ModuleCat R) ℤ where
  X i := K.X i
  d i j := μ • K.d i j
  shape i j hij := by rw [K.shape i j hij, smul_zero]
  d_comp_d' i j k _ _ := by
    rw [Linear.smul_comp, Linear.comp_smul, HomologicalComplex.d_comp_d, smul_zero, smul_zero]

/-- Definitional characterization of `PaperLib.CochainComplex.scaleD`. -/
theorem scaleD_def (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : R) :
    scaleD K μ =
      { X := K.X
        d := fun i j ↦ μ • K.d i j
        shape := fun i j hij ↦ by rw [K.shape i j hij, smul_zero]
        d_comp_d' := fun i j k _ _ ↦ by
          rw [Linear.smul_comp, Linear.comp_smul, HomologicalComplex.d_comp_d, smul_zero,
            smul_zero] } :=
  rfl

@[simp, grind =]
theorem scaleD_X (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : R) (i : ℤ) :
    (scaleD K μ).X i = K.X i := rfl

@[simp, grind =]
theorem scaleD_d (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : R) (i j : ℤ) :
    (scaleD K μ).d i j = μ • K.d i j := rfl

@[simp, grind =]
theorem scaleD_one (K : _root_.CochainComplex (ModuleCat R) ℤ) : scaleD K (1 : R) = K := by
  cases K; simp [scaleD]

@[simp, grind =]
theorem scaleD_mul (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ ν : R) :
    scaleD (scaleD K μ) ν = scaleD K (ν * μ) := by
  cases K; simp [scaleD, mul_smul]

/-- The canonical isomorphism `scaleD K (μ : R) ≅ K` for a unit `μ : Rˣ`, acting in degree `i` by
scalar multiplication by `μ ^ (-i)`. -/
@[expose]
def scaleDIso (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : Rˣ) : scaleD K (μ : R) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      { hom := ((μ ^ (-i) : Rˣ) : R) • 𝟙 (K.X i)
        inv := ((μ ^ i : Rˣ) : R) • 𝟙 (K.X i)
        hom_inv_id := by exact units_zpow_smul_comp_id μ (-i) i (neg_add_cancel i)
        inv_hom_id := by exact units_zpow_smul_comp_id μ i (-i) (add_neg_cancel i) })
    (fun i j hij ↦ by
      have hij' : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
      subst hij'
      change (((μ ^ (-i) : Rˣ) : R) • 𝟙 (K.X i)) ≫ K.d i (i + 1) =
        ((μ : R) • K.d i (i + 1)) ≫ (((μ ^ (-(i + 1)) : Rˣ) : R) • 𝟙 (K.X (i + 1)))
      rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
        smul_smul]
      congr 1
      have hpow : (μ ^ (-i) : Rˣ) = μ * μ ^ (-(i + 1)) := by
        rw [← zpow_one_add, neg_add, add_comm (-i : ℤ) (-1), ← add_assoc, add_neg_cancel, zero_add]
      rw [hpow, Units.val_mul, mul_comm])

@[simp, grind =]
theorem scaleDIso_hom_f (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleDIso K μ).hom.f i = ((μ ^ (-i) : Rˣ) : R) • 𝟙 (K.X i) := rfl

@[simp, grind =]
theorem scaleDIso_inv_f (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleDIso K μ).inv.f i = ((μ ^ i : Rˣ) : R) • 𝟙 (K.X i) := rfl

/-- Rescaling the differentials of a `ℤ`-graded cochain complex by a unit preserves exactness in
every degree. -/
theorem exactAt_scaleD_iff (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : Rˣ) (i : ℤ) :
    (scaleD K (μ : R)).ExactAt i ↔ K.ExactAt i :=
  ⟨fun h ↦ h.of_iso (scaleDIso K μ), fun h ↦ h.of_iso (scaleDIso K μ).symm⟩

/-- Rescaling the differentials of a `ℤ`-graded cochain complex by a unit preserves acyclicity. -/
theorem acyclic_scaleD_iff (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : Rˣ) :
    (scaleD K (μ : R)).Acyclic ↔ K.Acyclic :=
  forall_congr' fun i ↦ exactAt_scaleD_iff K μ i

end PaperLib.CochainComplex

end DifferentialScaling

/-! ### 2. Differential Scaling of Chain Reidemeister Torsion -/

section ChainTorsionScaling

variable {F : Type*} [Field F]

namespace PaperLib.ChainComplex

open _root_.ChainComplex

private lemma det_toMatrix_smul_id {V : ModuleCat F} {m : ℕ} (b : Basis (Fin m) F V) (a : F) :
    (LinearMap.toMatrix b b (a • 𝟙 V).hom).det = a ^ m := by
  rw [ModuleCat.hom_smul, ModuleCat.hom_id, map_smul, LinearMap.toMatrix_id, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin, mul_one]

private lemma finprod_zpow_eq_zpow_finsum {n : ℤ → ℕ} (hn : {i | n i ≠ 0}.Finite) (μ : Fˣ) :
    (∏ᶠ i : ℤ, (((μ ^ i : Fˣ) : F) ^ n i) ^ (i.negOnePow : ℤ)) =
      (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (n i : ℤ)) := by
  classical
  have hfin_prod : Function.mulSupport
      (fun i : ℤ ↦ (((μ ^ i : Fˣ) : F) ^ n i) ^ (i.negOnePow : ℤ)) ⊆ hn.toFinset := fun i hi ↦ by
    rw [Function.mem_mulSupport] at hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact fun hni ↦ hi (by simp [hni])
  have hfin_sum : Function.support
      (fun i : ℤ ↦ (i.negOnePow : ℤ) * i * (n i : ℤ)) ⊆ hn.toFinset := fun i hi ↦ by
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact fun hni ↦ hi (by simp [hni])
  rw [finprod_eq_prod_of_mulSupport_subset _ hfin_prod,
    finsum_eq_sum_of_support_subset _ hfin_sum,
    ← Finset.prod_zpow_eq_zpow_sum_of_isUnit hn.toFinset μ.isUnit]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast ((μ : F) ^ i) (n i), ← zpow_mul, ← zpow_mul]
  congr 1; ring

/-- **Differential scaling of chain Reidemeister torsion.** Let `C` be a `ℤ`-graded chain complex
of `F`-vector spaces with ordered bases `c i : Basis (Fin (n i)) F (C.X i)`, and let `μ : Fˣ` be a
unit. Rescaling every differential of `C` by `μ` multiplies its Reidemeister torsion by
`μ ^ (∑ᶠ i : ℤ, (-1) ^ i * i * n i)`. This holds unconditionally (both sides vanish when `C` is
unbounded or non-acyclic). -/
theorem reidemeisterTorsion_scaleD (C : _root_.ChainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (μ : Fˣ) :
    (scaleD C (μ : F)).reidemeisterTorsion c =
      C.reidemeisterTorsion c * (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (n i : ℤ)) := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · rw [HomologicalComplex.reidemeisterTorsion_of_not_finite (scaleD C (μ : F)) c hn,
      HomologicalComplex.reidemeisterTorsion_of_not_finite C c hn, zero_mul]
  rw [HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det_toMatrix
    (C := scaleD C (μ : F)) (D := C) c (scaleDIso C μ) c]
  congr 1
  calc
    ∏ᶠ i : ℤ, (LinearMap.toMatrix (c i) (c i) ((scaleDIso C μ).hom.f i).hom).det ^
        (i.negOnePow : ℤ)
      = ∏ᶠ i : ℤ, (((μ ^ i : Fˣ) : F) ^ n i) ^ (i.negOnePow : ℤ) :=
          finprod_congr fun i ↦ by rw [scaleDIso_hom_f, det_toMatrix_smul_id]
    _ = (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (n i : ℤ)) :=
          finprod_zpow_eq_zpow_finsum hn μ

/-- **Invariance of based-homology torsion under isomorphisms of complexes.** Transporting both the
chain bases `c i` and the homology bases `h i` along an isomorphism `e : C ≅ D` preserves
`HomologicalComplex.reidemeisterTorsionWithHomology`. -/
theorem reidemeisterTorsionWithHomology_map {C D : _root_.ChainComplex (ModuleCat F) ℤ} (e : C ≅ D)
    {n m : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Basis (Fin (m i)) F (C.homology i)) :
    D.reidemeisterTorsionWithHomology
        (fun i ↦ (c i).map (HomologicalComplex.Hom.isoApp e i).toLinearEquiv)
        (fun i ↦ (h i).map (HomologicalComplex.homologyMapIso e i).toLinearEquiv) =
      C.reidemeisterTorsionWithHomology c h := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · simp [HomologicalComplex.reidemeisterTorsionWithHomology_of_not_finite _ _ _ hn]
  have hfinC : ∀ i, Module.Finite F (C.X i) := fun i ↦ .of_basis (c i)
  have : ∀ i, Module.Finite F (D.X i) := fun i ↦
    .of_basis ((c i).map (HomologicalComplex.Hom.isoApp e i).toLinearEquiv)
  let eX (i : ℤ) : C.X i ≃ₗ[F] D.X i := (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  let eB (j : ℤ) : LinearMap.range (C.d (j + 1) j).hom ≃ₗ[F]
      LinearMap.range (D.d (j + 1) j).hom :=
    LinearEquiv.ofLinearMap (e.hom.boundaryMap (j + 1) j) (e.inv.boundaryMap (j + 1) j)
      (by
        ext ⟨_, x, rfl⟩
        simp only [LinearMap.comp_apply, LinearMap.id_apply, HomologicalComplex.Hom.coe_boundaryMap]
        rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.inv_hom_id,
          HomologicalComplex.id_f, ConcreteCategory.id_apply])
      (by
        ext ⟨_, x, rfl⟩
        simp only [LinearMap.comp_apply, LinearMap.id_apply, HomologicalComplex.Hom.coe_boundaryMap]
        rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.hom_inv_id,
          HomologicalComplex.id_f, ConcreteCategory.id_apply])
  let bC (j : ℤ) := HomologicalComplex.chosenBoundaryBasis C c (j + 1) j
  let sC (j : ℤ) := HomologicalComplex.chosenBoundaryLift C c (j + 1) j
  have hsC (j : ℤ) (k) : (C.d (j + 1) j).hom (sC j k) = bC j k :=
    HomologicalComplex.chosenBoundaryLift_spec C c (j + 1) j k
  let yC (i : ℤ) (k : Fin (m i)) : C.cycles i :=
    Function.surjInv (C.moduleCat_homologyπ_surjective i) (h i k)
  have hyC (i : ℤ) (k : Fin (m i)) : C.homologyπ i (yC i k) = h i k :=
    Function.surjInv_eq (C.moduleCat_homologyπ_surjective i) _
  let bD (j : ℤ) := (bC j).map (eB j)
  let sD (j : ℤ) (k) : D.X (j + 1) := eX (j + 1) (sC j k)
  have hsD (j : ℤ) (k) : (D.d (j + 1) j).hom (sD j k) = bD j k := by
    have hbD : (bD j k : D.X j) = (e.hom.f j).hom (bC j k) := by
      simp only [bD, eB, Basis.map_apply, LinearEquiv.coe_ofLinearMap,
        HomologicalComplex.Hom.coe_boundaryMap]
    rw [hbD]
    exact (HomologicalComplex.Hom.comm_apply e.hom (j + 1) j (sC j k)).trans
      (congrArg (e.hom.f j).hom (hsC j k))
  let yD (i : ℤ) (k : Fin (m i)) : D.cycles i := HomologicalComplex.cyclesMap e.hom i (yC i k)
  have hyD (i : ℤ) (k : Fin (m i)) :
      D.homologyπ i (yD i k) =
        (h i).map (HomologicalComplex.homologyMapIso e i).toLinearEquiv k := by
    simp only [yD, Basis.map_apply, Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom,
      ← HomologicalComplex.moduleCat_homologyMap_homologyπ, hyC]
  rw [HomologicalComplex.reidemeisterTorsionWithHomology_eq_finprod hn bD yD hyD sD hsD,
    HomologicalComplex.reidemeisterTorsionWithHomology_eq_finprod hn bC yC hyC sC hsC]
  refine finprod_congr fun j ↦ congrArg (· ^ (j.negOnePow : ℤ)) ?_
  have hdim : n (j + 1) = finrank F (LinearMap.range (C.d (j + 1 + 1) (j + 1)).hom) +
      m (j + 1) + finrank F (LinearMap.range (C.d (j + 1) j).hom) := by
    have hker := LinearMap.finrank_range_add_finrank_ker (C.d (j + 1) j).hom
    have hH := (C.exact_inclusion_moduleCatKerHomologyClass
        ((ComplexShape.down ℤ).next_eq' rfl) (_root_.ChainComplex.prev ℤ (j + 1))).finrank_eq_add
      (Submodule.inclusion_injective _) fun x ↦ by
        obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective (j + 1) x
        exact ⟨C.moduleCatCyclesToKer (j + 1) j z,
          C.moduleCatKerHomologyClass_moduleCatCyclesToKer _ _⟩
    rw [finrank_eq_card_basis (c (j + 1)), Fintype.card_fin] at hker
    rw [finrank_eq_card_basis (h (j + 1)), Fintype.card_fin] at hH
    omega
  rw [HomologicalComplex.torsionBracketWithHomology_eq_det_append _ _ _ _ _ _ _ _ hdim,
    HomologicalComplex.torsionBracketWithHomology_eq_det_append _ _ _ _ _ _ _ _ hdim,
    Basis.det_map]
  congr 1; ext k
  obtain ⟨k, rfl⟩ := (finCongr hdim.symm).surjective k
  have hcancel (v : C.X (j + 1)) : (e.inv.f (j + 1)).hom ((e.hom.f (j + 1)).hom v) = v := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.hom_inv_id,
      HomologicalComplex.id_f, ConcreteCategory.id_apply]
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left k => simpa [bD, eB] using hcancel (bC (j + 1) k)
    | right k => simpa [yD] using hcancel (C.iCycles (j + 1) (yC (j + 1) k))
  | right k => simpa [sD, eX] using hcancel (sC j k)

/-- **Differential scaling of based-homology Reidemeister torsion.** Let `(C, c, h)` be a based
`ℤ`-graded chain complex of `F`-vector spaces with homology bases `h i` of `H_i(C)`, and let
`μ : Fˣ` be a unit. Transporting the homology bases `h i` to `H_i(scaleD C μ)` along
`(scaleDIso C μ).symm` multiplies the based-homology torsion by
`μ ^ (∑ᶠ i : ℤ, (-1) ^ i * i * n i)`. -/
theorem reidemeisterTorsionWithHomology_scaleD (C : _root_.ChainComplex (ModuleCat F) ℤ)
    {n m : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Basis (Fin (m i)) F (C.homology i)) (μ : Fˣ) :
    (scaleD C (μ : F)).reidemeisterTorsionWithHomology c
        (fun i ↦
          (h i).map (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv) =
      C.reidemeisterTorsionWithHomology c h *
        (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (n i : ℤ)) := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · rw [HomologicalComplex.reidemeisterTorsionWithHomology_of_not_finite (scaleD C (μ : F)) c _ hn,
      HomologicalComplex.reidemeisterTorsionWithHomology_of_not_finite C c h hn, zero_mul]
  have hmap := reidemeisterTorsionWithHomology_map (scaleDIso C μ) c
    (fun i ↦ (h i).map (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv)
  have hh : (fun i ↦
      ((h i).map (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).map
        (HomologicalComplex.homologyMapIso (scaleDIso C μ) i).toLinearEquiv) = h := by
    funext i; ext k
    simp only [Basis.map_apply, Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom,
      ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.symm_hom,
      Iso.inv_hom_id, HomologicalComplex.homologyMap_id, ConcreteCategory.id_apply]
  rw [hh] at hmap
  rw [← hmap, HomologicalComplex.reidemeisterTorsionWithHomology_eq_mul_finprod_det
    (c := c) (h := h)
    (fun i ↦ (c i).map (HomologicalComplex.Hom.isoApp (scaleDIso C μ) i).toLinearEquiv)]
  congr 1
  calc
    ∏ᶠ i : ℤ, (c i).det
        ((c i).map (HomologicalComplex.Hom.isoApp (scaleDIso C μ) i).toLinearEquiv) ^
          (i.negOnePow : ℤ)
      = ∏ᶠ i : ℤ, (LinearMap.toMatrix (c i) (c i) ((scaleDIso C μ).hom.f i).hom).det ^
          (i.negOnePow : ℤ) :=
            finprod_congr fun i ↦ by
              rw [Basis.det_apply]; congr 2; ext r k
              simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    _ = ∏ᶠ i : ℤ, (((μ ^ i : Fˣ) : F) ^ n i) ^ (i.negOnePow : ℤ) :=
          finprod_congr fun i ↦ by rw [scaleDIso_hom_f, det_toMatrix_smul_id]
    _ = (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (n i : ℤ)) :=
          finprod_zpow_eq_zpow_finsum hn μ

/-- **Differential scaling of based-homology torsion with degreewise rescaled homology bases.** If
the homology basis of `H_i(scaleD C μ)` is obtained from `h i` by transporting along
`(scaleDIso C μ).symm` and rescaling each vector in degree `i` by `μ ^ i` (matching the
unrescaled cycle representatives in `C.X i`), then the based-homology torsion scales by
`μ ^ (∑ᶠ i : ℤ, (-1) ^ i * i * (n i - m i))`. -/
theorem reidemeisterTorsionWithHomology_scaleD_homology (C : _root_.ChainComplex (ModuleCat F) ℤ)
    {n m : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Basis (Fin (m i)) F (C.homology i)) (μ : Fˣ) :
    (scaleD C (μ : F)).reidemeisterTorsionWithHomology c
        (fun i ↦ ((h i).map
          (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).unitsSMul
            (fun _ ↦ μ ^ i)) =
      C.reidemeisterTorsionWithHomology c h *
        (μ : F) ^ (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * ((n i : ℤ) - (m i : ℤ))) := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · rw [HomologicalComplex.reidemeisterTorsionWithHomology_of_not_finite (scaleD C (μ : F)) c _ hn,
      HomologicalComplex.reidemeisterTorsionWithHomology_of_not_finite C c h hn, zero_mul]
  have hm_fin : {i | m i ≠ 0}.Finite := hn.subset fun i hi ↦ by
    have : Module.Finite F (C.X i) := .of_basis (c i)
    have hle := HomologicalComplex.finrank_homology_le_finrank_X C i
    rw [finrank_eq_card_basis (h i), finrank_eq_card_basis (c i), Fintype.card_fin,
      Fintype.card_fin] at hle
    simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  rw [HomologicalComplex.reidemeisterTorsionWithHomology_eq_mul_finprod_det_homology
      (C := scaleD C (μ : F)) (c := c)
      (h := fun i ↦ (h i).map
        (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv),
    reidemeisterTorsionWithHomology_scaleD C c h μ, mul_assoc]
  congr 1
  have hHprod : (∏ᶠ i : ℤ,
      ((h i).map (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).det
        (((h i).map
          (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).unitsSMul
            (fun _ ↦ μ ^ i)) ^ ((i + 1).negOnePow : ℤ)) =
      (μ : F) ^ (-(∑ᶠ i : ℤ, (i.negOnePow : ℤ) * i * (m i : ℤ))) := by
    rw [show (∏ᶠ i : ℤ,
          ((h i).map (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).det
            (((h i).map
              (HomologicalComplex.homologyMapIso (scaleDIso C μ).symm i).toLinearEquiv).unitsSMul
                (fun _ ↦ μ ^ i)) ^ ((i + 1).negOnePow : ℤ)) =
          (∏ᶠ i : ℤ, (((μ ^ i : Fˣ) : F) ^ m i) ^ (i.negOnePow : ℤ))⁻¹ by
        rw [← finprod_inv_distrib]
        exact finprod_congr fun i ↦ by simp [Int.negOnePow_succ],
      finprod_zpow_eq_zpow_finsum hm_fin μ, zpow_neg]
  rw [hHprod, ← zpow_add₀ μ.ne_zero]
  congr 1
  have hsupp_n : Function.HasFiniteSupport (fun i : ℤ ↦ (i.negOnePow : ℤ) * i * (n i : ℤ)) :=
    hn.subset fun i hi ↦ by
      rw [Function.mem_support] at hi; exact fun hni ↦ hi (by simp [hni])
  have hsupp_m : Function.HasFiniteSupport (fun i : ℤ ↦ (i.negOnePow : ℤ) * i * (m i : ℤ)) :=
    hm_fin.subset fun i hi ↦ by
      rw [Function.mem_support] at hi; exact fun hmi ↦ hi (by simp [hmi])
  rw [← sub_eq_add_neg, ← finsum_sub_distrib hsupp_n hsupp_m]
  exact finsum_congr fun i ↦ by ring

end PaperLib.ChainComplex

end ChainTorsionScaling

/-! ### 3. Cochain Regrading and Cochain Reidemeister Torsion -/

section CochainTorsion

namespace PaperLib.CochainComplex

open _root_.CochainComplex

section Regrading

variable {R : Type*} [CommRing R]

/-- Convert a `ℤ`-graded cochain complex `K` of `R`-modules into a `ℤ`-graded chain complex via
`TauCeti`'s `ChainComplex.regradeEquivalence (ModuleCat R) 0`, so that
`(toChainComplex K).X i = K.X (0 - i)` with the same differentials. -/
@[expose, implicit_reducible]
noncomputable def toChainComplex (K : _root_.CochainComplex (ModuleCat R) ℤ) :
    _root_.ChainComplex (ModuleCat R) ℤ :=
  (_root_.ChainComplex.regradeEquivalence (ModuleCat R) 0).inverse.obj K

/-- Definitional characterization of `PaperLib.CochainComplex.toChainComplex`. -/
theorem toChainComplex_def (K : _root_.CochainComplex (ModuleCat R) ℤ) :
    toChainComplex K = (_root_.ChainComplex.regradeEquivalence (ModuleCat R) 0).inverse.obj K := rfl

@[simp, grind =]
theorem toChainComplex_X (K : _root_.CochainComplex (ModuleCat R) ℤ) (i : ℤ) :
    (toChainComplex K).X i = K.X (0 - i) := rfl

@[simp, grind =]
theorem toChainComplex_d (K : _root_.CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    (toChainComplex K).d i j = K.d (0 - i) (0 - j) := rfl

/-- `PaperLib.CochainComplex.toChainComplex` intertwines differential scaling on cochain complexes
with differential scaling on chain complexes. -/
@[simp, grind =]
theorem toChainComplex_scaleD (K : _root_.CochainComplex (ModuleCat R) ℤ) (μ : R) :
    toChainComplex (scaleD K μ) = PaperLib.ChainComplex.scaleD (toChainComplex K) μ := by
  cases K; rfl

/-- The regraded chain complex `toChainComplex K` is exact at `i` if and only if `K` is exact at
`-i`. -/
theorem exactAt_toChainComplex_iff (K : _root_.CochainComplex (ModuleCat R) ℤ) (i : ℤ) :
    (toChainComplex K).ExactAt i ↔ K.ExactAt (-i) := by
  have hiso := HomologicalComplex.restriction.sc'Iso K (ComplexShape.embeddingDownIntUpIntSub 0)
    (i + 1) i (i - 1) (i' := -i - 1) (j' := -i) (k' := -i + 1)
    (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp)
  rw [(toChainComplex K).exactAt_iff' (i + 1) i (i - 1) (by simp) (by simp),
    K.exactAt_iff' (-i - 1) (-i) (-i + 1) (by simp) (by simp)]
  exact ShortComplex.exact_iff_of_iso hiso

/-- The regraded chain complex `toChainComplex K` is acyclic if and only if `K` is acyclic. -/
theorem acyclic_toChainComplex_iff (K : _root_.CochainComplex (ModuleCat R) ℤ) :
    (toChainComplex K).Acyclic ↔ K.Acyclic :=
  ⟨fun h k ↦ by simpa using (exactAt_toChainComplex_iff K (-k)).1 (h (-k)),
   fun h i ↦ (exactAt_toChainComplex_iff K i).2 (h (-i))⟩

end Regrading

section FieldTorsion

variable {F : Type*} [Field F]

/-- The Reidemeister torsion of a based `ℤ`-graded cochain complex `(K, c)` over a field `F`,
defined as the Reidemeister torsion of the regraded chain complex `toChainComplex K` with the
regraded bases `c (0 - i)` in degree `i`. -/
@[expose]
noncomputable def reidemeisterTorsion (K : _root_.CochainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ k, Basis (Fin (n k)) F (K.X k)) : F :=
  (toChainComplex K).reidemeisterTorsion (fun i ↦ c (0 - i))

/-- Definitional characterization of `PaperLib.CochainComplex.reidemeisterTorsion`. -/
theorem reidemeisterTorsion_def (K : _root_.CochainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ k, Basis (Fin (n k)) F (K.X k)) :
    reidemeisterTorsion K c = (toChainComplex K).reidemeisterTorsion (fun i ↦ c (0 - i)) := rfl

private lemma finite_support_zero_sub_iff {n : ℤ → ℕ} :
    {i : ℤ | n (0 - i) ≠ 0}.Finite ↔ {k : ℤ | n k ≠ 0}.Finite := by
  have himg : (fun i : ℤ ↦ -i) '' {i : ℤ | n (0 - i) ≠ 0} = {k : ℤ | n k ≠ 0} := by
    ext k
    exact ⟨by rintro ⟨i, hi, rfl⟩; simpa using hi, fun hk ↦ ⟨-k, by simpa using hk, by simp⟩⟩
  rw [← himg]
  exact (Set.finite_image_iff (Equiv.neg ℤ).injective.injOn).symm

/-- The Reidemeister torsion of a non-acyclic cochain complex is `0`. -/
@[simp]
theorem reidemeisterTorsion_of_not_acyclic (K : _root_.CochainComplex (ModuleCat F) ℤ)
    {n : ℤ → ℕ} (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (h : ¬K.Acyclic) :
    reidemeisterTorsion K c = 0 :=
  HomologicalComplex.reidemeisterTorsion_of_not_acyclic _ _ (mt (acyclic_toChainComplex_iff K).1 h)

/-- The Reidemeister torsion of an unbounded cochain complex is `0`. -/
@[simp]
theorem reidemeisterTorsion_of_not_finite (K : _root_.CochainComplex (ModuleCat F) ℤ)
    {n : ℤ → ℕ} (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (hn : ¬{k | n k ≠ 0}.Finite) :
    reidemeisterTorsion K c = 0 :=
  HomologicalComplex.reidemeisterTorsion_of_not_finite _ _ (mt finite_support_zero_sub_iff.1 hn)

/-- The Reidemeister torsion of a bounded acyclic cochain complex is nonzero. -/
theorem reidemeisterTorsion_ne_zero (K : _root_.CochainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (hn : {k | n k ≠ 0}.Finite) (h : K.Acyclic) :
    reidemeisterTorsion K c ≠ 0 :=
  HomologicalComplex.reidemeisterTorsion_ne_zero _ _
    (finite_support_zero_sub_iff.2 hn) ((acyclic_toChainComplex_iff K).2 h)

/-- The Reidemeister torsion of a bounded based cochain complex vanishes if and only if the complex
is not acyclic. -/
theorem reidemeisterTorsion_eq_zero_iff (K : _root_.CochainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (hn : {k | n k ≠ 0}.Finite) :
    reidemeisterTorsion K c = 0 ↔ ¬K.Acyclic :=
  ⟨fun h0 h ↦ reidemeisterTorsion_ne_zero K c hn h h0, reidemeisterTorsion_of_not_acyclic K c⟩

/-- **Differential scaling of cochain Reidemeister torsion.** Let `K` be a `ℤ`-graded cochain
complex of `F`-vector spaces with ordered bases `c k : Basis (Fin (n k)) F (K.X k)`, and let
`μ : Fˣ` be a unit. Rescaling every differential of `K` by `μ` multiplies its Reidemeister torsion
by `μ ^ (∑ᶠ k : ℤ, (-1) ^ (k + 1) * k * n k)`. This holds unconditionally (both sides vanish when
`K` is unbounded or non-acyclic). -/
theorem reidemeisterTorsion_scaleD (K : _root_.CochainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (μ : Fˣ) :
    reidemeisterTorsion (scaleD K (μ : F)) c =
      reidemeisterTorsion K c *
        (μ : F) ^ (∑ᶠ k : ℤ, ((k + 1).negOnePow : ℤ) * k * (n k : ℤ)) := by
  let c' : ∀ i, Basis (Fin (n (0 - i))) F ((toChainComplex K).X i) := fun i ↦ c (0 - i)
  have hsc := PaperLib.ChainComplex.reidemeisterTorsion_scaleD (toChainComplex K) c' μ
  change (PaperLib.ChainComplex.scaleD (toChainComplex K) (μ : F)).reidemeisterTorsion c' = _
  rw [hsc, reidemeisterTorsion_def]
  congr 2
  rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, sub_neg_eq_add, zero_add, Int.negOnePow_neg, Int.negOnePow_succ,
    Units.val_neg]
  ring

/-- **Finite-range differential scaling of cochain Reidemeister torsion.** When a based cochain
complex `(K, c)` is supported in degrees `0 ≤ k ≤ N`, rescaling every differential by `μ : Fˣ`
multiplies its Reidemeister torsion by `μ ^ (∑ k ∈ Finset.range (N + 1), (-1)^(k+1) * k * n k)`. -/
theorem reidemeisterTorsion_scaleD_of_supported_Icc (K : _root_.CochainComplex (ModuleCat F) ℤ)
    {n : ℤ → ℕ} (c : ∀ k, Basis (Fin (n k)) F (K.X k)) (μ : Fˣ) (N : ℕ)
    (hsupp : ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → n k = 0) :
    reidemeisterTorsion (scaleD K (μ : F)) c =
      reidemeisterTorsion K c *
        (μ : F) ^ (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (k + 1) * (k : ℤ) * (n k : ℤ)) := by
  rw [reidemeisterTorsion_scaleD K c μ]
  congr 2
  have hsub : Function.support (fun k : ℤ ↦ ((k + 1).negOnePow : ℤ) * k * (n k : ℤ)) ⊆
      (Finset.Icc (0 : ℤ) (N : ℤ) : Set ℤ) := fun k hk ↦ by
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    exact hk (by simp [hsupp k (by omega)])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_bij (fun (k : ℤ) _ ↦ k.toNat)
    (fun k hk ↦ Finset.mem_range.2 (by rw [Finset.mem_Icc] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨(m : ℤ), Finset.mem_Icc.2 ⟨Int.natCast_nonneg m,
      by rw [Finset.mem_range] at hm; omega⟩, Int.toNat_natCast m⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Int.toNat_of_nonneg hk.1, show k + 1 = ((k.toNat + 1 : ℕ) : ℤ) by omega,
        Int.coe_negOnePow_natCast])

/-- **Reversed-index weighted Euler exponent identity.** For any `N : ℕ` and dimension function
`d : ℕ → ℕ` on `0 ≤ j ≤ N`, reversing the index `k = N - j` yields
`(-1)^N * ∑ j ∈ Finset.range (N + 1), (-1)^j * j * d (N - j) =
  ∑ k ∈ Finset.range (N + 1), (-1)^(k + 1) * k * d k +
    N * ∑ k ∈ Finset.range (N + 1), (-1)^k * d k`. -/
theorem weightedEulerExponent_rev (N : ℕ) (d : ℕ → ℕ) :
    (-1 : ℤ) ^ N *
        (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (j : ℤ) * (d (N - j) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (k + 1) * (k : ℤ) * (d k : ℤ)) +
        (N : ℤ) * (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (d k : ℤ)) := by
  have hbij :
      (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ N * ((-1 : ℤ) ^ j * (j : ℤ) * (d (N - j) : ℤ))) =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * ((N - k : ℕ) : ℤ) * (d k : ℤ)) :=
    Finset.sum_bij (fun j _ ↦ N - j)
      (fun j hj ↦ Finset.mem_range.2 (by rw [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨N - k, Finset.mem_range.2 (by rw [Finset.mem_range] at hk; omega),
        by rw [Finset.mem_range] at hk; omega⟩)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [show N - (N - j) = j by omega])
  rw [Finset.mul_sum, hbij, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsign : (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k) = (-1 : ℤ) ^ k := by
    rw [← pow_add, show N + (N - k) = 2 * (N - k) + k by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [Nat.cast_sub (by omega)]
  calc
    (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * ((N : ℤ) - (k : ℤ)) * (d k : ℤ))
      = ((-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k)) * (((N : ℤ) - (k : ℤ)) * (d k : ℤ)) := by ring
    _ = (-1 : ℤ) ^ k * (((N : ℤ) - (k : ℤ)) * (d k : ℤ)) := by rw [hsign]
    _ = (-1 : ℤ) ^ (k + 1) * (k : ℤ) * (d k : ℤ) + (N : ℤ) * ((-1 : ℤ) ^ k * (d k : ℤ)) := by
          rw [pow_succ]; ring

/-- When the alternating Euler characteristic `∑ k ∈ range (N + 1), (-1)^k * d k` vanishes (for
instance, for any acyclic cochain complex supported in `[0, N]`), the reversed weighted Euler sum
equals the direct weighted Euler sum `∑ k, (-1)^(k+1) * k * d k`. -/
theorem weightedEulerExponent_rev_of_eulerChar_eq_zero (N : ℕ) (d : ℕ → ℕ)
    (hchi : ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (d k : ℤ) = 0) :
    (-1 : ℤ) ^ N *
        (∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (j : ℤ) * (d (N - j) : ℤ)) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (k + 1) * (k : ℤ) * (d k : ℤ) := by
  rw [weightedEulerExponent_rev, hchi, mul_zero, add_zero]

end FieldTorsion

end PaperLib.CochainComplex

end CochainTorsion

/-! ### 4. Concrete Two-Term Acyclic and Non-Acyclic Witnesses -/

section ScalingWitnesses

variable {F : Type*} [Field F]

namespace PaperLib.ChainComplex

open _root_.ChainComplex

/-- Dimension function `n(1) = n(0) = 1` and `n(i) = 0` for `i ∉ {0, 1}`. -/
@[expose]
def twoTermDim (i : ℤ) : ℕ :=
  if i = 0 ∨ i = 1 then 1 else 0

/-- Definitional characterization of `PaperLib.ChainComplex.twoTermDim`. -/
theorem twoTermDim_def (i : ℤ) : twoTermDim i = if i = 0 ∨ i = 1 then 1 else 0 := rfl

/-- `twoTermDim 0 = 1`. -/
theorem twoTermDim_zero : twoTermDim 0 = 1 := rfl

/-- `twoTermDim 1 = 1`. -/
theorem twoTermDim_one : twoTermDim 1 = 1 := rfl

/-- `twoTermDim i = 0` outside `{0, 1}`. -/
theorem twoTermDim_eq_zero {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) : twoTermDim i = 0 := by
  simp [twoTermDim, h0, h1]

/-- Concrete two-term `ℤ`-graded chain complex over `F` concentrated in degrees `1` and `0` with
differential `a • id : F → F` from degree `1` to degree `0`. -/
@[expose, implicit_reducible]
def twoTermScaleWitness (a : F) : _root_.ChainComplex (ModuleCat F) ℤ where
  X i := ModuleCat.of F (Fin (twoTermDim i) → F)
  d i j :=
    if h : i = 1 ∧ j = 0 then
      ModuleCat.ofHom
        ((a • LinearMap.id (R := F) (M := Fin (twoTermDim j) → F)).comp
          (LinearEquiv.funCongrLeft F F
            (finCongr (by simp [twoTermDim, h.1, h.2]))).toLinearMap)
    else 0
  shape i j hij := by
    have hne : ¬(i = 1 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; exact hij (by simp)
    simp [hne]
  d_comp_d' i j k _ _ := by by_cases h1 : i = 1 ∧ j = 0 <;> simp [h1]

/-- Standard coordinate bases `Pi.basisFun F (Fin (twoTermDim i))` on `twoTermScaleWitness a`. -/
noncomputable def twoTermScaleWitnessBasis (a : F) (i : ℤ) :
    Basis (Fin (twoTermDim i)) F ((twoTermScaleWitness a).X i) :=
  Pi.basisFun F (Fin (twoTermDim i))

/-- For any unit `a : Fˣ`, the two-term chain complex `twoTermScaleWitness (a : F)` is acyclic. -/
theorem acyclic_twoTermScaleWitness (a : Fˣ) : (twoTermScaleWitness (a : F)).Acyclic := by
  intro i
  rw [(twoTermScaleWitness (a : F)).exactAt_iff' (i + 1) i (i - 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨(fun k : Fin (twoTermDim 1) ↦ ((a⁻¹ : Fˣ) : F) * x (Fin.cast rfl k)), ?_⟩
    change ((twoTermScaleWitness (a : F)).d 1 0).hom _ = x
    funext k
    simp only [twoTermScaleWitness, and_self, ↓reduceDIte, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Units.mul_inv, one_mul]; rfl
  · by_cases hi1 : i = 1
    · subst hi1
      have hx' : ((twoTermScaleWitness (a : F)).d 1 0).hom x = 0 := hx
      refine ⟨0, by
        rw [map_zero]; symm; funext k
        have hval := congrFun hx' (Fin.cast (show twoTermDim 1 = twoTermDim 0 from rfl) k)
        simp only [twoTermScaleWitness, and_self, ↓reduceDIte, ModuleCat.hom_ofHom,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          LinearEquiv.funCongrLeft_apply, Pi.smul_apply, smul_eq_mul] at hval
        exact (mul_eq_zero.1 hval).resolve_left a.ne_zero⟩
    · have hdim0 : twoTermDim i = 0 := by simp [twoTermDim, hi0, hi1]
      exact ⟨0, by rw [map_zero]; symm; funext k; exact Fin.elim0 (Fin.cast hdim0 k)⟩

/-- For any unit `a : Fˣ`, the Reidemeister torsion of `twoTermScaleWitness (a : F)` is `a⁻¹`. -/
theorem reidemeisterTorsion_twoTermScaleWitness (a : Fˣ) :
    (twoTermScaleWitness (a : F)).reidemeisterTorsion (twoTermScaleWitnessBasis (a : F)) =
      (a : F)⁻¹ := by
  have hn : ∀ i : ℤ, i ≠ (-1 : ℤ) + 1 → i ≠ (-1 : ℤ) + 1 + 1 → twoTermDim i = 0 := fun i h0 h1 ↦ by
    simp only [twoTermDim]; exact ite_eq_right (by omega)
  rw [HomologicalComplex.reidemeisterTorsion_eq_det_zpow (j := -1)
    (acyclic_twoTermScaleWitness a) hn, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide,
    zpow_neg_one]
  congr 1
  rw [Basis.det_apply]
  have hmat : (twoTermScaleWitnessBasis (a : F) (-1 + 1)).toMatrix
      (fun k ↦ ((twoTermScaleWitness (a : F)).d (-1 + 1 + 1) (-1 + 1)).hom
        (twoTermScaleWitnessBasis (a : F) (-1 + 1 + 1)
          (Fin.cast (HomologicalComplex.card_eq_card_of_concentrated
            (twoTermScaleWitnessBasis (a : F)) (acyclic_twoTermScaleWitness a) hn) k))) =
      Matrix.diagonal (fun _ : Fin (twoTermDim (-1 + 1)) ↦ (a : F)) := by
    ext r k
    simp [twoTermScaleWitnessBasis, twoTermScaleWitness, Basis.toMatrix_apply,
      Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show twoTermDim (-1 + 1) = 1 by decide, pow_one]

/-- For any unit `a : Fˣ`, the Reidemeister torsion of `twoTermScaleWitness (a : F)` is nonzero,
and scaling its differential by `μ : Fˣ` multiplies the torsion by `μ⁻¹`. -/
theorem reidemeisterTorsion_twoTermScaleWitness_ne_zero (a μ : Fˣ) :
    (twoTermScaleWitness (a : F)).reidemeisterTorsion (twoTermScaleWitnessBasis (a : F)) ≠ 0 ∧
      (scaleD (twoTermScaleWitness (a : F)) (μ : F)).reidemeisterTorsion
          (twoTermScaleWitnessBasis (a : F)) =
        (twoTermScaleWitness (a : F)).reidemeisterTorsion (twoTermScaleWitnessBasis (a : F)) *
          (μ : F)⁻¹ := by
  refine ⟨by rw [reidemeisterTorsion_twoTermScaleWitness]; exact inv_ne_zero a.ne_zero, ?_⟩
  rw [reidemeisterTorsion_scaleD]
  congr 1
  have hsupp : Function.support (fun i : ℤ ↦ (i.negOnePow : ℤ) * i * (twoTermDim i : ℤ)) ⊆
      ({0, 1} : Finset ℤ) := fun i hi ↦ by
    rw [Function.mem_support] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne; push Not at hne; exact hi (by simp [twoTermDim, hne.1, hne.2])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega),
    show ((0 : ℤ).negOnePow : ℤ) * 0 * (twoTermDim 0 : ℤ) +
      ((1 : ℤ).negOnePow : ℤ) * 1 * (twoTermDim 1 : ℤ) = -1 by decide, zpow_neg_one]

/-- Negative sharpness witness: when the differential is zero (`a = 0`), the two-term chain complex
is not acyclic and its Reidemeister torsion vanishes both before and after unit scaling by `μ`,
even though the weighted Euler exponent is `-1 ≠ 0`. -/
theorem reidemeisterTorsion_twoTermZeroWitness (μ : Fˣ) :
    ¬(twoTermScaleWitness (0 : F)).Acyclic ∧
      (twoTermScaleWitness (0 : F)).reidemeisterTorsion (twoTermScaleWitnessBasis (0 : F)) = 0 ∧
      (scaleD (twoTermScaleWitness (0 : F)) (μ : F)).reidemeisterTorsion
          (twoTermScaleWitnessBasis (0 : F)) = 0 := by
  have hnot : ¬(twoTermScaleWitness (0 : F)).Acyclic := fun h ↦ by
    have h0 := h 0
    rw [(twoTermScaleWitness (0 : F)).exactAt_iff' 1 0 (-1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h0
    obtain ⟨y, hy⟩ := h0 (fun _ : Fin (twoTermDim 0) ↦ (1 : F)) (by
      change ((twoTermScaleWitness (0 : F)).d 0 (-1)).hom _ = 0
      simp [twoTermScaleWitness])
    have hy' : ((twoTermScaleWitness (0 : F)).d 1 0).hom y = (fun _ : Fin (twoTermDim 0) ↦ 1) := hy
    have hval := congrFun hy' ⟨0, by simp [twoTermDim]⟩
    simp only [twoTermScaleWitness, and_self, ↓reduceDIte, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, zero_smul, LinearMap.zero_apply, Pi.zero_apply] at hval
    exact zero_ne_one hval
  exact ⟨hnot, HomologicalComplex.reidemeisterTorsion_of_not_acyclic _ _ hnot,
    HomologicalComplex.reidemeisterTorsion_of_not_acyclic _ _
      (mt (acyclic_scaleD_iff (twoTermScaleWitness (0 : F)) μ).1 hnot)⟩

end PaperLib.ChainComplex

namespace PaperLib.CochainComplex

open _root_.CochainComplex

/-- Concrete two-term `ℤ`-graded cochain complex over `F` concentrated in degrees `0` and `1` with
differential `a • id : F → F` from degree `0` to degree `1`. -/
@[expose, implicit_reducible]
def twoTermScaleWitness (a : F) : _root_.CochainComplex (ModuleCat F) ℤ where
  X k := ModuleCat.of F (Fin (PaperLib.ChainComplex.twoTermDim k) → F)
  d i j :=
    if h : i = 0 ∧ j = 1 then
      ModuleCat.ofHom
        ((a • LinearMap.id (R := F) (M := Fin (PaperLib.ChainComplex.twoTermDim j) → F)).comp
          (LinearEquiv.funCongrLeft F F
            (finCongr (by simp [PaperLib.ChainComplex.twoTermDim, h.1, h.2]))).toLinearMap)
    else 0
  shape i j hij := by
    have hne : ¬(i = 0 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; exact hij (by simp)
    simp [hne]
  d_comp_d' i j k _ _ := by by_cases h1 : i = 0 ∧ j = 1 <;> simp [h1]

/-- Standard coordinate bases on `PaperLib.CochainComplex.twoTermScaleWitness a`. -/
noncomputable def twoTermScaleWitnessBasis (a : F) (k : ℤ) :
    Basis (Fin (PaperLib.ChainComplex.twoTermDim k)) F ((twoTermScaleWitness a).X k) :=
  Pi.basisFun F (Fin (PaperLib.ChainComplex.twoTermDim k))

@[simp, grind =]
theorem twoTermScaleWitness_X (a : F) (k : ℤ) :
    (twoTermScaleWitness a).X k =
      ModuleCat.of F (Fin (PaperLib.ChainComplex.twoTermDim k) → F) := rfl

/-- Scaling the parameter of `PaperLib.CochainComplex.twoTermScaleWitness` by `μ` equals
`scaleD _ μ`. -/
@[simp]
theorem twoTermScaleWitness_mul (μ a : F) :
    twoTermScaleWitness (μ * a) = scaleD (twoTermScaleWitness a) μ := by
  refine HomologicalComplex.ext rfl fun i j _ ↦ ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, scaleD_d, twoTermScaleWitness]
  split_ifs with h
  · apply ModuleCat.hom_ext
    ext v k
    simp only [ModuleCat.hom_smul, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · simp

/-- For any unit `a : Fˣ`, the two-term cochain complex `twoTermScaleWitness (a : F)` is acyclic. -/
theorem acyclic_twoTermScaleWitness (a : Fˣ) : (twoTermScaleWitness (a : F)).Acyclic := by
  intro k
  rw [(twoTermScaleWitness (a : F)).exactAt_iff' (k - 1) k (k + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨(fun j : Fin (PaperLib.ChainComplex.twoTermDim 0) ↦
        ((a⁻¹ : Fˣ) : F) * x (Fin.cast rfl j)), ?_⟩
    change ((twoTermScaleWitness (a : F)).d 0 1).hom _ = x
    funext j
    simp only [twoTermScaleWitness, and_self, ↓reduceDIte, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Units.mul_inv, one_mul]; rfl
  · by_cases hk0 : k = 0
    · subst hk0
      have hx' : ((twoTermScaleWitness (a : F)).d 0 1).hom x = 0 := hx
      refine ⟨0, by
        rw [map_zero]; symm; funext j
        have hval := congrFun hx'
          (Fin.cast (show PaperLib.ChainComplex.twoTermDim 0 =
              PaperLib.ChainComplex.twoTermDim 1 from rfl) j)
        simp only [twoTermScaleWitness, and_self, ↓reduceDIte, ModuleCat.hom_ofHom,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          LinearEquiv.funCongrLeft_apply, Pi.smul_apply, smul_eq_mul] at hval
        exact (mul_eq_zero.1 hval).resolve_left a.ne_zero⟩
    · have hdim0 : PaperLib.ChainComplex.twoTermDim k = 0 := by
        simp [PaperLib.ChainComplex.twoTermDim, hk0, hk1]
      exact ⟨0, by rw [map_zero]; symm; funext j; exact Fin.elim0 (Fin.cast hdim0 j)⟩

/-- For any unit `a : Fˣ`, the cochain Reidemeister torsion of `twoTermScaleWitness (a : F)`
(differential `a : F⁰ → F¹`) equals `a`, so scaling the differential by `μ : Fˣ` multiplies the
torsion by `μ` (matching `(-1)^(1+1) * 1 * 1 = 1`). -/
theorem reidemeisterTorsion_twoTermScaleWitness (a : Fˣ) :
    reidemeisterTorsion (twoTermScaleWitness (a : F)) (twoTermScaleWitnessBasis (a : F)) =
      (a : F) := by
  rw [reidemeisterTorsion_def]
  let c' : ∀ i, Basis (Fin (PaperLib.ChainComplex.twoTermDim (0 - i))) F
      ((toChainComplex (twoTermScaleWitness (a : F))).X i) :=
    fun i ↦ twoTermScaleWitnessBasis (a : F) (0 - i)
  have hacyc : (toChainComplex (twoTermScaleWitness (a : F))).Acyclic :=
    (acyclic_toChainComplex_iff (twoTermScaleWitness (a : F))).2 (acyclic_twoTermScaleWitness a)
  have hn : ∀ i : ℤ, i ≠ (-2 : ℤ) + 1 → i ≠ (-2 : ℤ) + 1 + 1 →
      PaperLib.ChainComplex.twoTermDim (0 - i) = 0 := fun i h0 h1 ↦ by
    simp only [PaperLib.ChainComplex.twoTermDim]; exact ite_eq_right (by omega)
  change (toChainComplex (twoTermScaleWitness (a : F))).reidemeisterTorsion c' = (a : F)
  rw [HomologicalComplex.reidemeisterTorsion_eq_det_zpow (j := -2) hacyc hn,
    show ((-2 : ℤ).negOnePow : ℤ) = 1 by decide, zpow_one, Basis.det_apply]
  have hdim : PaperLib.ChainComplex.twoTermDim (0 - (-2 + 1)) = 1 := by decide
  have hmat : (c' (-2 + 1)).toMatrix
      (fun k ↦ ((toChainComplex (twoTermScaleWitness (a : F))).d (-2 + 1 + 1) (-2 + 1)).hom
        (c' (-2 + 1 + 1)
          (Fin.cast (HomologicalComplex.card_eq_card_of_concentrated c' hacyc hn) k))) =
      Matrix.diagonal
        (fun _ : Fin (PaperLib.ChainComplex.twoTermDim (0 - (-2 + 1))) ↦ (a : F)) := by
    ext r k
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
    subst hr hk
    rw [Basis.toMatrix_apply, Matrix.diagonal_apply_eq]
    have hval : ((c' (-2 + 1)).repr
        (((toChainComplex (twoTermScaleWitness (a : F))).d (-2 + 1 + 1) (-2 + 1)).hom
          (c' (-2 + 1 + 1)
            (Fin.cast (HomologicalComplex.card_eq_card_of_concentrated c' hacyc hn)
              ⟨0, by omega⟩)))) ⟨0, by omega⟩ =
        (((twoTermScaleWitness (a : F)).d 0 1).hom
          (Pi.single ⟨0, by decide⟩ (1 : F))) ⟨0, by decide⟩ := by
      rw [show (c' (-2 + 1)) =
          Pi.basisFun F (Fin (PaperLib.ChainComplex.twoTermDim 1)) from rfl,
        show (c' (-2 + 1 + 1)) =
          Pi.basisFun F (Fin (PaperLib.ChainComplex.twoTermDim 0)) from rfl]
      change (Pi.basisFun F (Fin (PaperLib.ChainComplex.twoTermDim 1))).repr
        (((twoTermScaleWitness (a : F)).d 0 1).hom
          (Pi.basisFun F (Fin (PaperLib.ChainComplex.twoTermDim 0)) ⟨0, by decide⟩))
          ⟨0, by decide⟩ = _
      rw [Pi.basisFun_repr, Pi.basisFun_apply]
    rw [hval]
    simp [twoTermScaleWitness]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim,
    pow_one]

/-- For any units `a, μ : Fˣ`, the cochain Reidemeister torsion of `twoTermScaleWitness (a : F)`
is nonzero and scales by `μ` under differential scaling by `μ`. -/
theorem reidemeisterTorsion_twoTermScaleWitness_ne_zero (a μ : Fˣ) :
    reidemeisterTorsion (twoTermScaleWitness (a : F)) (twoTermScaleWitnessBasis (a : F)) ≠ 0 ∧
      reidemeisterTorsion (scaleD (twoTermScaleWitness (a : F)) (μ : F))
          (twoTermScaleWitnessBasis (a : F)) =
        reidemeisterTorsion (twoTermScaleWitness (a : F)) (twoTermScaleWitnessBasis (a : F)) *
          (μ : F) := by
  refine ⟨by rw [reidemeisterTorsion_twoTermScaleWitness]; exact a.ne_zero, ?_⟩
  rw [reidemeisterTorsion_scaleD_of_supported_Icc (twoTermScaleWitness (a : F))
    (twoTermScaleWitnessBasis (a : F)) μ 1 (fun k hk ↦ by
      simp only [PaperLib.ChainComplex.twoTermDim]; exact ite_eq_right (by omega)),
    show ∑ k ∈ Finset.range 2,
      (-1 : ℤ) ^ (k + 1) * (k : ℤ) * (PaperLib.ChainComplex.twoTermDim (k : ℤ) : ℤ) = 1 by
      decide,
    zpow_one]

end PaperLib.CochainComplex

end ScalingWitnesses
