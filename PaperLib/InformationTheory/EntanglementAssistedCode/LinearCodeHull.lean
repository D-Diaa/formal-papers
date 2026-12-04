module

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Semilinear.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Galois and Hermitian Hulls of Linear Codes and Symplectic Bridges

This module develops the theory of Galois and Hermitian hulls of linear codes over commutative
semirings and fields, building on the Euclidean hull (`Submodule.euclideanHull`, `Submodule.IsLCD`)
from `PaperLib.InformationTheory.Coding.Hull` and Galois LCD codes (`Submodule.IsGaloisLCD`) from
`PaperLib.InformationTheory.Coding.GaloisCyclic`:

1. **Galois and Hermitian hulls and LCD bridges** (`PaperLib.LinearCode.galoisHull`,
   `PaperLib.LinearCode.galoisHullDim`, `PaperLib.LinearCode.IsGaloisSelfOrthogonal`): lattice
   properties, Euclidean and `Submodule.IsGaloisLCD` bridges, duality symmetry, dimension bounds,
   unit diagonal scaling (`Submodule.unitDiagScale`), and coordinate relabelling invariance.
2. **Semilinear equivalence and MDS invariance** (`PaperLib.LinearCode.isMDS_iff_isMDS_galoisDual`):
   identification of `σ.galoisDual C` with a semilinear image of `Submodule.euclideanDual C` and
   invariance of the MDS property under semilinear equivalence and Galois duality.
3. **Gram-matrix rank formulas**
   (`PaperLib.LinearCode.rank_mul_map_transpose_of_isParityCheckMatrix`,
   `PaperLib.Matrix.rank_mul_map_transpose_add_galoisHullDim_generatedBy`): the
   Guenda–Jitman–Gulliver and Liu–Pan generator and parity-check Gram-rank identities.
4. **Hermitian hull-dimension reduction and symplectic bridge**
   (`PaperLib.Submodule.exists_unitDiagScale_galoisHullDim_eq`,
   `PaperLib.QuantumCoding.quadPiEquiv`): Carlet–Mesnager–Tang–Qi–Pellikaan hull-dimension
   reduction via unit diagonal scaling and the quadratic-extension symplectic bridge
   `K^n ≃ₗ[F₀] F₀^n × F₀^n`.

## Main definitions

* `PaperLib.LinearCode.galoisHull`, `PaperLib.LinearCode.galoisHullDim`,
  `PaperLib.LinearCode.IsGaloisSelfOrthogonal`: `σ`-Galois (and Hermitian) hull, hull dimension,
  and self-orthogonality predicate (with Euclidean hulls `Submodule.euclideanHull`, Euclidean LCD
  `Submodule.IsLCD`, and Galois LCD `Submodule.IsGaloisLCD` imported from
  `PaperLib.InformationTheory.Coding.Hull` and `PaperLib.InformationTheory.Coding.GaloisCyclic`).
* `PaperLib.Matrix.kerVecMulLinearMulMapTransposeEquivGaloisHull`: linear equivalence between
  `LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear` and `galoisHull σ G.generatedBy`.
* `PaperLib.QuantumCoding.quadSplitEquiv`, `PaperLib.QuantumCoding.quadPiEquiv`: `F₀`-linear
  quadratic-extension splitting `K ≃ₗ[F₀] F₀ × F₀` and `(ι → K) ≃ₗ[F₀] (ι → F₀) × (ι → F₀)`.

## Main results

* `PaperLib.LinearCode.galoisHull_refl`, `PaperLib.LinearCode.isGaloisLCD_iff_galoisHull_eq_bot`,
  `PaperLib.LinearCode.galoisHull_galoisDual`, `PaperLib.LinearCode.galoisHullDim_galoisDual`:
  Euclidean and Galois LCD bridges and dual invariance of hulls and hull dimensions.
* `PaperLib.LinearCode.galoisHull_unitDiagScale_of_mul_apply_eq_one`,
  `PaperLib.LinearCode.galoisHullDim_unitDiagScale_of_mul_apply_eq_one`,
  `PaperLib.LinearCode.galoisHull_map_funCongrLeft`,
  `PaperLib.LinearCode.galoisHullDim_map_funCongrLeft`: scaling and relabelling invariance.
* `PaperLib.LinearCode.isMDS_iff_of_isSemilinearEquivalent`,
  `PaperLib.LinearCode.isMDS_iff_isMDS_galoisDual`: MDS preservation under semilinear equivalence
  and Galois duality.
* `PaperLib.LinearCode.rank_mul_map_transpose_of_isParityCheckMatrix`,
  `PaperLib.LinearCode.rank_mul_map_transpose_eq_sub_finrank_galoisHull_dual`,
  `PaperLib.LinearCode.rank_mul_transpose_of_isParityCheckMatrix`,
  `PaperLib.Matrix.rank_mul_map_transpose_add_galoisHullDim_generatedBy`,
  `PaperLib.Matrix.rank_mul_map_transpose_eq_sub_galoisHullDim_generatedBy`: parity-check and
  generator Gram-matrix rank formulas.
* `PaperLib.FiniteField.exists_unit_mul_pow_ne_one`,
  `PaperLib.FiniteField.exists_unit_pow_card_add_one_eq_of_pow_eq`,
  `PaperLib.FiniteField.exists_quad_gen_of_card_eq_sq`: finite-field norm and quadratic-basis
  lemmas.
* `PaperLib.Submodule.exists_unitDiagScale_galoisHullDim_eq`,
  `PaperLib.Submodule.exists_unitDiagScale_galoisHullDim_eq_of_card_eq_sq`: realization of every
  hull dimension `ℓ ≤ galoisHullDim σ C` by unit diagonal scaling.
* `PaperLib.QuantumCoding.symplecticWeight_quadPiEquiv`,
  `PaperLib.QuantumCoding.algebraMap_symplecticForm_quadPiEquiv`,
  `PaperLib.QuantumCoding.map_quadPiEquiv_galoisDual`,
  `PaperLib.QuantumCoding.map_quadPiEquiv_galoisHull`,
  `PaperLib.QuantumCoding.finrank_symplecticHull_map_quadPiEquiv`,
  `PaperLib.QuantumCoding.hammingMinDist_symplecticDual_map_quadPiEquiv`: preservation of weights,
  duals, hulls, dimensions, and minimum distances under `quadPiEquiv`.

## References

* J. L. Massey, *Linear codes with complementary duals*, Discrete Mathematics 106–107 (1992),
  337–342, doi:10.1016/0012-365x(92)90563-u.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7, Zbl 1099.94030.
* K. Guenda, S. Jitman, and T. A. Gulliver, *Constructions of good entanglement-assisted quantum
  error correcting codes*, Designs, Codes and Cryptography 86 (2018), no. 1, 121–136,
  doi:10.1007/s10623-017-0330-z.
* C. Carlet, S. Mesnager, C. Tang, Y. Qi, and R. Pellikaan, *Linear Codes Over `𝔽_q` Are
  Equivalent to LCD Codes for `q > 3`*, IEEE Transactions on Information Theory 64 (2018), no. 4,
  3010–3017, doi:10.1109/tit.2018.2789347.
* H. Liu and X. Pan, *Galois hulls of linear codes over finite fields*, Designs, Codes and
  Cryptography 88 (2020), no. 2, 241–255 (published online 2019),
  doi:10.1007/s10623-019-00681-2.
-/

public section

open scoped Matrix Polynomial

namespace PaperLib

namespace LinearCode

open Module

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### 1. Galois and Hermitian Hulls, Hull Dimension, LCD, and Scaling Invariance -/

section GaloisSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The **`σ`-Galois hull** `C ⊓ σ.galoisDual C` of a linear code `C` (when `σ` is involutive,
this is the Hermitian hull). -/
noncomputable def galoisHull (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    TauCeti.LinearCode R ι :=
  C ⊓ σ.galoisDual C

/-- Defining formula `galoisHull σ C = C ⊓ σ.galoisDual C`. -/
theorem galoisHull_def (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    galoisHull σ C = C ⊓ σ.galoisDual C := by
  rfl

/-- Membership in `galoisHull σ C` means lying in both `C` and `σ.galoisDual C`. -/
@[simp, grind =]
theorem mem_galoisHull {σ : R ≃+* R} {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ galoisHull σ C ↔ x ∈ C ∧ x ∈ σ.galoisDual C := by
  rw [galoisHull_def, Submodule.mem_inf]

/-- The `σ`-Galois hull of `C` is contained in `C`. -/
theorem galoisHull_le_self (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    galoisHull σ C ≤ C :=
  inf_le_left

/-- The `σ`-Galois hull of `C` is contained in `σ.galoisDual C`. -/
theorem galoisHull_le_galoisDual (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    galoisHull σ C ≤ σ.galoisDual C :=
  inf_le_right

/-- The **`σ`-Galois hull dimension** `Module.finrank R (galoisHull σ C)` of `C`. -/
noncomputable def galoisHullDim (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) : ℕ :=
  Module.finrank R (galoisHull σ C)

/-- Defining formula `galoisHullDim σ C = Module.finrank R (galoisHull σ C)`. -/
theorem galoisHullDim_def (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    galoisHullDim σ C = Module.finrank R (galoisHull σ C) := by
  rfl

/-- For the identity automorphism `RingEquiv.refl R`, `galoisDual` agrees with `euclideanDual`. -/
@[simp]
theorem galoisDual_refl (C : TauCeti.LinearCode R ι) :
    (RingEquiv.refl R).galoisDual C = Submodule.euclideanDual C := by
  ext y
  simp [Submodule.mem_euclideanDual, dotProduct]

/-- For the identity automorphism `RingEquiv.refl R`, `galoisHull` agrees with
`Submodule.euclideanHull`. -/
@[simp]
theorem galoisHull_refl (C : TauCeti.LinearCode R ι) :
    galoisHull (RingEquiv.refl R) C = C.euclideanHull := by
  rw [galoisHull_def, galoisDual_refl, Submodule.euclideanHull_def]

/-- The `σ`-Galois hull of `⊥` is `⊥`. -/
@[simp]
theorem galoisHull_bot (σ : R ≃+* R) :
    galoisHull σ (⊥ : TauCeti.LinearCode R ι) = ⊥ := by
  rw [galoisHull_def, bot_inf_eq]

/-- The `σ`-Galois hull of `⊤` is `⊥`. -/
@[simp]
theorem galoisHull_top (σ : R ≃+* R) :
    galoisHull σ (⊤ : TauCeti.LinearCode R ι) = ⊥ := by
  rw [galoisHull_def, σ.galoisDual_top, top_inf_eq]

/-- A linear code `C` is **`σ`-Galois self-orthogonal** (or Hermitian self-orthogonal when `σ` is
involutive) if `C ≤ σ.galoisDual C`. -/
def IsGaloisSelfOrthogonal (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) : Prop :=
  C ≤ σ.galoisDual C

/-- Defining formula `IsGaloisSelfOrthogonal σ C ↔ C ≤ σ.galoisDual C`. -/
theorem isGaloisSelfOrthogonal_def (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    IsGaloisSelfOrthogonal σ C ↔ C ≤ σ.galoisDual C :=
  Iff.rfl

/-- Pointwise sesquilinear characterization of `IsGaloisSelfOrthogonal σ C`. -/
theorem isGaloisSelfOrthogonal_iff (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    IsGaloisSelfOrthogonal σ C ↔ ∀ x ∈ C, ∀ y ∈ C, ∑ i : ι, x i * σ (y i) = 0 := by
  rw [isGaloisSelfOrthogonal_def]
  exact ⟨fun h x hx y hy ↦ (σ.mem_galoisDual C y).mp (h hy) x hx,
    fun h y hy ↦ (σ.mem_galoisDual C y).mpr fun x hx ↦ h x hx y hy⟩

/-- `galoisHull σ C = C` holds if and only if `C` is `σ`-Galois self-orthogonal. -/
theorem galoisHull_eq_self_iff_isGaloisSelfOrthogonal (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    galoisHull σ C = C ↔ IsGaloisSelfOrthogonal σ C := by
  rw [galoisHull_def, inf_eq_left, isGaloisSelfOrthogonal_def]

/-- `C` is `σ`-Galois self-orthogonal if and only if `galoisHull σ C = C`. -/
theorem isGaloisSelfOrthogonal_iff_galoisHull_eq_self (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    IsGaloisSelfOrthogonal σ C ↔ galoisHull σ C = C :=
  (galoisHull_eq_self_iff_isGaloisSelfOrthogonal σ C).symm

/-- A linear code is `σ`-Galois LCD if and only if its `σ`-Galois hull is `⊥`. -/
theorem isGaloisLCD_iff_galoisHull_eq_bot (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    Submodule.IsGaloisLCD σ C ↔ galoisHull σ C = ⊥ := by
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, galoisHull_def]

/-- `σ`-Galois dual of a unit-diagonally scaled code `C.unitDiagScale u`. -/
@[simp]
theorem galoisDual_unitDiagScale (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) (u : ι → Rˣ) :
    σ.galoisDual (C.unitDiagScale u) =
      (σ.galoisDual C).unitDiagScale (fun i ↦ Units.map σ.symm.toMonoidHom (u i)⁻¹) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_unitDiagScale]
  refine ⟨fun hy ↦ ⟨fun i ↦ σ.symm (u i : R) * y i, (σ.mem_galoisDual C _).mpr fun x hx ↦ ?_,
    ?_⟩, ?_⟩
  · convert hy _ (Submodule.mem_unitDiagScale.mpr ⟨x, hx, rfl⟩) using 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, RingEquiv.apply_symm_apply]; ring
  · ext i
    change σ.symm ((u i)⁻¹ : Rˣ) * (σ.symm (u i : R) * y i) = y i
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨z, hz, rfl⟩ x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_unitDiagScale.mp hx
    convert (σ.mem_galoisDual C z).mp hz w hw using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((u i : R) * w i) * σ (σ.symm ((u i)⁻¹ : Rˣ) * z i) = w i * σ (z i)
    rw [map_mul, RingEquiv.apply_symm_apply]
    calc
      ((u i : R) * w i) * (((u i)⁻¹ : Rˣ) * σ (z i))
          = w i * (((u i : R) * ((u i)⁻¹ : Rˣ)) * σ (z i)) := by ring
      _ = w i * σ (z i) := by rw [Units.mul_inv, one_mul]

/-- Unit diagonal scaling by `u` with `(u i : R) * σ (u i : R) = 1` commutes with `galoisHull`. -/
theorem galoisHull_unitDiagScale_of_mul_apply_eq_one (σ : R ≃+* R) (C : TauCeti.LinearCode R ι)
    {u : ι → Rˣ} (hu : ∀ i, (u i : R) * σ (u i : R) = 1) :
    galoisHull σ (C.unitDiagScale u) = (galoisHull σ C).unitDiagScale u := by
  have hinv : (fun i ↦ Units.map σ.symm.toMonoidHom (u i)⁻¹) = u := funext fun i ↦ Units.ext <|
    σ.injective <| by
      change σ (σ.symm ((u i)⁻¹ : Rˣ)) = σ (u i : R)
      rw [RingEquiv.apply_symm_apply]
      exact Units.mul_left_inj (u i) |>.mp (by rw [Units.inv_mul, mul_comm, hu i])
  rw [galoisHull_def, galoisHull_def, galoisDual_unitDiagScale, hinv, Submodule.unitDiagScale_def,
    Submodule.unitDiagScale_def, Submodule.unitDiagScale_def,
    Submodule.map_inf _ (TauCeti.monomialEquiv u (Equiv.refl ι)).injective]

/-- Unit diagonal scaling by `u` with `(u i : R) * σ (u i : R) = 1` preserves `galoisHullDim`. -/
theorem galoisHullDim_unitDiagScale_of_mul_apply_eq_one (σ : R ≃+* R) (C : TauCeti.LinearCode R ι)
    {u : ι → Rˣ} (hu : ∀ i, (u i : R) * σ (u i : R) = 1) :
    galoisHullDim σ (C.unitDiagScale u) = galoisHullDim σ C := by
  rw [galoisHullDim_def, galoisHullDim_def, galoisHull_unitDiagScale_of_mul_apply_eq_one σ C hu,
    Submodule.finrank_unitDiagScale]

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with taking `σ.galoisDual`. -/
@[simp]
theorem galoisDual_map_funCongrLeft {κ : Type*} [Fintype κ] (σ : R ≃+* R)
    (C : TauCeti.LinearCode R ι) (e : ι ≃ κ) :
    σ.galoisDual (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (σ.galoisDual C).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨y ∘ e, (σ.mem_galoisDual C _).mpr fun x hx ↦ ?_, by ext j; simp⟩, ?_⟩
  · have hsum := hy (x ∘ e.symm) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← e.sum_comp] at hsum
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hsum
  · rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    change ∑ j : κ, x (e.symm j) * σ (z (e.symm j)) = 0
    rw [e.symm.sum_comp (fun i ↦ x i * σ (z i))]
    exact (σ.mem_galoisDual C z).mp hz x hx

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with taking `galoisHull`. -/
@[simp]
theorem galoisHull_map_funCongrLeft {κ : Type*} [Fintype κ] (σ : R ≃+* R)
    (C : TauCeti.LinearCode R ι) (e : ι ≃ κ) :
    galoisHull σ (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (galoisHull σ C).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  rw [galoisHull_def, galoisHull_def,
    Submodule.map_inf _ (LinearEquiv.funCongrLeft R R e.symm).injective,
    galoisDual_map_funCongrLeft]

/-- Coordinate relabelling along `e : ι ≃ κ` preserves `galoisHullDim`. -/
@[simp]
theorem galoisHullDim_map_funCongrLeft {κ : Type*} [Fintype κ] (σ : R ≃+* R)
    (C : TauCeti.LinearCode R ι) (e : ι ≃ κ) :
    galoisHullDim σ (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      galoisHullDim σ C := by
  rw [galoisHullDim_def, galoisHullDim_def, galoisHull_map_funCongrLeft,
    LinearEquiv.finrank_map_eq]

end GaloisSemiring

section GaloisField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, `⊥` has Galois hull dimension `0`. -/
@[simp]
theorem galoisHullDim_bot (σ : K ≃+* K) :
    galoisHullDim σ (⊥ : TauCeti.LinearCode K ι) = 0 := by
  rw [galoisHullDim_def, galoisHull_bot, finrank_bot]

/-- Over a field, `⊤` has Galois hull dimension `0`. -/
@[simp]
theorem galoisHullDim_top (σ : K ≃+* K) :
    galoisHullDim σ (⊤ : TauCeti.LinearCode K ι) = 0 := by
  rw [galoisHullDim_def, galoisHull_top, finrank_bot]

/-- For an involutive automorphism `σ`, the Hermitian hull of `σ.galoisDual C` equals the
Hermitian hull of `C`. -/
@[simp]
theorem galoisHull_galoisDual {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (C : TauCeti.LinearCode K ι) :
    galoisHull σ (σ.galoisDual C) = galoisHull σ C := by
  rw [galoisHull_def, σ.galoisDual_galoisDual hσ C, inf_comm, galoisHull_def]

/-- For an involutive automorphism `σ`, `galoisHull σ (σ.galoisDual C)` and `galoisHull σ C` have
the same dimension. -/
theorem finrank_galoisHull_galoisDual {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (C : TauCeti.LinearCode K ι) :
    finrank K (galoisHull σ (σ.galoisDual C)) = finrank K (galoisHull σ C) := by
  rw [galoisHull_galoisDual hσ]

/-- Over a field, for involutive `σ`, `C` and `σ.galoisDual C` have equal Hermitian hull
dimension. -/
@[simp]
theorem galoisHullDim_galoisDual (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (C : TauCeti.LinearCode K ι) :
    galoisHullDim σ (σ.galoisDual C) = galoisHullDim σ C := by
  rw [galoisHullDim_def, galoisHullDim_def, galoisHull_galoisDual hσ]

/-- The dimension of `galoisHull σ C` is at most `finrank K C`. -/
theorem finrank_galoisHull_le_finrank (σ : K ≃+* K) (C : TauCeti.LinearCode K ι) :
    finrank K (galoisHull σ C) ≤ finrank K C :=
  Submodule.finrank_mono (galoisHull_le_self σ C)

/-- The Galois hull dimension of `C` never exceeds `Module.finrank K C`. -/
theorem galoisHullDim_le_finrank (σ : K ≃+* K) (C : TauCeti.LinearCode K ι) :
    galoisHullDim σ C ≤ finrank K C :=
  finrank_galoisHull_le_finrank σ C

/-- The dimension of `galoisHull σ C` is at most `Fintype.card ι - finrank K C`. -/
theorem finrank_galoisHull_le_card_sub_finrank (σ : K ≃+* K) (C : TauCeti.LinearCode K ι) :
    finrank K (galoisHull σ C) ≤ Fintype.card ι - finrank K C := by
  have hle := Submodule.finrank_mono (galoisHull_le_galoisDual σ C)
  have hsum := σ.finrank_add_finrank_galoisDual C
  omega

/-- The Galois hull dimension of `C` never exceeds `Module.finrank K (σ.galoisDual C)`. -/
theorem galoisHullDim_le_finrank_galoisDual (σ : K ≃+* K) (C : TauCeti.LinearCode K ι) :
    galoisHullDim σ C ≤ finrank K (σ.galoisDual C) :=
  Submodule.finrank_mono (galoisHull_le_galoisDual σ C)

/-- Over a field, `finrank K (galoisHull σ C) = finrank K C` iff `C` is `σ`-Galois
self-orthogonal. -/
theorem finrank_galoisHull_eq_finrank_iff_isGaloisSelfOrthogonal (σ : K ≃+* K)
    (C : TauCeti.LinearCode K ι) :
    finrank K (galoisHull σ C) = finrank K C ↔ IsGaloisSelfOrthogonal σ C := by
  rw [← galoisHull_eq_self_iff_isGaloisSelfOrthogonal]
  exact ⟨Submodule.eq_of_le_of_finrank_eq (galoisHull_le_self σ C), fun h ↦ by rw [h]⟩

/-- Over a field, `C` is `σ`-Galois self-orthogonal iff `galoisHullDim σ C = finrank K C`. -/
theorem isGaloisSelfOrthogonal_iff_galoisHullDim_eq_finrank (σ : K ≃+* K)
    (C : TauCeti.LinearCode K ι) :
    IsGaloisSelfOrthogonal σ C ↔ galoisHullDim σ C = finrank K C :=
  (finrank_galoisHull_eq_finrank_iff_isGaloisSelfOrthogonal σ C).symm

/-- Over a field, `Submodule.IsGaloisLCD σ C` holds iff `finrank K (galoisHull σ C) = 0`. -/
theorem isGaloisLCD_iff_finrank_eq_zero (σ : K ≃+* K) (C : TauCeti.LinearCode K ι) :
    Submodule.IsGaloisLCD σ C ↔ finrank K (galoisHull σ C) = 0 := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, Submodule.finrank_eq_zero]

/-- For an involutive automorphism `σ`, `σ.galoisDual C` is `σ`-Galois LCD iff `C` is. -/
theorem isGaloisLCD_galoisDual_iff_of_involutive {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (C : TauCeti.LinearCode K ι) :
    Submodule.IsGaloisLCD σ (σ.galoisDual C) ↔ Submodule.IsGaloisLCD σ C := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_galoisDual hσ,
    isGaloisLCD_iff_galoisHull_eq_bot]

end GaloisField

/-! ### 2. Semilinear Equivalence of Galois Duals and MDS Preservation -/

section SemilinearGalois

/-- Membership in `σ.galoisDual C` holds if and only if `(fun i ↦ σ (y i))` lies in
`Submodule.euclideanDual C`. -/
theorem mem_galoisDual_iff_mem_euclideanDual {R ι : Type*} [CommSemiring R] [Fintype ι]
    (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) (y : ι → R) :
    y ∈ σ.galoisDual C ↔
      TauCeti.semilinearMonomialEquiv 1 (Equiv.refl ι) σ y ∈ Submodule.euclideanDual C := by
  simp [Submodule.mem_euclideanDual, dotProduct]

/-- The `σ`-Galois dual `σ.galoisDual C` is the image of `Submodule.euclideanDual C` under the
coordinatewise `σ.symm`-semilinear equivalence
`TauCeti.semilinearMonomialEquiv 1 (Equiv.refl ι) σ.symm`. -/
theorem galoisDual_eq_map_euclideanDual {R ι : Type*} [CommSemiring R] [Fintype ι]
    (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    σ.galoisDual C =
      (Submodule.euclideanDual C).map
        (TauCeti.semilinearMonomialEquiv 1 (Equiv.refl ι) σ.symm).toLinearMap := by
  ext y
  rw [mem_galoisDual_iff_mem_euclideanDual, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨TauCeti.semilinearMonomialEquiv 1 (Equiv.refl ι) σ y, hy, ?_⟩
    ext i
    rw [LinearEquiv.coe_toLinearMap, TauCeti.semilinearMonomialEquiv_apply,
      TauCeti.semilinearMonomialEquiv_apply]
    simp
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    ext i
    rw [LinearEquiv.coe_toLinearMap, TauCeti.semilinearMonomialEquiv_apply,
      TauCeti.semilinearMonomialEquiv_apply]
    simp

/-- The Euclidean dual and `σ`-Galois dual of any linear code are semilinearly equivalent. -/
theorem isSemilinearEquivalent_euclideanDual_galoisDual {R ι : Type*} [CommSemiring R] [Fintype ι]
    (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    TauCeti.IsSemilinearEquivalent (Submodule.euclideanDual C) (σ.galoisDual C) :=
  TauCeti.isSemilinearEquivalent_iff.mpr
    ⟨σ.symm, 1, Equiv.refl ι, (galoisDual_eq_map_euclideanDual σ C).symm⟩

/-- `σ.galoisDual C` and `Submodule.euclideanDual C` have the same minimum Hamming distance. -/
@[simp]
theorem hammingMinDist_galoisDual {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq R]
    (σ : R ≃+* R) (C : TauCeti.LinearCode R ι) :
    (σ.galoisDual C : Set (ι → R)).hammingMinDist =
      (Submodule.euclideanDual C : Set (ι → R)).hammingMinDist :=
  (isSemilinearEquivalent_euclideanDual_galoisDual σ C).symm.hammingMinDist_eq

/-- Semilinear equivalence of linear codes over a field preserves the `TauCeti.IsMDS` property. -/
theorem isMDS_iff_of_isSemilinearEquivalent {K ι κ : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [Fintype κ] {C : TauCeti.LinearCode K ι} {D : TauCeti.LinearCode K κ}
    (h : TauCeti.IsSemilinearEquivalent C D) :
    TauCeti.IsMDS C ↔ TauCeti.IsMDS D := by
  obtain ⟨σ, u, e, he⟩ := TauCeti.isSemilinearEquivalent_iff.mp h
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  have hbot : C ≠ ⊥ ↔ D ≠ ⊥ := by
    rw [← he]
    simp [Submodule.map_eq_bot_iff]
  rw [TauCeti.isMDS_def, TauCeti.isMDS_def, hbot, h.finrank_eq, h.hammingMinDist_eq, hcard]

/-- A nontrivial proper linear code `C` (`C ≠ ⊥`, `C ≠ ⊤`) over a field is MDS if and only if its
`σ`-Galois dual `σ.galoisDual C` is MDS. -/
theorem isMDS_iff_isMDS_galoisDual {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (σ : K ≃+* K) {C : TauCeti.LinearCode K ι} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    TauCeti.IsMDS C ↔ TauCeti.IsMDS (σ.galoisDual C) :=
  (TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop).trans
    (isMDS_iff_of_isSemilinearEquivalent (isSemilinearEquivalent_euclideanDual_galoisDual σ C))

/-- The `σ`-Galois dual (in particular, the Hermitian dual) of a proper MDS code is MDS. -/
theorem isMDS_galoisDual {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (σ : K ≃+* K) {C : TauCeti.LinearCode K ι} (hC : TauCeti.IsMDS C) (htop : C ≠ ⊤) :
    TauCeti.IsMDS (σ.galoisDual C) :=
  (isMDS_iff_isMDS_galoisDual σ hC.ne_bot htop).mp hC

end SemilinearGalois

/-! ### 3. Guenda–Jitman–Gulliver Parity-Check Gram-Hull Rank Theorem -/

section ParityCheckGramRank

/-- For any matrix `H : Matrix ρ ι K` and ring automorphism `σ : K ≃+* K`, the column space of
`(H.map σ)ᵀ` equals the coordinatewise `σ`-image of the row space `H.generatedBy`. -/
theorem range_mulVecLin_map_transpose {K ρ ι : Type*} [Field K] [Fintype ρ]
    (H : Matrix ρ ι K) (σ : K ≃+* K) :
    LinearMap.range (H.map σ)ᵀ.mulVecLin =
      H.generatedBy.map (TauCeti.semilinearMonomialEquiv 1 (Equiv.refl ι) σ).toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.generatedBy_def,
    Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(fun r ↦ σ.symm (u r)) ᵥ* H, ⟨fun r ↦ σ.symm (u r), rfl⟩, ?_⟩
    ext i
    rw [TauCeti.semilinearMonomialEquiv_apply]
    simp only [Equiv.refl_symm, Equiv.refl_apply, Pi.one_apply, Units.val_one, one_mul,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      map_sum, map_mul, RingEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm (u r) (σ (H r i))
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨fun r ↦ σ (v r), ?_⟩
    ext i
    rw [TauCeti.semilinearMonomialEquiv_apply, Matrix.vecMulLinear_apply]
    simp only [Equiv.refl_symm, Equiv.refl_apply, Pi.one_apply, Units.val_one, one_mul,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      map_sum, map_mul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm (σ (H r i)) (σ (v r))

variable {K ρ ι : Type*} [Field K] [Fintype ρ] [Fintype ι]

/-- **Guenda–Jitman–Gulliver parity-check Gram-rank formula** (general Galois form): if `H` is a
parity-check matrix of `C : TauCeti.LinearCode K ι` and `σ : K ≃+* K` is a field automorphism,
then `(H * (H.map σ.symm)ᵀ).rank = Fintype.card ι - finrank K C - finrank K (galoisHull σ C)`. -/
theorem rank_mul_map_symm_transpose_of_isParityCheckMatrix (σ : K ≃+* K)
    {C : TauCeti.LinearCode K ι} {H : Matrix ρ ι K} (hH : C.IsParityCheckMatrix H) :
    (H * (H.map σ.symm)ᵀ).rank =
      Fintype.card ι - finrank K C - finrank K (galoisHull σ C) := by
  have hchk : H.checkedBy = C := (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH
  have hgen : H.generatedBy = Submodule.euclideanDual C := by
    rw [← hchk, Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]
  have hran_T : LinearMap.range (H.map σ.symm)ᵀ.mulVecLin = σ.galoisDual C := by
    rw [range_mulVecLin_map_transpose, hgen, ← galoisDual_eq_map_euclideanDual]
  have hker_H : LinearMap.ker H.mulVecLin = C := by
    rwa [Matrix.checkedBy_def] at hchk
  let f := H.mulVecLin.domRestrict (σ.galoisDual C)
  have hran_f : LinearMap.range f = LinearMap.range (H * (H.map σ.symm)ᵀ).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hran_T]
    ext z
    simp [f, Submodule.mem_map]
  have hmem_ker (y : σ.galoisDual C) : y ∈ LinearMap.ker f ↔ (y : ι → K) ∈ galoisHull σ C := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← LinearMap.mem_ker, hker_H, mem_galoisHull]
    exact ⟨fun hyC ↦ ⟨hyC, y.2⟩, fun hy ↦ hy.1⟩
  have hle : galoisHull σ C ≤ σ.galoisDual C := galoisHull_le_galoisDual σ C
  let e : LinearMap.ker f ≃ₗ[K] galoisHull σ C :=
    { toFun := fun x ↦ ⟨x.1.1, (hmem_ker x.1).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, (hmem_ker ⟨x.1, hle x.2⟩).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_dim : finrank K (LinearMap.ker f) = finrank K (galoisHull σ C) :=
    LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hran_f, hker_dim] at hrn
  have hdual := σ.finrank_add_finrank_galoisDual C
  have hrk : (H * (H.map σ.symm)ᵀ).rank =
      finrank K (LinearMap.range (H * (H.map σ.symm)ᵀ).mulVecLin) := rfl
  omega

/-- **Guenda–Jitman–Gulliver parity-check Gram-rank theorem** (Hermitian / involutive form): if
`σ : K ≃+* K` is involutive and `H` is a parity-check matrix of `C : TauCeti.LinearCode K ι`, then
`(H * (H.map σ)ᵀ).rank = Fintype.card ι - finrank K C - finrank K (galoisHull σ C)`. -/
theorem rank_mul_map_transpose_of_isParityCheckMatrix {σ : K ≃+* K} (hσ : Function.Involutive σ)
    {C : TauCeti.LinearCode K ι} {H : Matrix ρ ι K} (hH : C.IsParityCheckMatrix H) :
    (H * (H.map σ)ᵀ).rank =
      Fintype.card ι - finrank K C - finrank K (galoisHull σ C) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  simpa only [hsymm] using rank_mul_map_symm_transpose_of_isParityCheckMatrix σ hH

/-- Dual-hull form of the Guenda–Jitman–Gulliver formula: for any field automorphism `σ` and
parity-check matrix `H` of `C`,
`(H * (H.map σ)ᵀ).rank = |ι| - finrank K C - finrank K (galoisHull σ (σ.galoisDual C))`. -/
theorem rank_mul_map_transpose_eq_sub_finrank_galoisHull_dual {σ : K ≃+* K}
    {C : TauCeti.LinearCode K ι} {H : Matrix ρ ι K} (hH : C.IsParityCheckMatrix H) :
    (H * (H.map σ)ᵀ).rank =
      Fintype.card ι - finrank K C - finrank K (galoisHull σ (σ.galoisDual C)) := by
  let e := TauCeti.semilinearMonomialEquiv (1 : ι → Kˣ) (Equiv.refl ι) (σ.trans σ)
  have he_apply : ∀ (x : ι → K) (i : ι), e x i = σ (σ (x i)) := fun x i ↦ by
    simpa [e, RingEquiv.trans_apply] using
      TauCeti.semilinearMonomialEquiv_apply (1 : ι → Kˣ) (Equiv.refl ι) (σ.trans σ) x i
  have hσ_esymm : ∀ (y : ι → K) (i : ι), σ (e.symm y i) = σ.symm (y i) := fun y i ↦ by
    have hy : σ (σ (e.symm y i)) = y i :=
      (he_apply (e.symm y) i).symm.trans (congrFun (e.apply_symm_apply y) i)
    simpa only [RingEquiv.symm_apply_apply] using congrArg σ.symm hy
  have hmem_dual (D : TauCeti.LinearCode K ι) (y : ι → K) :
      e.symm y ∈ σ.galoisDual D ↔ y ∈ σ.symm.galoisDual D := by
    simp only [RingEquiv.mem_galoisDual, hσ_esymm]
  have hmap : (galoisHull σ (σ.galoisDual C)).map e.toLinearMap = galoisHull σ.symm C := by
    ext y
    rw [Submodule.mem_map_equiv, mem_galoisHull, mem_galoisHull, and_comm,
      hmem_dual (σ.galoisDual C) y, RingEquiv.galoisDual_symm_galoisDual, hmem_dual C y]
  have hfin : finrank K (galoisHull σ (σ.galoisDual C)) = finrank K (galoisHull σ.symm C) :=
    (TauCeti.isSemilinearEquivalent_iff.mpr ⟨σ.trans σ, 1, Equiv.refl ι, hmap⟩).finrank_eq
  simpa only [RingEquiv.symm_symm, hfin] using
    rank_mul_map_symm_transpose_of_isParityCheckMatrix σ.symm hH

/-- **Euclidean Guenda–Jitman–Gulliver parity-check Gram-rank theorem**: if `H` is a parity-check
matrix of `C : TauCeti.LinearCode K ι`, then
`(H * Hᵀ).rank = Fintype.card ι - finrank K C - finrank K C.euclideanHull`. -/
theorem rank_mul_transpose_of_isParityCheckMatrix
    {C : TauCeti.LinearCode K ι} {H : Matrix ρ ι K} (hH : C.IsParityCheckMatrix H) :
    (H * Hᵀ).rank = Fintype.card ι - finrank K C - finrank K C.euclideanHull := by
  have hmap : H.map (RingEquiv.refl K) = H := by
    ext r i
    rfl
  have h := rank_mul_map_transpose_of_isParityCheckMatrix (σ := RingEquiv.refl K) (fun _ ↦ rfl) hH
  rwa [hmap, galoisHull_refl] at h

end ParityCheckGramRank

end LinearCode

/-! ### 4. Hermitian Gram-Matrix Rank Formula -/

namespace Matrix

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- For involutive `σ`, `a ᵥ* G ∈ σ.galoisDual G.generatedBy` iff
`a ᵥ* (G * (G.map σ)ᵀ) = 0`. -/
theorem vecMul_mem_galoisDual_generatedBy_iff (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (G : _root_.Matrix κ ι F) (a : κ → F) :
    a ᵥ* G ∈ σ.galoisDual G.generatedBy ↔ a ᵥ* (G * (G.map σ)ᵀ) = 0 := by
  rw [_root_.Matrix.generatedBy_def, σ.galoisDual_range_vecMulLinear_of_involutive hσ G,
    LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply, ← _root_.Matrix.vecMul_transpose,
    _root_.Matrix.vecMul_vecMul]

/-- `G.vecMulLinear` maps `LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear` onto
`LinearCode.galoisHull σ G.generatedBy`. -/
theorem map_vecMulLinear_ker_mul_map_transpose (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (G : _root_.Matrix κ ι F) :
    (LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear).map G.vecMulLinear =
      LinearCode.galoisHull σ G.generatedBy := by
  ext x
  rw [Submodule.mem_map, LinearCode.mem_galoisHull, _root_.Matrix.mem_generatedBy_iff]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨⟨a, rfl⟩,
      (vecMul_mem_galoisDual_generatedBy_iff σ hσ G a).mpr (LinearMap.mem_ker.mp ha)⟩,
    fun ⟨⟨a, hax⟩, hdual⟩ ↦ ⟨a, LinearMap.mem_ker.mpr
      ((vecMul_mem_galoisDual_generatedBy_iff σ hσ G a).mp (hax ▸ hdual)), hax⟩⟩

/-- Linear equivalence between `LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear` and
`LinearCode.galoisHull σ G.generatedBy` when `LinearIndependent F G.row`. -/
noncomputable def kerVecMulLinearMulMapTransposeEquivGaloisHull (σ : F ≃+* F)
    (hσ : Function.Involutive σ) {G : _root_.Matrix κ ι F} (hli : LinearIndependent F G.row) :
    LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear ≃ₗ[F] LinearCode.galoisHull σ G.generatedBy :=
  (Submodule.equivMapOfInjective G.vecMulLinear (_root_.Matrix.vecMul_injective_iff.mpr hli)
    (LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear)).trans
    (LinearEquiv.ofEq _ _ (map_vecMulLinear_ker_mul_map_transpose σ hσ G))

/-- Action of `kerVecMulLinearMulMapTransposeEquivGaloisHull` by row encoding `a ↦ a ᵥ* G`. -/
@[simp]
theorem coe_kerVecMulLinearMulMapTransposeEquivGaloisHull_apply (σ : F ≃+* F)
    (hσ : Function.Involutive σ) {G : _root_.Matrix κ ι F} (hli : LinearIndependent F G.row)
    (a : LinearMap.ker (G * (G.map σ)ᵀ).vecMulLinear) :
    (kerVecMulLinearMulMapTransposeEquivGaloisHull σ hσ hli a : ι → F) = (a : κ → F) ᵥ* G := by
  rfl

/-- **Hermitian Gram-matrix rank formula (row-count form)**: `(G * (G.map σ)ᵀ).rank` plus
`LinearCode.galoisHullDim σ G.generatedBy` equals `Fintype.card κ`. -/
theorem rank_mul_map_transpose_add_galoisHullDim_generatedBy (σ : F ≃+* F)
    (hσ : Function.Involutive σ) {G : _root_.Matrix κ ι F} (hli : LinearIndependent F G.row) :
    (G * (G.map σ)ᵀ).rank + LinearCode.galoisHullDim σ G.generatedBy = Fintype.card κ := by
  set M := G * (G.map σ)ᵀ
  have hrn := M.vecMulLinear.finrank_range_add_finrank_ker
  have hlin : M.vecMulLinear = Mᵀ.mulVecLin := by
    ext x r
    rw [_root_.Matrix.vecMulLinear_apply, _root_.Matrix.mulVecLin_apply,
      _root_.Matrix.mulVec_transpose]
  have hrank : Module.finrank F (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [hlin, ← _root_.Matrix.rank, M.rank_transpose]
  rw [Module.finrank_fintype_fun_eq_card, hrank,
    (kerVecMulLinearMulMapTransposeEquivGaloisHull σ hσ hli).finrank_eq,
    ← LinearCode.galoisHullDim_def] at hrn
  exact hrn

/-- **Hermitian Gram-matrix rank formula (code-dimension form)**: `(G * (G.map σ)ᵀ).rank` equals
`Module.finrank F G.generatedBy - LinearCode.galoisHullDim σ G.generatedBy`. -/
theorem rank_mul_map_transpose_eq_sub_galoisHullDim_generatedBy (σ : F ≃+* F)
    (hσ : Function.Involutive σ) {G : _root_.Matrix κ ι F} (hli : LinearIndependent F G.row) :
    (G * (G.map σ)ᵀ).rank =
      Module.finrank F G.generatedBy - LinearCode.galoisHullDim σ G.generatedBy := by
  have h1 := rank_mul_map_transpose_add_galoisHullDim_generatedBy σ hσ hli
  have h2 := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (_root_.Matrix.isGeneratorMatrix_generatedBy G) hli
  omega

end Matrix

/-! ### 5. Finite-Field Norm and Quadratic-Basis Lemmas -/

namespace FiniteField

/-- Over a finite field `K` of cardinality `q ^ 2` with `2 < q`, there exists a unit `α : Kˣ` with
`(α : K) ^ (q + 1) ≠ 1`. -/
theorem exists_unit_mul_pow_ne_one {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hcard : Fintype.card K = q ^ 2) (hq : 2 < q) : ∃ α : Kˣ, (α : K) ^ (q + 1) ≠ 1 := by
  classical
  by_contra! hall
  let P : K[X] := Polynomial.X ^ (q + 1) - Polynomial.C 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  have h1 := Finset.card_le_card
    (s := (Finset.univ : Finset Kˣ).map ⟨Units.val, Units.val_injective⟩)
    (t := P.roots.toFinset) fun x hx ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp [P, hall u]
  rw [Finset.card_map, Finset.card_univ, Fintype.card_units, hcard] at h1
  have hle : q ^ 2 - 1 ≤ q + 1 := h1.trans <| (Multiset.toFinset_card_le _).trans <|
    (Polynomial.card_roots' P).trans (Polynomial.natDegree_X_pow_sub_C (n := q + 1) (a := 1)).le
  have : q + 2 < q ^ 2 := by nlinarith
  omega

/-- Over `|K| = q ^ 2` (`2 < q`) with `σ x = x ^ q`, there exists `α : Kˣ` satisfying
`(α : K) * σ (α : K) ≠ 1`. -/
theorem exists_unit_mul_apply_ne_one_of_card_eq_sq {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hcard : Fintype.card K = q ^ 2) (hq : 2 < q) (σ : K ≃+* K) (hσ_pow : ∀ x : K, σ x = x ^ q) :
    ∃ α : Kˣ, (α : K) * σ (α : K) ≠ 1 := by
  obtain ⟨α, hα⟩ := exists_unit_mul_pow_ne_one hcard hq
  exact ⟨α, by rwa [hσ_pow, ← pow_succ']⟩

/-- Over `|K| = q ^ 2` (`1 ≤ q`), every unit `y : Kˣ` with `(y : K) ^ q = y` satisfies
`(v : K) ^ (q + 1) = y` for some `v : Kˣ`. -/
theorem exists_unit_pow_card_add_one_eq_of_pow_eq {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hcard : Fintype.card K = q ^ 2) (hq : 1 ≤ q) {y : Kˣ} (hy : (y : K) ^ q = y) :
    ∃ v : Kˣ, (v : K) ^ (q + 1) = y := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  by_cases hq1 : q = 1
  · subst hq1
    exact absurd (by simpa using hcard : Fintype.card K = 1) (Nat.ne_of_gt Fintype.one_lt_card)
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hsub_mul : (q - 1) * (q + 1) = q ^ 2 - 1 := by zify [hq, hq2]; ring
  have hpow_eq : g ^ (m * q) = g ^ (m * 1) := by
    rw [mul_one, zpow_mul, zpow_natCast]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hy)
  rw [zpow_eq_zpow_iff_modEq, hord] at hpow_eq
  have hdvd : ((q - 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) ∣ m * ((q - 1 : ℕ) : ℤ) := by
    have hcast : ((q ^ 2 - 1 : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
      exact_mod_cast hsub_mul.symm
    have hdiff : m * (q : ℤ) - m * 1 = m * ((q - 1 : ℕ) : ℤ) := by
      rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      ring
    rw [← hcast, ← hdiff]
    exact hpow_eq.symm.dvd
  obtain ⟨k, hk⟩ := (mul_comm ((q - 1 : ℕ) : ℤ) _ ▸ hdvd |> (mul_dvd_mul_iff_right (by omega)).mp)
  refine ⟨g ^ k, ?_⟩
  have hgk : (g ^ k) ^ (q + 1) = g ^ m := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, ← hk]
  simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hgk

/-- For a quadratic extension `K / F₀` of finite fields (`|K| = |F₀| ^ 2`), there exists `γ : K`
with `γ ^ Fintype.card F₀ ≠ γ` such that `{1, γ}` spans `K` over `F₀`. -/
theorem exists_quad_gen_of_card_eq_sq {F₀ K : Type*} [Field F₀] [Fintype F₀] [Field K] [Fintype K]
    [Algebra F₀ K] (hcard : Fintype.card K = Fintype.card F₀ ^ 2) :
    ∃ γ : K, γ ^ Fintype.card F₀ ≠ γ ∧
      ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y := by
  classical
  let q := Fintype.card F₀
  have hq : 1 < q := Fintype.one_lt_card
  have hP0 : (Polynomial.X ^ q - Polynomial.X : K[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
  have hroots : (Polynomial.X ^ q - Polynomial.X : K[X]).roots.toFinset.card < Fintype.card K :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans_lt <|
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le q)
        (Polynomial.natDegree_X_le.trans (by omega)))).trans_lt (by rw [hcard]; nlinarith)
  obtain ⟨γ, -, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Polynomial.X ^ q - Polynomial.X : K[X]).roots.toFinset) (t := Finset.univ)
    (by rwa [Finset.card_univ])
  have hγ_ne : γ ^ q ≠ γ := fun heq ↦ hγ_not <| by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, heq, sub_self]
  have hγ_not_mem : γ ∉ Set.range (algebraMap F₀ K) := by
    rintro ⟨a, rfl⟩
    exact hγ_ne (by rw [← map_pow, _root_.FiniteField.pow_card])
  have hfinrank : Module.finrank F₀ K = 2 :=
    Nat.pow_right_injective hq ((Module.card_eq_pow_finrank (K := F₀) (V := K)).symm.trans hcard)
  let v : Fin 2 → K := ![1, γ]
  have hli : LinearIndependent F₀ v := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hab
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero, map_eq_zero] at hab
      exact ⟨hab, rfl⟩
    · refine False.elim (hγ_not_mem ⟨-a * b⁻¹, mul_right_cancel₀
        ((map_ne_zero_iff _ (algebraMap F₀ K).injective).mpr hb) ?_⟩)
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one, map_neg]
      linear_combination -hab
  have hspan : Submodule.span F₀ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfinrank])
  have hrng : Set.range v = {1, γ} := by
    ext w
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
      fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  refine ⟨γ, hγ_ne, fun z ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (hrng ▸ hspan ▸ Submodule.mem_top (x := z))
  exact ⟨x, y, by simp [Algebra.smul_def, mul_comm]⟩

end FiniteField

/-! ### 6. Hermitian Hull-Dimension Reduction via Unit Diagonal Scaling -/

namespace Submodule

section HullReduction

private lemma gram_entry_zero_of_mem_galoisDual {K ι κ : Type*} [Field K] [Fintype ι]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (C : _root_.Submodule K (ι → K))
    (G : _root_.Matrix κ ι K) (hG_le : ∀ r, G.row r ∈ C) {r₀ : κ}
    (hr₀ : G.row r₀ ∈ σ.galoisDual C) (r : κ) :
    (G * (G.map σ)ᵀ) r₀ r = 0 ∧ (G * (G.map σ)ᵀ) r r₀ = 0 := by
  have hright : (G * (G.map σ)ᵀ) r r₀ = 0 := by
    rw [_root_.Matrix.mul_apply]
    simpa only [_root_.Matrix.transpose_apply, _root_.Matrix.map_apply, _root_.Matrix.row_apply]
      using (RingEquiv.mem_galoisDual σ C (G.row r₀)).mp hr₀ (G.row r) (hG_le r)
  refine ⟨σ.injective ?_, hright⟩
  rw [map_zero, _root_.Matrix.mul_apply, map_sum, ← hright, _root_.Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [_root_.Matrix.transpose_apply, _root_.Matrix.map_apply, map_mul, hσ _, mul_comm]

/-- **Hermitian hull-dimension reduction theorem**: over any field `K` with involutive
`σ : K ≃+* K` admitting a unit `α : Kˣ` with `(α : K) * σ (α : K) ≠ 1`, every linear code
`C ≤ (ι → K)` and every `ℓ ≤ LinearCode.galoisHullDim σ C` is realized as
`LinearCode.galoisHullDim σ (C.unitDiagScale u) = ℓ` for some `u : ι → Kˣ`. -/
theorem exists_unitDiagScale_galoisHullDim_eq {K ι : Type*} [Field K] [Fintype ι]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hα : ∃ α : Kˣ, (α : K) * σ (α : K) ≠ 1)
    (C : _root_.Submodule K (ι → K)) {ℓ : ℕ} (hℓ : ℓ ≤ LinearCode.galoisHullDim σ C) :
    ∃ u : ι → Kˣ, LinearCode.galoisHullDim σ (C.unitDiagScale u) = ℓ := by
  classical
  obtain ⟨α, hα_ne⟩ := hα
  set H := LinearCode.galoisHull σ C
  obtain ⟨s₁, hs₁_fin, hs₁⟩ := TauCeti.exists_isInformationSet H
  let _ : Fintype s₁ := hs₁_fin.fintype
  have hs₁_card : Fintype.card s₁ = LinearCode.galoisHullDim σ C := by
    rw [Set.fintypeCard_eq_ncard, hs₁.ncard_eq_finrank, LinearCode.galoisHullDim_def]
  let B : _root_.Submodule K (ι → K) :=
    C ⊓ LinearMap.ker (LinearMap.funLeft K K (Subtype.val : s₁ → ι))
  have hdisj : Disjoint H B := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxH, _, hxZ⟩
    exact (_root_.Submodule.mem_bot K).mpr
      (congrArg Subtype.val (hs₁.ext (x := ⟨x, hxH⟩) (y := 0) fun i ↦ congrFun hxZ i))
  have hsup : H ⊔ B = C :=
    le_antisymm (sup_le (LinearCode.galoisHull_le_self σ C) inf_le_left) fun c hc ↦ by
      let h := hs₁.equiv.symm (fun i : s₁ ↦ c i)
      simpa only [add_sub_cancel] using _root_.Submodule.add_mem_sup h.2
        (show c - (h : ι → K) ∈ B from ⟨C.sub_mem hc (LinearCode.galoisHull_le_self σ C h.2),
          LinearMap.mem_ker.mpr (funext fun i ↦ by simp [h, hs₁.equiv_symm_apply])⟩)
  let κ₂ := Fin (Module.finrank K B)
  let b₂ : Module.Basis κ₂ K B := Module.finBasis K B
  let hvec : s₁ → (ι → K) := fun i ↦ (hs₁.equiv.symm (Pi.single i 1) : ι → K)
  have hhvec_eval : ∀ i j : s₁, hvec i j = if i = j then 1 else 0 := fun i j ↦ by
    simp [hvec, hs₁.equiv_symm_apply, Pi.single_apply, eq_comm]
  let G : _root_.Matrix (s₁ ⊕ κ₂) ι K := _root_.Matrix.of (Sum.elim hvec (fun r ↦ (b₂ r : ι → K)))
  have hG_gen : G.generatedBy = C := by
    have hrng : Set.range (Sum.elim hvec (fun r ↦ (b₂ r : ι → K))) =
        Set.range hvec ∪ Set.range (fun r ↦ (b₂ r : ι → K)) := by
      ext w
      simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_union]
    rw [_root_.Matrix.generatedBy_eq_span_rows, _root_.Matrix.row_of, hrng,
      _root_.Submodule.span_union, ← hsup]
    congr 1
    · refine le_antisymm (_root_.Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ (hs₁.equiv.symm (Pi.single i 1)).2) fun x hx ↦ ?_
      have hy : ∑ i : s₁, x i • hvec i ∈ H :=
        sum_mem fun i _ ↦ H.smul_mem _ (hs₁.equiv.symm (Pi.single i 1)).2
      have hxval : x = ∑ i : s₁, x i • hvec i := congrArg Subtype.val <|
        hs₁.ext (x := ⟨x, hx⟩) (y := ⟨_, hy⟩) fun j ↦ by
          change x j = (∑ i : s₁, x i • hvec i) j
          rw [Finset.sum_apply]
          simp [hhvec_eval]
      rw [hxval]
      exact sum_mem fun i _ ↦ _root_.Submodule.smul_mem _ _
        (_root_.Submodule.subset_span ⟨i, rfl⟩)
    · exact (_root_.Submodule.span_range_subtype_eq_top_iff B fun r ↦ (b₂ r).2).mp b₂.span_eq
  have hG_li : LinearIndependent K G.row := by
    rw [_root_.Matrix.row_of, Fintype.linearIndependent_iff]
    intro g hg r
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have hl_mem : ∑ i : s₁, g (Sum.inl i) • hvec i ∈ H :=
      sum_mem fun i _ ↦ H.smul_mem _ (hs₁.equiv.symm (Pi.single i 1)).2
    have hr_mem : ∑ j : κ₂, g (Sum.inr j) • (b₂ j : ι → K) ∈ B :=
      sum_mem fun j _ ↦ B.smul_mem _ (b₂ j).2
    have hl_zero : ∑ i : s₁, g (Sum.inl i) • hvec i = 0 := (_root_.Submodule.mem_bot K).mp
      (hdisj.le_bot ⟨hl_mem, eq_neg_of_add_eq_zero_left hg ▸ B.neg_mem hr_mem⟩)
    cases r with
    | inl i₀ =>
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hhvec_eval, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using
        congrFun hl_zero i₀
    | inr j₀ =>
      rw [hl_zero, zero_add] at hg
      exact Fintype.linearIndependent_iff.mp b₂.linearIndependent_coe_basis
        (fun j ↦ g (Sum.inr j)) hg j₀
  let M : _root_.Matrix (s₁ ⊕ κ₂) (s₁ ⊕ κ₂) K := G * (G.map σ)ᵀ
  have hM_inl : ∀ (i : s₁) (r : s₁ ⊕ κ₂), M (Sum.inl i) r = 0 ∧ M r (Sum.inl i) = 0 :=
    fun i r ↦ by
      have hrow : G.row (Sum.inl i) = (hs₁.equiv.symm (Pi.single i 1) : ι → K) := by
        simp [G, hvec]
      exact gram_entry_zero_of_mem_galoisDual σ hσ C G (fun r' ↦ hG_gen ▸ G.row_mem_generatedBy r')
        (hrow ▸ LinearCode.galoisHull_le_galoisDual σ C (hs₁.equiv.symm (Pi.single i 1)).2) r
  let N : _root_.Matrix κ₂ κ₂ K := M.submatrix Sum.inr Sum.inr
  have hN_li : LinearIndependent K N.row := by
    have hMr := Matrix.rank_mul_map_transpose_add_galoisHullDim_generatedBy σ hσ hG_li
    change M.rank + LinearCode.galoisHullDim σ G.generatedBy = Fintype.card (s₁ ⊕ κ₂) at hMr
    rw [hG_gen, Fintype.card_sum, hs₁_card] at hMr
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← _root_.Matrix.rank_eq_finrank_span_row]
    have hM_rank : Fintype.card κ₂ = M.rank := by omega
    rw [hM_rank, _root_.Matrix.rank_eq_finrank_span_row, _root_.Matrix.rank_eq_finrank_span_row]
    let S_inr := _root_.Submodule.span K (Set.range (fun j : κ₂ ↦ M.row (Sum.inr j)))
    have hspan_eq : _root_.Submodule.span K (Set.range M.row) = S_inr :=
      le_antisymm (_root_.Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ match r with
        | Sum.inl i => (funext fun s ↦ (hM_inl i s).1 : M.row (Sum.inl i) = 0) ▸ zero_mem _
        | Sum.inr j => _root_.Submodule.subset_span ⟨j, rfl⟩)
        (_root_.Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨Sum.inr j, rfl⟩)
    let proj : (s₁ ⊕ κ₂ → K) →ₗ[K] (κ₂ → K) := LinearMap.funLeft K K Sum.inr
    have hmap_span : S_inr.map proj = _root_.Submodule.span K (Set.range N.row) := by
      rw [LinearMap.map_span, ← Set.range_comp]
      rfl
    have hinj : ∀ x ∈ S_inr, proj x = 0 → x = 0 := fun x hx hpx ↦ by
      ext (i | j)
      · exact _root_.Submodule.span_induction
          (fun w hw ↦ by obtain ⟨k, rfl⟩ := hw; exact (hM_inl i _).2)
          (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
      · exact congrFun hpx j
    rw [hspan_eq, ← hmap_span]
    exact (LinearEquiv.ofBijective
      (proj.restrict (p := S_inr) (q := S_inr.map proj)
        fun x hx ↦ _root_.Submodule.mem_map_of_mem hx)
      ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <| hinj (x.1 - y.1) (S_inr.sub_mem x.2 y.2) <| by
          have hp : proj x.1 = proj y.1 := congrArg Subtype.val hxy
          rw [map_sub, hp, sub_self],
       fun y ↦ by
          obtain ⟨x, hx, hxy⟩ := _root_.Submodule.mem_map.mp y.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).finrank_eq
  obtain ⟨R, -, hR_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset s₁))
    (n := LinearCode.galoisHullDim σ C - ℓ) (by rw [Finset.card_univ, hs₁_card]; omega)
  let Rset : Set ι := Subtype.val '' (R : Set s₁)
  let u : ι → Kˣ := fun m ↦ if m ∈ Rset then α else 1
  refine ⟨u, ?_⟩
  let G' : _root_.Matrix (s₁ ⊕ κ₂) ι K := G * _root_.Matrix.diagonal fun m ↦ (u m : K)
  have hG'_li : LinearIndependent K G'.row :=
    (_root_.Matrix.linearIndependent_row_mul_diagonal_units_iff G u).mpr hG_li
  let M' : _root_.Matrix (s₁ ⊕ κ₂) (s₁ ⊕ κ₂) K := G' * (G'.map σ)ᵀ
  let cα : K := (α : K) * σ (α : K) - 1
  have hcα_ne : cα ≠ 0 := sub_ne_zero.mpr hα_ne
  have hM'_diff : ∀ r₁ r₂ : s₁ ⊕ κ₂,
      M' r₁ r₂ - M r₁ r₂ = ∑ m ∈ R, cα * (G r₁ m.1 * σ (G r₂ m.1)) := fun r₁ r₂ ↦ by
    have hM'_eq : M' r₁ r₂ = ∑ m : ι, ((u m : K) * σ (u m : K)) * (G r₁ m * σ (G r₂ m)) := by
      change (G' * (G'.map σ)ᵀ) r₁ r₂ = _
      rw [_root_.Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [G', _root_.Matrix.transpose_apply, _root_.Matrix.map_apply,
          _root_.Matrix.mul_diagonal, map_mul]
        ring
    have hM_eq : M r₁ r₂ = ∑ m : ι, G r₁ m * σ (G r₂ m) := by
      change (G * (G.map σ)ᵀ) r₁ r₂ = _
      rw [_root_.Matrix.mul_apply]
      rfl
    rw [hM'_eq, hM_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ m : ι, ((u m : K) * σ (u m : K)) * (G r₁ m * σ (G r₂ m)) -
        G r₁ m * σ (G r₂ m) = if m ∈ Rset then cα * (G r₁ m * σ (G r₂ m)) else 0 := fun m ↦ by
      by_cases hm : m ∈ Rset <;> simp [u, cα, hm]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ Rset) =
      R.map ⟨Subtype.val, Subtype.val_injective⟩ by ext m; simp [Rset], Finset.sum_map]
    rfl
  have hG_s₁_inl : ∀ i k : s₁, G (Sum.inl i) k.1 = if i = k then 1 else 0 := hhvec_eval
  have hG_s₁_inr : ∀ (j : κ₂) (k : s₁), G (Sum.inr j) k.1 = 0 := fun j k ↦
    congrFun (LinearMap.mem_ker.mp (b₂ j).2.2) k
  have hM'_inl_inl : ∀ i j : s₁,
      M' (Sum.inl i) (Sum.inl j) = if i = j ∧ i ∈ R then cα else 0 := fun i j ↦ by
    have hd := hM'_diff (Sum.inl i) (Sum.inl j)
    rw [(hM_inl i (Sum.inl j)).1, sub_zero] at hd
    rw [hd]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, hiR⟩
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hG_s₁_inl, Ne.symm hki])
        (fun hnot ↦ absurd hiR hnot)]
      simp [hG_s₁_inl]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [hG_s₁_inl, show j ≠ i from fun h ↦ hcond ⟨h.symm, hk⟩]
      · simp [hG_s₁_inl, hik]
  have hM'_inl_inr : ∀ (i : s₁) (j : κ₂), M' (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
    have hd := hM'_diff (Sum.inl i) (Sum.inr j)
    rw [(hM_inl i (Sum.inr j)).1, sub_zero] at hd
    exact hd.trans (Finset.sum_eq_zero fun k _ ↦ by simp [hG_s₁_inr])
  have hM'_inr_inl : ∀ (a : κ₂) (j : s₁), M' (Sum.inr a) (Sum.inl j) = 0 := fun a j ↦ by
    have hd := hM'_diff (Sum.inr a) (Sum.inl j)
    rw [(hM_inl j (Sum.inr a)).2, sub_zero] at hd
    exact hd.trans (Finset.sum_eq_zero fun k _ ↦ by simp [hG_s₁_inr])
  have hM'_inr_inr : ∀ a b : κ₂, M' (Sum.inr a) (Sum.inr b) = N a b := fun a b ↦
    sub_eq_zero.mp ((hM'_diff (Sum.inr a) (Sum.inr b)).trans
      (Finset.sum_eq_zero fun k _ ↦ by simp [hG_s₁_inr]))
  let f : ({i : s₁ // i ∈ R} ⊕ κ₂) → (s₁ ⊕ κ₂ → K) :=
    Sum.elim (fun i ↦ M'.row (Sum.inl i.1)) (fun a ↦ M'.row (Sum.inr a))
  have hf_li : LinearIndependent K f := Fintype.linearIndependent_iff.mpr fun g hg r ↦ by
    rw [Fintype.sum_sum_type] at hg
    cases r with
    | inl i₀ =>
      have hi₀ := congrFun hg (Sum.inl i₀.1)
      simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, _root_.Matrix.row_apply, hM'_inl_inl, hM'_inr_inl, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.zero_apply] at hi₀
      rw [Finset.sum_eq_single i₀ (fun k _ hki₀ ↦ by
          simp [show k.1 ≠ i₀.1 from fun h ↦ hki₀ (Subtype.ext h)])
        (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)] at hi₀
      simp only [i₀.2, and_self, ↓reduceIte] at hi₀
      exact (mul_eq_zero.mp hi₀).resolve_right hcα_ne
    | inr a₀ =>
      exact Fintype.linearIndependent_iff.mp hN_li (fun a ↦ g (Sum.inr a)) (funext fun b ↦ by
        simpa only [f, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, _root_.Matrix.row_apply, hM'_inl_inr, hM'_inr_inr, mul_zero,
          Finset.sum_const_zero, zero_add, Pi.zero_apply] using congrFun hg (Sum.inr b)) a₀
  have hM'_span : _root_.Submodule.span K (Set.range M'.row) =
      _root_.Submodule.span K (Set.range f) :=
    le_antisymm (_root_.Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ match r with
      | Sum.inl i => if hiR : i ∈ R then _root_.Submodule.subset_span ⟨Sum.inl ⟨i, hiR⟩, rfl⟩
        else (show M'.row (Sum.inl i) = 0 from funext fun
          | Sum.inl j => by simp [hM'_inl_inl, hiR]
          | Sum.inr b => by simp [hM'_inl_inr]) ▸ zero_mem _
      | Sum.inr a => _root_.Submodule.subset_span ⟨Sum.inr a, rfl⟩)
      (_root_.Submodule.span_mono fun _ ⟨r, hr⟩ ↦ hr ▸ match r with
        | Sum.inl i => ⟨Sum.inl i.1, rfl⟩
        | Sum.inr a => ⟨Sum.inr a, rfl⟩)
  have hG'_rank_add := Matrix.rank_mul_map_transpose_add_galoisHullDim_generatedBy σ hσ hG'_li
  change M'.rank + LinearCode.galoisHullDim σ G'.generatedBy =
    Fintype.card (s₁ ⊕ κ₂) at hG'_rank_add
  rw [_root_.Matrix.rank_eq_finrank_span_row, hM'_span, finrank_span_eq_card hf_li,
    Fintype.card_sum,
    Fintype.card_coe, _root_.Matrix.generatedBy_mul_diagonal_units, hG_gen, Fintype.card_sum,
    hs₁_card, hR_card] at hG'_rank_add
  omega

/-- Over a finite field `K` of cardinality `q ^ 2` with `2 < q` and involutive `σ` acting as
`σ x = x ^ q`, every linear code `C ≤ (ι → K)` and every `ℓ ≤ LinearCode.galoisHullDim σ C` is
realized as `LinearCode.galoisHullDim σ (C.unitDiagScale u) = ℓ` for some `u : ι → Kˣ`. -/
theorem exists_unitDiagScale_galoisHullDim_eq_of_card_eq_sq {K ι : Type*} [Field K] [Fintype K]
    [Fintype ι] {q : ℕ} (hcard : Fintype.card K = q ^ 2) (hq : 2 < q)
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hσ_pow : ∀ x : K, σ x = x ^ q)
    (C : _root_.Submodule K (ι → K)) {ℓ : ℕ} (hℓ : ℓ ≤ LinearCode.galoisHullDim σ C) :
    ∃ u : ι → Kˣ, LinearCode.galoisHullDim σ (C.unitDiagScale u) = ℓ :=
  exists_unitDiagScale_galoisHullDim_eq σ hσ
    (FiniteField.exists_unit_mul_apply_ne_one_of_card_eq_sq hcard hq σ hσ_pow) C hℓ

end HullReduction

end Submodule

/-! ### 7. Quadratic-Extension Symplectic Bridge -/

namespace QuantumCoding

section QuadEquiv

variable {F₀ K ι : Type*} [Field F₀] [Field K] [Algebra F₀ K]

private lemma quadSplit_unique {σ : K ≃+* K}
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) {γ : K} (hγ_ne : σ γ ≠ γ)
    {x y : F₀} (hxy : algebraMap F₀ K x + γ * algebraMap F₀ K y = 0) : x = 0 ∧ y = 0 := by
  have hσxy : algebraMap F₀ K x + σ γ * algebraMap F₀ K y = 0 := by
    simpa only [map_add, map_mul, map_zero, hσ_fix] using congrArg σ hxy
  have hy : y = 0 := (map_eq_zero_iff _ (algebraMap F₀ K).injective).mp
    ((mul_eq_zero.mp (by linear_combination hσxy - hxy : (σ γ - γ) * algebraMap F₀ K y = 0)
      ).resolve_left (sub_ne_zero.mpr hγ_ne))
  subst hy
  simp only [map_zero, mul_zero, add_zero] at hxy
  exact ⟨(map_eq_zero_iff _ (algebraMap F₀ K).injective).mp hxy, rfl⟩

/-- `F₀`-linear equivalence `K ≃ₗ[F₀] F₀ × F₀` inverse to `(x, y) ↦ x + γ y` for `σ γ ≠ γ`. -/
noncomputable def quadSplitEquiv (σ : K ≃+* K)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y) :
    K ≃ₗ[F₀] F₀ × F₀ :=
  (LinearEquiv.ofBijective
    { toFun := fun p : F₀ × F₀ ↦ algebraMap F₀ K p.1 + γ * algebraMap F₀ K p.2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c p ↦ by
        rw [show (c • p).1 = c * p.1 from rfl, show (c • p).2 = c * p.2 from rfl,
          map_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
        ring }
    ⟨fun p q hpq ↦ by
      change algebraMap F₀ K p.1 + γ * algebraMap F₀ K p.2 =
        algebraMap F₀ K q.1 + γ * algebraMap F₀ K q.2 at hpq
      obtain ⟨h1, h2⟩ := quadSplit_unique hσ_fix hγ_ne (x := p.1 - q.1) (y := p.2 - q.2)
        (by simp only [map_sub]; linear_combination hpq)
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2),
     fun z ↦ by obtain ⟨x, y, rfl⟩ := hγ_span z; exact ⟨(x, y), rfl⟩⟩).symm

/-- Inverse evaluation of `quadSplitEquiv` on `(x, y) : F₀ × F₀`. -/
@[simp]
theorem quadSplitEquiv_symm_apply (σ : K ≃+* K)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (p : F₀ × F₀) :
    (quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span).symm p =
      algebraMap F₀ K p.1 + γ * algebraMap F₀ K p.2 := by
  rfl

/-- Coordinatewise `F₀`-linear phase-space equivalence `(ι → K) ≃ₗ[F₀] (ι → F₀) × (ι → F₀)`. -/
noncomputable def quadPiEquiv (ι : Type*) (σ : K ≃+* K)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y) :
    (ι → K) ≃ₗ[F₀] (ι → F₀) × (ι → F₀) :=
  let e := quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span
  { toFun := fun u ↦ (fun i ↦ (e (u i)).1, fun i ↦ (e (u i)).2)
    invFun := fun p i ↦ e.symm (p.1 i, p.2 i)
    left_inv := fun u ↦ funext fun i ↦ e.symm_apply_apply (u i)
    right_inv := fun p ↦ Prod.ext
      (funext fun i ↦ congrArg Prod.fst (e.apply_symm_apply (p.1 i, p.2 i)))
      (funext fun i ↦ congrArg Prod.snd (e.apply_symm_apply (p.1 i, p.2 i)))
    map_add' := fun u v ↦ Prod.ext (funext fun i ↦ congrArg Prod.fst (e.map_add (u i) (v i)))
      (funext fun i ↦ congrArg Prod.snd (e.map_add (u i) (v i)))
    map_smul' := fun c u ↦ Prod.ext (funext fun i ↦ congrArg Prod.fst (e.map_smul c (u i)))
      (funext fun i ↦ congrArg Prod.snd (e.map_smul c (u i))) }

/-- Coordinatewise evaluation of `quadPiEquiv`. -/
@[simp]
theorem quadPiEquiv_apply_coord (ι : Type*) (σ : K ≃+* K)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (u : ι → K) (i : ι) :
    ((quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span u).1 i,
     (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span u).2 i) =
      quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span (u i) := by
  simp [quadPiEquiv]

/-- `quadPiEquiv` sends Hamming weight on `ι → K` to symplectic weight on
`(ι → F₀) × (ι → F₀)`. -/
@[simp]
theorem symplecticWeight_quadPiEquiv [Fintype ι] [DecidableEq F₀] [DecidableEq K]
    (σ : K ≃+* K) (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a)
    (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y) (u : ι → K) :
    TauCeti.symplecticWeight (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span u) = hammingNorm u := by
  rw [TauCeti.symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1
  ext i
  simp [quadPiEquiv_apply_coord]

/-- **Hermitian–symplectic form identity**: for involutive `σ` fixing `F₀` and `σ γ ≠ γ`,
`algebraMap F₀ K (symplecticForm (quadPiEquiv u) (quadPiEquiv v)) * (σ γ - γ)` equals
`(∑ i, u i * σ (v i)) - σ (∑ i, u i * σ (v i))`. -/
theorem algebraMap_symplecticForm_quadPiEquiv [Fintype ι] (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a)
    (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (u v : ι → K) :
    algebraMap F₀ K
        (TauCeti.symplecticForm (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span u)
          (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span v)) * (σ γ - γ) =
      (∑ i, u i * σ (v i)) - σ (∑ i, u i * σ (v i)) := by
  let e := quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span
  rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct, map_sub, map_sum, map_sum,
    sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set x₁ := (e (u i)).1
  set y₁ := (e (u i)).2
  set x₂ := (e (v i)).1
  set y₂ := (e (v i)).2
  have hu : u i = algebraMap F₀ K x₁ + γ * algebraMap F₀ K y₁ := (e.symm_apply_apply (u i)).symm
  have hv : v i = algebraMap F₀ K x₂ + γ * algebraMap F₀ K y₂ := (e.symm_apply_apply (v i)).symm
  change algebraMap F₀ K (x₁ * y₂) * (σ γ - γ) - algebraMap F₀ K (y₁ * x₂) * (σ γ - γ) =
    u i * σ (v i) - σ (u i * σ (v i))
  rw [map_mul, map_mul, hu, hv]
  simp only [map_add, map_mul, hσ_fix, hσ γ]
  ring

/-- `quadPiEquiv` intertwines `σ.galoisDual C` with `TauCeti.symplecticDual`. -/
theorem map_quadPiEquiv_galoisDual [Fintype ι] (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (C : _root_.Submodule K (ι → K)) :
    ((σ.galoisDual C).restrictScalars F₀).map
        (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap =
      TauCeti.symplecticDual
        ((C.restrictScalars F₀).map (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap) := by
  let Φ := quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span
  ext w
  obtain ⟨v, rfl⟩ := Φ.surjective w
  rw [_root_.Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    _root_.Submodule.restrictScalars_mem, RingEquiv.mem_galoisDual, TauCeti.mem_symplecticDual]
  refine ⟨fun hv w' hw' ↦ ?_, fun hw u hu ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := _root_.Submodule.mem_map.mp hw'
    have hid := algebraMap_symplecticForm_quadPiEquiv σ hσ hσ_fix γ hγ_ne hγ_span u v
    rw [hv u hu, map_zero, sub_self] at hid
    exact (map_eq_zero_iff _ (algebraMap F₀ K).injective).mp
      ((mul_eq_zero.mp hid).resolve_right (sub_ne_zero.mpr hγ_ne))
  · have hid1 := algebraMap_symplecticForm_quadPiEquiv σ hσ hσ_fix γ hγ_ne hγ_span u v
    rw [hw (Φ u) (_root_.Submodule.mem_map_of_mem hu), map_zero, zero_mul] at hid1
    have hid2 := algebraMap_symplecticForm_quadPiEquiv σ hσ hσ_fix γ hγ_ne hγ_span (γ • u) v
    rw [hw (Φ (γ • u)) (_root_.Submodule.mem_map_of_mem (C.smul_mem γ hu)), map_zero, zero_mul]
      at hid2
    have hsmul : (∑ i, (γ • u) i * σ (v i)) = γ * ∑ i, u i * σ (v i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
    rw [hsmul, map_mul, ← sub_eq_zero.mp hid1.symm] at hid2
    exact (mul_eq_zero.mp (by linear_combination -hid2 : (γ - σ γ) * ∑ i, u i * σ (v i) = 0)
      ).resolve_left (sub_ne_zero.mpr hγ_ne.symm)

/-- `quadPiEquiv` maps `LinearCode.galoisHull σ C` onto `TauCeti.symplecticHull` of the image of
`C`. -/
theorem map_quadPiEquiv_galoisHull [Fintype ι] (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (C : _root_.Submodule K (ι → K)) :
    ((LinearCode.galoisHull σ C).restrictScalars F₀).map
        (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap =
      TauCeti.symplecticHull
        ((C.restrictScalars F₀).map (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap) := by
  rw [LinearCode.galoisHull_def, TauCeti.symplecticHull_def, _root_.Submodule.restrictScalars_inf,
    _root_.Submodule.map_inf _ (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).injective,
    map_quadPiEquiv_galoisDual σ hσ hσ_fix γ hγ_ne hγ_span C]

/-- The `F₀`-dimension of the `quadPiEquiv` image of `C` is `2 * Module.finrank K C`. -/
theorem finrank_map_quadPiEquiv (σ : K ≃+* K)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (C : _root_.Submodule K (ι → K)) :
    Module.finrank F₀
        ((C.restrictScalars F₀).map (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap) =
      2 * Module.finrank K C := by
  have hK : Module.finrank F₀ K = 2 := by
    rw [(quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span).finrank_eq, Module.finrank_prod,
      Module.finrank_self]
  rw [LinearEquiv.finrank_map_eq, ← hK]
  exact (Module.finrank_mul_finrank F₀ K (C.restrictScalars F₀)).symm

/-- The `F₀`-dimension of the symplectic hull of the `quadPiEquiv` image of `C` is
`2 * LinearCode.galoisHullDim σ C`. -/
theorem finrank_symplecticHull_map_quadPiEquiv [Fintype ι]
    (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (C : _root_.Submodule K (ι → K)) :
    Module.finrank F₀
        (TauCeti.symplecticHull
          ((C.restrictScalars F₀).map (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap)) =
      2 * LinearCode.galoisHullDim σ C := by
  rw [← map_quadPiEquiv_galoisHull σ hσ hσ_fix γ hγ_ne hγ_span C,
    finrank_map_quadPiEquiv σ hσ_fix γ hγ_ne hγ_span (LinearCode.galoisHull σ C),
    LinearCode.galoisHullDim_def]

/-- The symplectic minimum distance of the `quadPiEquiv` image of `C` equals the classical minimum
Hamming distance of `σ.galoisDual C`. -/
theorem hammingMinDist_symplecticDual_map_quadPiEquiv [Fintype ι] [DecidableEq F₀] [DecidableEq K]
    (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (hσ_fix : ∀ a : F₀, σ (algebraMap F₀ K a) = algebraMap F₀ K a) (γ : K) (hγ_ne : σ γ ≠ γ)
    (hγ_span : ∀ z : K, ∃ x y : F₀, z = algebraMap F₀ K x + γ * algebraMap F₀ K y)
    (C : _root_.Submodule K (ι → K)) :
    ((fun u : (ι → F₀) × (ι → F₀) ↦ fun i ↦ (u.1 i, u.2 i)) ''
        (TauCeti.symplecticDual
          ((C.restrictScalars F₀).map (quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span).toLinearMap) :
          Set ((ι → F₀) × (ι → F₀)))).hammingMinDist =
      (σ.galoisDual C : Set (ι → K)).hammingMinDist := by
  let e := quadSplitEquiv σ hσ_fix γ hγ_ne hγ_span
  let Φ := quadPiEquiv ι σ hσ_fix γ hγ_ne hγ_span
  rw [← map_quadPiEquiv_galoisDual σ hσ hσ_fix γ hγ_ne hγ_span C]
  have himg : ((fun u : (ι → F₀) × (ι → F₀) ↦ fun i ↦ (u.1 i, u.2 i)) ''
      ((((σ.galoisDual C).restrictScalars F₀).map Φ.toLinearMap :
        _root_.Submodule F₀ ((ι → F₀) × (ι → F₀))) : Set ((ι → F₀) × (ι → F₀)))) =
      (fun v : ι → K ↦ fun i ↦ e (v i)) '' (σ.galoisDual C : Set (ι → K)) := by
    ext w
    simp only [Set.mem_image, SetLike.mem_coe, _root_.Submodule.mem_map,
      _root_.Submodule.restrictScalars_mem, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨v, hv, hΦ⟩, hw⟩ ↦ ⟨v, hv, hw ▸ hΦ ▸ funext fun i ↦
        (quadPiEquiv_apply_coord _ _ _ _ _ _ v i).symm⟩,
      fun ⟨v, hv, hw⟩ ↦ ⟨Φ v, ⟨v, hv, rfl⟩, hw ▸ funext fun i ↦
        quadPiEquiv_apply_coord _ _ _ _ _ _ v i⟩⟩
  rw [himg]
  exact Set.hammingMinDist_image (fun v i ↦ e (v i)) fun x _ y _ _ ↦
    hammingDist_comp (fun _ ↦ e) (fun _ ↦ e.injective)

end QuadEquiv

end QuantumCoding

end PaperLib
