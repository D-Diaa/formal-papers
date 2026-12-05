module

public import PaperLib.NumberTheory.EpsteinZeta.Basic
public import PaperLib.NumberTheory.EpsteinZeta.RadialEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Orthogonal Lattice Symmetries and Volume-Preserving Stationarity

1. **Scalar commutant and trace-free averaging** (`ZLattice.HasScalarCommutant`,
   `ZLattice.sum_conj_eq_zero_of_hasScalarCommutant`): finite `G ≤ O(d)` (`d ≥ 1`) with scalar
   commutant `ℝ I_d` annihilates `G`-averages of trace-free matrices.
2. **Crystallographic symmetry groups**: `ZLattice.hyperoctahedralGroup d` (`B_d ≤ O(d)`, order
   `2^d d!`) on `stdUnitLattice d`, `ZLattice.hexagonalDihedralGroup` (`D_6 ≤ O(2)`, order `12`,
   `≃* DihedralGroup 6`) on `unitTriangularLattice`, and `B_3` on `fccUnitLattice` and
   `bccUnitLattice`.
3. **Volume-preserving stationarity** (`ZLattice.covolume_map_exp_smul`,
   `ZLattice.hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant`): `exp (t • A)` (`A.trace = 0`)
   preserves covolume; `C¹` radial, multivariable `Φ`, and EAM energies with dimension-`d` decay
   for `ρ` and `r * deriv ρ r` are stationary at `t = 0`.

## Main declarations

* `ZLattice.HasScalarCommutant`, `ZLattice.sum_conj_eq_zero_of_hasScalarCommutant`
* `ZLattice.signedPermMatrix`, `ZLattice.hyperoctahedralGroup`, `ZLattice.card_hyperoctahedralGroup`
* `ZLattice.hexagonalDihedralGroup`, `ZLattice.hexagonalDihedralGroupMulEquiv`,
  `ZLattice.card_hexagonalDihedralGroup`
* `ZLattice.covolume_map_exp_smul`, `ZLattice.hasDerivAt_latticeEnergy_map_exp`,
  `ZLattice.hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant`,
  `ZLattice.hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant`,
  `ZLattice.hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant`
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Module Submodule Topology
open scoped Matrix MatrixGroups Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### Orthogonal symmetry, scalar commutants, and trace-free averaging -/

section TraceFreeAveraging

/-- A subgroup `G ≤ O(d)` has *scalar commutant* if every real `d × d` matrix commuting with
all elements of `G` is a scalar multiple `c • 1` of the identity matrix. -/
def HasScalarCommutant {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℝ,
    (∀ g ∈ G, (g : Matrix (Fin d) (Fin d) ℝ) * M = M * (g : Matrix (Fin d) (Fin d) ℝ)) →
      ∃ c : ℝ, M = c • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem hasScalarCommutant_def {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    HasScalarCommutant G ↔ ∀ M : Matrix (Fin d) (Fin d) ℝ, (∀ g ∈ G,
      (g : Matrix (Fin d) (Fin d) ℝ) * M = M * (g : Matrix (Fin d) (Fin d) ℝ)) →
      ∃ c : ℝ, M = c • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

theorem hasScalarCommutant_iff_commutant_eq {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    HasScalarCommutant G ↔
      {M : Matrix (Fin d) (Fin d) ℝ |
        ∀ g ∈ G, (g : Matrix (Fin d) (Fin d) ℝ) * M = M * (g : Matrix (Fin d) (Fin d) ℝ)} =
        Set.range (fun c : ℝ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun h ↦ ?_, fun h M hM ↦ ?_⟩
  · ext M; exact ⟨fun hM ↦ let ⟨c, hc⟩ := h M hM; ⟨c, hc.symm⟩, fun ⟨c, hc⟩ g _ ↦ by
      rw [← hc]; simp⟩
  · obtain ⟨c, hc⟩ := (h ▸ hM : M ∈ Set.range (fun c : ℝ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ)))
    exact ⟨c, hc.symm⟩

private lemma orthogonalGroup_coe_inv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    ((g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (g : Matrix (Fin d) (Fin d) ℝ)⁻¹ := (Matrix.inv_eq_left_inv (by simp)).symm

private lemma orthogonalGroup_coe_transpose {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (g : Matrix (Fin d) (Fin d) ℝ)ᵀ = (g : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
  (Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' _ _).mp g.2)).symm

private lemma orthogonalGroup_coe_mul_inv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (g : Matrix (Fin d) (Fin d) ℝ) * (g : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by
  rw [← orthogonalGroup_coe_inv]; simp

private lemma orthogonalGroup_inv_mul_coe {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (g : Matrix (Fin d) (Fin d) ℝ)⁻¹ * (g : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [← orthogonalGroup_coe_inv]; simp

private lemma toLinearIsometryEquiv_apply_eq_toEuclideanLin {d : ℕ}
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv g x =
      (g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]

/-- If a finite subgroup `G ≤ O(d)` (`d ≥ 1`) has scalar commutant, then `∑ g : G, g⁻¹ * A * g`
vanishes for every trace-free matrix `A`. -/
theorem sum_conj_eq_zero_of_hasScalarCommutant {d : ℕ} (hd : 0 < d)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (hcomm : HasScalarCommutant G) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) :
    ∑ g : G, ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
        (g : Matrix.orthogonalGroup (Fin d) ℝ) = 0 := by
  set S : Matrix (Fin d) (Fin d) ℝ := ∑ g : G,
    ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
      (g : Matrix.orthogonalGroup (Fin d) ℝ)
  have hS_comm : ∀ h ∈ G, (h : Matrix (Fin d) (Fin d) ℝ) * S = S * h := fun h hh ↦ by
    let hG : G := ⟨h, hh⟩
    have hconj : ((h : Matrix (Fin d) (Fin d) ℝ))⁻¹ * S * h = S := by
      dsimp only [S]; rw [Matrix.mul_sum, Matrix.sum_mul]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight hG)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hmul : (((Equiv.mulRight hG g : G) : Matrix.orthogonalGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ) = (g : Matrix.orthogonalGroup (Fin d) ℝ) * h := rfl
      have hinv : (((Equiv.mulRight hG g : G) : Matrix.orthogonalGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ)⁻¹ = (h : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
            ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
        rw [← orthogonalGroup_coe_inv, ← orthogonalGroup_coe_inv, ← orthogonalGroup_coe_inv]
        change ((((g * hG)⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) = _
        rw [mul_inv_rev]; rfl
      rw [hinv, hmul]; simp only [Matrix.mul_assoc]
    calc (h : Matrix (Fin d) (Fin d) ℝ) * S
        = (h : Matrix (Fin d) (Fin d) ℝ) * ((h : Matrix (Fin d) (Fin d) ℝ)⁻¹ * S * h) := by
          rw [hconj]
      _ = ((h : Matrix (Fin d) (Fin d) ℝ) * (h : Matrix (Fin d) (Fin d) ℝ)⁻¹) * (S * h) := by
          simp only [Matrix.mul_assoc]
      _ = S * h := by rw [orthogonalGroup_coe_mul_inv, Matrix.one_mul]
  obtain ⟨c, hc⟩ := hcomm S hS_comm
  have htr_S : S.trace = 0 := by
    dsimp [S]; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun g _ ↦ by
      rw [Matrix.trace_mul_cycle, orthogonalGroup_coe_mul_inv, Matrix.one_mul, hA]
  have htr_c : S.trace = c * (d : ℝ) := by
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hc, (mul_eq_zero.mp (htr_c.symm.trans htr_S)).resolve_right (Nat.cast_ne_zero.mpr hd.ne'),
    zero_smul]

/-- Scaled `G`-conjugation average `(Fintype.card G : ℝ)⁻¹ • ∑ g : G, g⁻¹ * A * g` vanishes. -/
theorem inv_card_smul_sum_conj_eq_zero_of_hasScalarCommutant {d : ℕ} (hd : 0 < d)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (hcomm : HasScalarCommutant G) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) :
    (Fintype.card G : ℝ)⁻¹ •
      ∑ g : G, ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
        (g : Matrix.orthogonalGroup (Fin d) ℝ) = 0 := by
  rw [sum_conj_eq_zero_of_hasScalarCommutant hd hcomm hA, smul_zero]

/-- Reversed `G`-conjugation sum `∑ g : G, g * A * g⁻¹` vanishes under scalar commutant. -/
theorem sum_conj_symm_eq_zero_of_hasScalarCommutant {d : ℕ} (hd : 0 < d)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (hcomm : HasScalarCommutant G) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) :
    ∑ g : G, (g : Matrix (Fin d) (Fin d) ℝ) * A *
        ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 0 := by
  have hre : ∑ g : G, (g : Matrix (Fin d) (Fin d) ℝ) * A *
          ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ =
        ∑ g : G, ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
          (g : Matrix.orthogonalGroup (Fin d) ℝ) := by
    refine (Equiv.sum_comp (Equiv.inv G) _).symm.trans (Finset.sum_congr rfl fun g _ ↦ ?_)
    have h1 : (((g⁻¹ : G) : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
        ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
      rw [← orthogonalGroup_coe_inv]; rfl
    have h2 : ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹⁻¹ =
        (g : Matrix.orthogonalGroup (Fin d) ℝ) :=
      Matrix.inv_eq_left_inv (orthogonalGroup_coe_mul_inv (g.1))
    simp only [Equiv.inv_apply]; rw [h1, h2]
  rw [hre]; exact sum_conj_eq_zero_of_hasScalarCommutant hd hcomm hA

private lemma subgroup_map_toEuclideanLin_eq_self {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : ∀ g ∈ G, ∀ x ∈ L, (g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x ∈ L)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (hg : g ∈ G) :
    L.map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ hG g hg x hx) fun y hy ↦ ?_
  refine ⟨((g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y,
    hG g⁻¹ (G.inv_mem hg) y hy, ?_⟩
  change (((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.comp
    ((g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin) y) = y
  rw [← Matrix.toLpLin_mul_same, orthogonalGroup_coe_inv, orthogonalGroup_coe_mul_inv]; simp

end TraceFreeAveraging

/-! ### Hyperoctahedral group `B_d` on `ℤ^d` -/

section Hyperoctahedral

/-- The `d × d` signed permutation matrix sending `e_j` to `(ε j : ℝ) • e_{σ j}`. -/
def signedPermMatrix {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if i = σ j then ((ε j : ℤ) : ℝ) else 0

@[simp] theorem signedPermMatrix_apply {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d))
    (i j : Fin d) : signedPermMatrix ε σ i j = if i = σ j then ((ε j : ℤ) : ℝ) else 0 := rfl

@[simp] theorem signedPermMatrix_mulVec_apply {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d))
    (v : Fin d → ℝ) (i : Fin d) :
    (signedPermMatrix ε σ *ᵥ v) i = ((ε (σ⁻¹ i) : ℤ) : ℝ) * v (σ⁻¹ i) := by
  simp only [Matrix.mulVec, dotProduct, signedPermMatrix_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro j _ hj; split_ifs with h <;> [exact absurd (by rw [h]; simp) hj; rfl]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem signedPermMatrix_toEuclideanLin_apply {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (signedPermMatrix ε σ).toEuclideanLin x i =
      ((ε (σ⁻¹ i) : ℤ) : ℝ) * x (σ⁻¹ i) := signedPermMatrix_mulVec_apply ε σ x.ofLp i

/-- Every signed permutation matrix is orthogonal. -/
theorem signedPermMatrix_mem_orthogonalGroup {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)) :
    signedPermMatrix ε σ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMatrix_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; rw [Finset.sum_eq_single (σ j)]
    · simp only [↓reduceIte]; norm_cast; simp [Int.units_mul_self]
    · intro i _ hi; by_cases h : i = σ j <;> [exact absurd h hi; simp [h]]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = σ j
    · by_cases hik : i = σ k
      · exact absurd (σ.injective (hij.symm.trans hik)) hjk
      · simp [hij, hjk]
    · simp [hij]

/-- A signed permutation matrix bundled in `Matrix.orthogonalGroup (Fin d) ℝ`. -/
def signedPermOrth {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)) :
    Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨signedPermMatrix ε σ, signedPermMatrix_mem_orthogonalGroup ε σ⟩

@[simp] theorem coe_signedPermOrth {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)) :
    (signedPermOrth ε σ : Matrix (Fin d) (Fin d) ℝ) = signedPermMatrix ε σ := rfl

@[simp] theorem signedPermOrth_one {d : ℕ} :
    signedPermOrth (1 : Fin d → ℤˣ) (1 : Equiv.Perm (Fin d)) = 1 := by
  ext i j; simp [signedPermMatrix_apply, Matrix.one_apply]

@[simp] theorem signedPermOrth_mul {d : ℕ} (ε η : Fin d → ℤˣ) (σ τ : Equiv.Perm (Fin d)) :
    signedPermOrth ε σ * signedPermOrth η τ = signedPermOrth (fun k ↦ ε (τ k) * η k) (σ * τ) := by
  ext i k; change ((signedPermMatrix ε σ * signedPermMatrix η τ) i k) = _
  simp only [Matrix.mul_apply, signedPermMatrix_apply]; rw [Finset.sum_eq_single (τ k)]
  · by_cases hi : i = σ (τ k) <;> simp [hi]
  · intro j _ hj; by_cases h : j = τ k <;> [exact absurd h hj; simp [h]]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] theorem signedPermOrth_inv {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)) :
    (signedPermOrth ε σ)⁻¹ = signedPermOrth (fun i ↦ ε (σ⁻¹ i)) σ⁻¹ := by
  ext i j; rw [orthogonalGroup_coe_inv, ← orthogonalGroup_coe_transpose]
  simp only [coe_signedPermOrth, Matrix.transpose_apply, signedPermMatrix_apply]
  by_cases hij : i = σ⁻¹ j
  · subst hij; simp
  · have hji : j ≠ σ i := fun h ↦ hij (by rw [h]; exact (σ.symm_apply_apply i).symm)
    simp only [Equiv.Perm.inv_def] at hij ⊢; simp [hij, hji]

/-- The hyperoctahedral group `B_d ≤ O(d)` of all `d × d` signed permutation matrices. -/
def hyperoctahedralGroup (d : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ) where
  carrier := Set.range fun p : (Fin d → ℤˣ) × Equiv.Perm (Fin d) ↦ signedPermOrth p.1 p.2
  one_mem' := ⟨(1, 1), signedPermOrth_one⟩
  mul_mem' := by
    rintro _ _ ⟨⟨ε, σ⟩, rfl⟩ ⟨⟨η, τ⟩, rfl⟩
    exact ⟨(fun k ↦ ε (τ k) * η k, σ * τ), (signedPermOrth_mul ε η σ τ).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨ε, σ⟩, rfl⟩; exact ⟨(fun i ↦ ε (σ⁻¹ i), σ⁻¹), (signedPermOrth_inv ε σ).symm⟩

theorem mem_hyperoctahedralGroup_iff {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    g ∈ hyperoctahedralGroup d ↔
      ∃ (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d)), g = signedPermOrth ε σ :=
  ⟨fun ⟨p, h⟩ ↦ ⟨p.1, p.2, h.symm⟩, fun ⟨ε, σ, h⟩ ↦ ⟨(ε, σ), h.symm⟩⟩

@[simp] theorem signedPermOrth_mem_hyperoctahedralGroup {d : ℕ} (ε : Fin d → ℤˣ)
    (σ : Equiv.Perm (Fin d)) : signedPermOrth ε σ ∈ hyperoctahedralGroup d :=
  (mem_hyperoctahedralGroup_iff _).mpr ⟨ε, σ, rfl⟩

/-- Equivalence between `(Fin d → ℤˣ) × Equiv.Perm (Fin d)` and `hyperoctahedralGroup d`. -/
noncomputable def hyperoctahedralGroupEquiv (d : ℕ) :
    (Fin d → ℤˣ) × Equiv.Perm (Fin d) ≃ hyperoctahedralGroup d :=
  have hinj : Function.Injective
      (fun p : (Fin d → ℤˣ) × Equiv.Perm (Fin d) ↦ signedPermOrth p.1 p.2) := by
    rintro ⟨ε, σ⟩ ⟨η, τ⟩ h
    have hmat := congr_arg (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      (g : Matrix (Fin d) (Fin d) ℝ)) h
    dsimp only at hmat; rw [coe_signedPermOrth, coe_signedPermOrth] at hmat
    have hσ : σ = τ := by
      ext1 j; have hij := congr_arg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M (σ j) j) hmat
      simp only [signedPermMatrix_apply, ↓reduceIte] at hij
      by_contra hne; simp only [hne, ↓reduceIte] at hij
      rcases Int.units_eq_one_or (ε j) with h1 | h1 <;> simp [h1] at hij
    subst hσ
    have hε : ε = η := funext fun j ↦ Units.ext (Int.cast_injective (α := ℝ) <| by
      have hij := congr_arg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M (σ j) j) hmat
      simp only [signedPermMatrix_apply, ↓reduceIte] at hij; exact hij)
    subst hε; rfl
  Equiv.ofBijective
    (fun p ↦ ⟨signedPermOrth p.1 p.2, signedPermOrth_mem_hyperoctahedralGroup p.1 p.2⟩)
    ⟨fun _ _ h ↦ hinj (congr_arg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      obtain ⟨ε, σ, rfl⟩ := (mem_hyperoctahedralGroup_iff g).mp hg; exact ⟨(ε, σ), rfl⟩⟩

noncomputable instance instFintypeHyperoctahedralGroup (d : ℕ) :
    Fintype (hyperoctahedralGroup d) := Fintype.ofEquiv _ (hyperoctahedralGroupEquiv d)

/-- The hyperoctahedral group `B_d` has order `2^d * d!`. -/
theorem card_hyperoctahedralGroup (d : ℕ) :
    Fintype.card (hyperoctahedralGroup d) = 2 ^ d * Nat.factorial d := by
  rw [Fintype.card_congr (hyperoctahedralGroupEquiv d).symm, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Every element of `B_d` preserves `stdUnitLattice d`. -/
theorem map_toEuclideanLin_stdUnitLattice_of_mem_hyperoctahedralGroup {d : ℕ}
    {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ∈ hyperoctahedralGroup d) :
    (stdUnitLattice d).map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) =
      stdUnitLattice d := by
  refine subgroup_map_toEuclideanLin_eq_self (fun h hh x hx ↦ ?_) g hg
  obtain ⟨ε, σ, rfl⟩ := (mem_hyperoctahedralGroup_iff h).mp hh
  rw [mem_stdUnitLattice] at hx ⊢; intro i; obtain ⟨m, hm⟩ := hx (σ⁻¹ i)
  exact ⟨(ε (σ⁻¹ i) : ℤ) * m, by
    rw [coe_signedPermOrth, signedPermMatrix_toEuclideanLin_apply, hm, Int.cast_mul]⟩

/-- The hyperoctahedral group `B_d` has scalar commutant `ℝ I_d`. -/
theorem hasScalarCommutant_hyperoctahedralGroup (d : ℕ) :
    HasScalarCommutant (hyperoctahedralGroup d) := by
  intro M hM; rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, by ext i; exact Fin.elim0 i⟩
  have hdiag : ∀ i j : Fin d, i ≠ j → M j i = 0 := fun i j hij ↦ by
    have hji := congr_arg (fun N : Matrix (Fin d) (Fin d) ℝ ↦ N j i)
      (hM _ (signedPermOrth_mem_hyperoctahedralGroup (fun k ↦ if k = i then -1 else 1) 1))
    simp only [Matrix.mul_apply, coe_signedPermOrth, signedPermMatrix_apply,
      Equiv.Perm.one_apply] at hji
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at hji
    · simp only [↓reduceIte, hij.symm, Units.val_one, Int.cast_one, one_mul, Units.val_neg,
        Int.cast_neg, mul_neg, mul_one] at hji; linarith
    · intro k _ hk; by_cases h : k = i <;> [exact absurd h hk; simp [h]]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · intro k _ hk; by_cases h : j = k <;> [exact absurd h.symm hk; simp [h]]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  let i₀ : Fin d := ⟨0, hd⟩
  have hconst : ∀ i : Fin d, M i i = M i₀ i₀ := fun i ↦ by
    have hij := congr_arg (fun N : Matrix (Fin d) (Fin d) ℝ ↦ N i i₀)
      (hM _ (signedPermOrth_mem_hyperoctahedralGroup 1 (Equiv.swap i i₀)))
    simp only [Matrix.mul_apply, coe_signedPermOrth, signedPermMatrix_apply, Pi.one_apply,
      Units.val_one, Int.cast_one] at hij
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i] at hij
    · simp only [Equiv.swap_apply_right, ↓reduceIte, mul_one, one_mul] at hij; exact hij.symm
    · intro k _ hk; by_cases h : k = Equiv.swap i i₀ i₀
      · exact absurd (by simp [h]) hk
      · rw [Equiv.swap_apply_right] at h; simp [h]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · intro k _ hk; by_cases h : i = Equiv.swap i i₀ k
      · exact absurd (by simpa using congr_arg (Equiv.swap i i₀) h.symm) hk
      · simp [h]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  refine ⟨M i₀ i₀, ?_⟩
  ext i j; by_cases hij : i = j
  · subst hij; simp [hconst i]
  · simp [hij, hdiag j i (Ne.symm hij)]

end Hyperoctahedral

/-! ### Hexagonal dihedral group `D_6` on `A_2` -/

section HexagonalDihedral

/-- Planar counterclockwise rotation by `π / 3`. -/
noncomputable def hexRotationMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, -(Real.sqrt 3 / 2)], ![Real.sqrt 3 / 2, 1 / 2]]

/-- Planar reflection across the horizontal axis, `(x, y) ↦ (x, -y)`. -/
def reflYMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]

theorem hexRotationMatrix_def : hexRotationMatrix =
    Matrix.of ![![1 / 2, -(Real.sqrt 3 / 2)], ![Real.sqrt 3 / 2, 1 / 2]] := rfl

theorem reflYMatrix_def : reflYMatrix = Matrix.of ![![1, 0], ![0, -1]] := rfl

/-- `hexRotationMatrix` lies in `SO(2)`. -/
theorem hexRotationMatrix_mem_specialOrthogonalGroup :
    hexRotationMatrix ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, by simp [hexRotationMatrix_def], ?_⟩
  simp only [hexRotationMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- `hexRotationMatrix` lies in `O(2)`. -/
theorem hexRotationMatrix_mem_orthogonalGroup :
    hexRotationMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp hexRotationMatrix_mem_specialOrthogonalGroup).1

/-- `reflYMatrix` lies in `O(2)`. -/
theorem reflYMatrix_mem_orthogonalGroup : reflYMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  fin_cases i <;> fin_cases j <;> simp [reflYMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthogonal group element `hexRotationMatrix` in `O(2)`. -/
noncomputable def hexRotationOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨hexRotationMatrix, hexRotationMatrix_mem_orthogonalGroup⟩

/-- Orthogonal group element `reflYMatrix` in `O(2)`. -/
def reflYOrth : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨reflYMatrix, reflYMatrix_mem_orthogonalGroup⟩

@[simp] theorem coe_hexRotationOrth :
    (hexRotationOrth : Matrix (Fin 2) (Fin 2) ℝ) = hexRotationMatrix := rfl

@[simp] theorem coe_reflYOrth : (reflYOrth : Matrix (Fin 2) (Fin 2) ℝ) = reflYMatrix := rfl

/-- The hexagonal dihedral group `D_6 = ⟨R_{π/3}, J⟩ ≤ O(2)`. -/
noncomputable def hexagonalDihedralGroup : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  Subgroup.closure {hexRotationOrth, reflYOrth}

theorem hexagonalDihedralGroup_def :
    hexagonalDihedralGroup = Subgroup.closure {hexRotationOrth, reflYOrth} := rfl

@[simp] theorem hexRotationOrth_mem_hexagonalDihedralGroup :
    hexRotationOrth ∈ hexagonalDihedralGroup := Subgroup.subset_closure (by simp)

@[simp] theorem reflYOrth_mem_hexagonalDihedralGroup : reflYOrth ∈ hexagonalDihedralGroup :=
  Subgroup.subset_closure (by simp)

private lemma reflYOrth_mul_self : reflYOrth * reflYOrth = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reflYMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma reflYOrth_mul_hexRotationOrth :
    reflYOrth * hexRotationOrth = hexRotationOrth⁻¹ * reflYOrth := by
  apply Subtype.ext; ext i j
  change (reflYMatrix * hexRotationMatrix) i j =
    (((hexRotationOrth⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      reflYMatrix) i j
  rw [orthogonalGroup_coe_inv, ← orthogonalGroup_coe_transpose]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hexRotationMatrix_def, reflYMatrix_def]

private lemma hexRotationOrth_pow_two :
    (hexRotationOrth ^ 2 : Matrix.orthogonalGroup (Fin 2) ℝ).1 =
      Matrix.of ![![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)], ![Real.sqrt 3 / 2, -(1 / 2)]] := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hexRotationMatrix_def]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma hexRotationOrth_pow_three :
    hexRotationOrth ^ 3 = ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩ := by
  ext i j; rw [show hexRotationOrth ^ 3 = hexRotationOrth ^ 2 * hexRotationOrth from rfl]
  change ((hexRotationOrth ^ 2 : Matrix.orthogonalGroup (Fin 2) ℝ).1 * hexRotationMatrix) i j = _
  rw [hexRotationOrth_pow_two]; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hexRotationMatrix_def]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma hexRotationOrth_pow_add_mod (a b : ZMod 6) :
    hexRotationOrth ^ (a + b).val = hexRotationOrth ^ a.val * hexRotationOrth ^ b.val := by
  have h6 : hexRotationOrth ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, hexRotationOrth_pow_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rcases (by fin_cases a <;> fin_cases b <;> decide :
    a.val + b.val = (a + b).val ∨ a.val + b.val = (a + b).val + 6) with h | h <;> rw [← pow_add, h]
  rw [pow_add, h6, mul_one]

private lemma pow_mul_reflYOrth (k : ℕ) :
    hexRotationOrth ^ k * reflYOrth = reflYOrth * (hexRotationOrth⁻¹) ^ k := by
  have hr : ∀ m : ℕ, reflYOrth * hexRotationOrth ^ m = (hexRotationOrth⁻¹) ^ m * reflYOrth := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← mul_assoc, reflYOrth_mul_hexRotationOrth, mul_assoc, ih,
        ← mul_assoc, ← pow_succ']
  calc hexRotationOrth ^ k * reflYOrth
      = reflYOrth * (reflYOrth * hexRotationOrth ^ k * reflYOrth) := by
        simp [← mul_assoc, reflYOrth_mul_self]
    _ = reflYOrth * (hexRotationOrth⁻¹) ^ k := by rw [hr, mul_assoc, reflYOrth_mul_self, mul_one]

private lemma hexRotationOrth_inv_pow (a : ZMod 6) :
    (hexRotationOrth⁻¹) ^ a.val = hexRotationOrth ^ (-a).val := by
  have h1 : hexRotationOrth ^ a.val * hexRotationOrth ^ (-a).val = 1 := by
    rw [← hexRotationOrth_pow_add_mod, add_neg_cancel, ZMod.val_zero, pow_zero]
  rw [inv_pow]; exact eq_comm.mp (eq_inv_of_mul_eq_one_right h1)

/-- Group isomorphism `DihedralGroup 6 ≃* hexagonalDihedralGroup`. -/
noncomputable def hexagonalDihedralGroupMulEquiv : DihedralGroup 6 ≃* hexagonalDihedralGroup :=
  let φ : DihedralGroup 6 →* hexagonalDihedralGroup :=
    { toFun := fun
        | .r k => ⟨hexRotationOrth ^ k.val,
            Subgroup.pow_mem _ hexRotationOrth_mem_hexagonalDihedralGroup _⟩
        | .sr k => ⟨reflYOrth * hexRotationOrth ^ k.val, Subgroup.mul_mem _
            reflYOrth_mem_hexagonalDihedralGroup
            (Subgroup.pow_mem _ hexRotationOrth_mem_hexagonalDihedralGroup _)⟩
      map_one' := by rw [DihedralGroup.one_def]; simp
      map_mul' := fun x y ↦ Subtype.ext <| by
        rcases x with a | a <;> rcases y with b | b
        · simp [DihedralGroup.r_mul_r, hexRotationOrth_pow_add_mod]
        · simp only [DihedralGroup.r_mul_sr, Subgroup.coe_mul]; rw [← mul_assoc, pow_mul_reflYOrth,
            mul_assoc, hexRotationOrth_inv_pow, ← hexRotationOrth_pow_add_mod, sub_eq_neg_add]
        · simp only [DihedralGroup.sr_mul_r, Subgroup.coe_mul]
          rw [mul_assoc, hexRotationOrth_pow_add_mod]
        · simp only [DihedralGroup.sr_mul_sr, Subgroup.coe_mul]
          calc hexRotationOrth ^ (b - a).val
              = hexRotationOrth ^ (-a).val * hexRotationOrth ^ b.val := by
                rw [← hexRotationOrth_pow_add_mod, sub_eq_neg_add]
            _ = (reflYOrth * reflYOrth) *
                ((hexRotationOrth⁻¹) ^ a.val * hexRotationOrth ^ b.val) := by
                rw [reflYOrth_mul_self, one_mul, hexRotationOrth_inv_pow]
            _ = (reflYOrth * hexRotationOrth ^ a.val) * (reflYOrth * hexRotationOrth ^ b.val) := by
                rw [← mul_assoc (reflYOrth * hexRotationOrth ^ a.val),
                  mul_assoc reflYOrth (hexRotationOrth ^ a.val) reflYOrth, pow_mul_reflYOrth]
                simp only [mul_assoc] }
  have hsurj : Function.Surjective φ := by
    have hle : hexagonalDihedralGroup ≤ φ.range.map hexagonalDihedralGroup.subtype := by
      nth_rw 1 [hexagonalDihedralGroup_def]; rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · refine ⟨φ (.r 1), ⟨.r 1, rfl⟩, ?_⟩
        have h1 : (1 : ZMod 6).val = 1 := rfl
        change hexRotationOrth ^ _ = _; rw [h1, pow_one]
      · exact ⟨φ (.sr 0), ⟨.sr 0, rfl⟩, by simp [φ]⟩
    rintro ⟨g, hg⟩; obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hle hg; exact ⟨x, Subtype.ext hx⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx ↦ by
    rcases x with k | k
    · have e00 := congr_arg (fun g : Matrix.orthogonalGroup (Fin 2) ℝ ↦
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (congr_arg Subtype.val hx)
      dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk] at e00; have hlt : k.val < 6 := ZMod.val_lt k
      interval_cases hv : k.val
      · rw [(ZMod.val_eq_zero k).mp hv]; rfl
      · exfalso; rw [pow_one] at e00; simp [hexRotationMatrix_def] at e00
      · exfalso; rw [hexRotationOrth_pow_two] at e00; simp at e00; norm_num at e00
      · exfalso; rw [hexRotationOrth_pow_three] at e00; simp at e00; norm_num at e00
      · exfalso; rw [show hexRotationOrth ^ 4 = hexRotationOrth ^ 3 * hexRotationOrth from rfl,
          hexRotationOrth_pow_three] at e00
        simp [Matrix.mul_apply, Fin.sum_univ_two, hexRotationMatrix_def] at e00; norm_num at e00
      · exfalso; have h4 : ((hexRotationOrth ^ 5 : Matrix.orthogonalGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) = ((hexRotationOrth ^ 3 : Matrix.orthogonalGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) * (hexRotationOrth ^ 2).1 := by
          rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add]; rfl
        rw [h4, hexRotationOrth_pow_three, hexRotationOrth_pow_two] at e00
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e00
    · exfalso; have hdet := congr_arg (fun g : Matrix.orthogonalGroup (Fin 2) ℝ ↦
        (g : Matrix (Fin 2) (Fin 2) ℝ).det) (congr_arg Subtype.val hx)
      have hr : hexRotationMatrix.det = 1 :=
        (Matrix.mem_specialOrthogonalGroup_iff.mp hexRotationMatrix_mem_specialOrthogonalGroup).2
      have hj : reflYMatrix.det = -1 := by rw [Matrix.det_fin_two]; simp [reflYMatrix_def]
      change (reflYMatrix * hexRotationMatrix ^ k.val).det =
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det at hdet
      rw [Matrix.det_mul, Matrix.det_pow, hj, hr, one_pow, mul_one, Matrix.det_one] at hdet
      norm_num at hdet
  MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

@[simp] theorem hexagonalDihedralGroupMulEquiv_r (k : ZMod 6) :
    (hexagonalDihedralGroupMulEquiv (.r k) : Matrix.orthogonalGroup (Fin 2) ℝ) =
      hexRotationOrth ^ k.val := rfl

@[simp] theorem hexagonalDihedralGroupMulEquiv_sr (k : ZMod 6) :
    (hexagonalDihedralGroupMulEquiv (.sr k) : Matrix.orthogonalGroup (Fin 2) ℝ) =
      reflYOrth * hexRotationOrth ^ k.val := rfl

noncomputable instance instFintypeHexagonalDihedralGroup : Fintype hexagonalDihedralGroup :=
  Fintype.ofEquiv _ hexagonalDihedralGroupMulEquiv.toEquiv

/-- The hexagonal dihedral group `D_6` has order `12`. -/
theorem card_hexagonalDihedralGroup : Fintype.card hexagonalDihedralGroup = 12 := by
  rw [Fintype.card_congr hexagonalDihedralGroupMulEquiv.toEquiv.symm, DihedralGroup.card]

private lemma hex_generators_action :
    let y : ℝ := Real.sqrt 3 / 2
    let b₁ : EuclideanSpace ℝ (Fin 2) := !₂[(Real.sqrt y)⁻¹, 0]
    let b₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]
    hexRotationMatrix.toEuclideanLin b₁ = b₂ ∧ hexRotationMatrix.toEuclideanLin b₂ = b₂ - b₁ ∧
      reflYMatrix.toEuclideanLin b₁ = b₁ ∧ reflYMatrix.toEuclideanLin b₂ = b₁ - b₂ := by
  set y : ℝ := Real.sqrt 3 / 2
  set b₁ : EuclideanSpace ℝ (Fin 2) := !₂[(Real.sqrt y)⁻¹, 0]
  set b₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]
  have hy : 0 < y := by positivity
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hy2 : y ^ 2 = 3 / 4 := by dsimp [y]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hy_inv : y * (Real.sqrt y)⁻¹ = Real.sqrt y := by
    conv_lhs => enter [1]; rw [← Real.mul_self_sqrt hy.le]
    rw [mul_assoc, mul_inv_cancel₀ hsy, mul_one]
  have hy_sqrt : (Real.sqrt 3 / 2) * Real.sqrt y = (3 / 4) * (Real.sqrt y)⁻¹ := by
    calc (Real.sqrt 3 / 2) * Real.sqrt y = y * (y * (Real.sqrt y)⁻¹) := by nth_rw 1 [← hy_inv]
      _ = y ^ 2 * (Real.sqrt y)⁻¹ := by ring
      _ = (3 / 4) * (Real.sqrt y)⁻¹ := by rw [hy2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> dsimp [b₁, b₂]
    · suffices (Real.sqrt y)⁻¹ * 2⁻¹ = 2⁻¹ * (Real.sqrt y)⁻¹ by
        simpa [hexRotationMatrix_def] using this
      ring
    · suffices (Real.sqrt y)⁻¹ * (Real.sqrt 3 / 2) = Real.sqrt y by
        simpa [hexRotationMatrix_def] using this
      rw [mul_comm, show Real.sqrt 3 / 2 = y from rfl, hy_inv]
  · ext i; fin_cases i <;> dsimp [b₁, b₂]
    · suffices 2⁻¹ * (Real.sqrt y)⁻¹ * 2⁻¹ + -(Real.sqrt y * (Real.sqrt 3 / 2)) =
          2⁻¹ * (Real.sqrt y)⁻¹ - (Real.sqrt y)⁻¹ by simpa [hexRotationMatrix_def] using this
      rw [mul_comm (Real.sqrt y)]; linarith [hy_sqrt]
    · suffices 2⁻¹ * (Real.sqrt y)⁻¹ * (Real.sqrt 3 / 2) + Real.sqrt y * 2⁻¹ = Real.sqrt y by
        simpa [hexRotationMatrix_def] using this
      rw [mul_assoc (2⁻¹ : ℝ), mul_comm (Real.sqrt y)⁻¹, show Real.sqrt 3 / 2 = y from rfl, hy_inv]
      ring
  · ext i; fin_cases i <;> dsimp [b₁] <;> simp [reflYMatrix_def]
  · ext i; fin_cases i <;> dsimp [b₁, b₂] <;> simp [reflYMatrix_def]; ring

/-- Every element of `D_6` preserves `unitTriangularLattice` (`A_2`). -/
theorem map_toEuclideanLin_unitTriangularLattice_of_mem_hexagonalDihedralGroup
    {g : Matrix.orthogonalGroup (Fin 2) ℝ} (hg : g ∈ hexagonalDihedralGroup) :
    unitTriangularLattice.map
        ((g : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.restrictScalars ℤ) =
      unitTriangularLattice := by
  let y := Real.sqrt 3 / 2
  let b₁ : EuclideanSpace ℝ (Fin 2) := !₂[(Real.sqrt y)⁻¹, 0]
  let b₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y]
  obtain ⟨hR1, hR2, hJ1, hJ2⟩ := hex_generators_action
  have hb₁ : b₁ ∈ unitTriangularLattice := by
    rw [unitTriangularLattice_def, planarParamLattice_def]; exact Submodule.subset_span ⟨0, rfl⟩
  have hb₂ : b₂ ∈ unitTriangularLattice := by
    rw [unitTriangularLattice_def, planarParamLattice_def]; exact Submodule.subset_span ⟨1, rfl⟩
  have hspan (M : Matrix (Fin 2) (Fin 2) ℝ) (h1 : M.toEuclideanLin b₁ ∈ unitTriangularLattice)
      (h2 : M.toEuclideanLin b₂ ∈ unitTriangularLattice) :
      ∀ x ∈ unitTriangularLattice, M.toEuclideanLin x ∈ unitTriangularLattice := by
    intro x hx; rw [unitTriangularLattice_def, planarParamLattice_def] at hx
    exact Submodule.span_induction
      (fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> [exact hi ▸ h1; exact hi ▸ h2])
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun a _ w hw ↦ by rw [map_zsmul]; exact zsmul_mem hw a) hx
  have hmem_R := hspan hexRotationMatrix (hR1 ▸ hb₂) (hR2 ▸ sub_mem hb₂ hb₁)
  have hmem_J := hspan reflYMatrix (hJ1 ▸ hb₁) (hJ2 ▸ sub_mem hb₁ hb₂)
  have hmem_pow (k : ℕ) : ∀ x ∈ unitTriangularLattice,
      ((hexRotationOrth ^ k : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x ∈ unitTriangularLattice := by
    induction k with
    | zero => exact fun x hx ↦ by simpa using hx
    | succ k ih =>
      intro x hx; have hmul : ((hexRotationOrth ^ (k + 1) : Matrix.orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = ((hexRotationOrth ^ k :
          Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (hexRotationMatrix.toEuclideanLin x) := by
        change (hexRotationMatrix ^ (k + 1)).toEuclideanLin x = _
        rw [pow_succ, Matrix.toLpLin_mul_same, LinearMap.comp_apply]; rfl
      rw [hmul]; exact ih _ (hmem_R x hx)
  refine subgroup_map_toEuclideanLin_eq_self (fun h hh x hx ↦ ?_) g hg
  obtain ⟨w, hw⟩ := hexagonalDihedralGroupMulEquiv.surjective ⟨h, hh⟩
  have hw' := congr_arg (fun z : hexagonalDihedralGroup ↦
    (z : Matrix.orthogonalGroup (Fin 2) ℝ)) hw
  dsimp only at hw'; rcases w with k | k
  · rw [← hw', hexagonalDihedralGroupMulEquiv_r]; exact hmem_pow k.val x hx
  · rw [← hw', hexagonalDihedralGroupMulEquiv_sr]
    have hmul : ((reflYOrth * hexRotationOrth ^ k.val : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = reflYMatrix.toEuclideanLin
        (((hexRotationOrth ^ k.val : Matrix.orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]; rfl
    rw [hmul]; exact hmem_J _ (hmem_pow k.val x hx)

/-- The hexagonal dihedral group `D_6` has scalar commutant `ℝ I_2`. -/
theorem hasScalarCommutant_hexagonalDihedralGroup :
    HasScalarCommutant hexagonalDihedralGroup := by
  intro M hM; have hJ := hM reflYOrth reflYOrth_mem_hexagonalDihedralGroup
  have hR := hM hexRotationOrth hexRotationOrth_mem_hexagonalDihedralGroup
  have h01 : M 0 1 = 0 := by
    have h := congr_arg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hJ
    simp [Matrix.mul_apply, Fin.sum_univ_two, reflYMatrix_def] at h; linarith
  have h10 : M 1 0 = 0 := by
    have h := congr_arg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 0) hJ
    simp [Matrix.mul_apply, Fin.sum_univ_two, reflYMatrix_def] at h; linarith
  have h00_11 : M 0 0 = M 1 1 := by
    have h := congr_arg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hR
    simp only [coe_hexRotationOrth, Matrix.mul_apply, Fin.sum_univ_two, hexRotationMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Real.sqrt 3 / 2) * (M 0 0 - M 1 1) = 0 by
      linarith)).resolve_left (by positivity))
  exact ⟨M 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00_11]⟩

end HexagonalDihedral

/-! ### Cubic symmetry `B_3` on `fccUnitLattice` and `bccUnitLattice` -/

section CubicFccBcc

/-- The cubic signed permutation group `B_3` has order `48`. -/
theorem card_hyperoctahedralGroup_three : Fintype.card (hyperoctahedralGroup 3) = 48 := by
  rw [card_hyperoctahedralGroup]; norm_num

private lemma mem_fccRaw_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Submodule.span ℤ (Set.range ![!₂[(1 : ℝ), 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]]) ↔
      ∃ a b c : ℤ, x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ Even (a + b + c) := by
  constructor
  · intro hx; obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    rw [Fin.sum_univ_three]; exact ⟨f 0 + f 2, f 1 + f 2, f 0 + f 1, by simp [Int.cast_add],
      by simp [Int.cast_add], by simp [Int.cast_add], ⟨f 0 + f 1 + f 2, by ring⟩⟩
  · rintro ⟨a, b, c, hx0, hx1, hx2, ⟨k, hk⟩⟩
    have hx_eq : x = (k - b) • !₂[(1 : ℝ), 0, 1] + (k - a) • !₂[0, 1, 1] +
        (k - c) • !₂[1, 1, 0] := by
      ext i; fin_cases i <;> [simp [hx0]; simp [hx1]; simp [hx2]] <;> norm_cast <;> omega
    rw [hx_eq]
    refine add_mem (add_mem (zsmul_mem (Submodule.subset_span ?_) _)
      (zsmul_mem (Submodule.subset_span ?_) _)) (zsmul_mem (Submodule.subset_span ?_) _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Every element of `B_3` preserves `fccUnitLattice`. -/
theorem map_toEuclideanLin_fccUnitLattice_of_mem_hyperoctahedralGroup
    {g : Matrix.orthogonalGroup (Fin 3) ℝ} (hg : g ∈ hyperoctahedralGroup 3) :
    fccUnitLattice.map ((g : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.restrictScalars ℤ) =
      fccUnitLattice := by
  let fccRaw : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℤ (Set.range ![!₂[(1 : ℝ), 0, 1], !₂[0, 1, 1], !₂[1, 1, 0]])
  have hraw : ∀ h ∈ hyperoctahedralGroup 3, ∀ x ∈ fccRaw,
      (h : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x ∈ fccRaw := by
    intro h hh x hx; obtain ⟨ε, σ, rfl⟩ := (mem_hyperoctahedralGroup_iff h).mp hh
    obtain ⟨a, b, c, hx0, hx1, hx2, ⟨k, hk⟩⟩ := (mem_fccRaw_iff x).mp hx
    let coord : Fin 3 → ℤ := ![a, b, c]
    have hx_coord (j : Fin 3) : x j = coord j := by fin_cases j <;> simp [coord, hx0, hx1, hx2]
    let a' (i : Fin 3) : ℤ := (ε (σ⁻¹ i) : ℤ) * coord (σ⁻¹ i)
    have hsum_diff : (∑ i : Fin 3, a' i) - (a + b + c) =
        ∑ j : Fin 3, ((ε j : ℤ) - 1) * coord j := by
      rw [Equiv.sum_comp σ⁻¹ fun j ↦ (ε j : ℤ) * coord j,
        show a + b + c = ∑ j : Fin 3, coord j by simp [Fin.sum_univ_three, coord],
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have heven_term (j : Fin 3) : Even (((ε j : ℤ) - 1) * coord j) := by
      rcases Int.units_eq_one_or (ε j) with h1 | h1 <;>
        [simp [h1]; exact ⟨-coord j, by simp [h1]; ring⟩]
    have heven_sum : Even (a' 0 + a' 1 + a' 2) := by
      rw [← Fin.sum_univ_three]
      have hdiff : Even ((∑ i : Fin 3, a' i) - (a + b + c)) := by
        rw [hsum_diff]; simp only [Fin.sum_univ_three]
        exact ((heven_term 0).add (heven_term 1)).add (heven_term 2)
      obtain ⟨m, hm⟩ := hdiff; exact ⟨m + k, by omega⟩
    rw [mem_fccRaw_iff]; refine ⟨a' 0, a' 1, a' 2, ?_, ?_, ?_, heven_sum⟩ <;>
      simp [coe_signedPermOrth, signedPermMatrix_toEuclideanLin_apply, hx_coord, a']
  have hraw_eq := subgroup_map_toEuclideanLin_eq_self hraw g hg
  rw [fccUnitLattice_def]; set c : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  change (c • fccRaw).map ((g : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.restrictScalars ℤ) =
    c • fccRaw
  ext y; simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists,
    LinearMap.coe_restrictScalars]
  refine ⟨fun ⟨x, ⟨v, hv, hxv⟩, hxy⟩ ↦ ⟨(g : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v,
      hraw g hg v hv, by rw [← hxy, ← hxv, map_smul]⟩, fun ⟨v, hv, hvy⟩ ↦ ?_⟩
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp (hraw_eq.symm ▸ hv)
  refine ⟨c • w, ⟨w, hw, rfl⟩, ?_⟩
  change (g : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (c • w) = y
  rw [map_smul, ← hvy]; exact congr_arg (c • ·) hwv

private lemma comap_toLinearIsometryEquiv_symm_eq_map_toEuclideanLin {d : ℕ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    ZLattice.comap ℝ M
        (Matrix.UnitaryGroup.toLinearIsometryEquiv g).symm.toLinearEquiv.toLinearMap =
      M.map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) := by
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  ext y; simp only [ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Submodule.mem_map, LinearMap.coe_restrictScalars]
  refine ⟨fun hy ↦ ⟨e.symm y, hy, (toLinearIsometryEquiv_apply_eq_toEuclideanLin g _).symm.trans
      (e.apply_symm_apply y)⟩, fun ⟨x, hx, hxy⟩ ↦ by
    rwa [← (toLinearIsometryEquiv_apply_eq_toEuclideanLin g x).trans hxy, e.symm_apply_apply]⟩

/-- If an orthogonal matrix `g` preserves a lattice `L`, then `g` also preserves `dual L`. -/
theorem map_toEuclideanLin_dual_of_map_eq_self {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {g : Matrix.orthogonalGroup (Fin d) ℝ}
    (hg : L.map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L) :
    (dual L).map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = dual L := by
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  have hcomap := (comap_toLinearIsometryEquiv_symm_eq_map_toEuclideanLin L g).trans hg
  have hdual : ZLattice.comap ℝ (dual L) e.symm.toLinearEquiv.toLinearMap = dual L := by
    rw [← dual_comap, hcomap]
  exact (comap_toLinearIsometryEquiv_symm_eq_map_toEuclideanLin (dual L) g).symm.trans hdual

/-- Every element of `B_3` preserves `bccUnitLattice`. -/
theorem map_toEuclideanLin_bccUnitLattice_of_mem_hyperoctahedralGroup
    {g : Matrix.orthogonalGroup (Fin 3) ℝ} (hg : g ∈ hyperoctahedralGroup 3) :
    bccUnitLattice.map ((g : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.restrictScalars ℤ) =
      bccUnitLattice := by
  rw [← dual_fccUnitLattice]; exact map_toEuclideanLin_dual_of_map_eq_self
    (map_toEuclideanLin_fccUnitLattice_of_mem_hyperoctahedralGroup hg)

end CubicFccBcc
/-! ### Volume-preserving stationarity of symmetric lattices -/
section Stationarity

/-- For a trace-free matrix `A`, `det (exp (t • A)) = 1` for every `t : ℝ`. -/
theorem det_exp_smul_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) (t : ℝ) :
    (NormedSpace.exp (t • A)).det = 1 := by
  rw [Matrix.det_exp, Matrix.trace_smul, hA, smul_zero, NormedSpace.exp_zero]

private lemma det_exp_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (NormedSpace.exp M).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp M)).ne_zero

private lemma map_exp_eq_comap {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (M : Matrix (Fin d) (Fin d) ℝ) :
    L.map ((Matrix.toEuclideanLin (NormedSpace.exp M)).restrictScalars ℤ) =
      ZLattice.comap ℝ L
        ((NormedSpace.exp M).toEuclideanCLE (det_exp_ne_zero M)).symm.toLinearMap := by
  let e := (NormedSpace.exp M).toEuclideanCLE (det_exp_ne_zero M)
  ext y; simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, ZLattice.mem_comap,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← (Matrix.toEuclideanCLE_apply (NormedSpace.exp M)
      (det_exp_ne_zero M) x).trans hxy, e.symm_apply_apply], fun hy ↦ ⟨e.symm y, hy, ?_⟩⟩
  rw [← Matrix.toEuclideanCLE_apply (NormedSpace.exp M) (det_exp_ne_zero M)]
  exact e.apply_symm_apply y

/-- Mapping a full lattice `L` by `exp (t • A)` with `A.trace = 0` preserves `covolume L`. -/
theorem covolume_map_exp_smul {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0)
    (t : ℝ) :
    covolume (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)) =
      covolume L := by
  let e := (NormedSpace.exp (t • A)).toEuclideanCLE (det_exp_ne_zero (t • A))
  rw [map_exp_eq_comap]
  have hcov := ZLattice.covolume_comap_continuousLinearEquiv L e.symm volume
  have h1 : (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det = 1 := by
    rw [Matrix.det_toEuclideanCLE]; exact det_exp_smul_eq_one hA t
  have hdet_symm : (e.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det = 1 := by
    change e.toLinearEquiv.symm.toLinearMap.det = 1
    rw [LinearEquiv.det_coe_symm]; change (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).det⁻¹ = 1
    rw [h1, inv_one]
  change covolume (ZLattice.comap ℝ L e.symm.toLinearMap) volume = _
  rw [hcov, hdet_symm, abs_one, inv_one, one_mul]

/-- Mapping a unit-covolume lattice `L` by `exp (t • A)` with `A.trace = 0` preserves unit
covolume. -/
theorem isUnitCovolume_map_exp_smul {d : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (hL : IsUnitCovolume L) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) (t : ℝ) :
    IsUnitCovolume
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)) := by
  have : DiscreteTopology L := hL.discreteTopology; have : IsZLattice ℝ L := hL.isZLattice
  let e := (NormedSpace.exp (t • A)).toEuclideanCLE (det_exp_ne_zero (t • A))
  have hmap := map_exp_eq_comap L (t • A)
  refine ⟨by rw [hmap]; infer_instance, ?_,
    by rw [covolume_map_exp_smul L hA t, hL.covolume_eq_one]⟩
  have : DiscreteTopology (ZLattice.comap ℝ L e.symm.toLinearMap) := inferInstance
  rw [hmap]; exact IsZLattice.span_top

/-- Reindexing of `latticeEnergy ρ (exp M · L)` onto `{q : L // q ≠ 0}`. -/
theorem latticeEnergy_map_exp_eq_tsum {d : ℕ} (ρ : ℝ → ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (M : Matrix (Fin d) (Fin d) ℝ) :
    latticeEnergy ρ (L.map ((Matrix.toEuclideanLin (NormedSpace.exp M)).restrictScalars ℤ)) =
      ∑' q : {q : L // q ≠ 0},
        ρ ‖Matrix.toEuclideanLin (NormedSpace.exp M) (q : EuclideanSpace ℝ (Fin d))‖ := by
  let e := (NormedSpace.exp M).toEuclideanCLE (det_exp_ne_zero M)
  let L' := L.map ((Matrix.toEuclideanLin (NormedSpace.exp M)).restrictScalars ℤ)
  have he_apply (x : EuclideanSpace ℝ (Fin d)) :
      e x = Matrix.toEuclideanLin (NormedSpace.exp M) x := Matrix.toEuclideanCLE_apply _ _ x
  let σ : {q : L // q ≠ 0} ≃ {p : L' // p ≠ 0} :=
    { toFun := fun q ↦ ⟨⟨e q.1, Submodule.mem_map.mpr ⟨q.1, q.1.2, (he_apply q.1).symm⟩⟩,
        fun h0 ↦ q.2 (Subtype.ext (e.injective (by simpa using congr_arg Subtype.val h0)))⟩
      invFun := fun p ↦ ⟨⟨e.symm p.1, by
          obtain ⟨x, hx, hxp⟩ := Submodule.mem_map.mp p.1.2
          rwa [← (he_apply x).trans hxp, e.symm_apply_apply]⟩,
        fun h0 ↦ p.2 (Subtype.ext (e.symm.injective (by simpa using congr_arg Subtype.val h0)))⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun p ↦ by ext; simp }
  rw [latticeEnergy_def]
  refine (σ.tsum_eq (fun p ↦ ρ ‖(p.1 : EuclideanSpace ℝ (Fin d))‖)).symm.trans ?_
  congr 1; ext q; simp [σ, he_apply]

private lemma toEuclideanCLM_exp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toRingHom Matrix.continuous_toEuclideanCLM M

private lemma norm_exp_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) : ‖NormedSpace.exp S‖ ≤ Real.exp ‖S‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hnorm_sum := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) S
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum (fun n ↦ ?_) (Real.summable_pow_div_factorial ‖S‖))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]; gcongr
  cases n with
  | zero => exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k => exact norm_pow_le' S (Nat.succ_pos k)

private lemma exp_clm_apply_ne_zero_and_bounds {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (∀ t : ℝ, (NormedSpace.exp (t • T)) x ≠ 0) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, (Real.exp ‖T‖)⁻¹ * ‖x‖ ≤ ‖(NormedSpace.exp (t • T)) x‖ := by
  have hback (t : ℝ) : (NormedSpace.exp (-t • T)) ((NormedSpace.exp (t • T)) x) = x := by
    let E := EuclideanSpace ℝ (Fin d)
    have hball (s : ℝ) : s • T ∈ Metric.eball (0 : E →L[ℝ] E)
        (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← NormedSpace.exp_add_of_commute_of_mem_ball
        (((Commute.refl T).smul_left (-t)).smul_right t) (hball (-t)) (hball t),
      neg_smul, neg_add_cancel, NormedSpace.exp_zero]; rfl
  refine ⟨fun t ht0 ↦ hx (by simpa [ht0] using (hback t).symm), fun t ht ↦ ?_⟩
  have hnt : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hexp_norm : ‖NormedSpace.exp (-t • T)‖ ≤ Real.exp ‖T‖ :=
    (norm_exp_clm_le (-t • T)).trans (Real.exp_le_exp.mpr <| by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg T) (abs_le.mpr hnt))
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr <|
    calc ‖x‖ = ‖(NormedSpace.exp (-t • T)) ((NormedSpace.exp (t • T)) x)‖ := by rw [hback t]
      _ ≤ ‖NormedSpace.exp (-t • T)‖ * ‖(NormedSpace.exp (t • T)) x‖ :=
          (NormedSpace.exp (-t • T)).le_opNorm _
      _ ≤ Real.exp ‖T‖ * ‖(NormedSpace.exp (t • T)) x‖ :=
          mul_le_mul_of_nonneg_right hexp_norm (norm_nonneg _)

private lemma hasDerivAt_and_continuous_first_variation_term {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0)) (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0)) :
    (∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ ρ ‖(NormedSpace.exp (u • T)) x‖)
      ((deriv ρ ‖(NormedSpace.exp (t • T)) x‖ / ‖(NormedSpace.exp (t • T)) x‖) *
        ⟪(NormedSpace.exp (t • T)) x, T ((NormedSpace.exp (t • T)) x)⟫) t) ∧
      Continuous (fun t : ℝ ↦
        (deriv ρ ‖(NormedSpace.exp (t • T)) x‖ / ‖(NormedSpace.exp (t • T)) x‖) *
          ⟪(NormedSpace.exp (t • T)) x, T ((NormedSpace.exp (t • T)) x)⟫) := by
  have hv_pos (t : ℝ) : 0 < ‖(NormedSpace.exp (t • T)) x‖ :=
    norm_pos_iff.mpr ((exp_clm_apply_ne_zero_and_bounds T hx).1 t)
  have hv_cont : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • T)) x :=
    (Differentiable.continuous fun t ↦ (hasDerivAt_exp_smul_const' T t).differentiableAt).clm_apply
      continuous_const
  refine ⟨fun t ↦ ?_, ((hcont.comp_continuous hv_cont.norm hv_pos).div hv_cont.norm
      (fun t ↦ (hv_pos t).ne')).mul (hv_cont.inner (T.continuous.comp hv_cont))⟩
  have hv_deriv : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • T)) x)
      (T ((NormedSpace.exp (t • T)) x)) t := by
    simpa using (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t x)
  have hnorm_deriv : HasDerivAt (fun u : ℝ ↦ ‖(NormedSpace.exp (u • T)) x‖)
      (⟪(NormedSpace.exp (t • T)) x, T ((NormedSpace.exp (t • T)) x)⟫ /
        ‖(NormedSpace.exp (t • T)) x‖) t := by
    have hsqrt := hv_deriv.norm_sq.sqrt (pow_ne_zero 2 (hv_pos t).ne')
    have heq : (fun u : ℝ ↦ Real.sqrt (‖(NormedSpace.exp (u • T)) x‖ ^ 2)) =
        fun u ↦ ‖(NormedSpace.exp (u • T)) x‖ := by ext u; exact Real.sqrt_sq (norm_nonneg _)
    rw [heq] at hsqrt; convert hsqrt using 1; rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp [(hv_pos t).ne']
  exact (((hdiff.differentiableAt (Ioi_mem_nhds (hv_pos t))).hasDerivAt).comp
    t hnorm_deriv).congr_deriv (by ring)

private lemma finite_norm_lt_of_discrete {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] (R : ℝ) :
    {q : {q : L // q ≠ 0} | ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ < R}.Finite := by
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩ (L : Set _)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall L.toAddSubgroup.isClosed_of_discreteTopology
  refine (hfin.preimage fun q₁ _ q₂ _ h ↦ Subtype.ext (Subtype.ext h)).subset ?_
  intro q hq; exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hq.le, q.1.2⟩

private lemma norm_first_variation_term_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (ρ : ℝ → ℝ) {w : E} (hw : 0 < ‖w‖) :
    ‖(deriv ρ ‖w‖ / ‖w‖) * ⟪w, T w⟫‖ ≤ ‖T‖ * ‖‖w‖ * deriv ρ ‖w‖‖ := by
  have hcs : |⟪w, T w⟫| ≤ ‖w‖ * (‖T‖ * ‖w‖) :=
    (abs_real_inner_le_norm w (T w)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hw]
  calc (|deriv ρ ‖w‖| / ‖w‖) * |⟪w, T w⟫|
      ≤ (|deriv ρ ‖w‖| / ‖w‖) * (‖w‖ * (‖T‖ * ‖w‖)) := by gcongr
    _ = ‖T‖ * |‖w‖ * deriv ρ ‖w‖| := by rw [abs_mul, abs_of_pos hw]; field_simp [hw.ne']

private lemma exists_summable_bound_first_variation {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0)) (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0))
    (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    ∃ u : {q : L // q ≠ 0} → ℝ, Summable u ∧
      ∀ (q : {q : L // q ≠ 0}) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        ‖(deriv ρ ‖(NormedSpace.exp (t • T)) (q.1 : EuclideanSpace ℝ (Fin d))‖ /
          ‖(NormedSpace.exp (t • T)) (q.1 : EuclideanSpace ℝ (Fin d))‖) *
          ⟪(NormedSpace.exp (t • T)) (q.1 : EuclideanSpace ℝ (Fin d)),
            T ((NormedSpace.exp (t • T)) (q.1 : EuclideanSpace ℝ (Fin d)))⟫‖ ≤ u q := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let M : ℝ := Real.exp ‖T‖
  have hM_pos : 0 < M := Real.exp_pos _; obtain ⟨η, hη, hO⟩ := hderiv_decay
  obtain ⟨C, _, hbound⟩ := hO.exists_pos; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hbound.bound
  let R : ℝ := max R₀ 1; let v (q : {q : L // q ≠ 0}) (t : ℝ) := (NormedSpace.exp (t • T)) (q.1 : E)
  have hS_fin := finite_norm_lt_of_discrete L (M * R); let Sf := hS_fin.toFinset
  have hcore : ∀ q ∈ Sf, ∃ B ≥ (0 : ℝ), ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖(deriv ρ ‖v q t‖ / ‖v q t‖) * ⟪v q t, T (v q t)⟫‖ ≤ B := fun q _ ↦
    let ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hasDerivAt_and_continuous_first_variation_term T (fun h0 ↦ q.2 (Subtype.ext h0))
        hdiff hcont).2.continuousOn)
    ⟨max B 0, le_max_right B 0, fun t ht ↦ (hB t ht).trans (le_max_left B 0)⟩
  choose B _ hB_bound using fun q (hq : q ∈ Sf) ↦ hcore q hq
  let Ctail : ℝ := ‖T‖ * C * M ^ ((d : ℝ) + η)
  let u : {q : L // q ≠ 0} → ℝ := fun q ↦
    (if hq : q ∈ Sf then B q hq else 0) + Ctail * ‖(q.1 : E)‖ ^ (-(d : ℝ) - η)
  have hrank : -(d : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]; linarith
  refine ⟨u, (summable_of_ne_finset_zero (s := Sf) fun q hq ↦ by simp [hq]).add
    (((ZLattice.summable_norm_rpow L _ hrank).subtype _).mul_left Ctail), fun q t ht ↦ ?_⟩
  by_cases hq : q ∈ Sf
  · simp only [u, hq, ↓reduceDIte]
    exact (hB_bound q hq t ht).trans (le_add_of_nonneg_right (by dsimp [Ctail]; positivity))
  · have hq_ne : (q.1 : E) ≠ 0 := fun h0 ↦ q.2 (Subtype.ext h0)
    have hge : M * R ≤ ‖(q.1 : E)‖ := by by_contra! hlt; exact hq (hS_fin.mem_toFinset.mpr hlt)
    have hlow := (exp_clm_apply_ne_zero_and_bounds T hq_ne).2 t ht
    have hv_pos : 0 < ‖v q t‖ := norm_pos_iff.mpr ((exp_clm_apply_ne_zero_and_bounds T hq_ne).1 t)
    have hv_ge_R : R ≤ ‖v q t‖ := by
      calc R = M⁻¹ * (M * R) := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
        _ ≤ M⁻¹ * ‖(q.1 : E)‖ := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hM_pos.le)
        _ ≤ ‖v q t‖ := hlow
    have hR_bd : ‖‖v q t‖ * deriv ρ ‖v q t‖‖ ≤ C * ‖v q t‖ ^ (-(d : ℝ) - η) := by
      have hbd := hR₀ _ ((le_max_left R₀ 1).trans hv_ge_R)
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg
        (zero_le_one.trans ((le_max_right R₀ 1).trans hv_ge_R)) _)] at hbd
    have h1 : (M⁻¹ * ‖(q.1 : E)‖) ^ (-(d : ℝ) - η) = M ^ ((d : ℝ) + η) *
        ‖(q.1 : E)‖ ^ (-(d : ℝ) - η) := by rw [Real.mul_rpow (inv_nonneg.mpr hM_pos.le)
      (norm_nonneg _), Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]; congr 2; ring
    have hpow_bd := h1 ▸ Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr hM_pos) (norm_pos_iff.mpr hq_ne)) hlow (by linarith)
    simp only [u, hq, ↓reduceDIte, zero_add]
    calc ‖(deriv ρ ‖v q t‖ / ‖v q t‖) * ⟪v q t, T (v q t)⟫‖
        ≤ ‖T‖ * ‖‖v q t‖ * deriv ρ ‖v q t‖‖ := norm_first_variation_term_le T ρ hv_pos
      _ ≤ ‖T‖ * (C * ‖v q t‖ ^ (-(d : ℝ) - η)) := by gcongr
      _ ≤ ‖T‖ * (C * (M ^ ((d : ℝ) + η) * ‖(q.1 : E)‖ ^ (-(d : ℝ) - η))) := by gcongr
      _ = Ctail * ‖(q.1 : E)‖ ^ (-(d : ℝ) - η) := by dsimp [Ctail]; ring

private lemma hasDerivAt_and_continuousOn_deriv_latticeEnergy_map_exp {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0)) (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0))
    (hdecay : HasRadialDecay d ρ) (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ latticeEnergy ρ
          (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (s • A))).restrictScalars ℤ)))
        (∑' q : {q : L // q ≠ 0},
          (deriv ρ ‖(NormedSpace.exp (t • A)).toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d))‖ /
            ‖(NormedSpace.exp (t • A)).toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d))‖) *
            ⟪(NormedSpace.exp (t • A)).toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d)),
              A.toEuclideanLin
                ((NormedSpace.exp (t • A)).toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d)))⟫) t) ∧
      ContinuousOn (deriv fun s : ℝ ↦ latticeEnergy ρ
          (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (s • A))).restrictScalars ℤ)))
        (Set.Ioo (-1 : ℝ) 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
  have hv_eq (q : {q : L // q ≠ 0}) (t : ℝ) :
      (NormedSpace.exp (t • T)) (q.1 : E) = (NormedSpace.exp (t • A)).toEuclideanLin (q.1 : E) := by
    dsimp [T]; rw [← map_smul, ← toEuclideanCLM_exp, Matrix.toEuclideanCLM_apply]
  obtain ⟨u, hu_sum, hu_bound⟩ :=
    exists_summable_bound_first_variation (L := L) T hdiff hcont hderiv_decay
  have hrank : Module.finrank ℤ L ≤ d := by rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  have hg0 : Summable fun q : {q : L // q ≠ 0} ↦ ρ ‖(NormedSpace.exp ((0 : ℝ) • T)) (q.1 : E)‖ :=
    (hdecay.summable_latticeEnergy (L := L) hrank).congr fun q ↦ by simp
  have htsum_eq (s : ℝ) : latticeEnergy ρ
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (s • A))).restrictScalars ℤ)) =
        ∑' q : {q : L // q ≠ 0}, ρ ‖(NormedSpace.exp (s • T)) (q.1 : E)‖ := by
    rw [latticeEnergy_map_exp_eq_tsum]; congr 1; ext q; rw [hv_eq]
  have hderiv_Ioo : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ latticeEnergy ρ
          (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (s • A))).restrictScalars ℤ)))
        (∑' q : {q : L // q ≠ 0},
          (deriv ρ ‖(NormedSpace.exp (t • T)) (q.1 : E)‖ / ‖(NormedSpace.exp (t • T)) (q.1 : E)‖) *
            ⟪(NormedSpace.exp (t • T)) (q.1 : E), T ((NormedSpace.exp (t • T)) (q.1 : E))⟫) t :=
    fun t ht ↦ (hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun q y _ ↦ (hasDerivAt_and_continuous_first_variation_term T
        (fun h0 ↦ q.2 (Subtype.ext h0)) hdiff hcont).1 y)
      (fun q y hy ↦ hu_bound q y ⟨hy.1.le, hy.2.le⟩)
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) hg0 ht).congr_of_eventuallyEq
      (Eventually.of_forall htsum_eq)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · convert hderiv_Ioo t ht using 2; ext q; rw [hv_eq q t]; rfl
  · exact (continuousOn_tsum (fun q ↦ (hasDerivAt_and_continuous_first_variation_term T
        (fun h0 ↦ q.2 (Subtype.ext h0)) hdiff hcont).2.continuousOn) hu_sum
        (fun q t ht ↦ hu_bound q t ⟨ht.1.le, ht.2.le⟩) : ContinuousOn (fun t : ℝ ↦ _ )
        (Set.Ioo (-1 : ℝ) 1)).congr fun t ht ↦ (hderiv_Ioo t ht).deriv

/-- First variation formula at `t = 0` for radial lattice energies along `t ↦ exp (t • A) L`. -/
theorem hasDerivAt_latticeEnergy_map_exp {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0)) (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0))
    (hdecay : HasRadialDecay d ρ) (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
        (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))
      (∑' q : {q : L // q ≠ 0},
        (deriv ρ ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ / ‖(q.1 : EuclideanSpace ℝ (Fin d))‖) *
          ⟪(q.1 : EuclideanSpace ℝ (Fin d)), A.toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d))⟫)
      0 := by
  simpa using (hasDerivAt_and_continuousOn_deriv_latticeEnergy_map_exp (L := L) A hdiff hcont
    hdecay hderiv_decay).1 0 (by norm_num)

/-- `t ↦ latticeEnergy ρ (exp (t • A) L)` is `C¹` at `t = 0`. -/
theorem contDiffAt_latticeEnergy_map_exp {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0)) (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0))
    (hdecay : HasRadialDecay d ρ) (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    ContDiffAt ℝ 1 (fun t : ℝ ↦ latticeEnergy ρ
        (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ))) 0 := by
  obtain ⟨hd, hc⟩ := hasDerivAt_and_continuousOn_deriv_latticeEnergy_map_exp (L := L) A hdiff hcont
    hdecay hderiv_decay
  have hcontDiffOn : ContDiffOn ℝ 1 (fun t : ℝ ↦ latticeEnergy ρ
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))
      (Set.Ioo (-1 : ℝ) 1) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    exact ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
      hc.congr fun t ht ↦ derivWithin_of_isOpen isOpen_Ioo ht⟩
  exact hcontDiffOn.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))

private lemma summable_first_variation_term {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ → ℝ}
    (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    Summable fun q : {q : L // q ≠ 0} ↦
      (deriv ρ ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ / ‖(q.1 : EuclideanSpace ℝ (Fin d))‖) *
        ⟪(q.1 : EuclideanSpace ℝ (Fin d)), B.toEuclideanLin (q.1 : EuclideanSpace ℝ (Fin d))⟫ := by
  let E := EuclideanSpace ℝ (Fin d)
  let TB : E →L[ℝ] E := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B
  obtain ⟨η, hη, hO⟩ := hderiv_decay; obtain ⟨C, _, hbound⟩ := hO.exists_pos
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hbound.bound
  have hrank : -(d : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]; linarith
  refine Summable.of_norm_bounded_eventually (((ZLattice.summable_norm_rpow L _ hrank).subtype
    _).mul_left (‖TB‖ * C)) (Filter.eventually_cofinite.mpr <|
    ((finite_norm_lt_of_discrete L (max R₀ 1)).preimage (fun q₁ _ q₂ _ h ↦ h)).subset ?_)
  intro q hq; change ‖(q.1 : E)‖ < max R₀ 1; by_contra! hge; apply hq
  have hq_pos : 0 < ‖(q.1 : E)‖ := norm_pos_iff.mpr fun h0 ↦ q.2 (Subtype.ext h0)
  have hr_bd := hR₀ ‖(q.1 : E)‖ ((le_max_left R₀ 1).trans hge)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ((le_max_right R₀ 1).trans hge)) _)]
    at hr_bd
  calc ‖(deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) * ⟪(q.1 : E), B.toEuclideanLin (q.1 : E)⟫‖
      ≤ ‖TB‖ * ‖‖(q.1 : E)‖ * deriv ρ ‖(q.1 : E)‖‖ := norm_first_variation_term_le TB ρ hq_pos
    _ ≤ ‖TB‖ * (C * ‖(q.1 : E)‖ ^ (-(d : ℝ) - η)) := mul_le_mul_of_nonneg_left hr_bd (norm_nonneg _)
    _ = (‖TB‖ * C) * ‖(q.1 : E)‖ ^ (-(d : ℝ) - η) := by ring

/-- **Volume-preserving stationarity of symmetric lattices (single potential)**. -/
theorem hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant
    {d : ℕ} (hd : 0 < d) {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] [IsZLattice ℝ L] {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Finite G]
    (hG : ∀ g ∈ G, L.map ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L)
    (hcomm : HasScalarCommutant G) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0)
    {ρ : ℝ → ℝ} (hdiff : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hcont : ContinuousOn (deriv ρ) (Set.Ioi 0)) (hdecay : HasRadialDecay d ρ)
    (hderiv_decay : HasRadialDecay d (fun r ↦ r * deriv ρ r)) :
    HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
        (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ))) 0 0 := by
  have : Fintype G := Fintype.ofFinite G; let E := EuclideanSpace ℝ (Fin d)
  set D : ℝ := ∑' q : {q : L // q ≠ 0},
    (deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) * ⟪(q.1 : E), A.toEuclideanLin (q.1 : E)⟫
  have hD_eq (g : G) : D = ∑' q : {q : L // q ≠ 0}, (deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) *
      ⟪(q.1 : E), (((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
          (g : Matrix.orthogonalGroup (Fin d) ℝ)).toEuclideanLin (q.1 : E)⟫ := by
    let e := Matrix.UnitaryGroup.toLinearIsometryEquiv (g : Matrix.orthogonalGroup (Fin d) ℝ)
    have he_mem (x : E) : e x ∈ L ↔ x ∈ L := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ hG g.1 g.2 ▸ Submodule.mem_map.mpr ⟨x, hx,
        (toLinearIsometryEquiv_apply_eq_toEuclideanLin g.1 x).symm⟩⟩
      have hx' := (hG _ (G.inv_mem g.2)) ▸ Submodule.mem_map.mpr ⟨e x, hx, rfl⟩
      rw [LinearMap.coe_restrictScalars, toLinearIsometryEquiv_apply_eq_toEuclideanLin] at hx'
      change (((g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin)
        (((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) ∈ L
        at hx'
      rwa [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, orthogonalGroup_coe_inv,
        orthogonalGroup_inv_mul_coe, Matrix.toLpLin_one, LinearMap.id_apply] at hx'
    let σ : {q : L // q ≠ 0} ≃ {q : L // q ≠ 0} :=
      { toFun := fun q ↦ ⟨⟨e q.1, (he_mem q.1).mpr q.1.2⟩,
          fun h0 ↦ q.2 (Subtype.ext (e.injective (by simpa using congr_arg Subtype.val h0)))⟩
        invFun := fun q ↦ ⟨⟨e.symm q.1, (he_mem (e.symm q.1)).mp (by simp)⟩,
          fun h0 ↦ q.2 (Subtype.ext (e.symm.injective (by simpa using congr_arg Subtype.val h0)))⟩
        left_inv := fun q ↦ by ext; simp
        right_inv := fun q ↦ by ext; simp }
    refine (σ.tsum_eq (fun q ↦ (deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) *
      ⟪(q.1 : E), A.toEuclideanLin (q.1 : E)⟫)).symm.trans (by
      congr 1; ext q; change (deriv ρ ‖e (q.1 : E)‖ / ‖e (q.1 : E)‖) *
        ⟪e (q.1 : E), A.toEuclideanLin (e (q.1 : E))⟫ = _
      rw [e.norm_map, toLinearIsometryEquiv_apply_eq_toEuclideanLin,
        Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
        orthogonalGroup_coe_transpose])
  have hsum_D : (Fintype.card G : ℝ) * D = 0 := by
    calc (Fintype.card G : ℝ) * D = ∑ g : G, ∑' q : {q : L // q ≠ 0},
          (deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) * ⟪(q.1 : E), (((g : Matrix.orthogonalGroup
            (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
              (g : Matrix.orthogonalGroup (Fin d) ℝ)).toEuclideanLin (q.1 : E)⟫ := by
          rw [← Finset.sum_congr rfl fun g _ ↦ hD_eq g, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ = ∑' q : {q : L // q ≠ 0}, (deriv ρ ‖(q.1 : E)‖ / ‖(q.1 : E)‖) * ⟪(q.1 : E), (∑ g : G,
            ((g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A *
              (g : Matrix.orthogonalGroup (Fin d) ℝ)).toEuclideanLin (q.1 : E)⟫ := by
          rw [← Summable.tsum_finsetSum (fun g _ ↦ summable_first_variation_term _ hderiv_decay)]
          congr 1; ext q; rw [← Finset.mul_sum, map_sum, LinearMap.sum_apply, inner_sum]
      _ = 0 := by rw [sum_conj_eq_zero_of_hasScalarCommutant hd hcomm hA]; simp
  have hD0 : D = 0 := (mul_eq_zero.mp hsum_D).resolve_left
    (by exact_mod_cast (Fintype.card_pos (α := G)).ne')
  have hderiv := hasDerivAt_latticeEnergy_map_exp (L := L) A hdiff hcont hdecay hderiv_decay
  change HasDerivAt _ D 0 at hderiv; rwa [hD0] at hderiv

/-- **Volume-preserving stationarity (multivariable `Φ`)**. -/
theorem hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant {d m : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Finite G] (hG : ∀ g ∈ G, L.map ((g : Matrix
      (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L) (hcomm : HasScalarCommutant G)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ}
    (hdiff : ∀ i, DifferentiableOn ℝ (ρ i) (Set.Ioi 0)) (hcont : ∀ i, ContinuousOn (deriv (ρ i))
      (Set.Ioi 0)) (hdecay : ∀ i, HasRadialDecay d (ρ i)) (hderiv_decay : ∀ i, HasRadialDecay d
      (fun r ↦ r * deriv (ρ i) r)) {Φ : (Fin m → ℝ) → ℝ} (hΦ : DifferentiableAt ℝ Φ (fun i ↦
      latticeEnergy (ρ i) L)) : HasDerivAt (fun t : ℝ ↦ Φ (fun i ↦ latticeEnergy (ρ i)
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 := by
  have hvec := hasDerivAt_pi.mpr fun i ↦ hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant
    hd hG hcomm hA (hdiff i) (hcont i) (hdecay i) (hderiv_decay i)
  have h0 : (fun i : Fin m ↦ latticeEnergy (ρ i)
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp ((0 : ℝ) • A))).restrictScalars ℤ))) =
      fun i ↦ latticeEnergy (ρ i) L := by ext i; simp
  have hc := (h0.symm ▸ hΦ).hasFDerivAt.comp_hasDerivAt 0 hvec
  have hzero : (fun _ : Fin m ↦ (0 : ℝ)) = 0 := rfl
  rw [hzero, ContinuousLinearMap.map_zero] at hc
  simpa [Function.comp_def] using hc

/-- Open-neighborhood variant of multivariable stationarity for `Φ : U → ℝ` (`IsOpen U`). -/
theorem hasDerivAt_comp_latticeEnergy_map_exp_within_of_hasScalarCommutant {d m : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Finite G] (hG : ∀ g ∈ G, L.map ((g : Matrix
      (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L) (hcomm : HasScalarCommutant G)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ}
    (hdiff : ∀ i, DifferentiableOn ℝ (ρ i) (Set.Ioi 0)) (hcont : ∀ i, ContinuousOn (deriv (ρ i))
      (Set.Ioi 0)) (hdecay : ∀ i, HasRadialDecay d (ρ i)) (hderiv_decay : ∀ i, HasRadialDecay d
      (fun r ↦ r * deriv (ρ i) r)) {Φ : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hmem : (fun i ↦ latticeEnergy (ρ i) L) ∈ U) (hΦ : DifferentiableWithinAt ℝ Φ U (fun i ↦
      latticeEnergy (ρ i) L)) : HasDerivAt (fun t : ℝ ↦ Φ (fun i ↦ latticeEnergy (ρ i)
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 :=
  hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant hd hG hcomm hA
    hdiff hcont hdecay hderiv_decay (hΦ.differentiableAt (hU.mem_nhds hmem))

/-- **Volume-preserving stationarity for Embedded Atom Method (EAM) energies**. -/
theorem hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant {d : ℕ} (hd : 0 < d)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Finite G] (hG : ∀ g ∈ G, L.map ((g : Matrix
      (Fin d) (Fin d) ℝ).toEuclideanLin.restrictScalars ℤ) = L) (hcomm : HasScalarCommutant G)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ₁ ρ₂ : ℝ → ℝ} (hdiff₁ : DifferentiableOn ℝ
      ρ₁ (Set.Ioi 0)) (hcont₁ : ContinuousOn (deriv ρ₁) (Set.Ioi 0)) (hdecay₁ : HasRadialDecay d
      ρ₁) (hderiv_decay₁ : HasRadialDecay d (fun r ↦ r * deriv ρ₁ r)) (hdiff₂ : DifferentiableOn ℝ
      ρ₂ (Set.Ioi 0)) (hcont₂ : ContinuousOn (deriv ρ₂) (Set.Ioi 0)) (hdecay₂ : HasRadialDecay d
      ρ₂) (hderiv_decay₂ : HasRadialDecay d (fun r ↦ r * deriv ρ₂ r)) {F : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (latticeEnergy ρ₂ L)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ₁
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)) +
      F (latticeEnergy ρ₂ (L.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
        ℤ)))) 0 0 := by
  have h1 := hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant hd hG hcomm hA
    hdiff₁ hcont₁ hdecay₁ hderiv_decay₁
  have h2 := hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant hd hG hcomm hA
    hdiff₂ hcont₂ hdecay₂ hderiv_decay₂
  have hF' : DifferentiableAt ℝ F (latticeEnergy ρ₂
      (L.map ((Matrix.toEuclideanLin (NormedSpace.exp ((0 : ℝ) • A))).restrictScalars ℤ))) := by
    simpa using hF
  simpa using h1.fun_add ((hF'.hasDerivAt).comp 0 h2)

/-! ### Benchmark specializations: `ℤ^d`, `A_2`, `D_3` (FCC), and `D_3^*` (BCC) -/

/-- `stdUnitLattice d` (`d > 0`) is volume-preserving stationary for smooth radial energies. -/
theorem hasDerivAt_latticeEnergy_stdUnitLattice_map_exp {d : ℕ} (hd : 0 < d) {A : Matrix
    (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ : ℝ → ℝ} (hdρ : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hcρ : ContinuousOn (deriv ρ) (Set.Ioi 0)) (hdec : HasRadialDecay d ρ)
    (hddec : HasRadialDecay d (fun r ↦ r * deriv ρ r)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
    ((stdUnitLattice d).map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ))) 0 0 :=
  hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant hd
    (fun _ ↦ map_toEuclideanLin_stdUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup d) hA hdρ hcρ hdec hddec

/-- `unitTriangularLattice` is volume-preserving stationary for smooth radial energies. -/
theorem hasDerivAt_latticeEnergy_unitTriangularLattice_map_exp {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.trace = 0) {ρ : ℝ → ℝ} (hdρ : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hcρ : ContinuousOn (deriv ρ) (Set.Ioi 0)) (hdec : HasRadialDecay 2 ρ)
    (hddec : HasRadialDecay 2 (fun r ↦ r * deriv ρ r)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
    (unitTriangularLattice.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ))) 0 0 :=
  hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_unitTriangularLattice_of_mem_hexagonalDihedralGroup)
    hasScalarCommutant_hexagonalDihedralGroup hA hdρ hcρ hdec hddec

/-- `fccUnitLattice` is volume-preserving stationary for smooth radial energies. -/
theorem hasDerivAt_latticeEnergy_fccUnitLattice_map_exp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ : ℝ → ℝ} (hdρ : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hcρ : ContinuousOn (deriv ρ) (Set.Ioi 0)) (hdec : HasRadialDecay 3 ρ)
    (hddec : HasRadialDecay 3 (fun r ↦ r * deriv ρ r)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
    (fccUnitLattice.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ))) 0 0 :=
  hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_fccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hdρ hcρ hdec hddec

/-- `bccUnitLattice` is volume-preserving stationary for smooth radial energies. -/
theorem hasDerivAt_latticeEnergy_bccUnitLattice_map_exp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ : ℝ → ℝ} (hdρ : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hcρ : ContinuousOn (deriv ρ) (Set.Ioi 0)) (hdec : HasRadialDecay 3 ρ)
    (hddec : HasRadialDecay 3 (fun r ↦ r * deriv ρ r)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ
    (bccUnitLattice.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ))) 0 0 :=
  hasDerivAt_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_bccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hdρ hcρ hdec hddec

/-- `stdUnitLattice d` (`d > 0`) is volume-preserving stationary for multivariable `Φ`. -/
theorem hasDerivAt_comp_latticeEnergy_stdUnitLattice_map_exp {d m : ℕ} (hd : 0 < d) {A : Matrix
    (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ} (hdρ : ∀ i, DifferentiableOn ℝ
      (ρ i) (Set.Ioi 0)) (hcρ : ∀ i, ContinuousOn (deriv (ρ i)) (Set.Ioi 0)) (hdec : ∀ i,
      HasRadialDecay d (ρ i)) (hddec : ∀ i, HasRadialDecay d (fun r ↦ r * deriv (ρ i) r))
    {Φ : (Fin m → ℝ) → ℝ} (hΦ : DifferentiableAt ℝ Φ (fun i ↦ latticeEnergy (ρ i)
      (stdUnitLattice d))) : HasDerivAt (fun t : ℝ ↦ Φ (fun i ↦ latticeEnergy (ρ i)
    ((stdUnitLattice d).map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ)))) 0 0 :=
  hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant hd
    (fun _ ↦ map_toEuclideanLin_stdUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup d) hA hdρ hcρ hdec hddec hΦ

/-- `unitTriangularLattice` is volume-preserving stationary for multivariable `Φ`. -/
theorem hasDerivAt_comp_latticeEnergy_unitTriangularLattice_map_exp {m : ℕ} {A : Matrix (Fin 2)
    (Fin 2) ℝ} (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ} (hdρ : ∀ i, DifferentiableOn ℝ (ρ i)
      (Set.Ioi 0)) (hcρ : ∀ i, ContinuousOn (deriv (ρ i)) (Set.Ioi 0)) (hdec : ∀ i,
      HasRadialDecay 2 (ρ i)) (hddec : ∀ i, HasRadialDecay 2 (fun r ↦ r * deriv (ρ i) r))
    {Φ : (Fin m → ℝ) → ℝ} (hΦ : DifferentiableAt ℝ Φ (fun i ↦ latticeEnergy (ρ i)
      unitTriangularLattice)) : HasDerivAt (fun t : ℝ ↦ Φ (fun i ↦ latticeEnergy (ρ i)
    (unitTriangularLattice.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
      ℤ)))) 0 0 :=
  hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_unitTriangularLattice_of_mem_hexagonalDihedralGroup)
    hasScalarCommutant_hexagonalDihedralGroup hA hdρ hcρ hdec hddec hΦ

/-- `fccUnitLattice` is volume-preserving stationary for multivariable `Φ`. -/
theorem hasDerivAt_comp_latticeEnergy_fccUnitLattice_map_exp {m : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ} (hdρ : ∀ i, DifferentiableOn ℝ (ρ i) (Set.Ioi 0))
    (hcρ : ∀ i, ContinuousOn (deriv (ρ i)) (Set.Ioi 0)) (hdec : ∀ i, HasRadialDecay 3 (ρ i))
    (hddec : ∀ i, HasRadialDecay 3 (fun r ↦ r * deriv (ρ i) r)) {Φ : (Fin m → ℝ) → ℝ} (hΦ :
      DifferentiableAt ℝ Φ (fun i ↦ latticeEnergy (ρ i) fccUnitLattice)) : HasDerivAt (fun t : ℝ ↦
    Φ (fun i ↦ latticeEnergy (ρ i) (fccUnitLattice.map ((Matrix.toEuclideanLin
      (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 :=
  hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_fccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hdρ hcρ hdec hddec hΦ

/-- `bccUnitLattice` is volume-preserving stationary for multivariable `Φ`. -/
theorem hasDerivAt_comp_latticeEnergy_bccUnitLattice_map_exp {m : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ : Fin m → ℝ → ℝ} (hdρ : ∀ i, DifferentiableOn ℝ (ρ i) (Set.Ioi 0))
    (hcρ : ∀ i, ContinuousOn (deriv (ρ i)) (Set.Ioi 0)) (hdec : ∀ i, HasRadialDecay 3 (ρ i))
    (hddec : ∀ i, HasRadialDecay 3 (fun r ↦ r * deriv (ρ i) r)) {Φ : (Fin m → ℝ) → ℝ} (hΦ :
      DifferentiableAt ℝ Φ (fun i ↦ latticeEnergy (ρ i) bccUnitLattice)) : HasDerivAt (fun t : ℝ ↦
    Φ (fun i ↦ latticeEnergy (ρ i) (bccUnitLattice.map ((Matrix.toEuclideanLin
      (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 :=
  hasDerivAt_comp_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_bccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hdρ hcρ hdec hddec hΦ

/-- `stdUnitLattice d` (`d > 0`) is volume-preserving stationary for EAM energies. -/
theorem hasDerivAt_eam_latticeEnergy_stdUnitLattice_map_exp {d : ℕ} (hd : 0 < d) {A : Matrix
    (Fin d) (Fin d) ℝ} (hA : A.trace = 0) {ρ₁ ρ₂ : ℝ → ℝ} (hd₁ : DifferentiableOn ℝ ρ₁ (Set.Ioi 0))
    (hc₁ : ContinuousOn (deriv ρ₁) (Set.Ioi 0)) (h₁ : HasRadialDecay d ρ₁) (hd₁' : HasRadialDecay d
      (fun r ↦ r * deriv ρ₁ r)) (hd₂ : DifferentiableOn ℝ ρ₂ (Set.Ioi 0)) (hc₂ : ContinuousOn
      (deriv ρ₂) (Set.Ioi 0)) (h₂ : HasRadialDecay d ρ₂) (hd₂' : HasRadialDecay d
      (fun r ↦ r * deriv ρ₂ r)) {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (latticeEnergy ρ₂
      (stdUnitLattice d))) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ₁ ((stdUnitLattice d).map
      ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)) + F (latticeEnergy ρ₂
      ((stdUnitLattice d).map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
        ℤ)))) 0 0 :=
  hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant hd
    (fun _ ↦ map_toEuclideanLin_stdUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup d) hA hd₁ hc₁ h₁ hd₁' hd₂ hc₂ h₂ hd₂' hF

/-- `unitTriangularLattice` is volume-preserving stationary for EAM energies. -/
theorem hasDerivAt_eam_latticeEnergy_unitTriangularLattice_map_exp {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.trace = 0) {ρ₁ ρ₂ : ℝ → ℝ} (hd₁ : DifferentiableOn ℝ ρ₁ (Set.Ioi 0))
    (hc₁ : ContinuousOn (deriv ρ₁) (Set.Ioi 0)) (h₁ : HasRadialDecay 2 ρ₁) (hd₁' : HasRadialDecay 2
      (fun r ↦ r * deriv ρ₁ r)) (hd₂ : DifferentiableOn ℝ ρ₂ (Set.Ioi 0)) (hc₂ : ContinuousOn
      (deriv ρ₂) (Set.Ioi 0)) (h₂ : HasRadialDecay 2 ρ₂) (hd₂' : HasRadialDecay 2 (fun r ↦ r *
      deriv ρ₂ r)) {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (latticeEnergy ρ₂
      unitTriangularLattice)) : HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ₁ (unitTriangularLattice.map
      ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)) + F (latticeEnergy ρ₂
      (unitTriangularLattice.map ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars
        ℤ)))) 0 0 :=
  hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_unitTriangularLattice_of_mem_hexagonalDihedralGroup)
    hasScalarCommutant_hexagonalDihedralGroup hA hd₁ hc₁ h₁ hd₁' hd₂ hc₂ h₂ hd₂' hF

/-- `fccUnitLattice` is volume-preserving stationary for EAM energies. -/
theorem hasDerivAt_eam_latticeEnergy_fccUnitLattice_map_exp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ₁ ρ₂ : ℝ → ℝ} (hd₁ : DifferentiableOn ℝ ρ₁ (Set.Ioi 0))
    (hc₁ : ContinuousOn (deriv ρ₁) (Set.Ioi 0)) (h₁ : HasRadialDecay 3 ρ₁) (hd₁' : HasRadialDecay 3
      (fun r ↦ r * deriv ρ₁ r)) (hd₂ : DifferentiableOn ℝ ρ₂ (Set.Ioi 0)) (hc₂ : ContinuousOn
      (deriv ρ₂) (Set.Ioi 0)) (h₂ : HasRadialDecay 3 ρ₂) (hd₂' : HasRadialDecay 3 (fun r ↦ r *
      deriv ρ₂ r)) {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (latticeEnergy ρ₂ fccUnitLattice)) :
    HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ₁ (fccUnitLattice.map ((Matrix.toEuclideanLin
      (NormedSpace.exp (t • A))).restrictScalars ℤ)) + F (latticeEnergy ρ₂ (fccUnitLattice.map
      ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 :=
  hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_fccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hd₁ hc₁ h₁ hd₁' hd₂ hc₂ h₂ hd₂' hF

/-- `bccUnitLattice` is volume-preserving stationary for EAM energies. -/
theorem hasDerivAt_eam_latticeEnergy_bccUnitLattice_map_exp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {ρ₁ ρ₂ : ℝ → ℝ} (hd₁ : DifferentiableOn ℝ ρ₁ (Set.Ioi 0))
    (hc₁ : ContinuousOn (deriv ρ₁) (Set.Ioi 0)) (h₁ : HasRadialDecay 3 ρ₁) (hd₁' : HasRadialDecay 3
      (fun r ↦ r * deriv ρ₁ r)) (hd₂ : DifferentiableOn ℝ ρ₂ (Set.Ioi 0)) (hc₂ : ContinuousOn
      (deriv ρ₂) (Set.Ioi 0)) (h₂ : HasRadialDecay 3 ρ₂) (hd₂' : HasRadialDecay 3 (fun r ↦ r *
      deriv ρ₂ r)) {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (latticeEnergy ρ₂ bccUnitLattice)) :
    HasDerivAt (fun t : ℝ ↦ latticeEnergy ρ₁ (bccUnitLattice.map ((Matrix.toEuclideanLin
      (NormedSpace.exp (t • A))).restrictScalars ℤ)) + F (latticeEnergy ρ₂ (bccUnitLattice.map
      ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).restrictScalars ℤ)))) 0 0 :=
  hasDerivAt_eam_latticeEnergy_map_exp_of_hasScalarCommutant (by norm_num)
    (fun _ ↦ map_toEuclideanLin_bccUnitLattice_of_mem_hyperoctahedralGroup)
    (hasScalarCommutant_hyperoctahedralGroup 3) hA hd₁ hc₁ h₁ hd₁' hd₂ hc₂ h₂ hd₂' hF

/-! ### Canonical potential regularity and non-vacuity checks -/

/-- Quadratic-weighted derivative decay `r^2 * deriv ρ r` implies `r * deriv ρ r` decay. -/
theorem hasRadialDecay_mul_deriv_of_sq_mul_deriv {d : ℕ} {ρ : ℝ → ℝ}
    (h : HasRadialDecay d (fun r ↦ r ^ 2 * deriv ρ r)) :
    HasRadialDecay d (fun r ↦ r * deriv ρ r) := by
  refine h.of_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (zero_le_one.trans hr), abs_of_nonneg (sq_nonneg r)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hr two_ne_zero) (abs_nonneg _)

/-- Inverse-power potentials `r ↦ r ^ (-s)` (`s > d`) satisfy all stationarity hypotheses. -/
theorem rpow_neg_smooth_radial_deriv {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    DifferentiableOn ℝ (fun r : ℝ ↦ r ^ (-s)) (Set.Ioi 0) ∧
      ContinuousOn (deriv fun r : ℝ ↦ r ^ (-s)) (Set.Ioi 0) ∧ HasRadialDecay d
      (fun r : ℝ ↦ r ^ (-s)) ∧ HasRadialDecay d (fun r ↦ r * deriv (fun r : ℝ ↦ r ^ (-s)) r) := by
  have hderiv : ∀ r > (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ (-s)) (-s * r ^ (-s - 1)) r :=
    fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have heq : Set.EqOn (deriv fun r : ℝ ↦ r ^ (-s)) (fun r : ℝ ↦ -s * r ^ (-s - 1)) (Set.Ioi 0) :=
    fun r hr ↦ (hderiv r hr).deriv
  refine ⟨fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt,
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun r hr ↦
      Or.inl (Set.mem_Ioi.mp hr).ne')).congr heq, HasRadialDecay.rpow_neg hs,
    ((HasRadialDecay.rpow_neg hs).smul (-s)).of_isBigO (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [heq (show r ∈ Set.Ioi 0 from hr), one_mul]
  have heq' : r * (-s * r ^ (-s - 1)) = -s * r ^ (-s) := by
    calc r * (-s * r ^ (-s - 1)) = -s * (r ^ (1 : ℝ) * r ^ (-s - 1)) := by rw [Real.rpow_one]; ring
      _ = -s * r ^ (1 + (-s - 1)) := by rw [← Real.rpow_add hr]
      _ = -s * r ^ (-s) := by congr 2; ring
  rw [heq']

/-- Gaussian potentials `r ↦ exp (-δ * r ^ 2)` (`δ > 0`) satisfy all stationarity hypotheses. -/
theorem exp_neg_mul_sq_smooth_radial_deriv (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℝ (fun r : ℝ ↦ Real.exp (-δ * r ^ 2)) (Set.Ioi 0) ∧
      ContinuousOn (deriv fun r : ℝ ↦ Real.exp (-δ * r ^ 2)) (Set.Ioi 0) ∧
      HasRadialDecay d (fun r : ℝ ↦ Real.exp (-δ * r ^ 2)) ∧
      HasRadialDecay d (fun r ↦ r * deriv (fun r : ℝ ↦ Real.exp (-δ * r ^ 2)) r) := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-δ * x ^ 2))
      (Real.exp (-δ * r ^ 2) * (-2 * δ * r)) r := fun r ↦
    (by convert ((hasDerivAt_pow 2 r).const_mul (-δ)) using 1; ring :
      HasDerivAt (fun x : ℝ ↦ -δ * x ^ 2) (-2 * δ * r) r).exp
  have heq : (deriv fun r : ℝ ↦ Real.exp (-δ * r ^ 2)) =
      fun r : ℝ ↦ Real.exp (-δ * r ^ 2) * (-2 * δ * r) := funext fun r ↦ (hderiv r).deriv
  refine ⟨fun r _ ↦ (hderiv r).differentiableAt.differentiableWithinAt, heq ▸
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (continuous_const.mul continuous_id)).continuousOn,
    HasRadialDecay.exp_neg_mul_sq d hδ, ?_⟩
  rw [heq]; have htend : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.exp (-(δ / 2) * r ^ 2)) atTop (𝓝 0) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (δ / 2) (half_pos hδ)).comp
      (tendsto_pow_atTop two_ne_zero)).congr' (by filter_upwards with r; simp [mul_comm])
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  refine ((HasRadialDecay.exp_neg_mul_sq d (half_pos hδ)).smul (2 * δ)).of_isBigO
    (IsBigO.of_bound 1 ?_); filter_upwards [eventually_ge_atTop (max R 0)] with r hr
  have hbd := hR r ((le_max_left R 0).trans hr)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r)
    (Real.exp_pos _).le)] at hbd
  have hrew : r * (Real.exp (-δ * r ^ 2) * (-2 * δ * r)) =
      -(2 * δ * Real.exp (-(δ / 2) * r ^ 2) * (r ^ 2 * Real.exp (-(δ / 2) * r ^ 2))) := by
    have hexp : Real.exp (-δ * r ^ 2) = Real.exp (-(δ / 2) * r ^ 2) *
        Real.exp (-(δ / 2) * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [one_mul, hrew, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hbd.le
end Stationarity
end ZLattice
end
