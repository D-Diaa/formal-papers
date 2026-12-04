module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.Basic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SiegelReduction

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# HKZ Siegel Sets, Covering, and Lattice-Point Counting Bounds

This module develops Hermite--Korkine--Zolotareff (HKZ) Siegel reduction in
$\mathrm{SL}(d, \mathbb{R})$ and the resulting lattice-point counting estimates in Lean with
standard axioms:

1. **HKZ Siegel sets and covering**: `PaperLib.Dynamics.hkzSiegelRightSet d` and
   `PaperLib.Dynamics.hkzSiegelLeftSet d` refine `Dynamics.siegelRightSet d` and
   `Dynamics.siegelLeftSet d`
   with the HKZ Gram--Schmidt norm ratio bound $\|b_k^*\| < 2 \|b_{k+1}^*\|$, are open, and
   cover $\mathrm{SL}(d, \mathbb{R})$ under $\mathrm{SL}(d, \mathbb{Z})$ for $d \ge 1$.
2. **HKZ lattice-point counting bound**: for $g \in \mathrm{hkzSiegelRightSet}\ d$ and $R \ge 0$,
   $|(g \mathbb{Z}^d \setminus \{0\}) \cap \overline{B}(0, R)|$ is bounded by
   $C_d \sum_{m=0}^{d-1} R^{m+1} (\prod_{j=0}^m \|b_j^*\|)^{-1}$
   (`PaperLib.Dynamics.hkzSiegel_encard_sdiff_zero_le`), yielding a uniform $R^{-d}$ bound
   independent of
   $R \ge 1$ (`PaperLib.Dynamics.hkzSiegel_encard_sdiff_zero_div_rpow_le`).

## Main declarations

- `PaperLib.Dynamics.hkzSiegelRightSet`, `PaperLib.Dynamics.hkzSiegelLeftSet`,
  `PaperLib.Dynamics.isOpen_hkzSiegelRightSet`,
  `PaperLib.Dynamics.isOpen_hkzSiegelLeftSet`, `PaperLib.Dynamics.primIntVectors`,
  `PaperLib.Dynamics.exists_slInt_mul_mem_hkzSiegelLeftSet`.
- `PaperLib.Dynamics.hkzSiegelConstant`, `PaperLib.Dynamics.hkzSiegel_encard_sdiff_zero_le`,
  `PaperLib.Dynamics.hkzSiegel_encard_sdiff_zero_div_rpow_le`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### 1. HKZ Siegel sets and primitive integer vectors -/

section HkzDefs

/-- Open HKZ right-reduced Siegel set in $\mathrm{SL}(d, \mathbb{R})$, refining
`Dynamics.siegelRightSet d` with the Hermite--Korkine--Zolotareff Gram--Schmidt norm ratios
$\|b_k^*\| < 2 \|b_{k+1}^*\|$. -/
@[expose] def hkzSiegelRightSet (d : ℕ) : Set SL(d, ℝ) :=
  {g : SL(d, ℝ) | g ∈ siegelRightSet d ∧
    ∀ k : Fin d, ∀ hk : k.val + 1 < d,
      ‖gramSchmidt ℝ (matrixCols g.1) k‖ <
        2 * ‖gramSchmidt ℝ (matrixCols g.1) ⟨k.val + 1, hk⟩‖}

/-- Definitional unfolding of `PaperLib.Dynamics.hkzSiegelRightSet`. -/
theorem hkzSiegelRightSet_def (d : ℕ) :
    hkzSiegelRightSet d =
      {g : SL(d, ℝ) | g ∈ siegelRightSet d ∧
        ∀ k : Fin d, ∀ hk : k.val + 1 < d,
          ‖gramSchmidt ℝ (matrixCols g.1) k‖ <
            2 * ‖gramSchmidt ℝ (matrixCols g.1) ⟨k.val + 1, hk⟩‖} := rfl

/-- Membership characterization for `PaperLib.Dynamics.hkzSiegelRightSet`. -/
@[grind =] theorem mem_hkzSiegelRightSet_iff {d : ℕ} {g : SL(d, ℝ)} :
    g ∈ hkzSiegelRightSet d ↔ g ∈ siegelRightSet d ∧
      ∀ k : Fin d, ∀ hk : k.val + 1 < d,
        ‖gramSchmidt ℝ (matrixCols g.1) k‖ <
          2 * ‖gramSchmidt ℝ (matrixCols g.1) ⟨k.val + 1, hk⟩‖ := Iff.rfl

/-- Inclusion of `PaperLib.Dynamics.hkzSiegelRightSet d` in `Dynamics.siegelRightSet d`. -/
theorem hkzSiegelRightSet_subset_siegelRightSet (d : ℕ) :
    hkzSiegelRightSet d ⊆ siegelRightSet d := fun _ hg ↦ hg.1

/-- Open HKZ left-reduced Siegel set in $\mathrm{SL}(d, \mathbb{R})$, obtained from
`PaperLib.Dynamics.hkzSiegelRightSet` by matrix transposition. -/
@[expose] def hkzSiegelLeftSet (d : ℕ) : Set SL(d, ℝ) :=
  {g : SL(d, ℝ) | (⟨g.1ᵀ, by simp [g.2]⟩ : SL(d, ℝ)) ∈ hkzSiegelRightSet d}

/-- Definitional unfolding of `PaperLib.Dynamics.hkzSiegelLeftSet`. -/
theorem hkzSiegelLeftSet_def (d : ℕ) :
    hkzSiegelLeftSet d =
      {g : SL(d, ℝ) | (⟨g.1ᵀ, by simp [g.2]⟩ : SL(d, ℝ)) ∈ hkzSiegelRightSet d} := rfl

/-- Membership characterization for `PaperLib.Dynamics.hkzSiegelLeftSet`. -/
@[simp, grind =] theorem mem_hkzSiegelLeftSet_iff {d : ℕ} {g : SL(d, ℝ)} :
    g ∈ hkzSiegelLeftSet d ↔
      (⟨g.1ᵀ, by simp [g.2]⟩ : SL(d, ℝ)) ∈ hkzSiegelRightSet d := Iff.rfl

/-- Inclusion of `PaperLib.Dynamics.hkzSiegelLeftSet d` in `Dynamics.siegelLeftSet d`. -/
theorem hkzSiegelLeftSet_subset_siegelLeftSet (d : ℕ) :
    hkzSiegelLeftSet d ⊆ siegelLeftSet d := fun _ hg ↦ by
  rw [siegelLeftSet_def]; exact hg.1

/-- The set of primitive nonzero integer vectors $z \in \mathbb{Z}^d \setminus \{0\}$ with
$\gcd(z_0, \dots, z_{d-1}) = 1$. -/
@[expose] def primIntVectors (d : ℕ) : Set (Fin d → ℤ) :=
  {z : Fin d → ℤ | z ≠ 0 ∧ ∀ k : ℕ, 2 ≤ k → ¬ ∀ i : Fin d, (k : ℤ) ∣ z i}

/-- Definitional unfolding of `PaperLib.Dynamics.primIntVectors`. -/
theorem primIntVectors_def (d : ℕ) :
    primIntVectors d =
      {z : Fin d → ℤ | z ≠ 0 ∧ ∀ k : ℕ, 2 ≤ k → ¬ ∀ i : Fin d, (k : ℤ) ∣ z i} := rfl

/-- Membership characterization for `PaperLib.Dynamics.primIntVectors`. -/
@[grind =] theorem mem_primIntVectors_iff {d : ℕ} {z : Fin d → ℤ} :
    z ∈ primIntVectors d ↔
      z ≠ 0 ∧ ∀ k : ℕ, 2 ≤ k → ¬ ∀ i : Fin d, (k : ℤ) ∣ z i := Iff.rfl

/-- Explicit constant $C_d = 2 (2 + 2^d)^d$ appearing in the HKZ lattice-point bound. -/
@[expose] noncomputable def hkzSiegelConstant (d : ℕ) : ℝ := 2 * (2 + (2 : ℝ) ^ d) ^ d

/-- Definitional unfolding of `PaperLib.Dynamics.hkzSiegelConstant`. -/
theorem hkzSiegelConstant_def (d : ℕ) :
    hkzSiegelConstant d = 2 * (2 + (2 : ℝ) ^ d) ^ d := rfl

end HkzDefs

end PaperLib.Dynamics

end

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

section OpennessAndHKZCovering

private lemma matrixCols_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    matrixCols (A * B) j = ∑ k : Fin n, B k j • matrixCols A k := by
  ext i; simp only [matrixCols_apply_ofLp, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma linearIndependent_matrixCols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) : LinearIndependent ℝ (matrixCols A) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, matrixCols_apply_ofLp] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hA hmul) i

private lemma continuous_gramSchmidt_matrixCols {n : ℕ} (k : Fin n) :
    Continuous (fun g : SL(n, ℝ) ↦ gramSchmidt ℝ (matrixCols g.1) k) := by
  have hcol_cont : ∀ j : Fin n, Continuous (fun g : SL(n, ℝ) ↦ matrixCols g.1 j) := fun j ↦ by
    have heq : (fun g : SL(n, ℝ) ↦ matrixCols g.1 j) =
        fun g ↦ WithLp.toLp 2 (fun i ↦ g.1 i j) := by
      funext g; ext i; exact matrixCols_apply_ofLp g.1 j i
    rw [heq]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply_apply i j).comp
        (continuous_subtype_val : Continuous fun g : SL(n, ℝ) ↦ g.1))
  induction k using WellFoundedLT.induction with | ind k ih =>
  have heq : (fun g : SL(n, ℝ) ↦ gramSchmidt ℝ (matrixCols g.1) k) =
      fun g ↦ matrixCols g.1 k - ∑ j ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ (matrixCols g.1) j, matrixCols g.1 k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols g.1) j‖ ^ 2) • gramSchmidt ℝ (matrixCols g.1) j := by
    funext g; rw [gramSchmidt_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.starProjection_singleton]; rfl
  rw [heq]
  refine (hcol_cont k).sub (continuous_finsetSum _ fun j hj ↦ ?_)
  have hcj := ih j (Finset.mem_Iio.mp hj)
  have hcoeff : Continuous fun g : SL(n, ℝ) ↦
      ⟪gramSchmidt ℝ (matrixCols g.1) j, matrixCols g.1 k⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols g.1) j‖ ^ 2 :=
    (hcj.inner (hcol_cont k)).div (hcj.norm.pow 2) fun g ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (gramSchmidt_ne_zero j (linearIndependent_matrixCols (A := g.1) (by simp [g.2]))))
  exact hcoeff.smul hcj

/-- `PaperLib.Dynamics.hkzSiegelRightSet d` is open in $\mathrm{SL}(d, \mathbb{R})$. -/
theorem isOpen_hkzSiegelRightSet (d : ℕ) : IsOpen (hkzSiegelRightSet d) := by
  rw [hkzSiegelRightSet_def]
  have h2 : IsOpen {g : SL(d, ℝ) | ∀ k : Fin d, ∀ hk : k.val + 1 < d,
      ‖gramSchmidt ℝ (matrixCols g.1) k‖ <
        2 * ‖gramSchmidt ℝ (matrixCols g.1) ⟨k.val + 1, hk⟩‖} := by
    simp_rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun hk ↦ isOpen_lt ?_ ?_
    · exact (continuous_gramSchmidt_matrixCols k).norm
    · exact continuous_const.mul (continuous_gramSchmidt_matrixCols ⟨k.val + 1, hk⟩).norm
  exact (isOpen_siegelRightSet d).inter h2

/-- `PaperLib.Dynamics.hkzSiegelLeftSet d` is open in $\mathrm{SL}(d, \mathbb{R})$. -/
theorem isOpen_hkzSiegelLeftSet (d : ℕ) : IsOpen (hkzSiegelLeftSet d) := by
  rw [hkzSiegelLeftSet_def]
  let τ : SL(d, ℝ) → SL(d, ℝ) := fun g ↦ ⟨g.1ᵀ, by simp [g.2]⟩
  have hτ : Continuous τ := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply_apply j i).comp
      (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)) _
  exact (isOpen_hkzSiegelRightSet d).preimage hτ

private lemma gramSchmidt_comp_linearIsometry {ι E F : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (f : ι → E) (k : ι) :
    gramSchmidt ℝ (U ∘ f) k = U (gramSchmidt ℝ f k) := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Function.comp_apply, ih j (Finset.mem_Iio.mp hj), Submodule.starProjection_singleton,
    map_smul, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
    RCLike.ofReal_real_eq_id, id_eq]

private lemma gramSchmidt_blockUpper_zero {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0) :
    gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 ∧
      ‖gramSchmidt ℝ (matrixCols M) 0‖ = |M 0 0| := by
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 := gramSchmidt_bot ℝ (matrixCols M)
  refine ⟨hg0, ?_⟩
  rw [hg0, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have htail : ∑ i : Fin (m + 1), ‖(matrixCols M 0).ofLp i.succ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
  rw [htail, add_zero, matrixCols_apply_ofLp, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma gramSchmidt_blockUpper_succ {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) :
    ∀ k : Fin (m + 1),
      (gramSchmidt ℝ (matrixCols M) k.succ).ofLp 0 = 0 ∧
      (∀ i : Fin (m + 1),
        (gramSchmidt ℝ (matrixCols M) k.succ).ofLp i.succ =
          (gramSchmidt ℝ (matrixCols B) k).ofLp i) := by
  intro k
  induction k using WellFoundedLT.induction with | ind k ih =>
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 := gramSchmidt_bot ℝ (matrixCols M)
  have hnorm0 : ‖gramSchmidt ℝ (matrixCols M) 0‖ ^ 2 = M 0 0 ^ 2 := by
    rw [(gramSchmidt_blockUpper_zero M h0).2, sq_abs]
  have hinner0 : ∀ v : EuclideanSpace ℝ (Fin (m + 2)),
      ⟪gramSchmidt ℝ (matrixCols M) 0, v⟫_ℝ = M 0 0 * v.ofLp 0 := fun v ↦ by
    rw [hg0, PiLp.inner_apply, Fin.sum_univ_succ]
    have htail : ∑ i : Fin (m + 1), inner ℝ ((matrixCols M 0).ofLp i.succ) (v.ofLp i.succ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    rw [htail, add_zero, matrixCols_apply_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
  have hIio_eq : Finset.Iio k.succ = insert 0 ((Finset.Iio k).image Fin.succ) := by
    ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
    exact Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_lt_succ_iff]) j
  have hgs : gramSchmidt ℝ (matrixCols M) k.succ =
      matrixCols M k.succ - (M 0 k.succ / M 0 0) • matrixCols M 0 -
        ∑ j ∈ Finset.Iio k, (⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2) • gramSchmidt ℝ (matrixCols M) j.succ := by
    rw [gramSchmidt_def, hIio_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), sub_add_eq_sub_sub]
    congr 1
    · congr 1
      rw [Submodule.starProjection_singleton, hinner0, hnorm0, hg0, matrixCols_apply_ofLp,
        RCLike.ofReal_real_eq_id, id_eq]
      congr 1; field_simp [hM00]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.starProjection_singleton]; rfl
  have hinner_eq : ∀ j ∈ Finset.Iio k,
      ⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ =
        ⟪gramSchmidt ℝ (matrixCols B) j, matrixCols B k⟫_ℝ := fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, (ih j hjlt).1,
      inner_zero_left, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(ih j hjlt).2 i, matrixCols_apply_ofLp, matrixCols_apply_ofLp, hB i k]
  have hnorm_eq : ∀ j ∈ Finset.Iio k,
      ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2 = ‖gramSchmidt ℝ (matrixCols B) j‖ ^ 2 :=
    fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      (ih j hjlt).1, norm_zero, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(ih j hjlt).2 i]
  constructor
  · rw [hgs, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp]
    have hsum0 : ∑ j ∈ Finset.Iio k, (⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2) *
        (gramSchmidt ℝ (matrixCols M) j.succ).ofLp 0 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(ih j (Finset.mem_Iio.mp hj)).1, mul_zero]
    rw [hsum0, sub_zero, div_mul_cancel₀ _ hM00, sub_self]
  · intro i
    rw [hgs, gramSchmidt_def, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp, h0 i, mul_zero, sub_zero, hB i k]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Submodule.starProjection_singleton, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hinner_eq j hj, hnorm_eq j hj, (ih j (Finset.mem_Iio.mp hj)).2 i]; rfl

private lemma gramSchmidt_blockUpper_norm_succ {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) (k : Fin (m + 1)) :
    ‖gramSchmidt ℝ (matrixCols M) k.succ‖ = ‖gramSchmidt ℝ (matrixCols B) k‖ := by
  have h := gramSchmidt_blockUpper_succ M hM00 h0 B hB k
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ, h.1, norm_zero,
    zero_pow two_ne_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [h.2 i]

private lemma exists_slInt_mulVec_eq_single_zero {m : ℕ} (z : Fin (m + 2) → ℤ)
    (hz : z ∈ primIntVectors (m + 2)) :
    ∃ γ : SL(m + 2, ℤ), γ.1.mulVec (Pi.single 0 1) = z := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range z)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hd_dvd : ∀ i : Fin (m + 2), d ∣ z i := fun i ↦ by
    obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
      (Ideal.subset_span ⟨i, rfl⟩)
    exact ⟨a, by rw [ha, smul_eq_mul, mul_comm]⟩
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    apply hz.1; ext i; obtain ⟨q, hq⟩ := hd_dvd i; rw [hd0, zero_mul] at hq; exact hq
  have hd_natAbs_lt : d.natAbs < 2 := by
    by_contra hge
    refine hz.2 d.natAbs (Nat.le_of_not_lt hge) fun i ↦ ?_
    exact Int.natAbs_dvd.mpr (hd_dvd i)
  have hd_unit : IsUnit d := by
    rw [Int.isUnit_iff_natAbs_eq]
    have : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne0
    omega
  have hI_top : I = ⊤ := by
    rw [← Ideal.span_singleton_generator I]
    exact Ideal.span_singleton_eq_top.mpr hd_unit
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hI_top ▸ Submodule.mem_top : (1 : ℤ) ∈ I)
  have hzw : z ⬝ᵥ w = 1 := by
    simpa [dotProduct, mul_comm, smul_eq_mul] using hw
  let φ : (Fin (m + 2) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun u ↦ u ⬝ᵥ w
      map_add' := fun x y ↦ add_dotProduct x y w
      map_smul' := fun r x ↦ by
        change (r • x) ⬝ᵥ w = r * (x ⬝ᵥ w)
        rw [smul_dotProduct, smul_eq_mul] }
  have hφz : φ z = 1 := by simpa [φ, dotProduct_comm] using hzw
  let K := LinearMap.ker φ
  let eSplit : (Fin (m + 2) → ℤ) ≃ₗ[ℤ] ℤ × K :=
    { toFun := fun u ↦ (φ u, ⟨u - φ u • z, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφz, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p ↦ p.1 • z + p.2.1
      left_inv := fun u ↦ by dsimp only; exact add_sub_cancel (φ u • z) u
      right_inv := fun ⟨c, k⟩ ↦ by
        have hk : φ k.1 = 0 := LinearMap.mem_ker.mp k.2
        have hcz : φ (c • z) = c := by rw [map_smul, hφz, smul_eq_mul, mul_one]
        apply Prod.ext
        · change φ (c • z + k.1) = c; rw [map_add, hcz, hk, add_zero]
        · apply Subtype.ext
          change (c • z + k.1) - φ (c • z + k.1) • z = k.1
          rw [map_add, hcz, hk, add_zero, add_sub_cancel_left]
      map_add' := fun x y ↦ by
        apply Prod.ext
        · exact map_add φ x y
        · apply Subtype.ext; change (x + y) - φ (x + y) • z = (x - φ x • z) + (y - φ y • z)
          rw [map_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        apply Prod.ext
        · exact map_smul φ r x
        · apply Subtype.ext; change (r • x) - φ (r • x) • z = r • (x - φ x • z)
          rw [map_smul, smul_eq_mul, mul_smul, smul_sub] }
  have hK_fin : Module.Finite ℤ K := by
    let proj : (Fin (m + 2) → ℤ) →ₗ[ℤ] K := LinearMap.snd ℤ ℤ K ∘ₗ eSplit.toLinearMap
    have hsurj : Function.Surjective proj :=
      (LinearMap.snd_surjective (R := ℤ)).comp eSplit.surjective
    exact Module.Finite.of_surjective proj hsurj
  have hK_free : Module.Free ℤ K := Module.free_of_finite_type_torsion_free'
  have hK_rank : Module.finrank ℤ K = m + 1 := by
    have h1 := eSplit.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  let bK : Basis (Fin (m + 1)) ℤ K := (Module.Free.chooseBasis ℤ K).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ K).symm.trans hK_rank))
  let eFin : (Fin (m + 2) → ℤ) ≃ₗ[ℤ] ℤ × (Fin (m + 1) → ℤ) :=
    { toFun := fun u ↦ (u 0, Fin.tail u)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun u ↦ Fin.cons_self_tail u
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E_equiv : (Fin (m + 2) → ℤ) ≃ₗ[ℤ] (Fin (m + 2) → ℤ) :=
    (eFin.trans ((LinearEquiv.refl ℤ ℤ).prodCongr bK.equivFun.symm)).trans eSplit.symm
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
    LinearMap.toMatrix (Pi.basisFun ℤ _) (Pi.basisFun ℤ _) E_equiv.toLinearMap
  have hM_unit : IsUnit M.det := by
    let Minv := LinearMap.toMatrix (Pi.basisFun ℤ _) (Pi.basisFun ℤ _) E_equiv.symm.toLinearMap
    refine isUnit_iff_exists_inv.mpr ⟨Minv.det, ?_⟩
    rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul]
    have hcomp : (E_equiv.toLinearMap * E_equiv.symm.toLinearMap) = LinearMap.id :=
      E_equiv.comp_symm
    rw [hcomp, LinearMap.toMatrix_id, Matrix.det_one]
  have hcol0 : M.mulVec (Pi.single 0 1) = z := by
    let e0 : Fin (m + 2) → ℤ := Pi.single (0 : Fin (m + 2)) (1 : ℤ)
    have htail : Fin.tail e0 = 0 := by
      ext i; simp [e0, Fin.tail, Fin.succ_ne_zero]
    ext i
    change M.mulVec e0 i = z i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0
      (fun j _ hj ↦ by simp [e0, hj]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp only [e0, Pi.single_eq_same, mul_one, M, LinearMap.toMatrix_apply, Pi.basisFun_apply,
      Pi.basisFun_repr, LinearEquiv.coe_coe]
    have he1 : (eFin e0).1 = 1 := by change e0 0 = 1; simp [e0]
    have he2 : (eFin e0).2 = 0 := htail
    have heval : E_equiv e0 = z := by
      change eSplit.symm ((eFin e0).1, bK.equivFun.symm (eFin e0).2) = z
      rw [he1, he2, map_zero]
      change (1 : ℤ) • z + (0 : K).1 = z
      simp
    rw [heval]
  rcases Int.isUnit_iff.mp hM_unit with h1 | hm1
  · exact ⟨⟨M, h1⟩, hcol0⟩
  · let i1 : Fin (m + 2) := ⟨1, by omega⟩
    let D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
      Matrix.diagonal fun j ↦ if j = i1 then -1 else 1
    have hD_det : D.det = -1 := by
      rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
        Finset.prod_eq_one (fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj)]), mul_one]
      simp
    refine ⟨⟨M * D, by rw [Matrix.det_mul, hm1, hD_det]; norm_num⟩, ?_⟩
    have hi1_ne : i1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [i1] at this
    rw [← Matrix.mulVec_mulVec]
    have hDe0 : D.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
      ext i; simp only [D, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hi : i = 0
      · subst hi; simp [hi1_ne.symm]
      · simp [hi]
    rw [hDe0, hcol0]

private lemma exists_primitive_minkowski_gl {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ z : Fin n → ℤ, z ∈ primIntVectors n ∧
      (∀ u : Fin n → ℤ, u ≠ 0 →
        ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ≤
          ‖WithLp.toLp 2 (A.mulVec fun i ↦ (u i : ℝ))‖) ∧
      ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ^ n ≤ (Real.sqrt n) ^ n * |A.det| := by
  have _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hA
  let s : ℝ := |A.det| ^ (-(n : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hdet_pos _
  let sgn : Fin n → ℤ := fun i ↦ if i.val = 0 ∧ A.det < 0 then -1 else 1
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (sgn i : ℝ))
  have hD_det : D.det = if A.det < 0 then -1 else 1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (by simp [h0, i0]))
        simp [sgn, hne], mul_one]
    dsimp only [sgn, i0]; simp
  have hdet_AD : (A * D).det = |A.det| := by
    rw [Matrix.det_mul, hD_det]
    by_cases hneg : A.det < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hs_pow : s ^ n = |A.det|⁻¹ := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_mul hdet_pos.le,
      neg_mul, inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
  let g' : SL(n, ℝ) := ⟨s • (A * D), by
    rw [Matrix.det_smul, Fintype.card_fin, hdet_AD, hs_pow, inv_mul_cancel₀ hdet_pos.ne']⟩
  obtain ⟨v', hv'_mem, hv'_ne, hv'_eq⟩ :=
    exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g')
  have hv'_le : ‖v'‖ ≤ Real.sqrt n := hv'_eq.trans_le (cosetMinkowskiSystole_le_sqrt _)
  rw [unimodularLatticeOfCoset_mk] at hv'_mem
  obtain ⟨z', hz'⟩ := mem_unimodularLatticeOfMatrix_iff.mp hv'_mem
  let z : Fin n → ℤ := fun i ↦ sgn i * z' i
  have hsgn_sq : ∀ i : Fin n, sgn i * sgn i = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hAu_eq : ∀ w : Fin n → ℤ,
      WithLp.toLp 2 (A.mulVec fun i ↦ ((sgn i * w i : ℤ) : ℝ)) =
        s⁻¹ • WithLp.toLp 2 (g'.1.mulVec fun i ↦ (w i : ℝ)) := fun w ↦ by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, g', Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, D, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [inv_mul_cancel_left₀ hs_pos.ne']
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  have hAz : WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) = s⁻¹ • v' := by
    rw [← hz']; exact hAu_eq z'
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by
    apply hv'_ne; have h1 := hAz; rw [h0] at h1
    have hzero : (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
    rw [hzero, Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp (h1.symm.trans rfl)).resolve_left (inv_ne_zero hs_pos.ne')
  have hprim : z ∈ primIntVectors n := by
    refine ⟨hz_ne0, fun d hd hdiv ↦ ?_⟩
    let w' : Fin n → ℤ := fun i ↦ sgn i * (z i / (d : ℤ))
    have hz'_eq : ∀ i : Fin n, (d : ℤ) * w' i = z' i := fun i ↦ by
      calc (d : ℤ) * w' i = sgn i * ((d : ℤ) * (z i / (d : ℤ))) := by dsimp only [w']; ring
        _ = sgn i * z i := by rw [Int.mul_ediv_cancel' (hdiv i)]
        _ = (sgn i * sgn i) * z' i := by dsimp only [z]; ring
        _ = z' i := by rw [hsgn_sq i, one_mul]
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g'.1.mulVec fun i ↦ (w' i : ℝ))
    have hu_mem : u ∈ unimodularLatticeOfMatrix g' :=
      mem_unimodularLatticeOfMatrix_iff.mpr ⟨w', rfl⟩
    have hv'_du : v' = (d : ℝ) • u := by
      rw [← hz']; ext i
      simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hz'_eq j, Int.cast_mul, Int.cast_natCast]; ring
    have hu_ne : u ≠ 0 := fun h0 ↦ hv'_ne (by rw [hv'_du, h0, smul_zero])
    have hsys_le : ‖v'‖ ≤ ‖u‖ := by
      rw [hv'_eq, cosetMinkowskiSystole_mk]; exact minkowskiSystole_le_norm hu_mem hu_ne
    have hnorm_v : ‖v'‖ = (d : ℝ) * ‖u‖ := by
      rw [hv'_du, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d)]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hmin : ∀ u : Fin n → ℤ, u ≠ 0 →
      ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ≤
        ‖WithLp.toLp 2 (A.mulVec fun i ↦ (u i : ℝ))‖ := fun u hu0 ↦ by
    let u' : Fin n → ℤ := fun i ↦ sgn i * u i
    have hu'_eq : u = fun i ↦ sgn i * u' i := funext fun i ↦ by
      dsimp only [u']; rw [← mul_assoc, hsgn_sq i, one_mul]
    have hu_eq : WithLp.toLp 2 (A.mulVec fun i ↦ (u i : ℝ)) =
        s⁻¹ • WithLp.toLp 2 (g'.1.mulVec fun i ↦ (u' i : ℝ)) := by
      conv_lhs => rw [hu'_eq]
      exact hAu_eq u'
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu0 (by rw [hu'_eq, h0]; ext i; simp)
    have hvec_ne : WithLp.toLp 2 (g'.1.mulVec fun i ↦ (u' i : ℝ)) ≠ 0 := fun h0 ↦ by
      apply hu0
      have h1 := hu_eq; rw [h0, smul_zero] at h1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ A⁻¹.mulVec v.ofLp) h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec] at h2
      ext i; exact Int.cast_injective (α := ℝ) (by simpa using congr_fun h2 i)
    have hsys_le : ‖v'‖ ≤ ‖WithLp.toLp 2 (g'.1.mulVec fun i ↦ (u' i : ℝ))‖ := by
      rw [hv'_eq, cosetMinkowskiSystole_mk]
      exact minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨u', rfl⟩) hvec_ne
    rw [hAz, hu_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    exact mul_le_mul_of_nonneg_left hsys_le (inv_nonneg.mpr hs_pos.le)
  refine ⟨z, hprim, hmin, ?_⟩
  rw [hAz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_pow,
    inv_inv, mul_comm |A.det|]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv'_le n) hdet_pos.le

private def blockOneSLInt {m : ℕ} (γ : SL(m + 1, ℤ)) : SL(m + 2, ℤ) :=
  ⟨Matrix.of fun i j ↦ Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ γ.1 i' j') j) i, by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.succ : ℕ) *
        (Matrix.of fun a b ↦ Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
          (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.1 a' b') b) a) i.succ 0 *
        ((Matrix.of fun a b ↦ Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
          (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.1 a' b') b) a).submatrix
          i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [htail, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
    have hsub : (Matrix.of fun a b ↦ Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
        (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.1 a' b') b) a).submatrix
        (0 : Fin (m + 2)).succAbove Fin.succ = γ.1 := by ext i j; simp [Fin.succAbove_zero]
    rw [hsub, γ.2]⟩

private def rowZeroShearSLInt {n : ℕ} (m : Fin n → ℤ) : SL(n, ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else if i.val = 0 ∧ 0 < j.val then m j else 0, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ (i.val = 0 ∧ 0 < j.val) := fun ⟨_, hj⟩ ↦ by
        change j.val < i.val at hij; omega
      simp [hne, hnot]⟩

private lemma exists_slInt_hkz_full : ∀ n : ℕ, 1 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
      ∃ γ : SL(n, ℤ),
        (∀ k : Fin n,
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) k‖ ^ (n - k.val) *
            ∏ j ∈ Finset.Iio k,
              ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) j‖ ≤
            (Real.sqrt (n - k.val : ℕ)) ^ (n - k.val) * |A.det|) ∧
        (∀ j k : Fin n, j < k →
          |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) j,
            matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1) k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) j‖ ^ 2| ≤
              1 / 2) ∧
        (∀ k : Fin n, ∀ hk : k.val + 1 < n,
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) k‖ <
            2 * ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1))
              ⟨k.val + 1, hk⟩‖) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ A hA
    rcases m with _ | m
    · refine ⟨1, fun k ↦ ?_, fun j k hjk ↦ absurd hjk (by omega), fun k hk ↦ absurd hk (by omega)⟩
      have hk : k = 0 := Fin.eq_zero k; subst hk
      have hIio0 : Finset.Iio (0 : Fin 1) = ∅ := by ext x; simp
      have hgs0 : gramSchmidt ℝ (matrixCols A) 0 = matrixCols A 0 :=
        gramSchmidt_bot ℝ (matrixCols A)
      simp only [Matrix.SpecialLinearGroup.coe_one, map_one, mul_one, Fin.val_zero,
        Nat.sub_zero, hIio0, Finset.prod_empty]
      rw [hgs0, EuclideanSpace.norm_eq, Fin.sum_univ_one, matrixCols_apply_ofLp,
        Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), Matrix.det_fin_one]; simp
    · obtain ⟨z, hprim, hmin, hmink⟩ := exists_primitive_minkowski_gl (by omega) A hA
      obtain ⟨γ₁, hγ₁⟩ := exists_slInt_mulVec_eq_single_zero z hprim
      let A₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A * (Int.castRingHom ℝ).mapMatrix γ₁.1
      have hA₁_det : A₁.det = A.det := by
        dsimp only [A₁]; rw [Matrix.det_mul, ← RingHom.map_det, γ₁.2, map_one, mul_one]
      have hcol0 : matrixCols A₁ 0 = WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) := by
        ext i; simp only [matrixCols_apply_ofLp, A₁, Matrix.mul_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : γ₁.1 k 0 = z k := by
          have := congr_fun hγ₁ k; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        rw [hk]
      let v₀ : EuclideanSpace ℝ (Fin (m + 2)) := matrixCols A₁ 0
      have hv₀_ne : v₀ ≠ 0 :=
        fun h0 ↦ (linearIndependent_matrixCols (hA₁_det.symm ▸ hA)).ne_zero 0 h0
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let u₀ : EuclideanSpace ℝ (Fin (m + 2)) := ‖v₀‖⁻¹ • v₀
      have hu₀_orth : Orthonormal ℝ (({0} : Set (Fin (m + 2))).domRestrict (fun _ ↦ u₀)) := by
        rw [orthonormal_iff_ite]; intro i j
        have hij : i = j := Subtype.ext (i.2.trans j.2.symm); subst hij
        simp only [Set.domRestrict_apply, u₀, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, ↓reduceIte]
        field_simp [hv₀_pos.ne']
      obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (E := EuclideanSpace ℝ (Fin (m + 2))) (by simp) hu₀_orth
      let U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) := b.repr
      let Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.of fun i j ↦ (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)).ofLp i
      have hQ_cols : ∀ M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, ∀ j : Fin (m + 2),
          matrixCols (Q * M) j = U (matrixCols M j) := fun M j ↦ by
        have hdecomp : matrixCols M j =
            ∑ k : Fin (m + 2), M k j • EuclideanSpace.basisFun (Fin (m + 2)) ℝ k := by
          ext i; simp [matrixCols_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
            EuclideanSpace.basisFun_apply, Pi.single_apply]
        rw [hdecomp, map_sum]; ext i; rw [matrixCols_apply_ofLp, Matrix.mul_apply]
        simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Q, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hQ_orth : Qᵀ * Q = 1 := by
        ext i j; rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
        have hinner := U.inner_map_map (EuclideanSpace.basisFun (Fin (m + 2)) ℝ i)
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)
        rw [PiLp.inner_apply] at hinner
        have hlhs : ∑ k : Fin (m + 2), (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ i)).ofLp k *
            (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)).ofLp k =
            ⟪EuclideanSpace.basisFun (Fin (m + 2)) ℝ i,
              EuclideanSpace.basisFun (Fin (m + 2)) ℝ j⟫_ℝ := by
          simpa [RCLike.inner_apply, mul_comm] using hinner
        rw [hlhs, OrthonormalBasis.inner_eq_ite, eq_comm]
      have hQ_abs_det : |Q.det| = 1 := by
        have hsq : Q.det ^ 2 = 1 := calc Q.det ^ 2 = Q.det * Q.det := sq _
          _ = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
          _ = (Qᵀ * Q).det := (Matrix.det_mul _ _).symm
          _ = 1 := by rw [hQ_orth, Matrix.det_one]
        nlinarith [sq_abs Q.det, abs_nonneg Q.det]
      let M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Q * A₁
      have hUv0 : U v₀ = ‖v₀‖ • EuclideanSpace.basisFun (Fin (m + 2)) ℝ 0 := by
        have hv0_eq : v₀ = ‖v₀‖ • b 0 := by
          rw [hb0 0 rfl, smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
        conv_lhs => rw [hv0_eq, map_smul]
        refine congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ ‖v₀‖ • x) ?_
        ext i; simp [U, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self]
      have hM₁_00 : M₁ 0 0 = ‖v₀‖ := by
        simpa [M₁, v₀, hUv0, EuclideanSpace.basisFun_apply] using
          congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x.ofLp 0) (hQ_cols A₁ 0)
      have hM₁_col0 : ∀ i : Fin (m + 1), M₁ i.succ 0 = 0 := fun i ↦ by
        simpa [M₁, v₀, hUv0, EuclideanSpace.basisFun_apply] using
          congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x.ofLp i.succ) (hQ_cols A₁ 0)
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ M₁ i.succ j.succ
      have hM₁_det : M₁.det = ‖v₀‖ * B.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i.succ : ℕ) * M₁ i.succ 0 *
            (M₁.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hM₁_col0 i]
        rw [htail, add_zero, hM₁_00]; simp only [Fin.val_zero, pow_zero, one_mul]
        exact congrArg (‖v₀‖ * Matrix.det ·) (by ext i j; simp [B, Fin.succAbove_zero])
      have hB_abs_det : |B.det| = |A.det| / ‖v₀‖ := by
        have h1 : |M₁.det| = |A.det| := by
          rw [show M₁.det = Q.det * A₁.det from Matrix.det_mul Q A₁, abs_mul, hQ_abs_det,
            one_mul, hA₁_det]
        rw [hM₁_det, abs_mul, abs_of_pos hv₀_pos] at h1
        rw [eq_div_iff hv₀_pos.ne', mul_comm, h1]
      have hB_det : B.det ≠ 0 := fun h0 ↦ by
        have h := hB_abs_det; rw [h0, abs_zero] at h
        exact div_ne_zero (abs_pos.mpr hA).ne' hv₀_pos.ne' h.symm
      obtain ⟨γ', hγ'_norm, hγ'_shear, hγ'_hkz⟩ := ih (by omega) B hB_det
      let γ₂ : SL(m + 2, ℤ) := blockOneSLInt γ'
      let M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := M₁ * (Int.castRingHom ℝ).mapMatrix γ₂.1
      have hM₂_00 : M₂ 0 0 = ‖v₀‖ := by
        dsimp only [M₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ i : Fin (m + 1),
            M₁ 0 i.succ * ((Int.castRingHom ℝ).mapMatrix γ₂.1) i.succ 0 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [γ₂, blockOneSLInt]
        rw [htail, add_zero, hM₁_00]; simp [γ₂, blockOneSLInt]
      have hM₂_col0 : ∀ i : Fin (m + 1), M₂ i.succ 0 = 0 := fun i ↦ by
        dsimp only [M₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ k : Fin (m + 1),
            M₁ i.succ k.succ * ((Int.castRingHom ℝ).mapMatrix γ₂.1) k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [γ₂, blockOneSLInt]
        rw [htail, add_zero, hM₁_col0 i, zero_mul]
      let sVec : Fin (m + 2) → ℤ := fun k ↦
        if k = 0 then 0 else -round (M₂ 0 k / M₂ 0 0)
      let T : SL(m + 2, ℤ) := rowZeroShearSLInt sVec
      let TR : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := (Int.castRingHom ℝ).mapMatrix T.1
      let M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := M₂ * TR
      have hM₃_col0 : matrixCols M₃ 0 = matrixCols M₂ 0 := by
        ext i; simp only [matrixCols_apply_ofLp, M₃, Matrix.mul_apply]
        rw [Finset.sum_eq_single 0]
        · have hTR00 : TR 0 0 = 1 := by
            simp [TR, T, rowZeroShearSLInt, RingHom.mapMatrix_apply]
          rw [hTR00, mul_one]
        · intro k _ hk0
          have hTRk0 : TR k 0 = 0 := by
            dsimp only [TR, T, rowZeroShearSLInt]
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
            split_ifs with h1 h2
            · exact absurd h1 hk0
            · exact absurd h2.2 (by simp)
            · simp
          rw [hTRk0, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hM₃_succ : ∀ j : Fin (m + 1),
          matrixCols M₃ j.succ = matrixCols M₂ j.succ + (sVec j.succ : ℝ) • matrixCols M₂ 0 :=
        fun j ↦ by
        rw [matrixCols_mul]
        have hsum : ∑ k : Fin (m + 2), TR k j.succ • matrixCols M₂ k =
            TR j.succ j.succ • matrixCols M₂ j.succ + TR 0 j.succ • matrixCols M₂ 0 := by
          rw [Finset.sum_eq_add j.succ 0 (Fin.succ_ne_zero j)]
          · intro k _ ⟨hkj, hk0⟩
            have hTR0 : TR k j.succ = 0 := by
              dsimp only [TR, T, rowZeroShearSLInt]
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
              split_ifs with h1 h2
              · exact absurd h1 hkj
              · exact absurd (Fin.ext h2.1) hk0
              · simp
            rw [hTR0, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdiag : TR j.succ j.succ = 1 := by
          simp [TR, T, rowZeroShearSLInt, RingHom.mapMatrix_apply]
        have h0j : TR 0 j.succ = (sVec j.succ : ℝ) := by
          dsimp only [TR, T, rowZeroShearSLInt]
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
            Int.coe_castRingHom]
          split_ifs with h1 h2
          · exact absurd h1 (Fin.succ_ne_zero j).symm
          · rfl
          · exact absurd ⟨rfl, Fin.succ_pos j⟩ h2
        rw [hsum, hdiag, one_smul, h0j]
      have hM₃_00 : M₃ 0 0 = ‖v₀‖ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp 0) hM₃_col0
        simpa [matrixCols_apply_ofLp, hM₂_00] using this
      have hM₃_subcol0 : ∀ i : Fin (m + 1), M₃ i.succ 0 = 0 := fun i ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp i.succ) hM₃_col0
        simpa [matrixCols_apply_ofLp, hM₂_col0 i] using this
      have hM₃_block : ∀ i j : Fin (m + 1),
          (B * (Int.castRingHom ℝ).mapMatrix γ'.1) i j = M₃ i.succ j.succ := fun i j ↦ by
        have h1 : M₃ i.succ j.succ = M₂ i.succ j.succ := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp i.succ) (hM₃_succ j)
          simpa [matrixCols_apply_ofLp, hM₂_col0 i] using this
        rw [h1]; dsimp only [M₂]; symm
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hM₁_col0 i, zero_mul, zero_add, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [B, γ₂, blockOneSLInt]
      let γ : SL(m + 2, ℤ) := γ₁ * γ₂ * T
      let H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A * (Int.castRingHom ℝ).mapMatrix γ.1
      have hM₃_eq : M₃ = Q * H := by
        dsimp only [M₃, M₂, M₁, A₁, H, TR, γ]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          map_mul, map_mul]
        simp only [Matrix.mul_assoc]
      have hU_cols : matrixCols M₃ = U ∘ matrixCols H :=
        funext fun j ↦ by rw [hM₃_eq, hQ_cols]; rfl
      have hU_gs : ∀ k : Fin (m + 2), gramSchmidt ℝ (matrixCols M₃) k =
          U (gramSchmidt ℝ (matrixCols H) k) := fun k ↦ by
        rw [hU_cols, gramSchmidt_comp_linearIsometry]
      have hnorm_Q : ∀ k : Fin (m + 2),
          ‖gramSchmidt ℝ (matrixCols H) k‖ = ‖gramSchmidt ℝ (matrixCols M₃) k‖ := fun k ↦ by
        rw [hU_gs k, LinearIsometryEquiv.norm_map]
      have hgs_succ : ∀ j : Fin (m + 1),
          ‖gramSchmidt ℝ (matrixCols M₃) j.succ‖ =
            ‖gramSchmidt ℝ (matrixCols (B * (Int.castRingHom ℝ).mapMatrix γ'.1)) j‖ :=
        gramSchmidt_blockUpper_norm_succ M₃ (hM₃_00.symm ▸ hv₀_pos.ne') hM₃_subcol0 _ hM₃_block
      have hgs0_M₃ : ‖gramSchmidt ℝ (matrixCols M₃) 0‖ = ‖v₀‖ := by
        rw [(gramSchmidt_blockUpper_zero M₃ hM₃_subcol0).2, hM₃_00, abs_of_pos hv₀_pos]
      have hshear_all : ∀ j k : Fin (m + 2), j < k →
          |⟪gramSchmidt ℝ (matrixCols H) j, matrixCols H k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols H) j‖ ^ 2| ≤ 1 / 2 := by
        intro j k hjk
        rw [← U.inner_map_map, ← LinearIsometryEquiv.norm_map U, ← hU_gs j,
          show U (matrixCols H k) = matrixCols M₃ k from (congrFun hU_cols k).symm]
        revert hjk
        refine Fin.cases ?_ ?_ j
        · intro h0k
          have hk0 : k ≠ 0 := fun hk_eq ↦ by subst hk_eq; exact Fin.not_lt_zero _ h0k
          obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
          have hg0 : gramSchmidt ℝ (matrixCols M₃) 0 = matrixCols M₃ 0 :=
            gramSchmidt_bot ℝ (matrixCols M₃)
          have hinner0 : ⟪gramSchmidt ℝ (matrixCols M₃) 0, matrixCols M₃ k'.succ⟫_ℝ =
              ‖v₀‖ * M₃ 0 k'.succ := by
            rw [hg0, PiLp.inner_apply, Fin.sum_univ_succ]
            have htail : ∑ i : Fin (m + 1),
                inner ℝ ((matrixCols M₃ 0).ofLp i.succ) ((matrixCols M₃ k'.succ).ofLp i.succ) =
                0 := Finset.sum_eq_zero fun i _ ↦ by
              simp only [matrixCols_apply_ofLp, hM₃_subcol0 i, inner_zero_left]
            rw [htail, add_zero, matrixCols_apply_ofLp, matrixCols_apply_ofLp, hM₃_00,
              RCLike.inner_apply, conj_trivial, mul_comm]
          have h0k' : M₃ 0 k'.succ = M₂ 0 k'.succ + (sVec k'.succ : ℝ) * M₂ 0 0 := by
            have h := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp 0) (hM₃_succ k')
            rw [matrixCols_apply_ofLp, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
              Pi.smul_apply, smul_eq_mul, matrixCols_apply_ofLp, matrixCols_apply_ofLp] at h
            exact h
          rw [hinner0, hgs0_M₃, h0k', hM₂_00]
          have hdiv : ‖v₀‖ * (M₂ 0 k'.succ + (sVec k'.succ : ℝ) * ‖v₀‖) / ‖v₀‖ ^ 2 =
              M₂ 0 k'.succ / ‖v₀‖ + (sVec k'.succ : ℝ) := by field_simp [hv₀_pos.ne']
          rw [hdiv]
          have hs_eq : sVec k'.succ = -round (M₂ 0 k'.succ / ‖v₀‖) := by
            simp [sVec, Fin.succ_ne_zero, hM₂_00]
          rw [hs_eq, Int.cast_neg, ← sub_eq_add_neg]
          exact abs_sub_round _
        · intro j' hj'k
          have hk0 : k ≠ 0 := fun h0 ↦ by subst h0; exact not_lt.mpr (Fin.zero_le _) hj'k
          obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
          have hj'k' : j' < k' := Fin.succ_lt_succ_iff.mp hj'k
          have hblk_j := gramSchmidt_blockUpper_succ M₃ (hM₃_00.symm ▸ hv₀_pos.ne')
            hM₃_subcol0 _ hM₃_block j'
          have hinner_eq : ⟪gramSchmidt ℝ (matrixCols M₃) j'.succ, matrixCols M₃ k'.succ⟫_ℝ =
              ⟪gramSchmidt ℝ (matrixCols (B * (Int.castRingHom ℝ).mapMatrix γ'.1)) j',
                matrixCols (B * (Int.castRingHom ℝ).mapMatrix γ'.1) k'⟫_ℝ := by
            rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, hblk_j.1,
              inner_zero_left, zero_add]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hblk_j.2 i, matrixCols_apply_ofLp, matrixCols_apply_ofLp, hM₃_block i k']
          rw [hinner_eq, hgs_succ j']
          exact hγ'_shear j' k' hj'k'
      have hnorm_H : ∀ k : Fin (m + 2),
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.1)) k‖ =
            ‖gramSchmidt ℝ (matrixCols M₃) k‖ := hnorm_Q
      refine ⟨γ, fun k ↦ ?_, hshear_all, fun k hk ↦ ?_⟩
      · simp_rw [hnorm_H]
        refine Fin.cases ?_ ?_ k
        · have hIio0 : Finset.Iio (0 : Fin (m + 2)) = ∅ := by ext x; simp
          simp only [Fin.val_zero, Nat.sub_zero, hIio0, Finset.prod_empty, mul_one, hgs0_M₃]
          simpa [v₀, hcol0] using hmink
        · intro k'
          have hIio : Finset.Iio k'.succ = insert 0 ((Finset.Iio k').image Fin.succ) := by
            ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
            exact Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_lt_succ_iff]) j
          rw [hIio, Finset.prod_insert (by simp),
            Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), hgs0_M₃]
          simp_rw [hgs_succ]
          have hsub : m + 2 - k'.succ.val = m + 1 - k'.val := by simp
          rw [hsub]
          have hstep := hγ'_norm k'; rw [hB_abs_det] at hstep
          have hmul := mul_le_mul_of_nonneg_right hstep hv₀_pos.le
          have hrhs : (Real.sqrt (m + 1 - k'.val : ℕ)) ^ (m + 1 - k'.val) *
              (|A.det| / ‖v₀‖) * ‖v₀‖ =
              (Real.sqrt (m + 1 - k'.val : ℕ)) ^ (m + 1 - k'.val) * |A.det| := by
            rw [mul_assoc, div_mul_cancel₀ _ hv₀_pos.ne']
          linarith
      · simp_rw [hnorm_H]
        refine Fin.cases ?_ ?_ k hk
        · intro hk0
          have hidx : (⟨(0 : Fin (m + 2)).val + 1, hk0⟩ : Fin (m + 2)) = (1 : Fin (m + 2)) :=
            Fin.ext rfl
          rw [hidx, hgs0_M₃]
          let e1 : Fin (m + 2) → ℤ := Pi.single 1 1
          let z1 : Fin (m + 2) → ℤ := γ.1.mulVec e1
          have hz1_ne : z1 ≠ 0 := fun h0 ↦ by
            have h := congrArg (fun u : Fin (m + 2) → ℤ ↦ γ⁻¹.1.mulVec u) h0
            rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
            have h11 := congr_fun h 1; simp [e1] at h11
          have hcol1_eq : matrixCols H 1 = WithLp.toLp 2 (A.mulVec fun i ↦ (z1 i : ℝ)) := by
            ext i; simp only [matrixCols_apply_ofLp, H, Matrix.mul_apply, RingHom.mapMatrix_apply,
              Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hr : γ.1 r 1 = z1 r := by simp [z1, e1]
            rw [hr]
          have hmin_le : ‖v₀‖ ≤ ‖matrixCols H 1‖ := by
            rw [hcol1_eq]; simpa [v₀, hcol0] using hmin z1 hz1_ne
          have hdecomp1 : matrixCols H 1 = gramSchmidt ℝ (matrixCols H) 1 +
              (⟪gramSchmidt ℝ (matrixCols H) 0, matrixCols H 1⟫_ℝ /
                ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2) • gramSchmidt ℝ (matrixCols H) 0 := by
            rw [gramSchmidt_def]
            have hIio1 : Finset.Iio (1 : Fin (m + 2)) = {0} := by
              ext j; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def,
                Fin.val_zero, Fin.val_one]
              omega
            rw [hIio1, Finset.sum_singleton, Submodule.starProjection_singleton]
            exact (sub_add_cancel _ _).symm
          have hnorm_col1 : ‖matrixCols H 1‖ ^ 2 = ‖gramSchmidt ℝ (matrixCols H) 1‖ ^ 2 +
              (⟪gramSchmidt ℝ (matrixCols H) 0, matrixCols H 1⟫_ℝ /
                ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2) ^ 2 *
                ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2 := by
            have horth : ⟪gramSchmidt ℝ (matrixCols H) 1,
                (⟪gramSchmidt ℝ (matrixCols H) 0, matrixCols H 1⟫_ℝ /
                  ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2) •
                  gramSchmidt ℝ (matrixCols H) 0⟫_ℝ = 0 := by
              rw [inner_smul_right, gramSchmidt_orthogonal ℝ (matrixCols H) (by simp), mul_zero]
            conv_lhs =>
              rw [hdecomp1, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
                Real.norm_eq_abs, mul_pow, sq_abs]
          have hmu01 : (⟪gramSchmidt ℝ (matrixCols H) 0, matrixCols H 1⟫_ℝ /
              ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2) ^ 2 ≤ 1 / 4 := by
            have h := hshear_all 0 1 (by simp)
            nlinarith [sq_abs (⟪gramSchmidt ℝ (matrixCols H) 0, matrixCols H 1⟫_ℝ /
              ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2), abs_nonneg (⟪gramSchmidt ℝ (matrixCols H) 0,
              matrixCols H 1⟫_ℝ / ‖gramSchmidt ℝ (matrixCols H) 0‖ ^ 2)]
          rw [hnorm_Q 0, hgs0_M₃] at hmu01
          have hv₀_sq_le : ‖v₀‖ ^ 2 ≤ ‖matrixCols H 1‖ ^ 2 :=
            pow_le_pow_left₀ hv₀_pos.le hmin_le 2
          rw [hnorm_col1, hnorm_Q 0, hnorm_Q 1, hgs0_M₃] at hv₀_sq_le
          have h34 : (3 / 4 : ℝ) * ‖v₀‖ ^ 2 ≤ ‖gramSchmidt ℝ (matrixCols M₃) 1‖ ^ 2 := by
            nlinarith [sq_nonneg ‖v₀‖]
          nlinarith [norm_nonneg (gramSchmidt ℝ (matrixCols M₃) 1), hv₀_pos]
        · intro k' hk'
          have hk'lt : k'.val + 1 < m + 1 := by simp only [Fin.val_succ] at hk'; omega
          have hsucc_eq : (⟨k'.succ.val + 1, hk'⟩ : Fin (m + 2)) =
              (⟨k'.val + 1, hk'lt⟩ : Fin (m + 1)).succ := Fin.ext (by simp)
          rw [hsucc_eq, hgs_succ k', hgs_succ ⟨k'.val + 1, hk'lt⟩]
          exact hγ'_hkz k' hk'lt

/-- **HKZ–Siegel covering theorem for $\mathrm{SL}_d(\mathbb{Z}) \le \mathrm{SL}_d(\mathbb{R})$.**
For every $d \ge 1$ and every $g \in \mathrm{SL}_d(\mathbb{R})$, there exists
$\gamma \in \mathrm{SL}_d(\mathbb{Z})$ such that $\gamma g \in \mathrm{hkzSiegelLeftSet}\ d$. -/
theorem exists_slInt_mul_mem_hkzSiegelLeftSet {d : ℕ} (hd : 1 ≤ d) (g : SL(d, ℝ)) :
    ∃ γ ∈ specialLinearIntSubgroup d, γ * g ∈ hkzSiegelLeftSet d := by
  have hdet : g.1ᵀ.det ≠ 0 := by simp [g.2]
  obtain ⟨γ₀, hnorm, hshear, hhkz⟩ := exists_slInt_hkz_full d hd g.1ᵀ hdet
  let γT : SL(d, ℤ) := ⟨γ₀.1ᵀ, by simp [γ₀.2]⟩
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT,
    (mem_specialLinearIntSubgroup_iff _).mpr ⟨γT, rfl⟩, ?_⟩
  have hmap : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT : SL(d, ℝ)) :
      Matrix (Fin d) (Fin d) ℝ) = (Int.castRingHom ℝ).mapMatrix γT.1 :=
    Matrix.SpecialLinearGroup.map_apply_coe (Int.castRingHom ℝ) γT
  have htrans : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT * g).1ᵀ) =
      g.1ᵀ * (Int.castRingHom ℝ).mapMatrix γ₀.1 := by
    ext i j; simp [Matrix.SpecialLinearGroup.coe_mul, hmap, γT, Matrix.mul_apply, mul_comm]
  let gT : SL(d, ℝ) :=
    ⟨(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT * g).1ᵀ, by
      rw [Matrix.det_transpose]
      exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT * g).2⟩
  rw [mem_hkzSiegelLeftSet_iff]
  change gT ∈ hkzSiegelRightSet d
  rw [mem_hkzSiegelRightSet_iff, siegelRightSet_def]
  have hgT : gT.1 = g.1ᵀ * (Int.castRingHom ℝ).mapMatrix γ₀.1 := htrans
  simp only [Set.mem_ofPred_eq, hgT]
  refine ⟨⟨fun j k hjk ↦ lt_of_le_of_lt (hshear j k hjk) (by norm_num), fun k ↦ ?_⟩, hhkz⟩
  have hpos : 0 < (Real.sqrt (d - k.val : ℕ)) ^ (d - k.val) :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt))) _
  have hk := hnorm k
  rw [Matrix.det_transpose, g.2, abs_one, mul_one] at hk
  rw [siegelBound_def]; linarith

end OpennessAndHKZCovering

/-! ### 2. HKZ lattice-point counting bound -/

section HkzLatticeCounting

private lemma encard_int_abs_add_le (s L : ℝ) :
    {k : ℤ | |(k : ℝ) + s| ≤ L}.Finite ∧
      {k : ℤ | |(k : ℝ) + s| ≤ L}.encard ≤ ((⌊2 * L⌋₊ + 1 : ℕ) : ℕ∞) := by
  let a : ℤ := ⌈-L - s⌉
  let N : ℕ := ⌊2 * L⌋₊ + 1
  let f : ℤ → ℕ := fun k ↦ (k - a).toNat
  have hmem : ∀ k : ℤ, |(k : ℝ) + s| ≤ L → f k ∈ Finset.range N := fun k hk ↦ by
    have hlow : -L - s ≤ (k : ℝ) := by linarith [(abs_le.mp hk).1]
    have hhi : (k : ℝ) ≤ L - s := by linarith [(abs_le.mp hk).2]
    have hak : a ≤ k := Int.ceil_le.mpr hlow
    have hle_real : ((k - a : ℤ) : ℝ) ≤ 2 * L := by
      push_cast; linarith [Int.le_ceil (-L - s)]
    have hnat : f k ≤ ⌊2 * L⌋₊ := Nat.le_floor (by
      have hcast : ((f k : ℕ) : ℝ) = ((k - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hak)
      linarith)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hnat)
  have hinj : Set.InjOn f {k : ℤ | |(k : ℝ) + s| ≤ L} := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    change |(k₁ : ℝ) + s| ≤ L at hk₁; change |(k₂ : ℝ) + s| ≤ L at hk₂
    have h1 : a ≤ k₁ := Int.ceil_le.mpr (by linarith [(abs_le.mp hk₁).1])
    have h2 : a ≤ k₂ := Int.ceil_le.mpr (by linarith [(abs_le.mp hk₂).1])
    have heq' : ((k₁ - a).toNat : ℤ) = ((k₂ - a).toNat : ℤ) := congrArg Int.ofNat heq
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr h1), Int.toNat_of_nonneg (sub_nonneg.mpr h2)] at heq'
    omega
  have himg_sub : f '' {k : ℤ | |(k : ℝ) + s| ≤ L} ⊆ (Finset.range N : Set ℕ) := by
    rintro _ ⟨k, hk, rfl⟩; exact hmem k hk
  refine ⟨((Finset.range N).finite_toSet.subset himg_sub).of_finite_image hinj, ?_⟩
  rw [← hinj.encard_image]
  refine (Set.encard_mono himg_sub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

private lemma encard_int_ne_zero_abs_le (L : ℝ) :
    {k : ℤ | k ≠ 0 ∧ |(k : ℝ)| ≤ L}.Finite ∧
      {k : ℤ | k ≠ 0 ∧ |(k : ℝ)| ≤ L}.encard ≤ ((2 * ⌊L⌋₊ : ℕ) : ℕ∞) := by
  let S : Set ℤ := {k : ℤ | k ≠ 0 ∧ |(k : ℝ)| ≤ L}
  let B : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 ⌊L⌋₊
  let f : ℤ → Bool × ℕ := fun k ↦ (decide (0 < k), k.natAbs)
  have hmem : ∀ k ∈ S, f k ∈ (B : Set (Bool × ℕ)) := fun k ⟨hk0, hkL⟩ ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hk0, Nat.le_floor ?_⟩⟩)
    have habs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ) k.natAbs, Int.natCast_natAbs, Int.cast_abs]
    linarith
  have hinj : Set.InjOn f S := fun k₁ ⟨hk₁0, _⟩ k₂ ⟨hk₂0, _⟩ heq ↦ by
    have hbool : decide (0 < k₁) = decide (0 < k₂) := congrArg Prod.fst heq
    have habs : k₁.natAbs = k₂.natAbs := congrArg Prod.snd heq
    rcases Int.natAbs_eq k₁ with h1 | h1 <;> rcases Int.natAbs_eq k₂ with h2 | h2
    · omega
    · have hk1p : 0 < k₁ := by omega
      have hk2n : ¬ 0 < k₂ := by omega
      simp [hk1p, hk2n] at hbool
    · have hk1n : ¬ 0 < k₁ := by omega
      have hk2p : 0 < k₂ := by omega
      simp [hk1n, hk2p] at hbool
    · omega
  have himg_sub : f '' S ⊆ (B : Set (Bool × ℕ)) := by rintro _ ⟨k, hk, rfl⟩; exact hmem k hk
  refine ⟨(B.finite_toSet.subset himg_sub).of_finite_image hinj, ?_⟩
  rw [← hinj.encard_image]
  refine (Set.encard_mono himg_sub).trans ?_
  have hcardB : B.card = 2 * ⌊L⌋₊ := by
    simp [B, Finset.card_product, Nat.card_Icc]
  rw [Set.encard_coe_eq_coe_finsetCard, hcardB]

private lemma encard_iUnion_fin_le_sum {ι α : Type*} [Fintype ι] (s : ι → Set α) :
    (⋃ i : ι, s i).encard.toENNReal ≤ ∑ i : ι, (s i).encard.toENNReal := by
  classical
  have hsub : ∀ t : Finset ι,
      (⋃ i ∈ t, s i).encard.toENNReal ≤ ∑ i ∈ t, (s i).encard.toENNReal := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
      calc (s a ∪ ⋃ i ∈ t, s i).encard.toENNReal
          ≤ (s a).encard.toENNReal + (⋃ i ∈ t, s i).encard.toENNReal := by
            rw [← ENat.toENNReal_add]
            exact ENat.toENNReal_le.mpr (Set.encard_union_le _ _)
        _ ≤ (s a).encard.toENNReal + ∑ i ∈ t, (s i).encard.toENNReal := add_le_add le_rfl ih
  simpa using hsub Finset.univ

private lemma encard_le_mul_of_mapsTo_fibers {α β : Type*} {A : Set α} {B : Set β}
    (f : α → β) (hB : B.Finite) (hmap : ∀ a ∈ A, f a ∈ B) {M : ℕ}
    (hfib : ∀ b ∈ B, (A ∩ f ⁻¹' {b}).Finite ∧ (A ∩ f ⁻¹' {b}).encard ≤ (M : ℕ∞)) :
    A.Finite ∧ A.encard ≤ B.encard * (M : ℕ∞) := by
  classical
  have hA_sub : A ⊆ ⋃ b ∈ hB.toFinset, (A ∩ f ⁻¹' {b}) := fun a ha ↦
    Set.mem_biUnion (hB.mem_toFinset.mpr (hmap a ha)) ⟨ha, rfl⟩
  have hfin_uni : (⋃ b ∈ hB.toFinset, (A ∩ f ⁻¹' {b})).Finite :=
    hB.toFinset.finite_toSet.biUnion fun b hb ↦ (hfib b (hB.mem_toFinset.mp hb)).1
  have hle_sum : ∀ s : Finset β, (∀ b ∈ s, (A ∩ f ⁻¹' {b}).encard ≤ (M : ℕ∞)) →
      (⋃ b ∈ s, (A ∩ f ⁻¹' {b})).encard ≤ (s.card : ℕ∞) * (M : ℕ∞) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert b s hbs ih =>
      intro hs
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hbs, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm]
      exact (Set.encard_union_le _ _).trans (add_le_add
        (hs b (Finset.mem_insert_self b s))
        (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)))
  refine ⟨hfin_uni.subset hA_sub, (Set.encard_mono hA_sub).trans ?_⟩
  calc (⋃ b ∈ hB.toFinset, (A ∩ f ⁻¹' {b})).encard
      ≤ (hB.toFinset.card : ℕ∞) * (M : ℕ∞) :=
        hle_sum hB.toFinset fun b hb ↦ (hfib b (hB.mem_toFinset.mp hb)).2
    _ = B.encard * (M : ℕ∞) := by rw [hB.encard_eq_coe_toFinset_card]

private lemma inner_gramSchmidt_self_eq_norm_sq {d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪gramSchmidt ℝ x i, x i⟫_ℝ = ‖gramSchmidt ℝ x i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ x i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  have h0 : ∑ j ∈ Finset.Iio i, ⟪gramSchmidt ℝ x i,
      (⟪gramSchmidt ℝ x j, x i⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right,
        gramSchmidt_orthogonal ℝ x (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
  have hres := congrArg (‖gramSchmidt ℝ x i‖ ^ 2 + ·) h0
  rwa [add_zero] at hres

private lemma hkz_norm_ratio_pow_le {d : ℕ} {g : SL(d, ℝ)} (hg : g ∈ hkzSiegelRightSet d) :
    ∀ {i m : Fin d}, i.val ≤ m.val →
      ‖gramSchmidt ℝ (matrixCols g.1) i‖ ≤
        (2 : ℝ) ^ (m.val - i.val) * ‖gramSchmidt ℝ (matrixCols g.1) m‖ := by
  have hstep : ∀ t : ℕ, ∀ i m : Fin d, m.val - i.val = t → i.val ≤ m.val →
      ‖gramSchmidt ℝ (matrixCols g.1) i‖ ≤
        (2 : ℝ) ^ t * ‖gramSchmidt ℝ (matrixCols g.1) m‖ := by
    intro t
    induction t with
    | zero =>
      intro i m ht him
      have heq : i = m := Fin.ext (by omega)
      subst heq; simp
    | succ t ih =>
      intro i m ht him
      have hi1_lt : i.val + 1 < d := by have := m.isLt; omega
      let i1 : Fin d := ⟨i.val + 1, hi1_lt⟩
      have h1 : ‖gramSchmidt ℝ (matrixCols g.1) i‖ < 2 * ‖gramSchmidt ℝ (matrixCols g.1) i1‖ :=
        hg.2 i hi1_lt
      have h2 := ih i1 m (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      calc ‖gramSchmidt ℝ (matrixCols g.1) i‖
          ≤ 2 * ‖gramSchmidt ℝ (matrixCols g.1) i1‖ := h1.le
        _ ≤ 2 * ((2 : ℝ) ^ t * ‖gramSchmidt ℝ (matrixCols g.1) m‖) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (2 : ℝ) ^ (t + 1) * ‖gramSchmidt ℝ (matrixCols g.1) m‖ := by rw [pow_succ']; ring
  intro i m him; exact hstep (m.val - i.val) i m rfl him

/-- **HKZ lattice-point counting bound**: for `g ∈ hkzSiegelRightSet d` and `R ≥ 0`,
the number of nonzero vectors of `unimodularLatticeOfMatrix g` in `Metric.closedBall 0 R` is
bounded by `hkzSiegelConstant d * ∑ m : Fin d, R ^ (m.1 + 1) * (∏ j ≤ m, ‖b_j^*‖)⁻¹`. -/
theorem hkzSiegel_encard_sdiff_zero_le {d : ℕ} {g : SL(d, ℝ)}
    (hg : g ∈ hkzSiegelRightSet d) {R : ℝ} (hR : 0 ≤ R) :
    (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
      Metric.closedBall 0 R).encard.toENNReal ≤
      ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d, R ^ (m.1 + 1) *
        (∏ j : Fin (m.1 + 1),
          ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
  classical
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ gramSchmidt ℝ (matrixCols g.1) j
  have hdet : g.1.det ≠ 0 := by simp [g.2]
  have hli : LinearIndependent ℝ (matrixCols g.1) := linearIndependent_matrixCols hdet
  have hw_pos : ∀ j : Fin d, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
  let μ : Fin d → Fin d → ℝ := fun i j ↦ ⟪w i, matrixCols g.1 j⟫_ℝ / ‖w i‖ ^ 2
  let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec v.ofLp) hz
    have hmul : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [φ, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
    ext i; exact Int.cast_injective (α := ℝ) (congr_fun h1 i)
  have hφ_sum : ∀ z : Fin d → ℤ, φ z = ∑ j : Fin d, (z j : ℝ) • matrixCols g.1 j := fun z ↦ by
    ext i; simp only [φ, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixCols_apply_ofLp]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let Sm : Fin d → Set (Fin d → ℤ) := fun m ↦
    {z : Fin d → ℤ | z m ≠ 0 ∧ (∀ j : Fin d, m < j → z j = 0) ∧ ‖φ z‖ ≤ R}
  have hSm_bound : ∀ m : Fin d, (Sm m).Finite ∧
      ((Sm m).encard : ℝ≥0∞) ≤ ENNReal.ofReal (hkzSiegelConstant d * R ^ (m.1 + 1) *
        (∏ j : Fin (m.1 + 1),
          ‖w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := fun m ↦ by
    by_cases hRm : R < ‖w m‖
    · have hemp : Sm m = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzm, htail, hnorm⟩ ↦ by
        have hinner : ⟪w m, φ z⟫_ℝ = (z m : ℝ) * ‖w m‖ ^ 2 := by
          rw [hφ_sum z, inner_sum]
          rw [Finset.sum_eq_single m]
          · rw [inner_smul_right, inner_gramSchmidt_self_eq_norm_sq, mul_comm]
          · intro j _ hjm
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · rw [inner_smul_right, gramSchmidt_inv_triangular ℝ (matrixCols g.1) hlt, mul_zero]
            · rw [htail j hgt, Int.cast_zero, zero_smul, inner_zero_right]
          · intro hm'; exact absurd (Finset.mem_univ m) hm'
        have hcs := abs_real_inner_le_norm (w m) (φ z)
        rw [hinner, abs_mul, abs_of_pos (pow_pos (hw_pos m) 2)] at hcs
        have hzm1 : (1 : ℝ) ≤ |(z m : ℝ)| := by exact_mod_cast Int.one_le_abs hzm
        have hle1 : ‖w m‖ ^ 2 ≤ |(z m : ℝ)| * ‖w m‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hzm1
        have hle2 : ‖w m‖ * ‖φ z‖ ≤ ‖w m‖ * R := mul_le_mul_of_nonneg_left hnorm (hw_pos m).le
        nlinarith [hw_pos m]
      rw [hemp]; simp
    · have hwmR : ‖w m‖ ≤ R := not_lt.mp hRm
      have hratio : ∀ j : Fin d, j ≤ m → 1 ≤ (2 : ℝ) ^ d * (R / ‖w j‖) := fun j hjm ↦ by
        have h1 := hkz_norm_ratio_pow_le hg (show j.val ≤ m.val from hjm)
        have hpow : (2 : ℝ) ^ (m.val - j.val) ≤ (2 : ℝ) ^ d :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : ‖w j‖ ≤ (2 : ℝ) ^ d * R :=
          h1.trans (mul_le_mul hpow hwmR (hw_pos m).le (by positivity))
        calc (1 : ℝ) = ‖w j‖ / ‖w j‖ := (div_self (hw_pos j).ne').symm
          _ ≤ ((2 : ℝ) ^ d * R) / ‖w j‖ := div_le_div_of_nonneg_right h2 (hw_pos j).le
          _ = (2 : ℝ) ^ d * (R / ‖w j‖) := (mul_div_assoc' ((2 : ℝ) ^ d) R ‖w j‖).symm
      let Bt : ℕ → Set (Fin d → ℤ) := fun t ↦
        {z : Fin d → ℤ |
          (∀ j : Fin d, j.val < t → z j = 0) ∧
          (∀ j : Fin d, m < j → z j = 0) ∧
          (t ≤ m.val → z m ≠ 0) ∧
          (∀ j : Fin d, t ≤ j.val → j ≤ m →
            |(z j : ℝ) + ∑ r ∈ Finset.Ioc j m, μ j r * (z r : ℝ)| ≤ R / ‖w j‖)}
      have hSm_sub : Sm m ⊆ Bt 0 := by
        rintro z ⟨hzm, htail, hnorm⟩
        refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), htail, fun _ ↦ hzm, fun j _ hjm ↦ ?_⟩
        have hinner : ⟪w j, φ z⟫_ℝ = (z j : ℝ) * ‖w j‖ ^ 2 +
            ∑ r ∈ Finset.Ioc j m, (z r : ℝ) * ⟪w j, matrixCols g.1 r⟫_ℝ := by
          rw [hφ_sum z, inner_sum]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), inner_smul_right,
            inner_gramSchmidt_self_eq_norm_sq, mul_comm]
          congr 1
          have hsub_ioc : Finset.Ioc j m ⊆ Finset.univ.erase j := fun r hr ↦
            Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioc.mp hr).1, Finset.mem_univ r⟩
          rw [← Finset.sum_subset hsub_ioc]
          · exact Finset.sum_congr rfl fun r _ ↦ by rw [inner_smul_right]
          · intro r hr hnot
            have hne := (Finset.mem_erase.mp hr).1
            simp only [Finset.mem_Ioc, not_and, not_le] at hnot
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [inner_smul_right, gramSchmidt_inv_triangular ℝ (matrixCols g.1) hlt, mul_zero]
            · rw [htail r (hnot hgt), Int.cast_zero, zero_smul, inner_zero_right]
        have hdiv_eq : ⟪w j, φ z⟫_ℝ / ‖w j‖ ^ 2 =
            (z j : ℝ) + ∑ r ∈ Finset.Ioc j m, μ j r * (z r : ℝ) := by
          rw [hinner, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hw_pos j).ne'),
            Finset.sum_div]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [μ]; ring
        have hcs := abs_real_inner_le_norm (w j) (φ z)
        have hcs_div : |⟪w j, φ z⟫_ℝ / ‖w j‖ ^ 2| ≤ R / ‖w j‖ := by
          rw [abs_div, abs_of_pos (pow_pos (hw_pos j) 2), div_le_div_iff₀ (pow_pos (hw_pos j) 2)
            (hw_pos j)]
          calc |⟪w j, φ z⟫_ℝ| * ‖w j‖ ≤ (‖w j‖ * ‖φ z‖) * ‖w j‖ :=
                mul_le_mul_of_nonneg_right hcs (hw_pos j).le
            _ ≤ (‖w j‖ * R) * ‖w j‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (hw_pos j).le)
                  (hw_pos j).le
            _ = R * ‖w j‖ ^ 2 := by ring
        rwa [← hdiv_eq]
      let tailProd : ℕ → ℝ := fun k ↦
        ∏ r : Fin k, if h : m.val + 1 - k + r.1 < d then ‖w ⟨m.val + 1 - k + r.1, h⟩‖ else 1
      have hBt_step : ∀ k : ℕ, k ≤ m.val + 1 →
          (Bt (m.val + 1 - k)).Finite ∧
          ((Bt (m.val + 1 - k)).encard : ℝ≥0∞) ≤
            ENNReal.ofReal ((if k = 0 then (1 : ℝ) else 2 * (2 + (2 : ℝ) ^ d) ^ (k - 1)) *
              R ^ k * (tailProd k)⁻¹) := by
        intro k
        induction k with
        | zero =>
          intro _
          have hsub0 : Bt (m.val + 1 - 0) ⊆ {0} := fun z ⟨h1, h2, _, _⟩ ↦ by
            ext j; by_cases hj : j.val < m.val + 1
            · exact h1 j hj
            · exact h2 j (show m < j from by change m.val < j.val; omega)
          refine ⟨Set.finite_singleton 0 |>.subset hsub0, ?_⟩
          have henc : (Bt (m.val + 1 - 0)).encard ≤ ({(0 : Fin d → ℤ)} : Set (Fin d → ℤ)).encard :=
            Set.encard_mono hsub0
          rw [Set.encard_singleton] at henc
          have hcast : ((Bt (m.val + 1 - 0)).encard : ℝ≥0∞) ≤ 1 := by exact_mod_cast henc
          have htp0 : tailProd 0 = 1 := by simp [tailProd]
          simpa [htp0] using hcast
        | succ k ih =>
          intro hk_le
          obtain ⟨hfin_prev, hcard_prev⟩ := ih (by omega)
          let t : ℕ := m.val - k
          have ht_eq : m.val + 1 - (k + 1) = t := by omega
          have ht1_eq : m.val + 1 - k = t + 1 := by omega
          have ht_le : t ≤ m.val := by omega
          have htd : t < d := lt_of_le_of_lt ht_le m.isLt
          let t₀ : Fin d := ⟨t, htd⟩
          let π : (Fin d → ℤ) → (Fin d → ℤ) := fun z ↦ Function.update z t₀ 0
          have hmap : ∀ z ∈ Bt t, π z ∈ Bt (t + 1) := fun z ⟨h1, h2, h3, h4⟩ ↦ by
            refine ⟨fun j hj ↦ ?_, fun j hmj ↦ ?_, fun hle ↦ ?_, fun j htj hjm ↦ ?_⟩
            · by_cases hjt : j = t₀
              · subst hjt; simp [π]
              · have hj' : j.val < t := by have : j.val ≠ t := fun hv ↦ hjt (Fin.ext hv); omega
                simp [π, hjt, h1 j hj']
            · have hjt : j ≠ t₀ := fun h ↦ by
                have := congrArg Fin.val h; change j.val = t at this
                change m.val < j.val at hmj; omega
              simp [π, hjt, h2 j hmj]
            · have hmt : m ≠ t₀ := fun h ↦ by
                have := congrArg Fin.val h; change m.val = t at this; omega
              simp [π, hmt, h3 (le_trans ht_le (by omega))]
            · have hjt : j ≠ t₀ := fun h ↦ by
                have := congrArg Fin.val h; change j.val = t at this; omega
              have hj_eq : π z j = z j := by simp [π, hjt]
              have hsum_eq : ∑ r ∈ Finset.Ioc j m, μ j r * (π z r : ℝ) =
                  ∑ r ∈ Finset.Ioc j m, μ j r * (z r : ℝ) := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hrt : r ≠ t₀ := fun h ↦ by
                  have := congrArg Fin.val h; change r.val = t at this
                  have hjr := (Finset.mem_Ioc.mp hr).1
                  change j.val < r.val at hjr; omega
                simp [π, hrt]
              rw [hj_eq, hsum_eq]; exact h4 j (le_trans (Nat.le_succ t) htj) hjm
          let M_real : ℝ := (if k = 0 then 2 else 2 + (2 : ℝ) ^ d) * (R / ‖w t₀‖)
          have hM_nn : 0 ≤ M_real := by
            dsimp only [M_real]; split_ifs <;> positivity
          let M_nat : ℕ := ⌊M_real⌋₊
          have hfib : ∀ y ∈ Bt (t + 1), (Bt t ∩ π ⁻¹' {y}).Finite ∧
              (Bt t ∩ π ⁻¹' {y}).encard ≤ (M_nat : ℕ∞) := fun y _ ↦ by
            let sh : ℝ := ∑ r ∈ Finset.Ioc t₀ m, μ t₀ r * (y r : ℝ)
            have hfib_inj : Set.InjOn (fun z : Fin d → ℤ ↦ z t₀) (Bt t ∩ π ⁻¹' {y}) := by
              intro z₁ ⟨_, hz₁y⟩ z₂ ⟨_, hz₂y⟩ heq
              ext j; by_cases hj : j = t₀
              · subst hj; exact heq
              · have h1 : z₁ j = y j := by simpa [π, hj] using congr_fun hz₁y j
                have h2 : z₂ j = y j := by simpa [π, hj] using congr_fun hz₂y j
                exact h1.trans h2.symm
            have hsh_eq : ∀ z ∈ Bt t ∩ π ⁻¹' {y},
                ∑ r ∈ Finset.Ioc t₀ m, μ t₀ r * (z r : ℝ) = sh := fun z ⟨_, hzy⟩ ↦ by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrt : r ≠ t₀ := ne_of_gt (Finset.mem_Ioc.mp hr).1
              have hr_eq : z r = y r := by simpa [π, hrt] using congr_fun hzy r
              rw [hr_eq]
            by_cases hk0 : k = 0
            · have hm_eq : t₀ = m := Fin.ext (by dsimp [t₀, t]; omega)
              have himg : (fun z : Fin d → ℤ ↦ z t₀) '' (Bt t ∩ π ⁻¹' {y}) ⊆
                  {a : ℤ | a ≠ 0 ∧ |(a : ℝ)| ≤ R / ‖w t₀‖} := by
                rintro _ ⟨z, ⟨hzB, _⟩, rfl⟩
                have hz_bd := hzB.2.2.2 t₀ (le_refl t) (by rw [hm_eq])
                have hioc : Finset.Ioc t₀ m = ∅ := by rw [hm_eq]; simp
                rw [hioc, Finset.sum_empty, add_zero] at hz_bd
                exact ⟨hm_eq ▸ hzB.2.2.1 ht_le, hz_bd⟩
              obtain ⟨hfin_Z, hcard_Z⟩ := encard_int_ne_zero_abs_le (R / ‖w t₀‖)
              have hfin_fib : (Bt t ∩ π ⁻¹' {y}).Finite :=
                (hfin_Z.subset himg).of_finite_image hfib_inj
              have hle_M : 2 * ⌊R / ‖w t₀‖⌋₊ ≤ M_nat := Nat.le_floor <| by
                dsimp only [M_real]; simp only [hk0, ↓reduceIte]; push_cast
                exact mul_le_mul_of_nonneg_left
                  (Nat.floor_le (div_nonneg hR (hw_pos t₀).le)) (by norm_num)
              refine ⟨hfin_fib, ?_⟩
              rw [← hfib_inj.encard_image]
              exact (Set.encard_mono himg).trans (hcard_Z.trans (by exact_mod_cast hle_M))
            · have himg : (fun z : Fin d → ℤ ↦ z t₀) '' (Bt t ∩ π ⁻¹' {y}) ⊆
                  {a : ℤ | |(a : ℝ) + sh| ≤ R / ‖w t₀‖} := by
                rintro _ ⟨z, ⟨hzB, hzy⟩, rfl⟩
                have hz_bd := hzB.2.2.2 t₀ (le_refl t)
                  (show t₀ ≤ m from Fin.mk_le_mk.mpr ht_le)
                rwa [hsh_eq z ⟨hzB, hzy⟩] at hz_bd
              obtain ⟨hfin_Z, hcard_Z⟩ := encard_int_abs_add_le sh (R / ‖w t₀‖)
              have hfin_fib : (Bt t ∩ π ⁻¹' {y}).Finite :=
                (hfin_Z.subset himg).of_finite_image hfib_inj
              have h1_le : 1 ≤ (2 : ℝ) ^ d * (R / ‖w t₀‖) :=
                hratio t₀ (Fin.mk_le_mk.mpr ht_le)
              have hle_M : ⌊2 * (R / ‖w t₀‖)⌋₊ + 1 ≤ M_nat := Nat.le_floor <| by
                dsimp only [M_real]; simp only [hk0, ↓reduceIte]; push_cast
                have h2R_nn : 0 ≤ 2 * (R / ‖w t₀‖) := by positivity
                have hf := Nat.floor_le h2R_nn
                calc (⌊2 * (R / ‖w t₀‖)⌋₊ : ℝ) + 1 ≤ 2 * (R / ‖w t₀‖) + 1 := add_le_add hf le_rfl
                  _ ≤ 2 * (R / ‖w t₀‖) + (2 : ℝ) ^ d * (R / ‖w t₀‖) := add_le_add le_rfl h1_le
                  _ = (2 + (2 : ℝ) ^ d) * (R / ‖w t₀‖) := by ring
              refine ⟨hfin_fib, ?_⟩
              rw [← hfib_inj.encard_image]
              exact (Set.encard_mono himg).trans (hcard_Z.trans (by exact_mod_cast hle_M))
          obtain ⟨hfin_t, hcard_t⟩ :=
            encard_le_mul_of_mapsTo_fibers π (ht1_eq ▸ hfin_prev)
              (fun z hz ↦ ht1_eq ▸ hmap z (ht_eq ▸ hz))
              (fun y hy ↦ hfib y (ht1_eq ▸ hy))
          rw [ht1_eq] at hcard_t
          rw [ht_eq]
          refine ⟨hfin_t, ?_⟩
          have hcard_enn : ((Bt t).encard : ℝ≥0∞) ≤
              ((Bt (t + 1)).encard : ℝ≥0∞) * ENNReal.ofReal M_real := by
            have h1 : ((Bt t).encard : ℝ≥0∞) ≤ ((Bt (t + 1)).encard : ℝ≥0∞) * (M_nat : ℝ≥0∞) := by
              have hcast := ENat.toENNReal_le.mpr hcard_t
              simpa [ENat.toENNReal_mul] using hcast
            refine h1.trans (mul_le_mul_right ?_ _)
            rw [← ENNReal.ofReal_natCast M_nat]
            exact ENNReal.ofReal_le_ofReal (Nat.floor_le hM_nn)
          have hprev_enn : ((Bt (t + 1)).encard : ℝ≥0∞) ≤ ENNReal.ofReal
              ((if k = 0 then (1 : ℝ) else 2 * (2 + (2 : ℝ) ^ d) ^ (k - 1)) * R ^ k *
                (tailProd k)⁻¹) := by
            simpa only [ht1_eq] using hcard_prev
          have hprod_eq : tailProd (k + 1) = ‖w t₀‖ * tailProd k := by
            dsimp only [tailProd]
            rw [Fin.prod_univ_succ]
            refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun r _ ↦ ?_)
            · simp only [Fin.val_zero, add_zero, ht_eq, htd, ↓reduceDIte]
              congr 1
            · simp only [Fin.val_succ, ht_eq, ht1_eq]
              have hsum_eq : t + (r.1 + 1) = t + 1 + r.1 := by omega
              simp only [hsum_eq]
          have hconst_eq : (if k = 0 then (1 : ℝ) else 2 * (2 + (2 : ℝ) ^ d) ^ (k - 1)) * R ^ k *
              (tailProd k)⁻¹ * M_real =
              (2 * (2 + (2 : ℝ) ^ d) ^ k) * R ^ (k + 1) * (tailProd (k + 1))⁻¹ := by
            rw [hprod_eq, mul_inv]
            rcases eq_or_ne k 0 with rfl | hkne
            · simp only [↓reduceIte, pow_zero, mul_one, one_mul, M_real, mul_div_assoc']
              rw [div_eq_mul_inv]; ring
            · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hkne)
              simp only [hkne, ↓reduceIte, M_real]
              calc (2 * (2 + (2 : ℝ) ^ d) ^ (k - 1)) * R ^ k * (tailProd k)⁻¹ *
                      ((2 + (2 : ℝ) ^ d) * (R / ‖w t₀‖))
                  = 2 * ((2 + (2 : ℝ) ^ d) ^ (k - 1) * (2 + (2 : ℝ) ^ d)) * (R ^ k * R) *
                      (‖w t₀‖⁻¹ * (tailProd k)⁻¹) := by ring
                _ = 2 * (2 + (2 : ℝ) ^ d) ^ k * R ^ (k + 1) * (‖w t₀‖⁻¹ * (tailProd k)⁻¹) := by
                    rw [← pow_succ, hk1, ← pow_succ]
          have htp_nn : 0 ≤ tailProd k :=
            Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have hprev_nn : 0 ≤ (if k = 0 then (1 : ℝ) else 2 * (2 + (2 : ℝ) ^ d) ^ (k - 1)) *
              R ^ k * (tailProd k)⁻¹ := by
            refine mul_nonneg (mul_nonneg ?_ (pow_nonneg hR k)) (inv_nonneg.mpr htp_nn)
            split_ifs <;> positivity
          refine hcard_enn.trans
            (mul_le_mul hprev_enn le_rfl (by positivity) (by positivity) |>.trans ?_)
          rw [← ENNReal.ofReal_mul hprev_nn, hconst_eq]
          simp only [Nat.add_sub_cancel]
          exact le_rfl
      obtain ⟨hfin0, hcard0⟩ := hBt_step (m.val + 1) le_rfl
      have hBt0_eq : m.val + 1 - (m.val + 1) = 0 := Nat.sub_self _
      rw [hBt0_eq] at hfin0 hcard0
      have htailProd_eq : tailProd (m.val + 1) = ∏ j : Fin (m.val + 1),
          ‖w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖ := by
        dsimp only [tailProd]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hlt : j.1 < d := Nat.lt_of_lt_of_le (by have hj := j.isLt; omega) m.isLt
        simp only [hBt0_eq, zero_add, hlt, ↓reduceDIte]
      rw [htailProd_eq] at hcard0
      refine ⟨hfin0.subset hSm_sub, ?_⟩
      have hsub_enn : ((Sm m).encard : ℝ≥0∞) ≤ ((Bt 0).encard : ℝ≥0∞) :=
        ENat.toENNReal_le.mpr (Set.encard_mono hSm_sub)
      refine hsub_enn.trans (hcard0.trans (ENNReal.ofReal_le_ofReal ?_))
      have hne0 : m.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, ↓reduceIte, Nat.add_sub_cancel]
      have hpow_le : (2 + (2 : ℝ) ^ d) ^ m.val ≤ (2 + (2 : ℝ) ^ d) ^ d :=
        pow_le_pow_right₀ (by have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith)
          m.isLt.le
      have hR_nn : 0 ≤ R ^ (m.val + 1) := pow_nonneg hR _
      have hP_nn : 0 ≤ (∏ j : Fin (m.val + 1),
          ‖w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ :=
        inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      rw [hkzSiegelConstant_def]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hR_nn) hP_nn
  have hunion : ((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
      Metric.closedBall 0 R ⊆ ⋃ m : Fin d, φ '' Sm m := by
    rintro v ⟨⟨hv_mem, hv_ne0⟩, hv_ball⟩
    obtain ⟨z, rfl⟩ := mem_unimodularLatticeOfMatrix_iff.mp hv_mem
    have hz_ne : z ≠ 0 := fun h0 ↦ hv_ne0 (by
      change φ z = 0; rw [h0]; ext i; simp [φ, Matrix.mulVec])
    let nz : Finset (Fin d) := Finset.univ.filter fun j ↦ z j ≠ 0
    have hnz_ne : nz.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hz_ne; ext j; by_contra hj
      have : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [h] at this; exact Finset.notMem_empty j this
    let m : Fin d := nz.max' hnz_ne
    have hm_mem : m ∈ nz := Finset.max'_mem nz hnz_ne
    have hzm : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have htail : ∀ j : Fin d, m < j → z j = 0 := fun j hmj ↦ by
      by_contra hj0
      have hj_le : j ≤ m := Finset.le_max' nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
      exact not_le_of_gt hmj hj_le
    refine Set.mem_iUnion.mpr ⟨m, z, ⟨hzm, htail, ?_⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
  calc (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 R).encard.toENNReal
      ≤ (⋃ m : Fin d, φ '' Sm m).encard.toENNReal := by
        exact_mod_cast Set.encard_mono hunion
    _ ≤ ∑ m : Fin d, (φ '' Sm m).encard.toENNReal := encard_iUnion_fin_le_sum _
    _ = ∑ m : Fin d, (Sm m).encard.toENNReal := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hφ_inj.encard_image]
    _ ≤ ∑ m : Fin d, ENNReal.ofReal (hkzSiegelConstant d * (R ^ (m.1 + 1) *
          (∏ j : Fin (m.1 + 1),
            ‖w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)) :=
        Finset.sum_le_sum fun m _ ↦ by simpa only [mul_assoc] using (hSm_bound m).2
    _ = ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d, R ^ (m.1 + 1) *
          (∏ j : Fin (m.1 + 1),
            ‖w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
        have hC_nn : 0 ≤ hkzSiegelConstant d := by rw [hkzSiegelConstant_def]; positivity
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro m _
        exact mul_nonneg hC_nn (mul_nonneg (pow_nonneg hR _)
          (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))

/-- Uniform $R^{-d}$ lattice-point bound for `R ≥ 1` on `PaperLib.Dynamics.hkzSiegelRightSet d`. -/
theorem hkzSiegel_encard_sdiff_zero_div_rpow_le {d : ℕ} {g : SL(d, ℝ)}
    (hg : g ∈ hkzSiegelRightSet d) {R : ℝ} (hR : 1 ≤ R) :
    (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
      Metric.closedBall 0 R).encard.toENNReal ≤
      ENNReal.ofReal (R ^ d) * ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d,
        (∏ j : Fin (m.1 + 1),
          ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
  have h0 : 0 ≤ R := by linarith
  refine (hkzSiegel_encard_sdiff_zero_le hg h0).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg h0 d)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC_nn : 0 ≤ hkzSiegelConstant d := by rw [hkzSiegelConstant_def]; positivity
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hC_nn
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.succ_le_of_lt m.isLt))
    (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

end HkzLatticeCounting

end PaperLib.Dynamics

end
