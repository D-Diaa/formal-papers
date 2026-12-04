module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.HkzSiegel
public import PaperLib.Topology.LocallyCompactGroupLie.QuotientInd

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Primitive Lattice Vectors and Row-$0$ Stabilizer Quotient

This module develops the primitive-vector geometry and stabilizer coset space needed for Weil's
right-coset measure uniqueness in Siegel's Mean Value Theorem:

1. **Primitive integer and unimodular lattice vectors**: defines `PaperLib.Dynamics.primIntVectors`,
   `PaperLib.Dynamics.unimodularPrimVectorsOfMatrix`, and
   `PaperLib.Dynamics.unimodularPrimVectorsOfCoset` with
   left-$\mathrm{SL}(d, \mathbb{R})$ translation equivariance.
2. **Row-$0$ stabilizer subgroup and right-coset homeomorphism**: defines the closed subgroup
   `PaperLib.Dynamics.rowStabilizerSubgroup d` of matrices fixing row $0$ to $e_0$, constructs the
   explicit continuous-section homeomorphism `PaperLib.Dynamics.rightCosetRowEquiv` identifying
   $R_d \backslash \mathrm{SL}(d, \mathbb{R}) \simeq \mathbb{R}^d \setminus \{0\}$
   equivariantly with `ContRepresentation.rightCosetMul`, and proves `BorelSpace` for the
   right-coset quotient.

## Main declarations

- `PaperLib.Dynamics.primIntVectors`, `PaperLib.Dynamics.unimodularPrimVectorsOfMatrix`,
  `PaperLib.Dynamics.unimodularPrimVectorsOfCoset`,
  `PaperLib.Dynamics.zero_notMem_unimodularPrimVectorsOfCoset`,
  `PaperLib.Dynamics.unimodularPrimVectorsOfCoset_smul`.
- `PaperLib.Dynamics.rowStabilizerSubgroup`, `PaperLib.Dynamics.isClosed_rowStabilizerSubgroup`,
  `PaperLib.Dynamics.rightCosetRowEquiv`, `PaperLib.Dynamics.rightCosetRowEquiv_mk`,
  `PaperLib.Dynamics.rightCosetRowEquiv_rightCosetMul`,
  `PaperLib.Dynamics.borelSpace_rightCoset_rowStabilizer`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

section PrimVectorsAndStabilizer

private lemma mul_slInt_mem_primIntVectors {d : ℕ} {z : Fin d → ℤ} (hz : z ∈ primIntVectors d)
    (γ : SL(d, ℤ)) : γ.1.mulVec z ∈ primIntVectors d := by
  refine ⟨fun h0 ↦ ?_, fun k hk hdiv ↦ hz.2 k hk fun i ↦ ?_⟩
  · have h1 := congrArg (γ⁻¹.1.mulVec) h0
    have hmul : γ⁻¹.1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hz.1 h1
  · have hmul : γ⁻¹.1.mulVec (γ.1.mulVec z) = z := by
      have h1 : γ⁻¹.1 * γ.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [← hmul, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdiv j) _

/-- The set of primitive lattice vectors $g(\mathrm{primIntVectors}\ d) \subseteq \mathbb{R}^d$
for a matrix $g \in \mathrm{SL}(d, \mathbb{R})$. -/
@[expose] def unimodularPrimVectorsOfMatrix {d : ℕ} (g : SL(d, ℝ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v : EuclideanSpace ℝ (Fin d) |
    ∃ z ∈ primIntVectors d, v = WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))}

/-- Definitional unfolding of `PaperLib.Dynamics.unimodularPrimVectorsOfMatrix`. -/
theorem unimodularPrimVectorsOfMatrix_def {d : ℕ} (g : SL(d, ℝ)) :
    unimodularPrimVectorsOfMatrix g =
      {v : EuclideanSpace ℝ (Fin d) |
        ∃ z ∈ primIntVectors d, v = WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))} := rfl

/-- Membership characterization for `PaperLib.Dynamics.unimodularPrimVectorsOfMatrix`. -/
@[grind =] theorem mem_unimodularPrimVectorsOfMatrix_iff {d : ℕ} (g : SL(d, ℝ))
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ unimodularPrimVectorsOfMatrix g ↔
      ∃ z ∈ primIntVectors d, v = WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ)) := Iff.rfl

private lemma unimodularPrimVectorsOfMatrix_mul_slInt {d : ℕ} (g : SL(d, ℝ))
    {γ : SL(d, ℝ)} (hγ : γ ∈ specialLinearIntSubgroup d) :
    unimodularPrimVectorsOfMatrix (g * γ) = unimodularPrimVectorsOfMatrix g := by
  obtain ⟨γZ, rfl⟩ := (mem_specialLinearIntSubgroup_iff γ).mp hγ
  ext v; simp only [mem_unimodularPrimVectorsOfMatrix_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨γZ.1.mulVec z, mul_slInt_mem_primIntVectors hz γZ, ?_⟩
    congr 1
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    congr 1; ext i; simp [Matrix.mulVec, dotProduct]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨γZ⁻¹.1.mulVec z, mul_slInt_mem_primIntVectors hz γZ⁻¹, ?_⟩
    congr 1
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    congr 1
    have hmul : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ).1 *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        Matrix.SpecialLinearGroup.coe_one]
    have hmap_inv : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ⁻¹).1 =
        (Int.castRingHom ℝ).mapMatrix (γZ⁻¹).1 := rfl
    have hmap : (fun j ↦ ((γZ⁻¹.1.mulVec z) j : ℝ)) =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ⁻¹).1.mulVec fun j ↦ (z j : ℝ) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, hmap_inv, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom]
      push_cast; rfl
    rw [hmap, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Well-defined set of primitive lattice vectors $\Lambda_{\mathrm{prim}}(x) \subseteq
\mathbb{R}^d$ associated to a coset $x \in X_d = \mathrm{SL}(d, \mathbb{R}) /
\mathrm{SL}(d, \mathbb{Z})$. -/
@[expose] def unimodularPrimVectorsOfCoset {d : ℕ}
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) : Set (EuclideanSpace ℝ (Fin d)) :=
  Quotient.liftOn' x unimodularPrimVectorsOfMatrix fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ specialLinearIntSubgroup d := QuotientGroup.leftRel_apply.mp hab
    have hba : b = a * (a⁻¹ * b) := by simp
    rw [hba, unimodularPrimVectorsOfMatrix_mul_slInt a hmem]

/-- Definitional unfolding of `PaperLib.Dynamics.unimodularPrimVectorsOfCoset`. -/
theorem unimodularPrimVectorsOfCoset_def {d : ℕ}
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :
    unimodularPrimVectorsOfCoset x =
      Quotient.liftOn' x unimodularPrimVectorsOfMatrix (fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ specialLinearIntSubgroup d := QuotientGroup.leftRel_apply.mp hab
        have hba : b = a * (a⁻¹ * b) := by simp
        rw [hba, unimodularPrimVectorsOfMatrix_mul_slInt a hmem]) := rfl

/-- Evaluation of `PaperLib.Dynamics.unimodularPrimVectorsOfCoset` on `QuotientGroup.mk g`. -/
@[simp, grind =] theorem unimodularPrimVectorsOfCoset_mk {d : ℕ} (g : SL(d, ℝ)) :
    unimodularPrimVectorsOfCoset (QuotientGroup.mk g) = unimodularPrimVectorsOfMatrix g := rfl

/-- Every vector in `PaperLib.Dynamics.unimodularPrimVectorsOfCoset x` is nonzero. -/
theorem zero_notMem_unimodularPrimVectorsOfCoset {d : ℕ}
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ unimodularPrimVectorsOfCoset x := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [unimodularPrimVectorsOfCoset_mk, mem_unimodularPrimVectorsOfMatrix_iff]
  rintro ⟨z, hz, h0⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec v.ofLp) h0
  have hmul : g⁻¹.1 * g.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, WithLp.ofLp_zero,
    Matrix.mulVec_zero] at h1
  exact hz.1 (funext fun i ↦
    (Int.cast_injective (α := ℝ) (by simpa using congr_fun h1 i)).symm)

/-- Left translation equivariance of `PaperLib.Dynamics.unimodularPrimVectorsOfCoset`. -/
theorem unimodularPrimVectorsOfCoset_smul {d : ℕ} (h : SL(d, ℝ))
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :
    unimodularPrimVectorsOfCoset (h • x) =
      (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (h.1.mulVec v.ofLp)) ''
        unimodularPrimVectorsOfCoset x := by
  induction x using QuotientGroup.induction_on with | H g =>
  change unimodularPrimVectorsOfCoset (QuotientGroup.mk (h * g)) = _
  rw [unimodularPrimVectorsOfCoset_mk, unimodularPrimVectorsOfCoset_mk]
  ext v; simp only [mem_unimodularPrimVectorsOfMatrix_iff, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ)), ⟨z, hz, rfl⟩, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- The row-$0$ stabilizer subgroup $\{r \in \mathrm{SL}(d, \mathbb{R}) \mid r_{0, \bullet} = e_0\}
\le \mathrm{SL}(d, \mathbb{R})$. -/
@[expose] def rowStabilizerSubgroup (d : ℕ) : Subgroup SL(d, ℝ) where
  carrier := {r : SL(d, ℝ) | ∀ i j : Fin d, i.val = 0 → r.1 i j = if j.val = 0 then 1 else 0}
  one_mem' i j hi := by
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (hi.trans h.symm))
      simp [hij, hj]
  mul_mem' {a b} ha hb i j hi := by
    let i0 : Fin d := ⟨0, hi ▸ i.isLt⟩
    have ha' : ∀ k : Fin d, a.1 i k = if k.val = 0 then 1 else 0 := fun k ↦ ha i k hi
    change (a.1 * b.1) i j = if j.val = 0 then 1 else 0
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · rw [ha' i0]; simp [i0, hb i0 j rfl]
    · intro k _ hk
      have hkv : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      rw [ha' k]; simp [hkv]
    · intro h0; exact absurd (Finset.mem_univ i0) h0
  inv_mem' {a} ha i j hi := by
    let i0 : Fin d := ⟨0, hi ▸ i.isLt⟩
    have hi_eq : i = i0 := Fin.ext hi
    have hmul : (a.1 * a⁻¹.1) i j = if j.val = 0 then 1 else 0 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (hi.trans h.symm))
        simp [hij, hj]
    rw [Matrix.mul_apply, Finset.sum_eq_single i0] at hmul
    · have ha0 : a.1 i i0 = 1 := by simpa [i0] using ha i i0 hi
      rw [ha0, one_mul] at hmul; rw [← hi_eq] at hmul; exact hmul
    · intro k _ hk
      have hkv : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      rw [ha i k hi]; simp [hkv]
    · intro h0; exact absurd (Finset.mem_univ i0) h0

/-- Definitional unfolding of `PaperLib.Dynamics.rowStabilizerSubgroup`. -/
theorem rowStabilizerSubgroup_def (d : ℕ) :
    (rowStabilizerSubgroup d : Set SL(d, ℝ)) =
      {r : SL(d, ℝ) | ∀ i j : Fin d, i.val = 0 → r.1 i j = if j.val = 0 then 1 else 0} := rfl

/-- Membership characterization for `PaperLib.Dynamics.rowStabilizerSubgroup` when `d ≠ 0`. -/
@[grind =] theorem mem_rowStabilizerSubgroup_iff {d : ℕ} [NeZero d] {r : SL(d, ℝ)} :
    r ∈ rowStabilizerSubgroup d ↔ ∀ j : Fin d, r.1 0 j = if j = 0 then 1 else 0 := by
  change (∀ i j : Fin d, i.val = 0 → r.1 i j = if j.val = 0 then 1 else 0) ↔ _
  constructor
  · intro h j; have h0 := h 0 j rfl
    by_cases hj : j = 0
    · subst hj; simpa using h0
    · have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      simpa [hj, hjv] using h0
  · intro h i j hi; have hi0 : i = 0 := Fin.ext hi; subst hi0
    have h0 := h j
    by_cases hj : j = 0
    · subst hj; simpa using h0
    · have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      simpa [hj, hjv] using h0

/-- `PaperLib.Dynamics.rowStabilizerSubgroup d` is closed in $\mathrm{SL}(d, \mathbb{R})$. -/
theorem isClosed_rowStabilizerSubgroup (d : ℕ) :
    IsClosed (rowStabilizerSubgroup d : Set SL(d, ℝ)) := by
  rw [rowStabilizerSubgroup_def]
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply_apply i j).comp
      (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)) continuous_const

end PrimVectorsAndStabilizer

end PaperLib.Dynamics

end

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

section RightCosetRowEquiv

private lemma rowZero_ne_zero_of_sl {d : ℕ} (hd : 1 ≤ d) (g : SL(d, ℝ)) :
    WithLp.toLp 2 (g.1 ⟨0, hd⟩) ≠ 0 := by
  intro h0
  have hrow0 : ∀ j : Fin d, g.1 ⟨0, hd⟩ j = 0 := fun j ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp j) h0
  have hdet0 : g.1.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨0, hd⟩ hrow0
  linarith [g.2]

private lemma rightRel_rowStabilizer_iff {d : ℕ} (hd : 1 ≤ d) (a b : SL(d, ℝ)) :
    QuotientGroup.rightRel (rowStabilizerSubgroup d) a b ↔
      (∀ j : Fin d, a.1 ⟨0, hd⟩ j = b.1 ⟨0, hd⟩ j) := by
  have _ : NeZero d := ⟨by omega⟩
  rw [QuotientGroup.rightRel_apply, mem_rowStabilizerSubgroup_iff]
  have hzero_eq : (⟨0, hd⟩ : Fin d) = (0 : Fin d) := Fin.ext rfl
  rw [hzero_eq]
  constructor
  · intro h j
    have hba : ∀ k : Fin d, (b.1 * a⁻¹.1) 0 k = if k = 0 then 1 else 0 := fun k ↦ by
      rw [← Matrix.SpecialLinearGroup.coe_mul]; exact h k
    have hb_eq : b.1 0 j = ((b.1 * a⁻¹.1) * a.1) 0 j := by
      rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    rw [hb_eq, Matrix.mul_apply]
    have hsum : ∑ k : Fin d, (b.1 * a⁻¹.1) 0 k * a.1 k j = a.1 0 j := by
      rw [Finset.sum_eq_single (0 : Fin d)]
      · rw [hba 0]; simp
      · intro k _ hk; rw [hba k]; simp [hk]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    exact hsum.symm
  · intro h j
    change (b * a⁻¹).1 0 j = if j = 0 then 1 else 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    have hsum : ∑ k : Fin d, b.1 0 k * a⁻¹.1 k j = ∑ k : Fin d, a.1 0 k * a⁻¹.1 k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h k]
    rw [hsum, ← Matrix.mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]

private noncomputable def rowSectionMat {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ j₀
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  Matrix.of fun i j ↦
    if i = i0 then v.ofLp j
    else if i = i1 then (if j = σ i1 then (Equiv.Perm.sign σ : ℝ) * (v.ofLp j₀)⁻¹ else 0)
    else (if j = σ i then 1 else 0)

private lemma rowSectionMat_det {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v.ofLp j₀ ≠ 0) :
    (rowSectionMat hd j₀ v).det = 1 := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ j₀
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let M' : Matrix (Fin d) (Fin d) ℝ := (rowSectionMat hd j₀ v).submatrix id σ
  have hM'_ut : M'.BlockTriangular id := fun i j hij ↦ by
    change rowSectionMat hd j₀ v i (σ j) = 0
    have hij' : j.val < i.val := hij
    have hne0 : i ≠ i0 := fun h ↦ by subst h; simp [i0] at hij'
    have hneji : j ≠ i := ne_of_lt hij
    have hσne : σ j ≠ σ i := fun h ↦ hneji (σ.injective h)
    dsimp only [rowSectionMat, Matrix.of_apply, σ, i0, i1]
    split_ifs <;> simp_all
  have hM'_det : M'.det = (Equiv.Perm.sign σ : ℝ) := by
    rw [Matrix.det_of_isUpperTriangular hM'_ut]
    have h01_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _ h01_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, M' i i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        change rowSectionMat hd j₀ v i (σ i) = 1
        dsimp only [i0, i1] at hi0 hi1
        dsimp only [rowSectionMat, Matrix.of_apply, σ]
        split_ifs <;> simp_all
    have hm0 : M' i0 i0 = v.ofLp j₀ := by
      change rowSectionMat hd j₀ v i0 (σ i0) = v.ofLp j₀
      simp [rowSectionMat, σ, i0]
    have hm1 : M' i1 i1 = (Equiv.Perm.sign σ : ℝ) * (v.ofLp j₀)⁻¹ := by
      change rowSectionMat hd j₀ v i1 (σ i1) = (Equiv.Perm.sign σ : ℝ) * (v.ofLp j₀)⁻¹
      dsimp only [rowSectionMat, Matrix.of_apply, σ, i0, i1]
      split_ifs <;> simp_all [hi01.symm]
    rw [hrest, mul_one, hm0, hm1]
    calc v.ofLp j₀ * ((Equiv.Perm.sign σ : ℝ) * (v.ofLp j₀)⁻¹)
        = (Equiv.Perm.sign σ : ℝ) * (v.ofLp j₀ * (v.ofLp j₀)⁻¹) := by ring
      _ = (Equiv.Perm.sign σ : ℝ) := by rw [mul_inv_cancel₀ hv, mul_one]
  have hperm : M'.det = (Equiv.Perm.sign σ : ℝ) * (rowSectionMat hd j₀ v).det := by
    have ht : M'ᵀ = (rowSectionMat hd j₀ v)ᵀ.submatrix σ id := by ext i j; rfl
    rw [← Matrix.det_transpose M', ht, Matrix.det_permute, Matrix.det_transpose]
  rw [hM'_det] at hperm
  have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  calc (rowSectionMat hd j₀ v).det
      = (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) * (rowSectionMat hd j₀ v).det) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) := by rw [← hperm]
    _ = 1 := hsq

private noncomputable def rowSectionSL {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v.ofLp j₀ ≠ 0) : SL(d, ℝ) :=
  ⟨rowSectionMat hd j₀ v, rowSectionMat_det hd j₀ hv⟩

private lemma rowSectionSL_row0 {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v.ofLp j₀ ≠ 0) (j : Fin d) :
    (rowSectionSL hd j₀ v hv).1 ⟨0, by omega⟩ j = v.ofLp j := by
  simp [rowSectionSL, rowSectionMat]

private lemma continuous_rowSection_on {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin d) :
    Continuous (fun v : {v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) // v.1.ofLp j₀ ≠ 0} ↦
      rowSectionSL hd j₀ v.1.1 v.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  have hproj_cont : ∀ k : Fin d,
      Continuous fun v : {v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) // v.1.ofLp j₀ ≠ 0} ↦
        v.1.1.ofLp k := fun k ↦
    (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  change Continuous fun v : {v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) // v.1.ofLp j₀ ≠ 0} ↦
    rowSectionMat hd j₀ v.1.1 i j
  dsimp only [rowSectionMat, Matrix.of_apply]
  split_ifs
  · exact hproj_cont j
  · exact continuous_const.mul ((hproj_cont j₀).inv₀ fun v ↦ v.2)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- For $d \ge 2$, the right-coset space
`Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d))` is canonically homeomorphic to
$\mathbb{R}^d \setminus \{0\}$, sending `[g]` to the $0$-th row of `g`. -/
noncomputable def rightCosetRowEquiv {d : ℕ} (hd : 2 ≤ d) :
    Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d)) ≃ₜ
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) where
  toFun := Quotient.lift (fun g : SL(d, ℝ) ↦
      ⟨WithLp.toLp 2 (g.1 ⟨0, by omega⟩), rowZero_ne_zero_of_sl (by omega) g⟩) fun a b hab ↦ by
    have hrow := (rightRel_rowStabilizer_iff (by omega) a b).mp hab
    exact Subtype.ext (by ext j; exact hrow j)
  invFun v := by
    classical
    have hex : ∃ j₀ : Fin d, v.1.ofLp j₀ ≠ 0 := by
      by_contra h; push Not at h
      exact v.2 (by ext j; exact h j)
    let j₀ := Classical.choose hex
    exact Quotient.mk'' (rowSectionSL hd j₀ v.1 (Classical.choose_spec hex))
  left_inv q := by
    induction q using Quotient.inductionOn' with | h g =>
    classical
    refine Quotient.sound' ((rightRel_rowStabilizer_iff (by omega) _ g).mpr fun j ↦ ?_)
    have hex : ∃ j₀ : Fin d, (WithLp.toLp 2 (g.1 ⟨0, by omega⟩)).ofLp j₀ ≠ 0 := by
      by_contra h; push Not at h
      exact rowZero_ne_zero_of_sl (by omega) g (by ext k; exact h k)
    exact rowSectionSL_row0 hd (Classical.choose hex) _ (Classical.choose_spec hex) j
  right_inv v := by
    classical
    apply Subtype.ext; ext j
    have hex : ∃ j₀ : Fin d, v.1.ofLp j₀ ≠ 0 := by
      by_contra h; push Not at h
      exact v.2 (by ext k; exact h k)
    exact rowSectionSL_row0 hd (Classical.choose hex) v.1 (Classical.choose_spec hex) j
  continuous_toFun := by
    have hraw : Continuous (fun g : SL(d, ℝ) ↦
        (⟨WithLp.toLp 2 (g.1 ⟨0, by omega⟩), rowZero_ne_zero_of_sl (by omega) g⟩ :
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))))) := by
      refine Continuous.subtype_mk ?_ _
      change Continuous fun g : SL(d, ℝ) ↦ WithLp.toLp 2 (fun j : Fin d ↦ g.1 ⟨0, by omega⟩ j)
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun j ↦ ((continuous_apply_apply (⟨0, by omega⟩ : Fin d) j).comp
          (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)))
    exact hraw.quotient_lift _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro v₀
    have hex : ∃ j₀ : Fin d, v₀.1.ofLp j₀ ≠ 0 := by
      by_contra h; push Not at h
      exact v₀.2 (by ext j; exact h j)
    obtain ⟨j₀, hj₀⟩ := hex
    let U : Set ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := {v | v.1.ofLp j₀ ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage
      ((EuclideanSpace.proj j₀).continuous.comp continuous_subtype_val)
    let fU : U → Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d)) :=
      fun v ↦ Quotient.mk'' (rowSectionSL hd j₀ v.1.1 v.2)
    have hfU_cont : Continuous fU := continuous_quotient_mk'.comp (continuous_rowSection_on hd j₀)
    let extF : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) →
        Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d)) :=
      Function.extend Subtype.val fU (fun _ ↦ Quotient.mk'' 1)
    have hfU_at : ContinuousAt extF v₀ := by
      have hemb : Topology.IsOpenEmbedding
          (Subtype.val : U → ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :=
        hU_open.isOpenEmbedding_subtypeVal
      have hcomp : extF ∘ (Subtype.val : U → ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) = fU := by
        funext x; exact Subtype.val_injective.extend_apply fU (fun _ ↦ Quotient.mk'' 1) x
      refine (hemb.continuousAt_iff (x := ⟨v₀, hj₀⟩)).mp ?_
      rw [hcomp]
      exact hfU_cont.continuousAt
    refine hfU_at.congr ?_
    filter_upwards [hU_open.mem_nhds hj₀] with v hv
    have hv' : v.1.ofLp j₀ ≠ 0 := hv
    have hval : extF v = fU ⟨v, hv'⟩ := Subtype.val_injective.extend_apply fU _ ⟨v, hv'⟩
    rw [hval]
    classical
    have hex_v : ∃ j₁ : Fin d, v.1.ofLp j₁ ≠ 0 := ⟨j₀, hv'⟩
    refine Quotient.sound' ((rightRel_rowStabilizer_iff (by omega) _ _).mpr fun j ↦ ?_)
    exact (rowSectionSL_row0 hd j₀ v.1 hv' j).trans
      (rowSectionSL_row0 hd (Classical.choose hex_v) v.1 (Classical.choose_spec hex_v) j).symm

/-- Evaluation of `PaperLib.Dynamics.rightCosetRowEquiv hd` on `Quotient.mk'' g`. -/
@[simp, grind =] theorem rightCosetRowEquiv_mk {d : ℕ} (hd : 2 ≤ d) (g : SL(d, ℝ)) :
    (rightCosetRowEquiv hd (Quotient.mk'' g) : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (g.1 ⟨0, by omega⟩) := by
  rw [rightCosetRowEquiv]; rfl

/-- Equivariance of `PaperLib.Dynamics.rightCosetRowEquiv hd`: `ContRepresentation.rightCosetMul`
intertwines with right vector-matrix multiplication (equivalently left action by `hᵀ`). -/
theorem rightCosetRowEquiv_rightCosetMul {d : ℕ} (hd : 2 ≤ d) (h : SL(d, ℝ))
    (q : Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d))) :
    (rightCosetRowEquiv hd (ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h q) :
        EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (h.1ᵀ.mulVec (rightCosetRowEquiv hd q : EuclideanSpace ℝ (Fin d)).ofLp) := by
  induction q using Quotient.inductionOn' with | h g =>
  rw [ContRepresentation.rightCosetMul_mk, rightCosetRowEquiv_mk, rightCosetRowEquiv_mk]
  ext i
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The right-coset quotient `Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d))` is a
`BorelSpace` for $d \ge 2$. -/
theorem borelSpace_rightCoset_rowStabilizer {d : ℕ} (hd : 2 ≤ d) :
    BorelSpace (Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d))) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    have hs_sl : MeasurableSet ((Quotient.mk'' : SL(d, ℝ) → _) ⁻¹' s) := hs
    let U : Fin d → Set ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := fun j₀ ↦ {v | v.1.ofLp j₀ ≠ 0}
    have hU_open : ∀ j₀ : Fin d, IsOpen (U j₀) := fun j₀ ↦
      isOpen_ne.preimage ((EuclideanSpace.proj j₀).continuous.comp continuous_subtype_val)
    have hU_cov : (⋃ j₀ : Fin d, U j₀) = Set.univ := by
      ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, Set.mem_ofPred_eq]
      by_contra h; push Not at h
      exact v.2 (by ext j; exact h j)
    let sec : ∀ j₀ : Fin d, U j₀ → SL(d, ℝ) := fun j₀ v ↦ rowSectionSL hd j₀ v.1.1 v.2
    have hsec_cont : ∀ j₀ : Fin d, Continuous (sec j₀) := continuous_rowSection_on hd
    have hsec_mk : ∀ (j₀ : Fin d) (v : U j₀),
        rightCosetRowEquiv hd (Quotient.mk'' (sec j₀ v)) = v.1 := fun j₀ v ↦ by
      apply Subtype.ext; ext j
      rw [rightCosetRowEquiv_mk]
      exact rowSectionSL_row0 hd j₀ v.1.1 v.2 j
    have himg_eq : rightCosetRowEquiv hd '' s =
        ⋃ j₀ : Fin d, Subtype.val '' ((sec j₀) ⁻¹' ((Quotient.mk'' : SL(d, ℝ) → _) ⁻¹' s)) := by
      ext v; simp only [Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨q, hqs, rfl⟩
        have hv_cov : rightCosetRowEquiv hd q ∈ ⋃ j₀ : Fin d, U j₀ := by rw [hU_cov]; trivial
        obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hv_cov
        refine ⟨j₀, ⟨rightCosetRowEquiv hd q, hj₀⟩, ?_, rfl⟩
        change Quotient.mk'' (sec j₀ ⟨rightCosetRowEquiv hd q, hj₀⟩) ∈ s
        have hq_eq : Quotient.mk'' (sec j₀ ⟨rightCosetRowEquiv hd q, hj₀⟩) = q :=
          (rightCosetRowEquiv hd).injective (hsec_mk j₀ _)
        rwa [hq_eq]
      · rintro ⟨j₀, v', hv's, rfl⟩
        exact ⟨Quotient.mk'' (sec j₀ v'), hv's, hsec_mk j₀ v'⟩
    have himg_meas : MeasurableSet (rightCosetRowEquiv hd '' s) := by
      rw [himg_eq]
      refine MeasurableSet.iUnion fun j₀ ↦ ?_
      have hpre_meas : MeasurableSet ((sec j₀) ⁻¹' ((Quotient.mk'' : SL(d, ℝ) → _) ⁻¹' s)) :=
        (hsec_cont j₀).measurable hs_sl
      exact MeasurableSet.subtype_image (hU_open j₀).measurableSet hpre_meas
    have hs_pre : s = rightCosetRowEquiv hd ⁻¹' (rightCosetRowEquiv hd '' s) :=
      ((rightCosetRowEquiv hd).preimage_image s).symm
    rw [hs_pre]
    have hmeas_b : @Measurable (Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) (borel _) (borel _) (rightCosetRowEquiv hd) :=
      (rightCosetRowEquiv hd).continuous.borel_measurable
    have himg_borel : @MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) (borel _)
        (rightCosetRowEquiv hd '' s) := by
      rwa [← BorelSpace.measurable_eq (α := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))))]
    exact hmeas_b himg_borel
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    change MeasurableSet ((Quotient.mk'' : SL(d, ℝ) → _) ⁻¹' U)
    exact (hU.preimage continuous_quotient_mk').measurableSet

end RightCosetRowEquiv

end PaperLib.Dynamics

end
