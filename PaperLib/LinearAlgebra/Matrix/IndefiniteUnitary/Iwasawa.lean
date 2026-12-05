module

public import PaperLib.LinearAlgebra.Matrix.IndefiniteUnitary.Basic
public import PaperLib.Topology.Algebra.SemidirectProduct

import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Instances.Matrix

/-!
# Siegel–Iwasawa Subgroup and Global Iwasawa Decomposition of $\mathrm{U}(n, n; \mathbb{C})$

This module develops the solvable Siegel–Iwasawa subgroup $P_n = N_n \rtimes S_n$ and the global
Iwasawa decomposition $\mathrm{U}(n, n; \mathbb{C}) \simeq_{\mathrm{top}} P_n \times K_n$ of the
split indefinite unitary group for all $n \in \mathbb{N}$.

## Main declarations

- `PaperLib.Matrix.posDiagLowerGroup`,
  `PaperLib.Matrix.existsUnique_posDiagLower_conjTranspose_mul_self`,
  `PaperLib.Matrix.existsUnique_posDiagLower_inv_conjTranspose_mul_inv`: positive-diagonal
  lower-triangular complex matrix group and Cholesky existence and uniqueness for positive-definite
  matrices.
- `PaperLib.Matrix.skewHermitianSubmodule`, `PaperLib.Matrix.isClosed_skewHermitianSubmodule`,
  `PaperLib.Matrix.hyperbolicCongruenceMulAut`: closed real skew-Hermitian subspace and congruence
  action.
- `PaperLib.Matrix.hyperbolicUnipotentSubgroup`,
  `PaperLib.Matrix.hyperbolicUnipotentContinuousMulEquiv`,
  `PaperLib.Matrix.hyperbolicLeviSubgroup`, `PaperLib.Matrix.hyperbolicLeviContinuousMulEquiv`,
  `PaperLib.Matrix.hyperbolicIwasawaSubgroup`,
  `PaperLib.Matrix.isClosed_hyperbolicIwasawaSubgroup`,
  `PaperLib.Matrix.hyperbolicUnipotentSubgroup_inf_hyperbolicLeviSubgroup`,
  `PaperLib.Matrix.hyperbolicUnipotentSubgroup_sup_hyperbolicLeviSubgroup`,
  `PaperLib.Matrix.hyperbolicIwasawaSubgroup_le_special`,
  `PaperLib.Matrix.hyperbolicIwasawaSubgroup_inf_hyperbolicCompactSubgroup`: subgroups
  $N_n, S_n, P_n \le \mathrm{U}(n, n; \mathbb{C})$ and their lattice, determinant, and topological
  properties.
- `PaperLib.Matrix.hyperbolicIwasawaMulEquivSemidirect`,
  `PaperLib.Matrix.hyperbolicIwasawaContinuousMulEquivSemidirect`: semidirect product isomorphism
  $P_n \simeq_{\mathrm{top}} \mathrm{Multiplicative}(\mathfrak{u}_n) \rtimes S_n$.
- `PaperLib.Matrix.existsUnique_hyperbolicIwasawa`, `PaperLib.Matrix.hyperbolicIwasawaFactorP`,
  `PaperLib.Matrix.hyperbolicIwasawaFactorK`, `PaperLib.Matrix.hyperbolicIwasawaHomeomorph`,
  `PaperLib.Matrix.eq_of_mul_conjTranspose_eq_of_mem_hyperbolicIwasawaSubgroup`,
  `PaperLib.Matrix.coe_hyperbolicIwasawaFactorP_splitHyperbolicForm_mul_conjTranspose`: global
  Iwasawa decomposition $\mathrm{U}(n, n; \mathbb{C}) \simeq_{\mathrm{top}} P_n \times K_n$ and
  Gram API.
- `PaperLib.Matrix.exists_mul_ne_comm_posDiagLowerGroup_two`,
  `PaperLib.Matrix.exists_mem_hyperbolicIwasawaSubgroup_two_notMem_factors`,
  `PaperLib.Matrix.hyperbolicIwasawaSubgroup_two_lt_special`: explicit nondegenerate $n = 2$
  witnesses.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Positive-diagonal lower-triangular group and complex Cholesky factorization -/

section PosDiagLowerGroup

/-- The group of $n \times n$ complex lower-triangular matrices with positive real diagonal
entries, realized as a submonoid of `Matrix (Fin n) (Fin n) ℂ`. -/
def posDiagLowerGroup (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {s | s.IsLowerTriangular ∧ ∀ i, 0 < (s i i).re ∧ (s i i).im = 0}
  one_mem' := ⟨blockTriangular_one, fun _ ↦ by simp⟩
  mul_mem' {s t} hs ht := ⟨hs.1.mul ht.1, fun i ↦ by
    rw [mul_apply_diag_of_isLowerTriangular hs.1 ht.1]
    simp only [Complex.mul_re, Complex.mul_im, (hs.2 i).2, (ht.2 i).2, mul_zero, zero_mul,
      sub_zero, add_zero]
    exact ⟨mul_pos (hs.2 i).1 (ht.2 i).1, trivial⟩⟩

/-- Definitional unfolding of the carrier of `PaperLib.Matrix.posDiagLowerGroup`. -/
theorem posDiagLowerGroup_def (n : ℕ) :
    (posDiagLowerGroup n : Set (Matrix (Fin n) (Fin n) ℂ)) =
      {s | s.IsLowerTriangular ∧ ∀ i, 0 < (s i i).re ∧ (s i i).im = 0} := by rfl

variable {n : ℕ}

@[grind =] theorem mem_posDiagLowerGroup_iff {s : Matrix (Fin n) (Fin n) ℂ} :
    s ∈ posDiagLowerGroup n ↔ s.IsLowerTriangular ∧ ∀ i, 0 < (s i i).re ∧ (s i i).im = 0 := by rfl

open scoped ComplexOrder in
/-- Characterization of `posDiagLowerGroup n` via `0 < s i i` in the complex partial order. -/
theorem mem_posDiagLowerGroup_iff_pos {s : Matrix (Fin n) (Fin n) ℂ} :
    s ∈ posDiagLowerGroup n ↔ s.IsLowerTriangular ∧ ∀ i, 0 < s i i := by
  simp only [mem_posDiagLowerGroup_iff, Complex.pos_iff, eq_comm (a := (0 : ℝ))]

private lemma diag_ofReal_re_of_mem {s : Matrix (Fin n) (Fin n) ℂ}
    (hs : s ∈ posDiagLowerGroup n) (i : Fin n) : ((s i i).re : ℂ) = s i i :=
  Complex.ext rfl (hs.2 i).2.symm

private lemma det_re_pos_im_zero_of_mem {s : Matrix (Fin n) (Fin n) ℂ}
    (hs : s ∈ posDiagLowerGroup n) : 0 < s.det.re ∧ s.det.im = 0 := by
  have hdet : s.det = ((∏ i : Fin n, (s i i).re : ℝ) : ℂ) := by
    rw [det_of_isLowerTriangular s hs.1, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (diag_ofReal_re_of_mem hs i).symm
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_pos fun i _ ↦ (hs.2 i).1, rfl⟩

private lemma isUnit_of_mem_posDiagLower {s : Matrix (Fin n) (Fin n) ℂ}
    (hs : s ∈ posDiagLowerGroup n) : IsUnit s :=
  (isUnit_iff_isUnit_det s).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦
    lt_irrefl 0 (h0 ▸ (det_re_pos_im_zero_of_mem hs).1)

/-- Nonsingular matrix inversion preserves `posDiagLowerGroup n`. -/
theorem inv_mem_posDiagLowerGroup {s : Matrix (Fin n) (Fin n) ℂ}
    (hs : s ∈ posDiagLowerGroup n) : s⁻¹ ∈ posDiagLowerGroup n := by
  have hu := isUnit_of_mem_posDiagLower hs
  let _ : Invertible s := hu.invertible
  have htri : s⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hs.1
  refine ⟨htri, fun i ↦ ?_⟩
  have hmul : s⁻¹ i i * s i i = 1 := by
    rw [← mul_apply_diag_of_isLowerTriangular htri hs.1,
      nonsing_inv_mul s ((isUnit_iff_isUnit_det s).mp hu), one_apply_eq]
  have hdiag : s⁻¹ i i = (((s i i).re)⁻¹ : ℝ) := by
    rw [eq_inv_of_mul_eq_one_left hmul]; nth_rw 1 [← diag_ofReal_re_of_mem hs i]
    rw [Complex.ofReal_inv]
  rw [hdiag, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨inv_pos.mpr (hs.2 i).1, rfl⟩

/-- Inversion on `posDiagLowerGroup n` induced by nonsingular matrix inversion. -/
noncomputable instance instInvPosDiagLowerGroup : Inv (posDiagLowerGroup n) where
  inv s := ⟨s.1⁻¹, inv_mem_posDiagLowerGroup s.2⟩

/-- Group structure on `posDiagLowerGroup n`. -/
noncomputable instance instGroupPosDiagLowerGroup : Group (posDiagLowerGroup n) where
  inv_mul_cancel s := by
    exact Subtype.ext <|
      nonsing_inv_mul s.1 ((isUnit_iff_isUnit_det s.1).mp (isUnit_of_mem_posDiagLower s.2))

namespace PosDiagLowerGroup

/-- Function coercion from `posDiagLowerGroup n` to matrix entries. -/
instance instCoeFun : CoeFun (posDiagLowerGroup n) fun _ ↦ Fin n → Fin n → ℂ where coe s := s.1

theorem ext_iff {s t : posDiagLowerGroup n} : s = t ↔ ∀ i j, s i j = t i j :=
  Subtype.ext_iff.trans Matrix.ext_iff.symm

@[ext] theorem ext {s t : posDiagLowerGroup n} (H : ∀ i j, s i j = t i j) : s = t := ext_iff.mpr H

theorem coe_one : ((1 : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) = 1 := by rfl

theorem coe_mul (s t : posDiagLowerGroup n) :
    ((s * t : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) = s.1 * t.1 := by rfl

/-- The matrix coercion of `s⁻¹ : posDiagLowerGroup n` is `s.1⁻¹`. -/
@[simp, grind =] theorem coe_inv (s : posDiagLowerGroup n) :
    ((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) = s.1⁻¹ := by rfl

@[simp] theorem one_apply (i j : Fin n) :
    (1 : posDiagLowerGroup n) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by rfl

@[simp] theorem mul_apply (s t : posDiagLowerGroup n) (i j : Fin n) :
    (s * t) i j = (s.1 * t.1) i j := by rfl

@[simp] theorem inv_apply (s : posDiagLowerGroup n) (i j : Fin n) :
    (s⁻¹ : posDiagLowerGroup n) i j = s.1⁻¹ i j := by rfl

/-- Every element of `posDiagLowerGroup n` is lower triangular. -/
theorem isLowerTriangular (s : posDiagLowerGroup n) : s.1.IsLowerTriangular := s.2.1

/-- Every diagonal entry of $s \in \mathrm{posDiagLowerGroup}\,n$ has positive real part. -/
theorem diag_re_pos (s : posDiagLowerGroup n) (i : Fin n) : 0 < (s i i).re := (s.2.2 i).1

/-- Every diagonal entry of $s \in \mathrm{posDiagLowerGroup}\,n$ has zero imaginary part. -/
theorem diag_im_eq_zero (s : posDiagLowerGroup n) (i : Fin n) : (s i i).im = 0 := (s.2.2 i).2

/-- Every element of `posDiagLowerGroup n` has positive real determinant. -/
theorem det_re_pos_and_im_eq_zero (s : posDiagLowerGroup n) :
    0 < (s : Matrix (Fin n) (Fin n) ℂ).det.re ∧ (s : Matrix (Fin n) (Fin n) ℂ).det.im = 0 :=
  det_re_pos_im_zero_of_mem s.2

/-- The determinant of $s \in \mathrm{posDiagLowerGroup}\,n$ is fixed under complex conjugation. -/
theorem conj_det (s : posDiagLowerGroup n) :
    star (s : Matrix (Fin n) (Fin n) ℂ).det = (s : Matrix (Fin n) (Fin n) ℂ).det :=
  Complex.conj_eq_iff_im.mpr (det_re_pos_and_im_eq_zero s).2

/-- Every element of `posDiagLowerGroup n` has nonzero determinant. -/
theorem det_ne_zero (s : posDiagLowerGroup n) : (s : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
  fun h0 ↦ lt_irrefl 0 (h0 ▸ (det_re_pos_and_im_eq_zero s).1)

/-- Every element of `posDiagLowerGroup n` is a unit in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isUnit_coe (s : posDiagLowerGroup n) : IsUnit (s : Matrix (Fin n) (Fin n) ℂ) :=
  isUnit_of_mem_posDiagLower s.2

@[simp] theorem coe_mul_inv (s : posDiagLowerGroup n) :
    (s : Matrix (Fin n) (Fin n) ℂ) * (s : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 := by
  rw [← coe_inv, ← coe_mul, mul_inv_cancel, coe_one]

@[simp] theorem coe_inv_mul (s : posDiagLowerGroup n) :
    (s : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (s : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← coe_inv, ← coe_mul, inv_mul_cancel, coe_one]

@[simp] theorem conjTranspose_mul_inv_conjTranspose (s : posDiagLowerGroup n) :
    (s : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((s : Matrix (Fin n) (Fin n) ℂ)⁻¹)ᴴ = 1 := by
  rw [← conjTranspose_mul, coe_inv_mul, conjTranspose_one]

@[simp] theorem inv_conjTranspose_mul_conjTranspose (s : posDiagLowerGroup n) :
    ((s : Matrix (Fin n) (Fin n) ℂ)⁻¹)ᴴ * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  rw [← conjTranspose_mul, coe_mul_inv, conjTranspose_one]

end PosDiagLowerGroup

/-- Inversion on `posDiagLowerGroup n` is continuous in the subspace topology. -/
instance instContinuousInvPosDiagLowerGroup : ContinuousInv (posDiagLowerGroup n) where
  continuous_inv := continuous_induced_rng.mpr <| continuous_iff_continuousAt.mpr fun s ↦
    continuous_subtype_val.continuousAt.matrix_inv (PosDiagLowerGroup.det_ne_zero s)

/-- `posDiagLowerGroup n` is a topological group. -/
instance instIsTopologicalGroupPosDiagLowerGroup : IsTopologicalGroup (posDiagLowerGroup n) where

/-- `posDiagLowerGroup n` is locally closed in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isLocallyClosed_posDiagLowerGroup (n : ℕ) :
    IsLocallyClosed (posDiagLowerGroup n : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hId : Continuous (id : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := continuous_id
  refine ⟨{s | ∀ i, 0 < (s i i).re}, {s | s.IsLowerTriangular ∧ ∀ i, (s i i).im = 0}, ?_, ?_, ?_⟩
  · simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (Complex.continuous_re.comp (hId.matrix_elem i i))
  · rw [Set.ofPred_and]
    refine (isClosed_setOfPred_blockTriangular (R := ℂ) (m := Fin n)
      (b := OrderDual.toDual)).inter ?_
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun i ↦
      isClosed_eq (Complex.continuous_im.comp (hId.matrix_elem i i)) continuous_const
  · ext s; simp only [SetLike.mem_coe, mem_posDiagLowerGroup_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, hd⟩ ↦ ⟨fun i ↦ (hd i).1, ht, fun i ↦ (hd i).2⟩,
      fun ⟨hp, ht, hi⟩ ↦ ⟨ht, fun i ↦ ⟨hp i, hi i⟩⟩⟩

/-- `posDiagLowerGroup n` is a locally compact topological space. -/
instance instLocallyCompactSpacePosDiagLowerGroup : LocallyCompactSpace (posDiagLowerGroup n) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  exact (isLocallyClosed_posDiagLowerGroup n).locallyCompactSpace

/-- `posDiagLowerGroup n` has a second-countable topology. -/
instance instSecondCountableTopologyPosDiagLowerGroup :
    SecondCountableTopology (posDiagLowerGroup n) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

open scoped ComplexOrder in
/-- A matrix in `posDiagLowerGroup n` that is also unitary equals the identity matrix. -/
theorem eq_one_of_mem_unitaryGroup_of_mem_posDiagLowerGroup {s : Matrix (Fin n) (Fin n) ℂ}
    (hs : s ∈ posDiagLowerGroup n) (hu : s ∈ unitaryGroup (Fin n) ℂ) : s = 1 := by
  have htri : sᴴ.IsUpperTriangular := fun i j hji ↦ by rw [conjTranspose_apply, hs.1 hji, star_zero]
  have hu' : sᴴ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact star_eq_conjTranspose s ▸ mem_unitaryGroup_iff'.mp hu
  have hpos : ∀ i, 0 < sᴴ i i := fun i ↦ by
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr (hs.2 i).2]
    exact (mem_posDiagLowerGroup_iff_pos.mp hs).2 i
  simpa only [conjTranspose_conjTranspose, conjTranspose_one] using
    congrArg conjTranspose (htri.eq_one_of_mem_unitaryGroup hu' hpos)

/-- Elements of `posDiagLowerGroup n` are uniquely determined by $s^{\mathrm{H}} s$. -/
theorem eq_of_conjTranspose_mul_self_eq_of_posDiagLowerGroup {s₁ s₂ : posDiagLowerGroup n}
    (h : (s₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (s₁ : Matrix (Fin n) (Fin n) ℂ) =
      (s₂ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (s₂ : Matrix (Fin n) (Fin n) ℂ)) : s₁ = s₂ := by
  let w : posDiagLowerGroup n := s₁ * s₂⁻¹
  have hwU : w.1 ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    calc w.1ᴴ * w.1 = s₂.1⁻¹ᴴ * (s₁.1ᴴ * s₁.1) * s₂.1⁻¹ := by
          simp only [w, PosDiagLowerGroup.coe_mul, PosDiagLowerGroup.coe_inv, conjTranspose_mul,
            Matrix.mul_assoc]
      _ = (s₂.1⁻¹ᴴ * s₂.1ᴴ) * (s₂.1 * s₂.1⁻¹) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = 1 := by simp
  exact mul_inv_eq_one.mp
    (Subtype.ext (eq_one_of_mem_unitaryGroup_of_mem_posDiagLowerGroup w.2 hwU))

open scoped ComplexOrder in
/-- **Dual Cholesky factorization in `posDiagLowerGroup n`**: every positive-definite complex
matrix $M$ admits a unique $s \in \mathrm{posDiagLowerGroup}\,n$ satisfying
$(s^{-1})^{\mathrm{H}} s^{-1} = M$. -/
theorem existsUnique_posDiagLower_inv_conjTranspose_mul_inv {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : ∃! s : posDiagLowerGroup n,
      ((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) = M := by
  obtain ⟨C, hCtri, hCpos, hCC⟩ := hM.inv.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hs_mem : Cᴴ ∈ posDiagLowerGroup n := mem_posDiagLowerGroup_iff_pos.mpr
    ⟨fun i j hij ↦ by
        rw [conjTranspose_apply, hCtri (OrderDual.toDual_lt_toDual.mp hij), star_zero],
      fun i ↦ by
        rw [conjTranspose_apply, Complex.star_def,
          Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (hCpos i)).2.symm]
        exact hCpos i⟩
  let s : posDiagLowerGroup n := ⟨Cᴴ, hs_mem⟩
  have hCu : IsUnit C := (isUnit_iff_isUnit_det C).mpr
    (isUnit_iff_ne_zero.mpr (hCtri.det_ne_zero_iff.mpr fun i ↦ (hCpos i).ne'))
  let _ : Invertible C := hCu.invertible; let _ : Invertible M := hM.isUnit.invertible
  have hs_eq : ((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      ((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) = M := by
    change (Cᴴ⁻¹)ᴴ * Cᴴ⁻¹ = M
    rw [← conjTranspose_nonsing_inv, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      ← mul_inv_rev Cᴴ C, hCC, inv_inv_of_invertible M]
  exact ⟨s, hs_eq, fun t ht ↦
    inv_injective (eq_of_conjTranspose_mul_self_eq_of_posDiagLowerGroup (ht.trans hs_eq.symm))⟩

open scoped ComplexOrder in
/-- **Cholesky factorization in `posDiagLowerGroup n`**: every positive-definite complex matrix $M$
admits a unique $s \in \mathrm{posDiagLowerGroup}\,n$ satisfying $s^{\mathrm{H}} s = M$. -/
theorem existsUnique_posDiagLower_conjTranspose_mul_self {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : ∃! s : posDiagLowerGroup n,
      (s : Matrix (Fin n) (Fin n) ℂ)ᴴ * (s : Matrix (Fin n) (Fin n) ℂ) = M := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_posDiagLower_inv_conjTranspose_mul_inv hM
  exact ⟨t⁻¹, ht, fun s hs ↦
    inv_injective (by simpa only [inv_inv] using huniq s⁻¹ (by simpa only [inv_inv] using hs))⟩

end PosDiagLowerGroup

/-! ### 2. Skew-Hermitian real submodule and hyperbolic congruence action -/

section SkewHermitian

/-- The real subspace $\mathfrak{u}_n = \{X \in M_n(\mathbb{C}) \mid X + X^{\mathrm{H}} = 0\}$ of
$n \times n$ complex skew-Hermitian matrices. -/
def skewHermitianSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X + Xᴴ = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y) + (X + Y)ᴴ = 0
    rw [conjTranspose_add, show X + Y + (Xᴴ + Yᴴ) = (X + Xᴴ) + (Y + Yᴴ) by abel, hX, hY, add_zero]
  smul_mem' r {X} hX := by
    change r • X + (r • X)ᴴ = 0; rw [conjTranspose_smul, star_trivial, ← smul_add, hX, smul_zero]

/-- Definitional unfolding of the carrier of `PaperLib.Matrix.skewHermitianSubmodule`. -/
theorem skewHermitianSubmodule_def (n : ℕ) :
    (skewHermitianSubmodule n : Set (Matrix (Fin n) (Fin n) ℂ)) = {X | X + Xᴴ = 0} := by rfl

variable {n : ℕ}

@[simp, grind =] theorem mem_skewHermitianSubmodule_iff {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ skewHermitianSubmodule n ↔ X + Xᴴ = 0 := by rfl

/-- Equivalent characterization $X^{\mathrm{H}} = -X$ of `skewHermitianSubmodule n`. -/
theorem mem_skewHermitianSubmodule_iff_conjTranspose_eq_neg {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ skewHermitianSubmodule n ↔ Xᴴ = -X := by
  rw [mem_skewHermitianSubmodule_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- Congruence $X \mapsto A X A^{\mathrm{H}}$ preserves `skewHermitianSubmodule n`. -/
theorem conj_mul_mem_skewHermitianSubmodule (A : Matrix (Fin n) (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ skewHermitianSubmodule n) :
    A * X * Aᴴ ∈ skewHermitianSubmodule n := by
  rw [mem_skewHermitianSubmodule_iff, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    show A * X * Aᴴ + A * Xᴴ * Aᴴ = A * (X + Xᴴ) * Aᴴ by simp [Matrix.mul_add, Matrix.add_mul],
    mem_skewHermitianSubmodule_iff.mp hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The real subspace `skewHermitianSubmodule n` is closed in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isClosed_skewHermitianSubmodule (n : ℕ) :
    IsClosed (skewHermitianSubmodule n : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  isClosed_eq (continuous_id.add continuous_id.matrix_conjTranspose) continuous_const

/-- `skewHermitianSubmodule n` is a locally compact space. -/
instance instLocallyCompactSpaceSkewHermitianSubmodule :
    LocallyCompactSpace (skewHermitianSubmodule n) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  exact (isClosed_skewHermitianSubmodule n).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- `skewHermitianSubmodule n` is second-countable. -/
instance instSecondCountableTopologySkewHermitianSubmodule :
    SecondCountableTopology (skewHermitianSubmodule n) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- `Multiplicative (skewHermitianSubmodule n)` is second-countable. -/
instance instSecondCountableTopologyMultiplicativeSkewHermitianSubmodule :
    SecondCountableTopology (Multiplicative (skewHermitianSubmodule n)) :=
  inferInstanceAs (SecondCountableTopology (skewHermitianSubmodule n))

private noncomputable def congruenceAddHom (s : posDiagLowerGroup n) :
    skewHermitianSubmodule n →+ skewHermitianSubmodule n where
  toFun X := ⟨s.1 * X.1 * s.1ᴴ, conj_mul_mem_skewHermitianSubmodule _ X.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])

private lemma congruenceAddHom_comp_apply (s t : posDiagLowerGroup n)
    (X : skewHermitianSubmodule n) :
    congruenceAddHom s (congruenceAddHom t X) = congruenceAddHom (s * t) X :=
  Subtype.ext (by simp [congruenceAddHom, conjTranspose_mul, Matrix.mul_assoc])

/-- The congruence group action of `posDiagLowerGroup n` on
`Multiplicative (skewHermitianSubmodule n)` given by $s \cdot X = s X s^{\mathrm{H}}$. -/
noncomputable def hyperbolicCongruenceMulAut (n : ℕ) :
    posDiagLowerGroup n →* MulAut (Multiplicative (skewHermitianSubmodule n)) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := congruenceAddHom s
      invFun := congruenceAddHom s⁻¹
      left_inv := fun X ↦ by
        rw [congruenceAddHom_comp_apply, inv_mul_cancel]
        exact Subtype.ext (by simp [congruenceAddHom])
      right_inv := fun X ↦ by
        rw [congruenceAddHom_comp_apply, mul_inv_cancel]
        exact Subtype.ext (by simp [congruenceAddHom])
      map_add' := (congruenceAddHom s).map_add }
  map_one' := MulEquiv.ext fun x ↦
    Multiplicative.toAdd.injective <| Subtype.ext <| by simp [congruenceAddHom]
  map_mul' s t := MulEquiv.ext fun x ↦
    Multiplicative.toAdd.injective (congruenceAddHom_comp_apply s t x.toAdd).symm

@[simp, grind =] theorem coe_toAdd_hyperbolicCongruenceMulAut_apply (s : posDiagLowerGroup n)
    (x : Multiplicative (skewHermitianSubmodule n)) :
    ((hyperbolicCongruenceMulAut n s x).toAdd : Matrix (Fin n) (Fin n) ℂ) =
      (s : Matrix (Fin n) (Fin n) ℂ) * (x.toAdd : Matrix (Fin n) (Fin n) ℂ) *
        (s : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rfl

@[simp, grind =] theorem hyperbolicCongruenceMulAut_ofAdd (s : posDiagLowerGroup n)
    (X : skewHermitianSubmodule n) :
    hyperbolicCongruenceMulAut n s (Multiplicative.ofAdd X) =
      Multiplicative.ofAdd ⟨(s : Matrix (Fin n) (Fin n) ℂ) * X.1 *
        (s : Matrix (Fin n) (Fin n) ℂ)ᴴ, conj_mul_mem_skewHermitianSubmodule _ X.2⟩ := by rfl

/-- The congruence action `hyperbolicCongruenceMulAut n` is jointly continuous. -/
instance instContinuousActionHyperbolicCongruenceMulAut :
    SemidirectProduct.ContinuousAction (hyperbolicCongruenceMulAut n) where
  continuous_apply := by
    have hs := continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst : posDiagLowerGroup n ×
        Multiplicative (skewHermitianSubmodule n) → _))
    have hx := continuous_subtype_val.comp (continuous_toAdd.comp
      (continuous_snd : Continuous (Prod.snd : posDiagLowerGroup n ×
        Multiplicative (skewHermitianSubmodule n) → _)))
    exact continuous_ofAdd.comp (((hs.mul hx).mul hs.matrix_conjTranspose).subtype_mk _)

end SkewHermitian

/-! ### 3. Subgroups $N_n, S_n, P_n \le \mathrm{U}(n, n; \mathbb{C})$ -/

section IwasawaSubgroups

variable {n : ℕ}

private lemma continuous_toBlocks₁₂ {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hf : Continuous f) :
    Continuous fun x ↦ (f x).toBlocks₁₂ :=
  continuous_matrix fun i j ↦ hf.matrix_elem (Sum.inl i) (Sum.inr j)

private lemma continuous_toBlocks₂₁ {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hf : Continuous f) :
    Continuous fun x ↦ (f x).toBlocks₂₁ :=
  continuous_matrix fun i j ↦ hf.matrix_elem (Sum.inr i) (Sum.inl j)

private lemma continuous_toBlocks₂₂ {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hf : Continuous f) :
    Continuous fun x ↦ (f x).toBlocks₂₂ :=
  continuous_matrix fun i j ↦ hf.matrix_elem (Sum.inr i) (Sum.inr j)

/-- A block transvection `fromBlocks 1 0 X 1` belongs to $\mathrm{U}(n, n; \mathbb{C})$ when $X$ is
skew-Hermitian. -/
theorem fromBlocks_unipotent_mem_hyperbolicUnitaryGroup {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ skewHermitianSubmodule n) :
    fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 X 1 ∈ hyperbolicUnitaryGroup n ℂ := by
  rw [mem_hyperbolicUnitaryGroup_iff_blocks]
  simp [add_comm Xᴴ X, mem_skewHermitianSubmodule_iff.mp hX]

/-- A Levi block-diagonal matrix `fromBlocks (s⁻¹)ᴴ 0 0 s` belongs to $\mathrm{U}(n, n; \mathbb{C})$
for every $s \in \mathrm{posDiagLowerGroup}\,n$. -/
theorem fromBlocks_levi_mem_hyperbolicUnitaryGroup (s : posDiagLowerGroup n) :
    fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
      (s : Matrix (Fin n) (Fin n) ℂ) ∈ hyperbolicUnitaryGroup n ℂ := by
  rw [mem_hyperbolicUnitaryGroup_iff_blocks]; simp

/-- A block lower-triangular matrix `fromBlocks (s⁻¹)ᴴ 0 X s` belongs to
$\mathrm{U}(n, n; \mathbb{C})$ whenever $s X^{\mathrm{H}} + X s^{\mathrm{H}} = 0$. -/
theorem fromBlocks_iwasawa_mem_hyperbolicUnitaryGroup (s : posDiagLowerGroup n)
    {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : (s : Matrix (Fin n) (Fin n) ℂ) * Xᴴ + X * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0) :
    fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X
      (s : Matrix (Fin n) (Fin n) ℂ) ∈ hyperbolicUnitaryGroup n ℂ := by
  rw [mem_hyperbolicUnitaryGroup_iff_blocks]; exact ⟨by simp, by simp, hX⟩

/-- The abelian unipotent radical $N_n \le \mathrm{U}(n, n; \mathbb{C})$ of matrices
$\mathrm{fromBlocks}\,1\,0\,X\,1$ with $X \in \mathrm{skewHermitianSubmodule}\,n$. -/
def hyperbolicUnipotentSubgroup (n : ℕ) : Subgroup (hyperbolicUnitaryGroup n ℂ) where
  carrier := {g | ∃ X ∈ skewHermitianSubmodule n,
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = fromBlocks 1 0 X 1}
  one_mem' := ⟨0, zero_mem _, by simp [← fromBlocks_one]⟩
  mul_mem' {g₁ g₂} := by
    rintro ⟨X₁, hX₁, hg₁⟩ ⟨X₂, hX₂, hg₂⟩; refine ⟨X₁ + X₂, add_mem hX₁ hX₂, ?_⟩
    change g₁.1 * g₂.1 = _; rw [hg₁, hg₂, fromBlocks_multiply]; simp
  inv_mem' {g} := by
    rintro ⟨X, hX, hg⟩
    let u : hyperbolicUnitaryGroup n ℂ :=
      ⟨fromBlocks 1 0 (-X) 1, fromBlocks_unipotent_mem_hyperbolicUnitaryGroup (neg_mem hX)⟩
    have hmul : g * u = 1 := Subtype.ext <| by
      change g.1 * u.1 = 1; rw [hg, fromBlocks_multiply]; simp [← fromBlocks_one]
    exact ⟨-X, neg_mem hX, congrArg Subtype.val (inv_eq_of_mul_eq_one_right hmul)⟩

/-- Definitional unfolding of the carrier of `PaperLib.Matrix.hyperbolicUnipotentSubgroup`. -/
theorem hyperbolicUnipotentSubgroup_def (n : ℕ) :
    (hyperbolicUnipotentSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) =
      {g : hyperbolicUnitaryGroup n ℂ | ∃ X ∈ skewHermitianSubmodule n,
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = fromBlocks 1 0 X 1} := by rfl

@[grind =] theorem mem_hyperbolicUnipotentSubgroup_iff {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicUnipotentSubgroup n ↔ ∃ X ∈ skewHermitianSubmodule n,
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = fromBlocks 1 0 X 1 := by rfl

/-- Block-projection characterization of membership in `hyperbolicUnipotentSubgroup n`. -/
theorem mem_hyperbolicUnipotentSubgroup_iff_toBlocks {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicUnipotentSubgroup n ↔
      g.1.toBlocks₁₁ = 1 ∧ g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₂ = 1 := by
  refine ⟨fun ⟨X, _, hg⟩ ↦ by rw [hg]; exact ⟨rfl, rfl, rfl⟩, fun ⟨h11, h12, h22⟩ ↦ ?_⟩
  have hfb : g.1 = fromBlocks 1 0 g.1.toBlocks₂₁ 1 := by
    nth_rw 1 [← fromBlocks_toBlocks g.1]; rw [h11, h12, h22]
  obtain ⟨_, _, hskew⟩ := mem_hyperbolicUnitaryGroup_iff_blocks.mp (hfb ▸ g.2)
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at hskew
  exact ⟨g.1.toBlocks₂₁, mem_skewHermitianSubmodule_iff.mpr (add_comm g.1.toBlocks₂₁ᴴ _ ▸ hskew),
    hfb⟩

/-- Group isomorphism $\mathrm{Multiplicative}(\mathfrak{u}_n) \simeq N_n$ sending
$X \mapsto \mathrm{fromBlocks}\,1\,0\,X\,1$. -/
def hyperbolicUnipotentMulEquiv (n : ℕ) :
    Multiplicative (skewHermitianSubmodule n) ≃* hyperbolicUnipotentSubgroup n where
  toFun x :=
    ⟨⟨fromBlocks 1 0 x.toAdd.1 1, fromBlocks_unipotent_mem_hyperbolicUnitaryGroup x.toAdd.2⟩,
      ⟨x.toAdd.1, x.toAdd.2, rfl⟩⟩
  invFun u := Multiplicative.ofAdd ⟨u.1.1.toBlocks₂₁, by
    obtain ⟨X, hX, hu⟩ := u.2; rwa [hu, toBlocks_fromBlocks₂₁]⟩
  left_inv _ := Multiplicative.toAdd.injective (Subtype.ext rfl)
  right_inv u := by
    obtain ⟨X, _, hu⟩ := u.2; apply Subtype.ext; apply Subtype.ext
    change fromBlocks 1 0 u.1.1.toBlocks₂₁ 1 = u.1.1; rw [hu, toBlocks_fromBlocks₂₁]
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    change fromBlocks 1 0 (x.toAdd.1 + y.toAdd.1) 1 =
      fromBlocks 1 0 x.toAdd.1 1 * fromBlocks 1 0 y.toAdd.1 1
    rw [fromBlocks_multiply]; simp

@[simp, grind =] theorem coe_hyperbolicUnipotentMulEquiv_apply
    (x : Multiplicative (skewHermitianSubmodule n)) :
    (hyperbolicUnipotentMulEquiv n x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      fromBlocks 1 0 (x.toAdd : Matrix (Fin n) (Fin n) ℂ) 1 := by rfl

@[simp, grind =] theorem coe_toAdd_hyperbolicUnipotentMulEquiv_symm_apply
    (u : hyperbolicUnipotentSubgroup n) :
    (((hyperbolicUnipotentMulEquiv n).symm u).toAdd : Matrix (Fin n) (Fin n) ℂ) =
      (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₁ := by rfl

/-- Topological group isomorphism $\mathrm{Multiplicative}(\mathfrak{u}_n) \simeq_{\mathrm{top}}
N_n$ upgrading `PaperLib.Matrix.hyperbolicUnipotentMulEquiv`. -/
def hyperbolicUnipotentContinuousMulEquiv (n : ℕ) :
    Multiplicative (skewHermitianSubmodule n) ≃ₜ* hyperbolicUnipotentSubgroup n where
  __ := hyperbolicUnipotentMulEquiv n
  continuous_toFun := ((Continuous.matrix_fromBlocks continuous_const continuous_const
    (continuous_subtype_val.comp continuous_toAdd) continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := continuous_ofAdd.comp
    ((continuous_toBlocks₂₁ (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

@[simp] theorem coe_toMulEquiv_hyperbolicUnipotentContinuousMulEquiv :
    ((hyperbolicUnipotentContinuousMulEquiv n :
      Multiplicative (skewHermitianSubmodule n) ≃* hyperbolicUnipotentSubgroup n)) =
      hyperbolicUnipotentMulEquiv n := by rfl

@[simp, grind =] theorem hyperbolicUnipotentContinuousMulEquiv_apply
    (x : Multiplicative (skewHermitianSubmodule n)) :
    hyperbolicUnipotentContinuousMulEquiv n x = hyperbolicUnipotentMulEquiv n x := by rfl

@[simp, grind =] theorem hyperbolicUnipotentContinuousMulEquiv_symm_apply
    (u : hyperbolicUnipotentSubgroup n) :
    (hyperbolicUnipotentContinuousMulEquiv n).symm u =
      (hyperbolicUnipotentMulEquiv n).symm u := by rfl

private lemma toBlocks₁₁_eq_inv_conjTranspose_of_toBlocks₁₂_eq_zero {g : hyperbolicUnitaryGroup n ℂ}
    (h12 : g.1.toBlocks₁₂ = 0) (s : posDiagLowerGroup n) (h22 : g.1.toBlocks₂₂ = s.1) :
    g.1.toBlocks₁₁ = s.1⁻¹ᴴ := by
  obtain ⟨hrel, _, _⟩ :=
    mem_hyperbolicUnitaryGroup_iff_blocks.mp ((fromBlocks_toBlocks g.1).symm ▸ g.2)
  rw [h12, h22, Matrix.zero_mul, zero_add] at hrel
  calc g.1.toBlocks₁₁ = g.1.toBlocks₁₁ * (s.1ᴴ * s.1⁻¹ᴴ) := by simp
    _ = (g.1.toBlocks₁₁ * s.1ᴴ) * s.1⁻¹ᴴ := by rw [Matrix.mul_assoc]
    _ = s.1⁻¹ᴴ := by rw [hrel, Matrix.one_mul]

/-- The solvable Levi subgroup $S_n \le \mathrm{U}(n, n; \mathbb{C})$ of block-diagonal matrices
$\mathrm{fromBlocks}\,(s^{-1})^{\mathrm{H}}\,0\,0\,s$ for $s \in \mathrm{posDiagLowerGroup}\,n$. -/
def hyperbolicLeviSubgroup (n : ℕ) : Subgroup (hyperbolicUnitaryGroup n ℂ) where
  carrier := {g | ∃ s : posDiagLowerGroup n, (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
    fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
      (s : Matrix (Fin n) (Fin n) ℂ)}
  one_mem' := ⟨1, by simp [← fromBlocks_one]⟩
  mul_mem' {g₁ g₂} := by
    rintro ⟨s₁, hg₁⟩ ⟨s₂, hg₂⟩; refine ⟨s₁ * s₂, ?_⟩
    change g₁.1 * g₂.1 = _; rw [hg₁, hg₂, fromBlocks_multiply, _root_.mul_inv_rev]
    simp [conjTranspose_mul]
  inv_mem' {g} := by
    rintro ⟨s, hg⟩
    let l : hyperbolicUnitaryGroup n ℂ := ⟨_, fromBlocks_levi_mem_hyperbolicUnitaryGroup s⁻¹⟩
    have hmul : g * l = 1 := Subtype.ext <| by
      change g.1 * l.1 = 1; rw [hg, fromBlocks_multiply]; simp [inv_inv, ← fromBlocks_one]
    exact ⟨s⁻¹, congrArg Subtype.val (inv_eq_of_mul_eq_one_right hmul)⟩

/-- Definitional unfolding of the carrier of `PaperLib.Matrix.hyperbolicLeviSubgroup`. -/
theorem hyperbolicLeviSubgroup_def (n : ℕ) :
    (hyperbolicLeviSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) =
      {g : hyperbolicUnitaryGroup n ℂ | ∃ s : posDiagLowerGroup n,
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
          fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
            (s : Matrix (Fin n) (Fin n) ℂ)} := by rfl

@[grind =] theorem mem_hyperbolicLeviSubgroup_iff {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicLeviSubgroup n ↔ ∃ s : posDiagLowerGroup n,
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
        fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
          (s : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Block-projection characterization of membership in `hyperbolicLeviSubgroup n`. -/
theorem mem_hyperbolicLeviSubgroup_iff_toBlocks {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicLeviSubgroup n ↔
      g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₁ = 0 ∧ g.1.toBlocks₂₂ ∈ posDiagLowerGroup n := by
  refine ⟨fun ⟨s, hg⟩ ↦ by rw [hg]; exact ⟨rfl, rfl, s.2⟩, fun ⟨h12, h21, h22⟩ ↦ ?_⟩
  let s : posDiagLowerGroup n := ⟨g.1.toBlocks₂₂, h22⟩
  refine ⟨s, ?_⟩; nth_rw 1 [← fromBlocks_toBlocks g.1]
  rw [toBlocks₁₁_eq_inv_conjTranspose_of_toBlocks₁₂_eq_zero h12 s rfl, h12, h21,
    ← PosDiagLowerGroup.coe_inv s]

/-- Group isomorphism $\mathrm{posDiagLowerGroup}\,n \simeq S_n$ sending
$s \mapsto \mathrm{fromBlocks}\,(s^{-1})^{\mathrm{H}}\,0\,0\,s$. -/
noncomputable def hyperbolicLeviMulEquiv (n : ℕ) :
    posDiagLowerGroup n ≃* hyperbolicLeviSubgroup n where
  toFun s := ⟨⟨fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
    (s : Matrix (Fin n) (Fin n) ℂ), fromBlocks_levi_mem_hyperbolicUnitaryGroup s⟩, ⟨s, rfl⟩⟩
  invFun l := ⟨l.1.1.toBlocks₂₂, (mem_hyperbolicLeviSubgroup_iff_toBlocks.mp l.2).2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv l := by
    obtain ⟨s, hl⟩ := l.2; apply Subtype.ext; apply Subtype.ext
    change fromBlocks l.1.1.toBlocks₂₂⁻¹ᴴ 0 0 l.1.1.toBlocks₂₂ = l.1.1
    rw [hl, toBlocks_fromBlocks₂₂, PosDiagLowerGroup.coe_inv]
  map_mul' s₁ s₂ := by
    apply Subtype.ext; apply Subtype.ext
    change fromBlocks ((((s₁ * s₂)⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
        ((s₁ * s₂ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) =
      fromBlocks s₁.1⁻¹ᴴ 0 0 s₁.1 * fromBlocks s₂.1⁻¹ᴴ 0 0 s₂.1
    rw [_root_.mul_inv_rev, fromBlocks_multiply]; simp [conjTranspose_mul]

@[simp, grind =] theorem coe_hyperbolicLeviMulEquiv_apply (s : posDiagLowerGroup n) :
    (hyperbolicLeviMulEquiv n s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0
        (s : Matrix (Fin n) (Fin n) ℂ) := by rfl

@[simp, grind =] theorem coe_hyperbolicLeviMulEquiv_symm_apply (l : hyperbolicLeviSubgroup n) :
    ((hyperbolicLeviMulEquiv n).symm l : Matrix (Fin n) (Fin n) ℂ) =
      (l : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₂ := by rfl

/-- Topological group isomorphism $\mathrm{posDiagLowerGroup}\,n \simeq_{\mathrm{top}} S_n$
upgrading `PaperLib.Matrix.hyperbolicLeviMulEquiv`. -/
noncomputable def hyperbolicLeviContinuousMulEquiv (n : ℕ) :
    posDiagLowerGroup n ≃ₜ* hyperbolicLeviSubgroup n where
  __ := hyperbolicLeviMulEquiv n
  continuous_toFun := ((Continuous.matrix_fromBlocks
    (continuous_subtype_val.comp continuous_inv).matrix_conjTranspose continuous_const
    continuous_const continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_toBlocks₂₂ (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

@[simp] theorem coe_toMulEquiv_hyperbolicLeviContinuousMulEquiv :
    ((hyperbolicLeviContinuousMulEquiv n : posDiagLowerGroup n ≃* hyperbolicLeviSubgroup n)) =
      hyperbolicLeviMulEquiv n := by rfl

@[simp, grind =] theorem hyperbolicLeviContinuousMulEquiv_apply (s : posDiagLowerGroup n) :
    hyperbolicLeviContinuousMulEquiv n s = hyperbolicLeviMulEquiv n s := by rfl

@[simp, grind =] theorem hyperbolicLeviContinuousMulEquiv_symm_apply
    (l : hyperbolicLeviSubgroup n) :
    (hyperbolicLeviContinuousMulEquiv n).symm l = (hyperbolicLeviMulEquiv n).symm l := by rfl

private lemma exists_iwasawa_blocks_iff {g : hyperbolicUnitaryGroup n ℂ} :
    (∃ (s : posDiagLowerGroup n) (X : Matrix (Fin n) (Fin n) ℂ),
      (s : Matrix (Fin n) (Fin n) ℂ) * Xᴴ + X * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0 ∧
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
          fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X
            (s : Matrix (Fin n) (Fin n) ℂ)) ↔
      g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₂ ∈ posDiagLowerGroup n := by
  refine ⟨fun ⟨s, X, _, hg⟩ ↦ by rw [hg]; exact ⟨rfl, s.2⟩, fun ⟨h12, h22⟩ ↦ ?_⟩
  let s : posDiagLowerGroup n := ⟨g.1.toBlocks₂₂, h22⟩
  obtain ⟨_, _, hskew⟩ :=
    mem_hyperbolicUnitaryGroup_iff_blocks.mp ((fromBlocks_toBlocks g.1).symm ▸ g.2)
  refine ⟨s, g.1.toBlocks₂₁, hskew, ?_⟩
  nth_rw 1 [← fromBlocks_toBlocks g.1]
  rw [toBlocks₁₁_eq_inv_conjTranspose_of_toBlocks₁₂_eq_zero h12 s rfl, h12,
    ← PosDiagLowerGroup.coe_inv s]

/-- The solvable Siegel–Iwasawa subgroup $P_n \le \mathrm{U}(n, n; \mathbb{C})$ of block matrices
$\mathrm{fromBlocks}\,(s^{-1})^{\mathrm{H}}\,0\,X\,s$ with $s \in \mathrm{posDiagLowerGroup}\,n$ and
$s X^{\mathrm{H}} + X s^{\mathrm{H}} = 0$. -/
def hyperbolicIwasawaSubgroup (n : ℕ) : Subgroup (hyperbolicUnitaryGroup n ℂ) where
  carrier := {g | ∃ (s : posDiagLowerGroup n) (X : Matrix (Fin n) (Fin n) ℂ),
    (s : Matrix (Fin n) (Fin n) ℂ) * Xᴴ + X * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0 ∧
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
        fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X
          (s : Matrix (Fin n) (Fin n) ℂ)}
  one_mem' := ⟨1, 0, by simp, by simp [← fromBlocks_one]⟩
  mul_mem' {g₁ g₂} := by
    rintro ⟨s₁, X₁, _, h₁⟩ ⟨s₂, X₂, _, h₂⟩
    rw [Set.mem_ofPred_eq, exists_iwasawa_blocks_iff]
    change (g₁.1 * g₂.1).toBlocks₁₂ = 0 ∧ (g₁.1 * g₂.1).toBlocks₂₂ ∈ posDiagLowerGroup n
    rw [h₁, h₂, fromBlocks_multiply]; simp [mul_mem s₁.2 s₂.2]
  inv_mem' {g} := by
    rintro ⟨s, X, _, h⟩
    rw [Set.mem_ofPred_eq, exists_iwasawa_blocks_iff, HyperbolicUnitaryGroup.coe_inv, h,
      splitHyperbolicForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp [inv_mem_posDiagLowerGroup s.2]

/-- Definitional unfolding of the carrier of `PaperLib.Matrix.hyperbolicIwasawaSubgroup`. -/
theorem hyperbolicIwasawaSubgroup_def (n : ℕ) :
    (hyperbolicIwasawaSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) =
      {g : hyperbolicUnitaryGroup n ℂ | ∃ (s : posDiagLowerGroup n) (X : Matrix (Fin n) (Fin n) ℂ),
        (s : Matrix (Fin n) (Fin n) ℂ) * Xᴴ + X * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0 ∧
          (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X
              (s : Matrix (Fin n) (Fin n) ℂ)} := by rfl

@[grind =] theorem mem_hyperbolicIwasawaSubgroup_iff {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicIwasawaSubgroup n ↔
      ∃ (s : posDiagLowerGroup n) (X : Matrix (Fin n) (Fin n) ℂ),
        (s : Matrix (Fin n) (Fin n) ℂ) * Xᴴ + X * (s : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0 ∧
          (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
            fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X
              (s : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Block-projection characterization of membership in `hyperbolicIwasawaSubgroup n`. -/
theorem mem_hyperbolicIwasawaSubgroup_iff_toBlocks {g : hyperbolicUnitaryGroup n ℂ} :
    g ∈ hyperbolicIwasawaSubgroup n ↔
      g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₂ ∈ posDiagLowerGroup n :=
  exists_iwasawa_blocks_iff

/-- The Siegel–Iwasawa subgroup $P_n$ is closed in $\mathrm{U}(n, n; \mathbb{C})$. -/
theorem isClosed_hyperbolicIwasawaSubgroup (n : ℕ) :
    IsClosed (hyperbolicIwasawaSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) := by
  have heq : (hyperbolicIwasawaSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) =
      {g | g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₂.IsLowerTriangular ∧
        (∀ i, 0 ≤ (g.1.toBlocks₂₂ i i).re) ∧ ∀ i, (g.1.toBlocks₂₂ i i).im = 0} := by
    ext g
    rw [SetLike.mem_coe, mem_hyperbolicIwasawaSubgroup_iff_toBlocks, mem_posDiagLowerGroup_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨h12, htri, hd⟩ ↦ ⟨h12, htri, fun i ↦ (hd i).1.le, fun i ↦ (hd i).2⟩,
      fun ⟨h12, htri, hnonneg, him⟩ ↦ ⟨h12, htri, fun i ↦ ⟨?_, him i⟩⟩⟩
    obtain ⟨hrel, _, _⟩ :=
      mem_hyperbolicUnitaryGroup_iff_blocks.mp ((fromBlocks_toBlocks g.1).symm ▸ g.2)
    rw [h12, Matrix.zero_mul, zero_add] at hrel
    have hdet : g.1.toBlocks₂₂.det ≠ 0 := fun h0 ↦ (zero_ne_one (α := ℂ)) <| by
      simpa [det_mul, det_conjTranspose, h0] using congrArg det hrel
    rw [det_of_isLowerTriangular _ htri] at hdet
    have hne := Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
    exact (hnonneg i).lt_of_ne fun hr0 ↦ hne (Complex.ext hr0.symm (him i))
  rw [heq]; simp only [Set.ofPred_and, Set.ofPred_forall]
  have h12 := continuous_toBlocks₁₂ (continuous_subtype_val (p := (· ∈ hyperbolicUnitaryGroup n ℂ)))
  have h22 := continuous_toBlocks₂₂ (continuous_subtype_val (p := (· ∈ hyperbolicUnitaryGroup n ℂ)))
  refine (isClosed_eq h12 continuous_const).inter <|
    ((isClosed_setOfPred_blockTriangular (b := OrderDual.toDual)).preimage h22).inter <|
    (isClosed_iInter fun i ↦
      isClosed_le continuous_const (Complex.continuous_re.comp (h22.matrix_elem i i))).inter
    (isClosed_iInter fun i ↦
      isClosed_eq (Complex.continuous_im.comp (h22.matrix_elem i i)) continuous_const)

/-- `hyperbolicIwasawaSubgroup n` is a locally compact space. -/
instance instLocallyCompactSpaceHyperbolicIwasawaSubgroup :
    LocallyCompactSpace (hyperbolicIwasawaSubgroup n) :=
  (isClosed_hyperbolicIwasawaSubgroup n).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The unipotent subgroup $N_n$ is contained in the Iwasawa subgroup $P_n$. -/
theorem hyperbolicUnipotentSubgroup_le_hyperbolicIwasawaSubgroup (n : ℕ) :
    hyperbolicUnipotentSubgroup n ≤ hyperbolicIwasawaSubgroup n := by
  rintro g ⟨X, hX, hg⟩
  exact ⟨1, X, by simpa [PosDiagLowerGroup.coe_one, add_comm] using hX,
    by simpa [PosDiagLowerGroup.coe_one] using hg⟩

/-- The Levi subgroup $S_n$ is contained in the Iwasawa subgroup $P_n$. -/
theorem hyperbolicLeviSubgroup_le_hyperbolicIwasawaSubgroup (n : ℕ) :
    hyperbolicLeviSubgroup n ≤ hyperbolicIwasawaSubgroup n := by
  rintro g ⟨s, hg⟩; exact ⟨s, 0, by simp, hg⟩

/-- The unipotent subgroup $N_n$ and Levi subgroup $S_n$ intersect trivially. -/
theorem hyperbolicUnipotentSubgroup_inf_hyperbolicLeviSubgroup (n : ℕ) :
    hyperbolicUnipotentSubgroup n ⊓ hyperbolicLeviSubgroup n = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨⟨X, _, hgN⟩, hgS⟩
  have h21 := (mem_hyperbolicLeviSubgroup_iff_toBlocks.mp hgS).2.1
  rw [hgN, toBlocks_fromBlocks₂₁] at h21
  exact Subtype.ext (by rw [HyperbolicUnitaryGroup.coe_one, hgN, h21, fromBlocks_one])

/-- The subgroups $N_n$ and $S_n$ generate the Iwasawa subgroup $P_n$. -/
theorem hyperbolicUnipotentSubgroup_sup_hyperbolicLeviSubgroup (n : ℕ) :
    hyperbolicUnipotentSubgroup n ⊔ hyperbolicLeviSubgroup n = hyperbolicIwasawaSubgroup n := by
  refine le_antisymm (sup_le (hyperbolicUnipotentSubgroup_le_hyperbolicIwasawaSubgroup n)
    (hyperbolicLeviSubgroup_le_hyperbolicIwasawaSubgroup n)) fun g ⟨s, X, hX, hg⟩ ↦ ?_
  have hY : X * s.1ᴴ ∈ skewHermitianSubmodule n := by
    rw [mem_skewHermitianSubmodule_iff, conjTranspose_mul, conjTranspose_conjTranspose, add_comm]
    exact hX
  let u : hyperbolicUnitaryGroup n ℂ :=
    ⟨fromBlocks 1 0 (X * s.1ᴴ) 1, fromBlocks_unipotent_mem_hyperbolicUnitaryGroup hY⟩
  let l : hyperbolicUnitaryGroup n ℂ :=
    ⟨fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 0 s.1,
      fromBlocks_levi_mem_hyperbolicUnitaryGroup s⟩
  have hprod : u * l = g := Subtype.ext <| by
    change u.1 * l.1 = g.1; rw [hg, fromBlocks_multiply]; simp [Matrix.mul_assoc]
  exact hprod ▸ Subgroup.mul_mem_sup ⟨X * s.1ᴴ, hY, rfl⟩ ⟨s, rfl⟩

/-- Every element of the Iwasawa subgroup $P_n$ has determinant $1$, so $P_n \le
\mathrm{SU}(n, n; \mathbb{C})$. -/
theorem hyperbolicIwasawaSubgroup_le_special (n : ℕ) :
    hyperbolicIwasawaSubgroup n ≤ specialHyperbolicUnitaryGroup n ℂ := by
  rintro g ⟨s, X, _, hg⟩
  rw [mem_specialHyperbolicUnitaryGroup_iff, hg, det_fromBlocks_zero₁₂, det_conjTranspose,
    PosDiagLowerGroup.conj_det s⁻¹, ← det_mul, PosDiagLowerGroup.coe_inv,
    PosDiagLowerGroup.coe_inv_mul, det_one]

/-- The Iwasawa subgroup $P_n$ and maximal compact subgroup $K_n$ intersect trivially. -/
theorem hyperbolicIwasawaSubgroup_inf_hyperbolicCompactSubgroup (n : ℕ) :
    hyperbolicIwasawaSubgroup n ⊓ hyperbolicCompactSubgroup n ℂ = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨⟨s, X, _, hg⟩, hk⟩
  have hg' : fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X s.1 ∈
      hyperbolicUnitaryGroup n ℂ := hg ▸ g.2
  have heq : (⟨_, hg'⟩ : hyperbolicUnitaryGroup n ℂ) = g := Subtype.ext hg.symm
  obtain ⟨h11, h12, hnorm, _⟩ :=
    (fromBlocks_mem_hyperbolicCompactSubgroup_iff hg').mp (heq.symm ▸ hk)
  have hsU : s.1 ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simpa only [h11, conjTranspose_zero, Matrix.mul_zero, add_zero] using hnorm
  have hs1 : s = 1 := Subtype.ext (eq_one_of_mem_unitaryGroup_of_mem_posDiagLowerGroup s.2 hsU)
  exact Subtype.ext <| by
    rw [HyperbolicUnitaryGroup.coe_one, hg, hs1, h12.symm]; simp [← fromBlocks_one]

end IwasawaSubgroups

/-! ### 4. Semidirect product isomorphism $P_n \simeq \mathrm{Multiplicative}(\mathfrak{u}_n)
\rtimes S_n$ -/

section SemidirectProduct

variable {n : ℕ}

private lemma toBlocks₂₁_mul_toBlocks₂₂_conjTranspose_mem_skewHermitian
    (p : hyperbolicIwasawaSubgroup n) :
    p.1.1.toBlocks₂₁ * p.1.1.toBlocks₂₂ᴴ ∈ skewHermitianSubmodule n := by
  obtain ⟨s, X, hX, hp⟩ := p.2
  rw [hp, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, mem_skewHermitianSubmodule_iff,
    conjTranspose_mul, conjTranspose_conjTranspose, add_comm]
  exact hX

private lemma skewHermitian_mul_inv_conjTranspose_rel (X : skewHermitianSubmodule n)
    (s : posDiagLowerGroup n) :
    s.1 * (X.1 * (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ))ᴴ +
      (X.1 * (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ)) * s.1ᴴ = 0 := by
  rw [PosDiagLowerGroup.coe_inv, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc s.1, PosDiagLowerGroup.coe_mul_inv, Matrix.one_mul,
    Matrix.mul_assoc X.1, PosDiagLowerGroup.inv_conjTranspose_mul_conjTranspose,
    Matrix.mul_one, add_comm]
  exact X.2

/-- Canonical group isomorphism $P_n \simeq \mathrm{Multiplicative}(\mathfrak{u}_n) \rtimes S_n$
sending $\mathrm{fromBlocks}\,(s^{-1})^{\mathrm{H}}\,0\,X\,s \mapsto
(\mathrm{ofAdd}(X s^{\mathrm{H}}), s)$, with inverse $(\mathrm{ofAdd}\,Y, s) \mapsto
\mathrm{fromBlocks}\,(s^{-1})^{\mathrm{H}}\,0\,(Y (s^{-1})^{\mathrm{H}})\,s$. -/
noncomputable def hyperbolicIwasawaMulEquivSemidirect (n : ℕ) :
    hyperbolicIwasawaSubgroup n ≃*
      Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
        posDiagLowerGroup n where
  toFun p := ⟨Multiplicative.ofAdd ⟨p.1.1.toBlocks₂₁ * p.1.1.toBlocks₂₂ᴴ,
      toBlocks₂₁_mul_toBlocks₂₂_conjTranspose_mem_skewHermitian p⟩,
    ⟨p.1.1.toBlocks₂₂, (mem_hyperbolicIwasawaSubgroup_iff_toBlocks.mp p.2).2⟩⟩
  invFun q :=
    let s := q.right
    let X := q.left.toAdd.1 * (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    have hrel := skewHermitian_mul_inv_conjTranspose_rel q.left.toAdd s
    ⟨⟨fromBlocks (((s⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0 X s.1,
        fromBlocks_iwasawa_mem_hyperbolicUnitaryGroup s hrel⟩, ⟨s, X, hrel, rfl⟩⟩
  left_inv p := by
    obtain ⟨s, X, _, hp⟩ := p.2; apply Subtype.ext; apply Subtype.ext
    change fromBlocks p.1.1.toBlocks₂₂⁻¹ᴴ 0
      ((p.1.1.toBlocks₂₁ * p.1.1.toBlocks₂₂ᴴ) * p.1.1.toBlocks₂₂⁻¹ᴴ) p.1.1.toBlocks₂₂ = p.1.1
    rw [hp, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_assoc,
      PosDiagLowerGroup.conjTranspose_mul_inv_conjTranspose, Matrix.mul_one,
      PosDiagLowerGroup.coe_inv]
  right_inv q := SemidirectProduct.ext
    (Multiplicative.toAdd.injective <| Subtype.ext <| by
      change (q.left.toAdd.1 * q.right.1⁻¹ᴴ) * q.right.1ᴴ = q.left.toAdd.1
      rw [Matrix.mul_assoc, PosDiagLowerGroup.inv_conjTranspose_mul_conjTranspose, Matrix.mul_one])
    (Subtype.ext rfl)
  map_mul' p₁ p₂ := by
    obtain ⟨s₁, X₁, _, hp₁⟩ := p₁.2; obtain ⟨s₂, X₂, _, hp₂⟩ := p₂.2
    have hmul : (p₁ * p₂ : hyperbolicIwasawaSubgroup n).1.1 =
        fromBlocks ((((s₁ * s₂)⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0
          (X₁ * (((s₂⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) + s₁.1 * X₂)
          ((s₁ * s₂ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ) := by
      change p₁.1.1 * p₂.1.1 = _
      rw [hp₁, hp₂, fromBlocks_multiply, _root_.mul_inv_rev]; simp [conjTranspose_mul]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective <| Subtype.ext ?_) (Subtype.ext ?_)
    · change (p₁ * p₂).1.1.toBlocks₂₁ * (p₁ * p₂).1.1.toBlocks₂₂ᴴ =
        (p₁.1.1.toBlocks₂₁ * p₁.1.1.toBlocks₂₂ᴴ) +
          p₁.1.1.toBlocks₂₂ * (p₂.1.1.toBlocks₂₁ * p₂.1.1.toBlocks₂₂ᴴ) * p₁.1.1.toBlocks₂₂ᴴ
      rw [hmul, hp₁, hp₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
        PosDiagLowerGroup.coe_mul, conjTranspose_mul, Matrix.add_mul, PosDiagLowerGroup.coe_inv]
      have hc : X₁ * s₂.1⁻¹ᴴ * (s₂.1ᴴ * s₁.1ᴴ) = X₁ * s₁.1ᴴ := by
        rw [Matrix.mul_assoc X₁, ← Matrix.mul_assoc s₂.1⁻¹ᴴ,
          PosDiagLowerGroup.inv_conjTranspose_mul_conjTranspose, Matrix.one_mul]
      rw [hc]; simp only [Matrix.mul_assoc]
    · change (p₁ * p₂).1.1.toBlocks₂₂ = p₁.1.1.toBlocks₂₂ * p₂.1.1.toBlocks₂₂
      rw [hmul, hp₁, hp₂, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂,
        PosDiagLowerGroup.coe_mul]

@[simp, grind =] theorem coe_toAdd_left_hyperbolicIwasawaMulEquivSemidirect_apply
    (p : hyperbolicIwasawaSubgroup n) :
    (((hyperbolicIwasawaMulEquivSemidirect n p).left).toAdd : Matrix (Fin n) (Fin n) ℂ) =
      (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₁ *
        ((p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₂)ᴴ := by rfl

@[simp, grind =] theorem coe_right_hyperbolicIwasawaMulEquivSemidirect_apply
    (p : hyperbolicIwasawaSubgroup n) :
    ((hyperbolicIwasawaMulEquivSemidirect n p).right : Matrix (Fin n) (Fin n) ℂ) =
      (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₂₂ := by rfl

@[simp, grind =] theorem coe_hyperbolicIwasawaMulEquivSemidirect_symm_apply
    (q : Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
      posDiagLowerGroup n) :
    ((hyperbolicIwasawaMulEquivSemidirect n).symm q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      fromBlocks (((q.right⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) 0
        ((q.left.toAdd : Matrix (Fin n) (Fin n) ℂ) *
          (((q.right⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ))
        (q.right : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Compatibility of `hyperbolicIwasawaMulEquivSemidirect.symm` with `SemidirectProduct.inl`. -/
@[simp, grind =] theorem hyperbolicIwasawaMulEquivSemidirect_symm_inl
    (x : Multiplicative (skewHermitianSubmodule n)) :
    (hyperbolicIwasawaMulEquivSemidirect n).symm (SemidirectProduct.inl x) =
      Subgroup.inclusion (hyperbolicUnipotentSubgroup_le_hyperbolicIwasawaSubgroup n)
        (hyperbolicUnipotentMulEquiv n x) := by apply Subtype.ext; apply Subtype.ext; simp

/-- Compatibility of `hyperbolicIwasawaMulEquivSemidirect.symm` with `SemidirectProduct.inr`. -/
@[simp, grind =] theorem hyperbolicIwasawaMulEquivSemidirect_symm_inr (s : posDiagLowerGroup n) :
    (hyperbolicIwasawaMulEquivSemidirect n).symm (SemidirectProduct.inr s) =
      Subgroup.inclusion (hyperbolicLeviSubgroup_le_hyperbolicIwasawaSubgroup n)
        (hyperbolicLeviMulEquiv n s) := by apply Subtype.ext; apply Subtype.ext; simp

@[simp, grind =] theorem hyperbolicIwasawaMulEquivSemidirect_inclusion_unipotent
    (u : hyperbolicUnipotentSubgroup n) :
    hyperbolicIwasawaMulEquivSemidirect n
      (Subgroup.inclusion (hyperbolicUnipotentSubgroup_le_hyperbolicIwasawaSubgroup n) u) =
      SemidirectProduct.inl ((hyperbolicUnipotentMulEquiv n).symm u) := by
  apply (hyperbolicIwasawaMulEquivSemidirect n).symm.injective; simp

@[simp, grind =] theorem hyperbolicIwasawaMulEquivSemidirect_inclusion_levi
    (l : hyperbolicLeviSubgroup n) :
    hyperbolicIwasawaMulEquivSemidirect n
      (Subgroup.inclusion (hyperbolicLeviSubgroup_le_hyperbolicIwasawaSubgroup n) l) =
      SemidirectProduct.inr ((hyperbolicLeviMulEquiv n).symm l) := by
  apply (hyperbolicIwasawaMulEquivSemidirect n).symm.injective; simp

/-- Topological group isomorphism
$P_n \simeq_{\mathrm{top}} \mathrm{Multiplicative}(\mathfrak{u}_n) \rtimes S_n$ upgrading
`PaperLib.Matrix.hyperbolicIwasawaMulEquivSemidirect`. -/
noncomputable def hyperbolicIwasawaContinuousMulEquivSemidirect (n : ℕ) :
    hyperbolicIwasawaSubgroup n ≃ₜ*
      Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
        posDiagLowerGroup n where
  __ := hyperbolicIwasawaMulEquivSemidirect n
  continuous_toFun := by
    have hM : Continuous fun p : hyperbolicIwasawaSubgroup n ↦ p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hleft : Continuous fun p : hyperbolicIwasawaSubgroup n ↦
        Multiplicative.ofAdd (⟨p.1.1.toBlocks₂₁ * p.1.1.toBlocks₂₂ᴴ,
          toBlocks₂₁_mul_toBlocks₂₂_conjTranspose_mem_skewHermitian p⟩ :
          skewHermitianSubmodule n) :=
      continuous_ofAdd.comp
        (((continuous_toBlocks₂₁ hM).mul (continuous_toBlocks₂₂ hM).matrix_conjTranspose).subtype_mk
          _)
    exact SemidirectProduct.continuous_mk hleft ((continuous_toBlocks₂₂ hM).subtype_mk _)
  continuous_invFun := by
    let Q := Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
      posDiagLowerGroup n
    have hs : Continuous fun q : Q ↦ (q.right : Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val.comp SemidirectProduct.continuous_right
    have hinvH : Continuous fun q : Q ↦
        (((q.right⁻¹ : posDiagLowerGroup n) : Matrix (Fin n) (Fin n) ℂ)ᴴ) :=
      (continuous_subtype_val.comp SemidirectProduct.continuous_right.inv).matrix_conjTranspose
    have hx : Continuous fun q : Q ↦ (q.left.toAdd : Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val.comp (continuous_toAdd.comp SemidirectProduct.continuous_left)
    exact ((Continuous.matrix_fromBlocks hinvH continuous_const (hx.mul hinvH) hs).subtype_mk
      _).subtype_mk _

@[simp] theorem coe_toMulEquiv_hyperbolicIwasawaContinuousMulEquivSemidirect :
    ((hyperbolicIwasawaContinuousMulEquivSemidirect n :
      hyperbolicIwasawaSubgroup n ≃*
        Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
          posDiagLowerGroup n)) = hyperbolicIwasawaMulEquivSemidirect n := by rfl

@[simp, grind =] theorem hyperbolicIwasawaContinuousMulEquivSemidirect_apply
    (p : hyperbolicIwasawaSubgroup n) :
    hyperbolicIwasawaContinuousMulEquivSemidirect n p =
      hyperbolicIwasawaMulEquivSemidirect n p := by rfl

@[simp, grind =] theorem hyperbolicIwasawaContinuousMulEquivSemidirect_symm_apply
    (q : Multiplicative (skewHermitianSubmodule n) ⋊[hyperbolicCongruenceMulAut n]
      posDiagLowerGroup n) :
    (hyperbolicIwasawaContinuousMulEquivSemidirect n).symm q =
      (hyperbolicIwasawaMulEquivSemidirect n).symm q := by rfl

end SemidirectProduct

/-! ### 5. Global Iwasawa decomposition $\mathrm{U}(n, n; \mathbb{C}) \simeq_{\mathrm{top}}
P_n \times K_n$ -/

section GlobalIwasawa

open scoped ComplexOrder in
private lemma posDef_topRow_gram {n : ℕ} (g : hyperbolicUnitaryGroup n ℂ) :
    (g.1.toBlocks₁₁ * g.1.toBlocks₁₁ᴴ + g.1.toBlocks₁₂ * g.1.toBlocks₁₂ᴴ).PosDef := by
  have hu : IsUnit g.1 :=
    isUnit_iff_exists.mpr ⟨_, mul_hyperbolicInv_eq_one g.2, hyperbolicInv_mul_eq_one g.2⟩
  have hsub :=
    (PosDef.mul_conjTranspose_self g.1 (vecMul_injective_of_isUnit hu)).submatrix Sum.inl_injective
  have heq : (g.1 * g.1ᴴ).submatrix Sum.inl Sum.inl =
      g.1.toBlocks₁₁ * g.1.toBlocks₁₁ᴴ + g.1.toBlocks₁₂ * g.1.toBlocks₁₂ᴴ := by
    change (g.1 * g.1ᴴ).toBlocks₁₁ = _; conv_lhs => rw [← fromBlocks_toBlocks g.1]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; rfl
  rwa [← heq]

/-- **Global Iwasawa decomposition of $\mathrm{U}(n, n; \mathbb{C})$**: every $g \in
\mathrm{U}(n, n; \mathbb{C})$ factors uniquely as $g = p k$ with $p \in P_n$ and $k \in K_n$. -/
theorem existsUnique_hyperbolicIwasawa (n : ℕ) (g : hyperbolicUnitaryGroup n ℂ) :
    ∃! pk : hyperbolicIwasawaSubgroup n × hyperbolicCompactSubgroup n ℂ,
      (pk.1 : hyperbolicUnitaryGroup n ℂ) * (pk.2 : hyperbolicUnitaryGroup n ℂ) = g := by
  open scoped ComplexOrder in
  obtain ⟨s, hs, _⟩ := existsUnique_posDiagLower_inv_conjTranspose_mul_inv (posDef_topRow_gram g)
  obtain ⟨hg_rel, hg_orth, _⟩ :=
    mem_hyperbolicUnitaryGroup_iff_blocks.mp ((fromBlocks_toBlocks g.1).symm ▸ g.2)
  let α := s.1ᴴ * g.1.toBlocks₁₁; let β := s.1ᴴ * g.1.toBlocks₁₂
  have hnorm : α * αᴴ + β * βᴴ = 1 := by
    rw [show α * αᴴ + β * βᴴ =
        s.1ᴴ * (g.1.toBlocks₁₁ * g.1.toBlocks₁₁ᴴ + g.1.toBlocks₁₂ * g.1.toBlocks₁₂ᴴ) * s.1 by
          simp [α, β, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
      ← hs, PosDiagLowerGroup.coe_inv]
    calc s.1ᴴ * (s.1⁻¹ᴴ * s.1⁻¹) * s.1 = (s.1ᴴ * s.1⁻¹ᴴ) * (s.1⁻¹ * s.1) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by simp
  have horth : α * βᴴ + β * αᴴ = 0 := by
    rw [show α * βᴴ + β * αᴴ =
        s.1ᴴ * (g.1.toBlocks₁₁ * g.1.toBlocks₁₂ᴴ + g.1.toBlocks₁₂ * g.1.toBlocks₁₁ᴴ) * s.1 by
          simp [α, β, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
      hg_orth, Matrix.mul_zero, Matrix.zero_mul]
  have hk_memU := fromBlocks_symm_mem_hyperbolicUnitaryGroup hnorm horth
  let k : hyperbolicCompactSubgroup n ℂ := ⟨⟨fromBlocks α β β α, hk_memU⟩,
    (fromBlocks_mem_hyperbolicCompactSubgroup_iff hk_memU).mpr ⟨rfl, rfl, hnorm, horth⟩⟩
  let p₀ : hyperbolicUnitaryGroup n ℂ := g * (k : hyperbolicUnitaryGroup n ℂ)⁻¹
  have hk_inv : ((k : hyperbolicUnitaryGroup n ℂ)⁻¹ : hyperbolicUnitaryGroup n ℂ).1 =
      fromBlocks αᴴ βᴴ βᴴ αᴴ := by
    let k_inv : hyperbolicUnitaryGroup n ℂ := ⟨fromBlocks αᴴ βᴴ βᴴ αᴴ,
      fromBlocks_conjTranspose α β β α ▸ conjTranspose_mem_hyperbolicUnitaryGroup_iff.mpr hk_memU⟩
    have hmul : (k : hyperbolicUnitaryGroup n ℂ) * k_inv = 1 := Subtype.ext <| by
      change fromBlocks α β β α * fromBlocks αᴴ βᴴ βᴴ αᴴ = 1
      rw [← fromBlocks_conjTranspose]
      exact mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose.mp k.2
    exact congrArg Subtype.val (inv_eq_of_mul_eq_one_right hmul)
  have hp_blocks : p₀.1 = fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ *
      fromBlocks αᴴ βᴴ βᴴ αᴴ := by
    change g.1 * ((k : hyperbolicUnitaryGroup n ℂ)⁻¹).1 = _; rw [hk_inv, fromBlocks_toBlocks g.1]
  have hp_mem : p₀ ∈ hyperbolicIwasawaSubgroup n := by
    rw [mem_hyperbolicIwasawaSubgroup_iff_toBlocks, hp_blocks, fromBlocks_multiply,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
    have hrel' : g.1.toBlocks₂₁ * g.1.toBlocks₁₂ᴴ + g.1.toBlocks₂₂ * g.1.toBlocks₁₁ᴴ = 1 := by
      simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_one] using congrArg conjTranspose hg_rel
    refine ⟨?_, ?_⟩
    · rw [show g.1.toBlocks₁₁ * βᴴ + g.1.toBlocks₁₂ * αᴴ =
        (g.1.toBlocks₁₁ * g.1.toBlocks₁₂ᴴ + g.1.toBlocks₁₂ * g.1.toBlocks₁₁ᴴ) * s.1 by
          simp [α, β, Matrix.add_mul, Matrix.mul_assoc], hg_orth, Matrix.zero_mul]
    · rw [show g.1.toBlocks₂₁ * βᴴ + g.1.toBlocks₂₂ * αᴴ =
        (g.1.toBlocks₂₁ * g.1.toBlocks₁₂ᴴ + g.1.toBlocks₂₂ * g.1.toBlocks₁₁ᴴ) * s.1 by
          simp [α, β, Matrix.add_mul, Matrix.mul_assoc], hrel', Matrix.one_mul]
      exact s.2
  refine ⟨(⟨p₀, hp_mem⟩, k), inv_mul_cancel_right g (k : hyperbolicUnitaryGroup n ℂ), ?_⟩
  rintro ⟨p', k'⟩ hpk'
  have heq : p'.1 * k'.1 = p₀ * k.1 := by rw [hpk', inv_mul_cancel_right]
  have hinter : p₀⁻¹ * p'.1 ∈ hyperbolicIwasawaSubgroup n ⊓ hyperbolicCompactSubgroup n ℂ := by
    rw [Subgroup.mem_inf]; refine ⟨mul_mem (inv_mem hp_mem) p'.2, ?_⟩
    have hkk : p₀⁻¹ * p'.1 = k.1 * k'.1⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, heq, inv_mul_cancel_left]
    rw [hkk]; exact mul_mem k.2 (inv_mem k'.2)
  rw [hyperbolicIwasawaSubgroup_inf_hyperbolicCompactSubgroup, Subgroup.mem_bot] at hinter
  have hp_eq : p' = ⟨p₀, hp_mem⟩ := Subtype.ext (inv_mul_eq_one.mp hinter).symm
  exact Prod.ext hp_eq (Subtype.ext (mul_left_cancel (congrArg Subtype.val hp_eq ▸ heq)))

variable {n : ℕ}

/-- The parabolic factor $p \in P_n$ in the global Iwasawa decomposition $g = p k$. -/
noncomputable def hyperbolicIwasawaFactorP (g : hyperbolicUnitaryGroup n ℂ) :
    hyperbolicIwasawaSubgroup n := (existsUnique_hyperbolicIwasawa n g).choose.1

/-- The compact factor $k \in K_n$ in the global Iwasawa decomposition $g = p k$. -/
noncomputable def hyperbolicIwasawaFactorK (g : hyperbolicUnitaryGroup n ℂ) :
    hyperbolicCompactSubgroup n ℂ := (existsUnique_hyperbolicIwasawa n g).choose.2

/-- Reconstruction identity `(hyperbolicIwasawaFactorP g) * (hyperbolicIwasawaFactorK g) = g`. -/
@[simp, grind =] theorem hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK
    (g : hyperbolicUnitaryGroup n ℂ) :
    (hyperbolicIwasawaFactorP g : hyperbolicUnitaryGroup n ℂ) *
      (hyperbolicIwasawaFactorK g : hyperbolicUnitaryGroup n ℂ) = g :=
  (existsUnique_hyperbolicIwasawa n g).choose_spec.1

/-- Uniqueness characterization of `hyperbolicIwasawaFactorP` and `hyperbolicIwasawaFactorK`. -/
theorem hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
    {g : hyperbolicUnitaryGroup n ℂ} {p : hyperbolicIwasawaSubgroup n}
    {k : hyperbolicCompactSubgroup n ℂ} :
    hyperbolicIwasawaFactorP g = p ∧ hyperbolicIwasawaFactorK g = k ↔
      (p : hyperbolicUnitaryGroup n ℂ) * (k : hyperbolicUnitaryGroup n ℂ) = g := by
  refine ⟨by rintro ⟨rfl, rfl⟩; exact hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g,
    fun hpk ↦ ?_⟩
  have heq := ((existsUnique_hyperbolicIwasawa n g).choose_spec.2 (p, k) hpk).symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- The parabolic Iwasawa factor of $p k$ ($p \in P_n$, $k \in K_n$) is $p$. -/
theorem hyperbolicIwasawaFactorP_mul (p : hyperbolicIwasawaSubgroup n)
    (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorP ((p : hyperbolicUnitaryGroup n ℂ) *
      (k : hyperbolicUnitaryGroup n ℂ)) = p :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff.mpr rfl).1

/-- The compact Iwasawa factor of $p k$ ($p \in P_n$, $k \in K_n$) is $k$. -/
theorem hyperbolicIwasawaFactorK_mul (p : hyperbolicIwasawaSubgroup n)
    (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorK ((p : hyperbolicUnitaryGroup n ℂ) *
      (k : hyperbolicUnitaryGroup n ℂ)) = k :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff.mpr rfl).2

@[simp, grind =] theorem hyperbolicIwasawaFactorP_one :
    hyperbolicIwasawaFactorP (1 : hyperbolicUnitaryGroup n ℂ) = 1 := by
  simpa using hyperbolicIwasawaFactorP_mul (1 : hyperbolicIwasawaSubgroup n) 1

@[simp, grind =] theorem hyperbolicIwasawaFactorK_one :
    hyperbolicIwasawaFactorK (1 : hyperbolicUnitaryGroup n ℂ) = 1 := by
  simpa using hyperbolicIwasawaFactorK_mul (1 : hyperbolicIwasawaSubgroup n) 1

@[simp, grind =] theorem hyperbolicIwasawaFactorP_coe_iwasawa (p : hyperbolicIwasawaSubgroup n) :
    hyperbolicIwasawaFactorP (p : hyperbolicUnitaryGroup n ℂ) = p := by
  simpa using hyperbolicIwasawaFactorP_mul p 1

@[simp, grind =] theorem hyperbolicIwasawaFactorK_coe_iwasawa (p : hyperbolicIwasawaSubgroup n) :
    hyperbolicIwasawaFactorK (p : hyperbolicUnitaryGroup n ℂ) = 1 := by
  simpa using hyperbolicIwasawaFactorK_mul p 1

@[simp, grind =] theorem hyperbolicIwasawaFactorP_coe_compact
    (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorP (k : hyperbolicUnitaryGroup n ℂ) = 1 := by
  simpa using hyperbolicIwasawaFactorP_mul 1 k

@[simp, grind =] theorem hyperbolicIwasawaFactorK_coe_compact
    (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorK (k : hyperbolicUnitaryGroup n ℂ) = k := by
  simpa using hyperbolicIwasawaFactorK_mul 1 k

@[simp, grind =] theorem hyperbolicIwasawaFactorP_mul_left_iwasawa
    (p : hyperbolicIwasawaSubgroup n) (g : hyperbolicUnitaryGroup n ℂ) :
    hyperbolicIwasawaFactorP ((p : hyperbolicUnitaryGroup n ℂ) * g) =
      p * hyperbolicIwasawaFactorP g :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
    (k := hyperbolicIwasawaFactorK g).mpr (by simp [mul_assoc])).1

@[simp, grind =] theorem hyperbolicIwasawaFactorK_mul_left_iwasawa
    (p : hyperbolicIwasawaSubgroup n) (g : hyperbolicUnitaryGroup n ℂ) :
    hyperbolicIwasawaFactorK ((p : hyperbolicUnitaryGroup n ℂ) * g) =
      hyperbolicIwasawaFactorK g :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
    (p := p * hyperbolicIwasawaFactorP g).mpr (by simp [mul_assoc])).2

@[simp, grind =] theorem hyperbolicIwasawaFactorP_mul_right_compact
    (g : hyperbolicUnitaryGroup n ℂ) (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorP (g * (k : hyperbolicUnitaryGroup n ℂ)) =
      hyperbolicIwasawaFactorP g :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
    (k := hyperbolicIwasawaFactorK g * k).mpr (by simp [← mul_assoc])).1

@[simp, grind =] theorem hyperbolicIwasawaFactorK_mul_right_compact
    (g : hyperbolicUnitaryGroup n ℂ) (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaFactorK (g * (k : hyperbolicUnitaryGroup n ℂ)) =
      hyperbolicIwasawaFactorK g * k :=
  (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
    (p := hyperbolicIwasawaFactorP g).mpr (by simp [← mul_assoc])).2

/-- Continuity of the compact Iwasawa projection $g \mapsto k$, proved via `CompactSpace K_n` and
closedness of its graph $\{ (g, k) \mid g k^{-1} \in P_n \}$. -/
theorem continuous_hyperbolicIwasawaFactorK :
    Continuous (hyperbolicIwasawaFactorK (n := n)) := by
  have hgraph : (hyperbolicIwasawaFactorK (n := n)).graph =
      (fun gk : hyperbolicUnitaryGroup n ℂ × hyperbolicCompactSubgroup n ℂ ↦
        gk.1 * (gk.2 : hyperbolicUnitaryGroup n ℂ)⁻¹) ⁻¹'
        (hyperbolicIwasawaSubgroup n : Set (hyperbolicUnitaryGroup n ℂ)) := by
    ext ⟨g, k⟩; simp only [Function.mem_graph, Set.mem_preimage, SetLike.mem_coe]
    refine ⟨by rintro rfl; rw [mul_inv_eq_iff_eq_mul.mpr
      (hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g).symm]
               exact (hyperbolicIwasawaFactorP g).2, fun hp ↦ ?_⟩
    exact (hyperbolicIwasawaFactorP_eq_and_hyperbolicIwasawaFactorK_eq_iff
      (p := ⟨_, hp⟩).mpr (inv_mul_cancel_right g (k : hyperbolicUnitaryGroup n ℂ))).2
  refine continuous_of_isClosed_graph ?_
  rw [hgraph]
  exact (isClosed_hyperbolicIwasawaSubgroup n).preimage
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd).inv)

/-- Continuity of the parabolic Iwasawa projection $g \mapsto p$. -/
theorem continuous_hyperbolicIwasawaFactorP :
    Continuous (hyperbolicIwasawaFactorP (n := n)) := by
  have hval : Continuous fun g : hyperbolicUnitaryGroup n ℂ ↦
      g * (hyperbolicIwasawaFactorK g : hyperbolicUnitaryGroup n ℂ)⁻¹ :=
    continuous_id.mul (continuous_subtype_val.comp continuous_hyperbolicIwasawaFactorK).inv
  exact (hval.subtype_mk fun g ↦ by
      rw [mul_inv_eq_iff_eq_mul.mpr (hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g).symm]
      exact (hyperbolicIwasawaFactorP g).2).congr fun g ↦ Subtype.ext <|
    mul_inv_eq_iff_eq_mul.mpr (hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g).symm

/-- **Global Iwasawa homeomorphism** $P_n \times K_n \simeq_{\mathrm{top}}
\mathrm{U}(n, n; \mathbb{C})$ given by group multiplication $(p, k) \mapsto p k$. -/
noncomputable def hyperbolicIwasawaHomeomorph (n : ℕ) :
    hyperbolicIwasawaSubgroup n × hyperbolicCompactSubgroup n ℂ ≃ₜ hyperbolicUnitaryGroup n ℂ where
  toFun pk := (pk.1 : hyperbolicUnitaryGroup n ℂ) * (pk.2 : hyperbolicUnitaryGroup n ℂ)
  invFun g := (hyperbolicIwasawaFactorP g, hyperbolicIwasawaFactorK g)
  left_inv pk :=
    Prod.ext (hyperbolicIwasawaFactorP_mul pk.1 pk.2) (hyperbolicIwasawaFactorK_mul pk.1 pk.2)
  right_inv g := hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    continuous_hyperbolicIwasawaFactorP.prodMk continuous_hyperbolicIwasawaFactorK

@[simp, grind =] theorem hyperbolicIwasawaHomeomorph_apply
    (pk : hyperbolicIwasawaSubgroup n × hyperbolicCompactSubgroup n ℂ) :
    hyperbolicIwasawaHomeomorph n pk =
      (pk.1 : hyperbolicUnitaryGroup n ℂ) * (pk.2 : hyperbolicUnitaryGroup n ℂ) := by rfl

@[simp, grind =] theorem hyperbolicIwasawaHomeomorph_symm_apply (g : hyperbolicUnitaryGroup n ℂ) :
    (hyperbolicIwasawaHomeomorph n).symm g =
      (hyperbolicIwasawaFactorP g, hyperbolicIwasawaFactorK g) := by rfl

/-- Elements of the Iwasawa subgroup $P_n$ are uniquely determined by their Gram matrices
$p p^{\mathrm{H}}$. -/
theorem eq_of_mul_conjTranspose_eq_of_mem_hyperbolicIwasawaSubgroup
    {p₁ p₂ : hyperbolicIwasawaSubgroup n}
    (h : (p₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (p₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ =
      (p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ) : p₁ = p₂ := by
  let u : hyperbolicIwasawaSubgroup n := p₂⁻¹ * p₁
  have hp₂_right : (p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * p₂.1.1 = 1 := by
    change ((p₂⁻¹ * p₂ : hyperbolicIwasawaSubgroup n) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1; rw [inv_mul_cancel]; rfl
  have huK : (u : hyperbolicUnitaryGroup n ℂ) ∈ hyperbolicCompactSubgroup n ℂ := by
    rw [mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose]
    calc u.1.1 * u.1.1ᴴ = (p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * (p₁.1.1 * p₁.1.1ᴴ) *
            ((p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1)ᴴ := by
          change ((p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * p₁.1.1) *
            ((p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * p₁.1.1)ᴴ = _
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = ((p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * p₂.1.1) *
            ((p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 * p₂.1.1)ᴴ := by
          change (p₂⁻¹ : hyperbolicIwasawaSubgroup n).1.1 *
            ((p₁ : Matrix _ _ ℂ) * (p₁ : Matrix _ _ ℂ)ᴴ) * _ = _; rw [h]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hp₂_right, conjTranspose_one, Matrix.mul_one]
  have hinter : (u : hyperbolicUnitaryGroup n ℂ) ∈
      hyperbolicIwasawaSubgroup n ⊓ hyperbolicCompactSubgroup n ℂ := ⟨u.2, huK⟩
  rw [hyperbolicIwasawaSubgroup_inf_hyperbolicCompactSubgroup, Subgroup.mem_bot] at hinter
  exact (inv_mul_eq_one.mp (Subtype.ext hinter : u = 1)).symm

/-- For every $g \in \mathrm{U}(n, n; \mathbb{C})$, its parabolic factor $p =
\mathrm{hyperbolicIwasawaFactorP}\,g$ satisfies $p p^{\mathrm{H}} = g g^{\mathrm{H}}$. -/
theorem coe_hyperbolicIwasawaFactorP_mul_conjTranspose (g : hyperbolicUnitaryGroup n ℂ) :
    (hyperbolicIwasawaFactorP g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      (hyperbolicIwasawaFactorP g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ =
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
  have hrec := congrArg Subtype.val (hyperbolicIwasawaFactorP_mul_hyperbolicIwasawaFactorK g)
  have hkU := mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose.mp (hyperbolicIwasawaFactorK g).2
  calc (hyperbolicIwasawaFactorP g).1.1 * (hyperbolicIwasawaFactorP g).1.1ᴴ
      = (hyperbolicIwasawaFactorP g).1.1 *
          ((hyperbolicIwasawaFactorK g).1.1 * (hyperbolicIwasawaFactorK g).1.1ᴴ) *
          (hyperbolicIwasawaFactorP g).1.1ᴴ := by rw [hkU, Matrix.mul_one]
    _ = ((hyperbolicIwasawaFactorP g : hyperbolicUnitaryGroup n ℂ) *
          (hyperbolicIwasawaFactorK g : hyperbolicUnitaryGroup n ℂ)).1 *
          ((hyperbolicIwasawaFactorP g : hyperbolicUnitaryGroup n ℂ) *
            (hyperbolicIwasawaFactorK g : hyperbolicUnitaryGroup n ℂ)).1ᴴ := by
        change _ = ((hyperbolicIwasawaFactorP g).1.1 * (hyperbolicIwasawaFactorK g).1.1) *
          ((hyperbolicIwasawaFactorP g).1.1 * (hyperbolicIwasawaFactorK g).1.1)ᴴ
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = g.1 * g.1ᴴ := by rw [hrec]

/-- Gram characterization of `hyperbolicIwasawaFactorP`: $p \in P_n$ equals
`hyperbolicIwasawaFactorP g` if and only if $p p^{\mathrm{H}} = g g^{\mathrm{H}}$. -/
theorem hyperbolicIwasawaFactorP_eq_iff_mul_conjTranspose_eq
    {g : hyperbolicUnitaryGroup n ℂ} {p : hyperbolicIwasawaSubgroup n} :
    hyperbolicIwasawaFactorP g = p ↔
      (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ =
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ :=
  ⟨fun h ↦ h ▸ coe_hyperbolicIwasawaFactorP_mul_conjTranspose g, fun h ↦
    eq_of_mul_conjTranspose_eq_of_mem_hyperbolicIwasawaSubgroup
      ((coe_hyperbolicIwasawaFactorP_mul_conjTranspose g).trans h.symm)⟩

/-- **Involution Gram identity**: for any $p \in P_n$, the parabolic Iwasawa factor $\hat{p}$ of
$\sigma_n p$ satisfies $\hat{p} \hat{p}^{\mathrm{H}} = \sigma_n p p^{\mathrm{H}} \sigma_n$. -/
theorem coe_hyperbolicIwasawaFactorP_splitHyperbolicForm_mul_conjTranspose
    (p : hyperbolicIwasawaSubgroup n) :
    (hyperbolicIwasawaFactorP
      (⟨splitHyperbolicForm n ℂ, splitHyperbolicForm_mem_hyperbolicUnitaryGroup n ℂ⟩ *
        (p : hyperbolicUnitaryGroup n ℂ)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      (hyperbolicIwasawaFactorP
        (⟨splitHyperbolicForm n ℂ, splitHyperbolicForm_mem_hyperbolicUnitaryGroup n ℂ⟩ *
          (p : hyperbolicUnitaryGroup n ℂ)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ =
      splitHyperbolicForm n ℂ * (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ * splitHyperbolicForm n ℂ := by
  rw [coe_hyperbolicIwasawaFactorP_mul_conjTranspose]
  change (splitHyperbolicForm n ℂ * p.1.1) * (splitHyperbolicForm n ℂ * p.1.1)ᴴ = _
  simp only [conjTranspose_mul, splitHyperbolicForm_conjTranspose, Matrix.mul_assoc]

/-- Uniqueness characterization of the parabolic factor $\hat{p}$ of $\sigma_n p$ via
$\hat{p} \hat{p}^{\mathrm{H}} = \sigma_n p p^{\mathrm{H}} \sigma_n$. -/
theorem hyperbolicIwasawaFactorP_splitHyperbolicForm_mul_eq_iff
    (p q : hyperbolicIwasawaSubgroup n) :
    hyperbolicIwasawaFactorP
      (⟨splitHyperbolicForm n ℂ, splitHyperbolicForm_mem_hyperbolicUnitaryGroup n ℂ⟩ *
        (p : hyperbolicUnitaryGroup n ℂ)) = q ↔
      (q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ =
      splitHyperbolicForm n ℂ * (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ * splitHyperbolicForm n ℂ := by
  rw [hyperbolicIwasawaFactorP_eq_iff_mul_conjTranspose_eq,
    ← coe_hyperbolicIwasawaFactorP_splitHyperbolicForm_mul_conjTranspose p,
    coe_hyperbolicIwasawaFactorP_mul_conjTranspose]

end GlobalIwasawa

/-! ### 6. Nondegenerate $n = 2$ witnesses in $S_2$, $\mathfrak{u}_2$, and $P_2$ -/

section RankTwoWitnesses

private def posLowerWitnessA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![1 + Complex.I, 3]]

private def posLowerWitnessB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 2]]

private lemma posLowerWitnessA_mem : posLowerWitnessA ∈ posDiagLowerGroup 2 := by
  rw [mem_posDiagLowerGroup_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> simp [posLowerWitnessA]⟩
  intro i j hij; rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all [posLowerWitnessA]

private lemma posLowerWitnessB_mem : posLowerWitnessB ∈ posDiagLowerGroup 2 := by
  rw [mem_posDiagLowerGroup_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> simp [posLowerWitnessB]⟩
  intro i j hij; rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all [posLowerWitnessB]

/-- Explicit non-commutativity of `posDiagLowerGroup 2`: there exist non-diagonal elements
$s, t \in \mathrm{posDiagLowerGroup}\,2$ with $s t \ne t s$. -/
theorem exists_mul_ne_comm_posDiagLowerGroup_two :
    ∃ s t : posDiagLowerGroup 2, s * t ≠ t * s := by
  refine ⟨⟨posLowerWitnessA, posLowerWitnessA_mem⟩, ⟨posLowerWitnessB, posLowerWitnessB_mem⟩, ?_⟩
  intro hcomm; have hentry := PosDiagLowerGroup.ext_iff.mp hcomm 1 0
  simp only [PosDiagLowerGroup.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, posLowerWitnessA,
    posLowerWitnessB, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hentry
  have him := congrArg Complex.im hentry; norm_num at him

private def skewWitnessTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 1 + Complex.I], ![-1 + Complex.I, -Complex.I]]

private lemma skewWitnessTwo_mem : skewWitnessTwo ∈ skewHermitianSubmodule 2 := by
  rw [mem_skewHermitianSubmodule_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewWitnessTwo, conjTranspose_apply] <;> ring

/-- Explicit nondegenerate element of the Siegel–Iwasawa subgroup $P_2$ lying outside both the
unipotent radical $N_2$ and the Levi subgroup $S_2$. -/
theorem exists_mem_hyperbolicIwasawaSubgroup_two_notMem_factors :
    ∃ p : hyperbolicIwasawaSubgroup 2,
      (p : hyperbolicUnitaryGroup 2 ℂ) ∉ hyperbolicUnipotentSubgroup 2 ∧
        (p : hyperbolicUnitaryGroup 2 ℂ) ∉ hyperbolicLeviSubgroup 2 := by
  let q : Multiplicative (skewHermitianSubmodule 2) ⋊[hyperbolicCongruenceMulAut 2]
      posDiagLowerGroup 2 :=
    ⟨Multiplicative.ofAdd ⟨skewWitnessTwo, skewWitnessTwo_mem⟩,
      ⟨posLowerWitnessA, posLowerWitnessA_mem⟩⟩
  refine ⟨(hyperbolicIwasawaMulEquivSemidirect 2).symm q, fun hN ↦ ?_, fun hS ↦ ?_⟩
  · have h22 := (mem_hyperbolicUnipotentSubgroup_iff_toBlocks.mp hN).2.2
    rw [coe_hyperbolicIwasawaMulEquivSemidirect_symm_apply, toBlocks_fromBlocks₂₂] at h22
    have h00 := congrFun (congrFun h22 0) 0; simp [q, posLowerWitnessA] at h00
  · have h21 := (mem_hyperbolicLeviSubgroup_iff_toBlocks.mp hS).2.1
    have hleft := congrArg (fun x ↦ (x.left.toAdd : Matrix (Fin 2) (Fin 2) ℂ))
      ((hyperbolicIwasawaMulEquivSemidirect 2).apply_symm_apply q)
    rw [coe_toAdd_left_hyperbolicIwasawaMulEquivSemidirect_apply, h21, Matrix.zero_mul] at hleft
    have h00 := congrArg Complex.im (congrFun (congrFun hleft.symm 0) 0)
    simp [q, skewWitnessTwo] at h00

/-- The split hyperbolic involution $\sigma_2$ does not belong to $P_2$, so $P_2$ is a strict
subgroup of $\mathrm{SU}(2, 2; \mathbb{C})$. -/
theorem hyperbolicIwasawaSubgroup_two_lt_special :
    hyperbolicIwasawaSubgroup 2 < specialHyperbolicUnitaryGroup 2 ℂ := by
  refine lt_of_le_of_ne (hyperbolicIwasawaSubgroup_le_special 2) fun heq ↦ ?_
  let σ : hyperbolicUnitaryGroup 2 ℂ :=
    ⟨splitHyperbolicForm 2 ℂ, splitHyperbolicForm_mem_hyperbolicUnitaryGroup 2 ℂ⟩
  have hσ := splitHyperbolicForm_mem_specialHyperbolicUnitaryGroup_two ℂ
  have hbot : σ ∈ hyperbolicIwasawaSubgroup 2 ⊓ hyperbolicCompactSubgroup 2 ℂ :=
    ⟨heq ▸ hσ.1, hσ.2⟩
  rw [hyperbolicIwasawaSubgroup_inf_hyperbolicCompactSubgroup, Subgroup.mem_bot] at hbot
  have h02 := congrFun (congrFun (congrArg Subtype.val hbot) (Sum.inl 0)) (Sum.inr 0)
  simp [σ] at h02

end RankTwoWitnesses

end PaperLib.Matrix
