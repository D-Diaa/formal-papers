module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.Topology.Algebra.SymplecticGroup

import Mathlib.Data.Fin.Rev
import Mathlib.Topology.Algebra.Group.Units

/-!
# Anti-Diagonal Symplectic Groups and Mirabolic Subgroups

Foundational linear-algebraic and topological infrastructure for the anti-diagonal permutation
matrix `w_{0,r}`, the `#`-involution `g ↦ w_{0,r} (g⁻¹)ᵀ w_{0,r}`, the anti-diagonal symplectic
form `J_{2r}` and group `Sp_{2r}`, and the mirabolic subgroups `Q_r` and `P(Sp_{2r})`.

## Main declarations

* `PadicGL.antiDiagMat`, `PadicGL.antiDiagMat_transpose`, `PadicGL.antiDiagMat_mul_self`,
  `PadicGL.antiDiagUnit`, `PadicGL.antiDiagUnit_inv`, `PadicGL.antiDiagInvTranspose`,
  `PadicGL.antiDiagInvTranspose_involutive`, `PadicGL.det_antiDiagInvTranspose`,
  `PadicGL.continuous_antiDiagInvTranspose`,
  `PadicGL.antiDiagInvTranspose_mem_maxUnipotentSubgroup`,
  `PadicGL.superdiagSum_antiDiagInvTranspose`,
  `PadicGL.genericUnipotentChar_antiDiagInvTranspose`.
* `PadicGL.antiDiagJ`, `PadicGL.antiDiagJ_transpose`, `PadicGL.antiDiagJ_mul_self`,
  `PadicGL.symplecticBilinForm`, `PadicGL.symplecticBilinForm_isAlt`,
  `PadicGL.symplecticBilinForm_nondegenerate`, `PadicGL.antiDiagSymplectic`,
  `PadicGL.antiDiagSymplecticEquivGLSymplecticFin`, `PadicGL.det_antiDiagSymplectic_eq_one`,
  `PadicGL.isClosed_antiDiagSymplectic`, `PadicGL.antiDiagSymplectic_zero_eq_top`.
* `PadicGL.mirabolicSubgroup`, `PadicGL.isClosed_mirabolicSubgroup`,
  `PadicGL.mirabolicSubgroup_one_eq_bot`, `PadicGL.mem_mirabolicSubgroup_iff_dual_fixes_e1`,
  `PadicGL.symplecticMirabolic`, `PadicGL.symplecticMirabolic_le_antiDiagSymplectic`,
  `PadicGL.isClosed_symplecticMirabolic`, `PadicGL.symplecticMirabolic_one_eq_maxUnipotent`.
* `PadicGL.exists_antiDiagSymplectic_nontrivial`, `PadicGL.exists_mirabolicSubgroup_nontrivial`.
-/

@[expose] public section

open Matrix Finset

namespace PadicGL

/-! ### Section 1: Anti-diagonal matrix `w_{0,r}` and involution `#` -/

section AntiDiag
variable (R : Type*) [Semiring R]

/-- The anti-diagonal permutation matrix $w_{0,r}$ with ones on the anti-diagonal and zeros
elsewhere. -/
def antiDiagMat (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

/-- Defining formula for `PadicGL.antiDiagMat`. -/
lemma antiDiagMat_def (r : ℕ) :
    antiDiagMat R r = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := rfl

@[simp, grind =] lemma antiDiagMat_apply (r : ℕ) (i j : Fin r) :
    antiDiagMat R r i j = if i.rev = j then 1 else 0 := rfl

/-- The anti-diagonal matrix $w_{0,r}$ is symmetric. -/
@[simp, grind =] theorem antiDiagMat_transpose (r : ℕ) : (antiDiagMat R r)ᵀ = antiDiagMat R r := by
  ext i j; simp only [Matrix.transpose_apply, antiDiagMat_apply]
  by_cases h : j.rev = i
  · have h' : i.rev = j := by rw [← h, Fin.rev_rev]
    simp [h, h']
  · have h' : i.rev ≠ j := fun heq ↦ h (by rw [← heq, Fin.rev_rev])
    simp [h, h']

/-- The anti-diagonal matrix $w_{0,r}$ satisfies $w_{0,r}^2 = I_r$. -/
@[simp, grind =] theorem antiDiagMat_mul_self (r : ℕ) : antiDiagMat R r * antiDiagMat R r = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [Matrix.one_apply]
  · intro _ _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =] lemma antiDiagMat_mul_apply {r m : ℕ} (M : Matrix (Fin r) (Fin m) R)
    (i : Fin r) (j : Fin m) : (antiDiagMat R r * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp
  · intro _ _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =] lemma mul_antiDiagMat_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) R)
    (i : Fin m) (j : Fin r) : (M * antiDiagMat R r) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk; have hne : k.rev ≠ j := fun h ↦ hk (by rw [← h, Fin.rev_rev]); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The anti-diagonal matrix $w_{0,r}$ viewed as an element of $\mathrm{GL}_r(R)$. -/
def antiDiagUnit (r : ℕ) : GL (Fin r) R where
  val := antiDiagMat R r
  inv := antiDiagMat R r
  val_inv := antiDiagMat_mul_self R r
  inv_val := antiDiagMat_mul_self R r

/-- Defining matrix formula for `PadicGL.antiDiagUnit`. -/
lemma antiDiagUnit_def (r : ℕ) :
    (antiDiagUnit R r : Matrix (Fin r) (Fin r) R) = antiDiagMat R r := rfl

@[simp, grind =] lemma coe_antiDiagUnit (r : ℕ) :
    ((antiDiagUnit R r : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) = antiDiagMat R r := rfl

/-- The anti-diagonal unit $w_{0,r}$ is its own inverse in $\mathrm{GL}_r(R)$. -/
@[simp, grind =] theorem antiDiagUnit_inv (r : ℕ) : (antiDiagUnit R r)⁻¹ = antiDiagUnit R r := rfl
end AntiDiag

section InvTranspose
variable {R : Type*} [CommRing R]

/-- Auxiliary unit constructor for `g ↦ w_{0,r} (g⁻¹)ᵀ w_{0,r}`. -/
def antiDiagInvTransposeUnit {r : ℕ} (g : GL (Fin r) R) : GL (Fin r) R where
  val := antiDiagMat R r * g.invᵀ * antiDiagMat R r
  inv := antiDiagMat R r * g.valᵀ * antiDiagMat R r
  val_inv := by
    have ht : g.invᵀ * g.valᵀ = 1 := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
    calc _ = antiDiagMat R r * (g.invᵀ * ((antiDiagMat R r * antiDiagMat R r) * g.valᵀ)) *
            antiDiagMat R r := by simp only [Matrix.mul_assoc]
      _ = antiDiagMat R r * (g.invᵀ * g.valᵀ) * antiDiagMat R r := by
            rw [antiDiagMat_mul_self, Matrix.one_mul]
      _ = 1 := by rw [ht, Matrix.mul_one, antiDiagMat_mul_self]
  inv_val := by
    have ht : g.valᵀ * g.invᵀ = 1 := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
    calc _ = antiDiagMat R r * (g.valᵀ * ((antiDiagMat R r * antiDiagMat R r) * g.invᵀ)) *
            antiDiagMat R r := by simp only [Matrix.mul_assoc]
      _ = antiDiagMat R r * (g.valᵀ * g.invᵀ) * antiDiagMat R r := by
            rw [antiDiagMat_mul_self, Matrix.one_mul]
      _ = 1 := by rw [ht, Matrix.mul_one, antiDiagMat_mul_self]

/-- Defining matrix formula for `PadicGL.antiDiagInvTransposeUnit`. -/
lemma antiDiagInvTransposeUnit_def {r : ℕ} (g : GL (Fin r) R) :
    (antiDiagInvTransposeUnit g).val = antiDiagMat R r * g.invᵀ * antiDiagMat R r := rfl

@[simp, grind =] lemma coe_antiDiagInvTransposeUnit {r : ℕ} (g : GL (Fin r) R) :
    (antiDiagInvTransposeUnit g).val = antiDiagMat R r * g.invᵀ * antiDiagMat R r := rfl

/-- The involutive automorphism $g^\# = w_{0,r} (g^{-1})^\top w_{0,r}$ of $\mathrm{GL}_r(R)$. -/
def antiDiagInvTranspose {r : ℕ} : GL (Fin r) R ≃* GL (Fin r) R where
  toFun := antiDiagInvTransposeUnit
  invFun := antiDiagInvTransposeUnit
  left_inv g := Units.ext <| by
    change antiDiagMat R r * (antiDiagMat R r * g.valᵀ * antiDiagMat R r)ᵀ * antiDiagMat R r = g.val
    simp [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (antiDiagMat R r) (antiDiagMat R r)]
  right_inv g := Units.ext <| by
    change antiDiagMat R r * (antiDiagMat R r * g.valᵀ * antiDiagMat R r)ᵀ * antiDiagMat R r = g.val
    simp [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (antiDiagMat R r) (antiDiagMat R r)]
  map_mul' g₁ g₂ := Units.ext <| by
    change antiDiagMat R r * (g₂.inv * g₁.inv)ᵀ * antiDiagMat R r =
      (antiDiagMat R r * g₁.invᵀ * antiDiagMat R r) * (antiDiagMat R r * g₂.invᵀ * antiDiagMat R r)
    simp [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (antiDiagMat R r) (antiDiagMat R r)]

/-- Defining matrix formula for `PadicGL.antiDiagInvTranspose`. -/
lemma antiDiagInvTranspose_def {r : ℕ} (g : GL (Fin r) R) :
    (antiDiagInvTranspose g).val = antiDiagMat R r * g.invᵀ * antiDiagMat R r := rfl

@[simp, grind =] lemma coe_antiDiagInvTranspose {r : ℕ} (g : GL (Fin r) R) :
    (antiDiagInvTranspose g).val = antiDiagMat R r * g.invᵀ * antiDiagMat R r := rfl

@[simp, grind =] lemma antiDiagInvTranspose_apply {r : ℕ} (g : GL (Fin r) R) (i j : Fin r) :
    (antiDiagInvTranspose g).val i j = g.inv j.rev i.rev := by
  rw [coe_antiDiagInvTranspose, mul_antiDiagMat_apply, antiDiagMat_mul_apply,
    Matrix.transpose_apply]

@[simp, grind =] lemma antiDiagInvTranspose_symm {r : ℕ} :
    (antiDiagInvTranspose (R := R) (r := r)).symm = antiDiagInvTranspose := rfl

/-- The automorphism $g \mapsto g^\#$ is an involution: $(g^\#)^\# = g$. -/
@[simp, grind =] theorem antiDiagInvTranspose_involutive {r : ℕ} (g : GL (Fin r) R) :
    antiDiagInvTranspose (antiDiagInvTranspose g) = g := antiDiagInvTranspose.symm_apply_apply g

/-- The determinant of $g^\#$ is the inverse of the determinant of $g$. -/
@[simp, grind =] theorem det_antiDiagInvTranspose {r : ℕ} (g : GL (Fin r) R) :
    (antiDiagInvTranspose g).det = g.det⁻¹ := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_antiDiagInvTranspose, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  have hinv : g.inv.det = (g.det⁻¹ : Rˣ).val := by
    change ((g⁻¹ : GL (Fin r) R).val).det = _
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv]
  have hw : (antiDiagMat R r).det * (antiDiagMat R r).det = 1 := by
    rw [← Matrix.det_mul, antiDiagMat_mul_self, Matrix.det_one]
  rw [hinv, mul_right_comm, hw, one_mul]

/-- The `#`-involution is continuous on $\mathrm{GL}_r(R)$ over any topological commutative ring. -/
@[fun_prop] theorem continuous_antiDiagInvTranspose {r : ℕ} [TopologicalSpace R]
    [IsTopologicalRing R] : Continuous (antiDiagInvTranspose (R := R) (r := r)) := by
  refine Units.continuous_iff.mpr ⟨
    (continuous_const.matrix_mul Units.continuous_coe_inv.matrix_transpose).matrix_mul
      continuous_const, ?_⟩
  have h : Continuous fun g : GL (Fin r) R ↦ antiDiagMat R r * g.valᵀ * antiDiagMat R r :=
    (continuous_const.matrix_mul Units.continuous_val.matrix_transpose).matrix_mul continuous_const
  exact h.congr fun g ↦ by
    change antiDiagMat R r * g.valᵀ * antiDiagMat R r = ((antiDiagInvTranspose g)⁻¹).val
    rw [← map_inv, coe_antiDiagInvTranspose]; rfl

/-- The maximal upper-unitriangular subgroup $N_r$ is stable under $g \mapsto g^\#$. -/
theorem antiDiagInvTranspose_mem_maxUnipotentSubgroup {r : ℕ} {u : GL (Fin r) R}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R r) :
    antiDiagInvTranspose u ∈ AutomorphicForm.maxUnipotentSubgroup R r := by
  rw [AutomorphicForm.maxUnipotentSubgroup_def,
    AutomorphicForm.mem_blockUnipotentSubgroup_iff] at hu ⊢
  rcases hu with ⟨hd, hl, hdi, hli⟩
  have hrev_lt : ∀ i j : Fin r, j < i → i.rev < j.rev := fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; simp only [Fin.val_rev]; omega
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have heq : i = j := hij; subst heq
    rw [antiDiagInvTranspose_apply]; exact (hdi i.rev i.rev rfl).trans (by simp)
  · rw [antiDiagInvTranspose_apply]; exact hli j.rev i.rev (hrev_lt i j hij)
  · have heq : i = j := hij; subst heq
    rw [← map_inv, antiDiagInvTranspose_apply]; exact (hd i.rev i.rev rfl).trans (by simp)
  · rw [← map_inv, antiDiagInvTranspose_apply]; exact hl j.rev i.rev (hrev_lt i j hij)

/-- On $N_r$, the superdiagonal sum satisfies
$\sigma_{\mathrm{sup}}(u^\#) = -\sigma_{\mathrm{sup}}(u)$. -/
theorem superdiagSum_antiDiagInvTranspose {r : ℕ} {u : GL (Fin r) R}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R r) :
    AutomorphicForm.superdiagSum (antiDiagInvTranspose u).val =
      -AutomorphicForm.superdiagSum u.val := by
  have hu_inv : u⁻¹ ∈ AutomorphicForm.maxUnipotentSubgroup R r := Subgroup.inv_mem _ hu
  have hsum_inv : AutomorphicForm.superdiagSum u.inv = -AutomorphicForm.superdiagSum u.val := by
    have hmul := AutomorphicForm.superdiagSum_mul
      (⟨u, hu⟩ : AutomorphicForm.maxUnipotentSubgroup R r) ⟨u⁻¹, hu_inv⟩
    have hone : (⟨u, hu⟩ * ⟨u⁻¹, hu_inv⟩ : AutomorphicForm.maxUnipotentSubgroup R r).1.val =
        (1 : Matrix (Fin r) (Fin r) R) := by
      change (u * u⁻¹ : GL (Fin r) R).val = 1; rw [mul_inv_cancel, Units.val_one]
    rw [hone, AutomorphicForm.superdiagSum_one] at hmul
    exact eq_neg_of_add_eq_zero_right hmul.symm
  rw [← hsum_inv, AutomorphicForm.superdiagSum_def, AutomorphicForm.superdiagSum_def]
  have hstep : ∀ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 = i.1 + 1), (antiDiagInvTranspose u).val i j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 = i.1 + 1), u.inv j.rev i.rev := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ antiDiagInvTranspose_apply u i j
  simp_rw [hstep]
  let f : Fin r → Fin r → R := fun i j ↦ u.inv i j
  change ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 = i.1 + 1), f j.rev i.rev =
    ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 = i.1 + 1), f i j
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_rev] at hp ⊢
    omega
  · intro _ _ _ _ heq
    exact Sigma.ext (Fin.rev_injective (congrArg Sigma.snd heq))
      (heq_of_eq (Fin.rev_injective (congrArg Sigma.fst heq)))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    refine ⟨⟨q.2.rev, q.1.rev⟩, ?_, Sigma.ext (Fin.rev_rev _) (heq_of_eq (Fin.rev_rev _))⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_rev]; omega
  · intro _ _; rfl

/-- For any additive character $\psi \colon R \to \mathbb{C}$, the generic unipotent character
satisfies $\psi_r(u^\#) = \psi_r(u)^{-1}$ on $N_r$. -/
theorem genericUnipotentChar_antiDiagInvTranspose {r : ℕ} (ψ : AddChar R ℂ)
    {u : GL (Fin r) R} (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R r) :
    ψ (AutomorphicForm.superdiagSum (antiDiagInvTranspose u).val) =
      (ψ (AutomorphicForm.superdiagSum u.val))⁻¹ := by
  rw [superdiagSum_antiDiagInvTranspose hu, AddChar.map_neg_eq_inv]
end InvTranspose

/-! ### Section 2: Anti-diagonal symplectic form `J_{2r}` and group `Sp_{2r}` -/

section AntiDiagSymplectic

/-- Permutation equivalence `Fin (r + r) ≃ Fin (2 * r)` fixing the first `r` indices and
reversing the last `r` indices. -/
def sympPermEquiv (r : ℕ) : Fin (r + r) ≃ Fin (2 * r) where
  toFun i := ⟨if i.1 < r then i.1 else r + (2 * r - 1 - i.1), by split_ifs <;> omega⟩
  invFun i := ⟨if i.1 < r then i.1 else r + (2 * r - 1 - i.1), by split_ifs <;> omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> omega
  right_inv i := by ext; dsimp; split_ifs <;> omega

/-- Defining formula for `PadicGL.sympPermEquiv`. -/
lemma sympPermEquiv_def (r : ℕ) (i : Fin (r + r)) :
    (sympPermEquiv r i).1 = if i.1 < r then i.1 else r + (2 * r - 1 - i.1) := rfl

@[simp, grind =] lemma sympPermEquiv_val (r : ℕ) (i : Fin (r + r)) :
    (sympPermEquiv r i).1 = if i.1 < r then i.1 else r + (2 * r - 1 - i.1) := rfl

section RingJ
variable (R : Type*) [Ring R]

/-- The anti-diagonal symplectic form matrix $J_{2r} = \begin{pmatrix} 0 & w_{0,r} \\
-w_{0,r} & 0 \end{pmatrix}$ on $\mathrm{Fin}(2r)$. -/
def antiDiagJ (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) R :=
  Matrix.of fun i j ↦
    if i.1 < r then (if i.1 + j.1 = 2 * r - 1 then 1 else 0)
    else (if i.1 + j.1 = 2 * r - 1 then -1 else 0)

/-- Defining formula for `PadicGL.antiDiagJ`. -/
lemma antiDiagJ_def (r : ℕ) :
    antiDiagJ R r = Matrix.of fun i j ↦
      if i.1 < r then (if i.1 + j.1 = 2 * r - 1 then 1 else 0)
      else (if i.1 + j.1 = 2 * r - 1 then -1 else 0) := rfl

@[simp, grind =] lemma antiDiagJ_apply (r : ℕ) (i j : Fin (2 * r)) :
    antiDiagJ R r i j =
      if i.1 < r then (if i.1 + j.1 = 2 * r - 1 then 1 else 0)
      else (if i.1 + j.1 = 2 * r - 1 then -1 else 0) := rfl

/-- The anti-diagonal symplectic form matrix is skew-symmetric: $J_{2r}^\top = -J_{2r}$. -/
@[simp, grind =] theorem antiDiagJ_transpose (r : ℕ) : (antiDiagJ R r)ᵀ = -antiDiagJ R r := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, antiDiagJ_apply]
  by_cases hij : i.1 + j.1 = 2 * r - 1
  · have hji : j.1 + i.1 = 2 * r - 1 := by omega
    by_cases hi : i.1 < r
    · have hj : ¬ j.1 < r := by omega
      simp [hi, hj, hij, hji]
    · have hj : j.1 < r := by omega
      simp [hi, hj, hij, hji]
  · have hji : j.1 + i.1 ≠ 2 * r - 1 := by omega
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp [hi, hj, hij, hji]

/-- The anti-diagonal symplectic form matrix satisfies $J_{2r}^2 = -I_{2r}$. -/
@[simp, grind =] theorem antiDiagJ_mul_self (r : ℕ) : antiDiagJ R r * antiDiagJ R r = -1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
  · simp only [antiDiagJ_apply, Fin.val_rev]
    have hsum1 : i.1 + (2 * r - (i.1 + 1)) = 2 * r - 1 := by omega
    by_cases hij : i = j
    · subst hij; have hsum2 : 2 * r - (i.1 + 1) + i.1 = 2 * r - 1 := by omega
      by_cases hi : i.1 < r
      · have hri : ¬ 2 * r - (i.1 + 1) < r := by omega
        simp [hi, hri, hsum1, hsum2]
      · have hri : 2 * r - (i.1 + 1) < r := by omega
        simp [hi, hri, hsum1, hsum2]
    · have hsum2 : 2 * r - (i.1 + 1) + j.1 ≠ 2 * r - 1 := fun h ↦ hij (Fin.ext (by omega))
      by_cases hi : i.1 < r <;> by_cases hri : 2 * r - (i.1 + 1) < r <;>
        simp [hi, hri, hsum2, hij]
  · intro k _ hk
    have hne : i.1 + k.1 ≠ 2 * r - 1 := fun h ↦ hk (Fin.ext (by simp only [Fin.val_rev]; omega))
    by_cases hi : i.1 < r <;> simp [antiDiagJ_apply, hi, hne]
  · intro h; exact absurd (Finset.mem_univ _) h
end RingJ

section BilinForm
variable (F : Type*) [Field F]

/-- The standard anti-diagonal alternating bilinear form $(v, w) \mapsto v^\top J_{2r} w$ on
$F^{2r}$. -/
def symplecticBilinForm (r : ℕ) : LinearMap.BilinForm F (Fin (2 * r) → F) :=
  Matrix.toBilin' (antiDiagJ F r)

/-- Defining formula for `PadicGL.symplecticBilinForm`. -/
lemma symplecticBilinForm_def (r : ℕ) :
    symplecticBilinForm F r = Matrix.toBilin' (antiDiagJ F r) := rfl

@[simp, grind =] lemma symplecticBilinForm_apply (r : ℕ) (v w : Fin (2 * r) → F) :
    symplecticBilinForm F r v w = v ⬝ᵥ (antiDiagJ F r).mulVec w :=
  Matrix.toBilin'_apply' (antiDiagJ F r) v w

/-- The anti-diagonal symplectic bilinear form is alternating. -/
theorem symplecticBilinForm_isAlt (r : ℕ) : (symplecticBilinForm F r).IsAlt := by
  intro v; rw [symplecticBilinForm_apply, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, antiDiagJ_apply]
  have hterm : ∀ j : Fin (2 * r),
      (∑ i : Fin (2 * r), v i *
        (if i.1 < r then if i.1 + j.1 = 2 * r - 1 then (1 : F) else 0
         else if i.1 + j.1 = 2 * r - 1 then -1 else 0)) * v j =
      if j.rev.1 < r then v j.rev * v j else -(v j.rev * v j) := by
    intro j; rw [Finset.sum_eq_single j.rev]
    · have hsum : 2 * r - (j.1 + 1) + j.1 = 2 * r - 1 := by omega
      simp only [Fin.val_rev, hsum, ↓reduceIte]
      by_cases hj : 2 * r - (j.1 + 1) < r <;> simp [hj]
    · intro i _ hi
      have hne : i.1 + j.1 ≠ 2 * r - 1 := fun h ↦ hi (Fin.ext (by simp only [Fin.val_rev]; omega))
      by_cases hlt : i.1 < r <;> simp [hlt, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢; omega
  · intro _ _ _ _ h; exact Fin.rev_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega
  · intro _ _; simp [mul_comm]

/-- The anti-diagonal symplectic bilinear form is nondegenerate. -/
theorem symplecticBilinForm_nondegenerate (r : ℕ) : (symplecticBilinForm F r).Nondegenerate := by
  rw [symplecticBilinForm_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
  intro hdet
  have hsq : (antiDiagJ F r * antiDiagJ F r).det = 0 := by rw [Matrix.det_mul, hdet, zero_mul]
  rw [antiDiagJ_mul_self, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one, pow_mul,
    neg_one_sq, one_pow] at hsq
  exact one_ne_zero hsq
end BilinForm

section GroupSp
variable (R : Type*) [CommRing R]

/-- Signed diagonal unit on `Fin (2 * r)` with `+1` on the first `r` entries and `-1` on the last
`r` entries, used to conjugate `antiDiagJ` to `TauCeti.JFin`. -/
def sympSignUnit (r : ℕ) : GL (Fin (2 * r)) R where
  val := Matrix.diagonal fun i : Fin (2 * r) ↦ if i.1 < r then 1 else -1
  inv := Matrix.diagonal fun i : Fin (2 * r) ↦ if i.1 < r then 1 else -1
  val_inv := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]
  inv_val := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]

/-- Defining matrix formula for `PadicGL.sympSignUnit`. -/
lemma sympSignUnit_def (r : ℕ) :
    (sympSignUnit R r).val =
      Matrix.diagonal fun i : Fin (2 * r) ↦ if i.1 < r then 1 else -1 := rfl

@[simp, grind =] lemma sympSignUnit_apply (r : ℕ) (i j : Fin (2 * r)) :
    (sympSignUnit R r).val i j = if i = j then (if i.1 < r then 1 else -1) else 0 := by
  simp [sympSignUnit_def, Matrix.diagonal_apply]

private lemma sympSignUnit_mul_self (r : ℕ) :
    (sympSignUnit R r).val * (sympSignUnit R r).val = 1 := (sympSignUnit R r).val_inv

/-- Conjugation isomorphism `GL (Fin (2 * r)) R ≃* GL (Fin (r + r)) R` sending
`h ↦ reindex(sympPermEquiv.symm) (D * h * D)` where `D = sympSignUnit R r`. -/
def sympConjGL (r : ℕ) : GL (Fin (2 * r)) R ≃* GL (Fin (r + r)) R :=
  MulEquiv.trans
    { toFun := fun h ↦ sympSignUnit R r * h * sympSignUnit R r
      invFun := fun h ↦ sympSignUnit R r * h * sympSignUnit R r
      left_inv := fun h ↦ by
        have hs : sympSignUnit R r * sympSignUnit R r = 1 :=
          Units.ext (sympSignUnit_mul_self R r)
        simp [mul_assoc, ← mul_assoc (sympSignUnit R r) (sympSignUnit R r), hs]
      right_inv := fun h ↦ by
        have hs : sympSignUnit R r * sympSignUnit R r = 1 :=
          Units.ext (sympSignUnit_mul_self R r)
        simp [mul_assoc, ← mul_assoc (sympSignUnit R r) (sympSignUnit R r), hs]
      map_mul' := fun h₁ h₂ ↦ by
        have hs : sympSignUnit R r * sympSignUnit R r = 1 :=
          Units.ext (sympSignUnit_mul_self R r)
        calc sympSignUnit R r * (h₁ * h₂) * sympSignUnit R r
              = sympSignUnit R r * h₁ * (sympSignUnit R r * sympSignUnit R r) *
                  h₂ * sympSignUnit R r := by rw [hs, mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc] }
    (Equiv.reindexGL (sympPermEquiv r).symm R)

/-- Defining matrix formula for `PadicGL.sympConjGL`. -/
lemma sympConjGL_def (r : ℕ) (h : GL (Fin (2 * r)) R) :
    (sympConjGL R r h).val =
      ((sympSignUnit R r).val * h.val * (sympSignUnit R r).val).submatrix
        (sympPermEquiv r) (sympPermEquiv r) := by
  simp [sympConjGL, Equiv.coe_reindexGL]

@[simp, grind =] lemma coe_sympConjGL (r : ℕ) (h : GL (Fin (2 * r)) R) :
    (sympConjGL R r h).val =
      ((sympSignUnit R r).val * h.val * (sympSignUnit R r).val).submatrix
        (sympPermEquiv r) (sympPermEquiv r) := sympConjGL_def R r h

private lemma sympConj_JFin (r : ℕ) :
    ((sympSignUnit R r).val * antiDiagJ R r * (sympSignUnit R r).val).submatrix
      (sympPermEquiv r) (sympPermEquiv r) = TauCeti.JFin r R := by
  have hsymm : ∀ k : Fin (r + r),
      (∀ hk : k.1 < r, finSumFinEquiv.symm k = Sum.inl ⟨k.1, hk⟩) ∧
      (∀ hk : ¬ k.1 < r, finSumFinEquiv.symm k = Sum.inr ⟨k.1 - r, by omega⟩) :=
    fun k ↦ ⟨fun _ ↦ finSumFinEquiv.injective (by simp),
      fun _ ↦ finSumFinEquiv.injective (by simp [Fin.ext_iff]; omega)⟩
  ext i j
  rw [Matrix.submatrix_apply, TauCeti.JFin_eq_submatrix, Matrix.submatrix_apply, sympSignUnit_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [sympPermEquiv, Equiv.coe_fn_mk, antiDiagJ_apply]
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
  · rw [(hsymm i).1 hi, (hsymm j).1 hj]
    have hne : i.1 + j.1 ≠ 2 * r - 1 := by omega
    simp [hi, hj, hne, Matrix.J]
  · rw [(hsymm i).1 hi, (hsymm j).2 hj]
    have hj' : ¬ r + (2 * r - 1 - j.1) < r := by omega
    have hiff : i.1 + (r + (2 * r - 1 - j.1)) = 2 * r - 1 ↔
        (⟨i.1, hi⟩ : Fin r) = ⟨j.1 - r, by omega⟩ := by simp only [Fin.ext_iff]; omega
    by_cases heq : i.1 + (r + (2 * r - 1 - j.1)) = 2 * r - 1
    · simp [hi, hj, hj', heq, hiff.mp heq, Matrix.J]
    · simp [hi, hj, hj', heq, mt hiff.mpr heq, Matrix.J]
  · rw [(hsymm i).2 hi, (hsymm j).1 hj]
    have hi' : ¬ r + (2 * r - 1 - i.1) < r := by omega
    have hiff : r + (2 * r - 1 - i.1) + j.1 = 2 * r - 1 ↔
        (⟨i.1 - r, by omega⟩ : Fin r) = ⟨j.1, hj⟩ := by simp only [Fin.ext_iff]; omega
    by_cases heq : r + (2 * r - 1 - i.1) + j.1 = 2 * r - 1
    · simp [hi, hj, hi', heq, hiff.mp heq, Matrix.J]
    · simp [hi, hj, hi', heq, mt hiff.mpr heq, Matrix.J]
  · rw [(hsymm i).2 hi, (hsymm j).2 hj]
    have hi' : ¬ r + (2 * r - 1 - i.1) < r := by omega
    have hne : r + (2 * r - 1 - i.1) + (r + (2 * r - 1 - j.1)) ≠ 2 * r - 1 := by omega
    simp [hi, hj, hi', hne, Matrix.J]

/-- The anti-diagonal symplectic group $\mathrm{Sp}_{2r}(R) = \{h \in \mathrm{GL}_{2r}(R) :
h^\top J_{2r} h = J_{2r}\}$. -/
def antiDiagSymplectic (r : ℕ) : Subgroup (GL (Fin (2 * r)) R) where
  carrier := {h : GL (Fin (2 * r)) R | h.valᵀ * antiDiagJ R r * h.val = antiDiagJ R r}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.transpose_mul] at ha hb ⊢
    calc b.valᵀ * a.valᵀ * antiDiagJ R r * (a.val * b.val)
          = b.valᵀ * (a.valᵀ * antiDiagJ R r * a.val) * b.val := by simp only [Matrix.mul_assoc]
      _ = antiDiagJ R r := by rw [ha, hb]
  one_mem' := by simp [Set.mem_ofPred_eq]
  inv_mem' {h} hh := by
    simp only [Set.mem_ofPred_eq] at hh ⊢
    have ht : h.invᵀ * h.valᵀ = 1 := by rw [← Matrix.transpose_mul, h.val_inv, Matrix.transpose_one]
    calc h.invᵀ * antiDiagJ R r * h.inv
          = h.invᵀ * (h.valᵀ * antiDiagJ R r * h.val) * h.inv := by rw [hh]
      _ = (h.invᵀ * h.valᵀ) * antiDiagJ R r * (h.val * h.inv) := by simp only [Matrix.mul_assoc]
      _ = antiDiagJ R r := by rw [ht, h.val_inv, Matrix.one_mul, Matrix.mul_one]

/-- Underlying carrier set of `PadicGL.antiDiagSymplectic`. -/
lemma antiDiagSymplectic_def (r : ℕ) :
    (antiDiagSymplectic R r : Set (GL (Fin (2 * r)) R)) =
      {h : GL (Fin (2 * r)) R | h.valᵀ * antiDiagJ R r * h.val = antiDiagJ R r} := rfl

@[simp, grind =] lemma mem_antiDiagSymplectic_iff {r : ℕ} {h : GL (Fin (2 * r)) R} :
    h ∈ antiDiagSymplectic R r ↔ h.valᵀ * antiDiagJ R r * h.val = antiDiagJ R r := Iff.rfl

/-- Compatibility of `sympConjGL` with membership in `antiDiagSymplectic` and
`TauCeti.GLSymplecticFin`. -/
theorem sympConjGL_mem_iff {r : ℕ} (h : GL (Fin (2 * r)) R) :
    sympConjGL R r h ∈ TauCeti.GLSymplecticFin r R ↔ h ∈ antiDiagSymplectic R r := by
  rw [TauCeti.GLSymplecticFin.mem_iff', mem_antiDiagSymplectic_iff, coe_sympConjGL,
    ← sympConj_JFin R r, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  let D : Matrix (Fin (2 * r)) (Fin (2 * r)) R := (sympSignUnit R r).val
  have hD_tr : Dᵀ = D := by dsimp only [D]; rw [sympSignUnit_def, Matrix.diagonal_transpose]
  have hD_sq : D * D = 1 := sympSignUnit_mul_self R r
  have hinj : ∀ A B : Matrix (Fin (2 * r)) (Fin (2 * r)) R,
      A.submatrix (sympPermEquiv r) (sympPermEquiv r) =
        B.submatrix (sympPermEquiv r) (sympPermEquiv r) ↔ A = B := fun A B ↦
    ⟨fun heq ↦ by
      have hsub := congrArg (fun M ↦ M.submatrix (sympPermEquiv r).symm (sympPermEquiv r).symm) heq
      simpa [Matrix.submatrix_submatrix] using hsub, fun heq ↦ by rw [heq]⟩
  rw [hinj]
  change (D * h.val * D)ᵀ * (D * antiDiagJ R r * D) * (D * h.val * D) = D * antiDiagJ R r * D ↔ _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hD_tr]
  have hsimp : D * (h.valᵀ * D) * (D * antiDiagJ R r * D) * (D * h.val * D) =
      D * (h.valᵀ * antiDiagJ R r * h.val) * D := by
    calc _ = D * (h.valᵀ * ((D * D) * (antiDiagJ R r * ((D * D) * h.val)))) * D := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD_sq, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hsimp]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have h1 := congrArg (fun M ↦ D * M * D) heq
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc D D, hD_sq] using h1

/-- Explicit multiplicative equivalence conjugating `antiDiagSymplectic R r` onto
`TauCeti.GLSymplecticFin r R`. -/
def antiDiagSymplecticEquivGLSymplecticFin (r : ℕ) :
    antiDiagSymplectic R r ≃* TauCeti.GLSymplecticFin r R where
  toFun h := ⟨sympConjGL R r h.1, (sympConjGL_mem_iff R h.1).mpr h.2⟩
  invFun g := ⟨(sympConjGL R r).symm g.1, by rw [← sympConjGL_mem_iff R]; simp⟩
  left_inv h := Subtype.ext ((sympConjGL R r).symm_apply_apply h.1)
  right_inv g := Subtype.ext ((sympConjGL R r).apply_symm_apply g.1)
  map_mul' h₁ h₂ := Subtype.ext (map_mul (sympConjGL R r) h₁.1 h₂.1)

/-- Defining formula for `PadicGL.antiDiagSymplecticEquivGLSymplecticFin`. -/
lemma antiDiagSymplecticEquivGLSymplecticFin_def (r : ℕ) (h : antiDiagSymplectic R r) :
    (antiDiagSymplecticEquivGLSymplecticFin R r h).1.val =
      ((sympSignUnit R r).val * h.1.val * (sympSignUnit R r).val).submatrix
        (sympPermEquiv r) (sympPermEquiv r) := coe_sympConjGL R r h.1

@[simp, grind =] lemma coe_antiDiagSymplecticEquivGLSymplecticFin (r : ℕ)
    (h : antiDiagSymplectic R r) :
    (antiDiagSymplecticEquivGLSymplecticFin R r h : GL (Fin (r + r)) R) = sympConjGL R r h.1 := rfl

/-- Every matrix in `antiDiagSymplectic R r` has determinant equal to `1`. -/
theorem det_antiDiagSymplectic_eq_one {r : ℕ} {h : GL (Fin (2 * r)) R}
    (hh : h ∈ antiDiagSymplectic R r) : h.val.det = 1 := by
  have hdet := TauCeti.GLSymplecticFin.det_eq_one
    (antiDiagSymplecticEquivGLSymplecticFin R r ⟨h, hh⟩)
  change (antiDiagSymplecticEquivGLSymplecticFin R r ⟨h, hh⟩).1.val.det = 1 at hdet
  rw [antiDiagSymplecticEquivGLSymplecticFin_def, Matrix.det_submatrix_equiv_self,
    Matrix.det_mul, Matrix.det_mul] at hdet
  have hD : (sympSignUnit R r).val.det * (sympSignUnit R r).val.det = 1 := by
    rw [← Matrix.det_mul, sympSignUnit_mul_self, Matrix.det_one]
  calc h.val.det = (sympSignUnit R r).val.det * (sympSignUnit R r).val.det * h.val.det := by
        rw [hD, one_mul]
    _ = (sympSignUnit R r).val.det * h.val.det * (sympSignUnit R r).val.det := by ring
    _ = 1 := hdet

/-- The anti-diagonal symplectic group is closed in $\mathrm{GL}_{2r}(R)$ over any $T_1$
topological commutative ring. -/
theorem isClosed_antiDiagSymplectic (r : ℕ) [TopologicalSpace R] [T1Space R] [IsTopologicalRing R] :
    IsClosed ((antiDiagSymplectic R r : Subgroup (GL (Fin (2 * r)) R)) :
      Set (GL (Fin (2 * r)) R)) := by
  have hcont : Continuous fun h : GL (Fin (2 * r)) R ↦ h.valᵀ * antiDiagJ R r * h.val :=
    (Units.continuous_val.matrix_transpose.matrix_mul continuous_const).matrix_mul
      Units.continuous_val
  have hpre : ((antiDiagSymplectic R r : Subgroup (GL (Fin (2 * r)) R)) :
      Set (GL (Fin (2 * r)) R)) =
      (fun h : GL (Fin (2 * r)) R ↦ h.valᵀ * antiDiagJ R r * h.val) ⁻¹' {antiDiagJ R r} := by
    ext h; rfl
  rw [hpre]; exact isClosed_singleton.preimage hcont

/-- In rank zero, $\mathrm{Sp}_0(R) = \top = \{1\}$ on $\mathrm{GL}_0(R)$. -/
@[simp, grind =] theorem antiDiagSymplectic_zero_eq_top : antiDiagSymplectic R 0 = ⊤ := by
  ext h; simp only [mem_antiDiagSymplectic_iff, Subgroup.mem_top, iff_true]
  ext i; exact Fin.elim0 i
end GroupSp
end AntiDiagSymplectic

/-! ### Section 3: Mirabolic subgroups `Q_r` and `P(Sp_{2r})` -/

section Mirabolic
variable (R : Type*) [CommRing R]

/-- The mirabolic subgroup $Q_r(R) \le \mathrm{GL}_r(R)$: for $r = 0$ it is $\top$, and for
$r \ge 1$ it is the stabilizer of the last standard row $e_r^\top$. -/
def mirabolicSubgroup (r : ℕ) : Subgroup (GL (Fin r) R) where
  carrier := {g : GL (Fin r) R | ∀ (hr : 0 < r) (j : Fin r),
    g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0}
  mul_mem' {a b} ha hb := by
    intro hr j; simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply] at ha hb ⊢
    rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
    · rw [ha hr ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]; simp [hb hr j]
    · intro k _ hk; have hne : k.1 ≠ r - 1 := fun h ↦ hk (Fin.ext h); rw [ha hr k]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' := fun _ _ ↦ by simp only [Units.val_one, Matrix.one_apply, Fin.ext_iff, eq_comm]
  inv_mem' {g} hg := by
    intro hr j; simp only [Set.mem_ofPred_eq] at hg ⊢
    have hmul := congrArg (fun M : Matrix (Fin r) (Fin r) R ↦
      M ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j) g.val_inv
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      at hmul
    · rw [hg hr ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩] at hmul
      simpa [Fin.ext_iff, eq_comm] using hmul
    · intro k _ hk; have hne : k.1 ≠ r - 1 := fun h ↦ hk (Fin.ext h); rw [hg hr k]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Underlying carrier set of `PadicGL.mirabolicSubgroup`. -/
lemma mirabolicSubgroup_def (r : ℕ) :
    (mirabolicSubgroup R r : Set (GL (Fin r) R)) =
      {g : GL (Fin r) R | ∀ (hr : 0 < r) (j : Fin r),
        g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0} := rfl

@[simp, grind =] lemma mem_mirabolicSubgroup_iff {r : ℕ} {g : GL (Fin r) R} :
    g ∈ mirabolicSubgroup R r ↔
      ∀ (hr : 0 < r) (j : Fin r),
        g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0 := Iff.rfl

/-- The mirabolic subgroup $Q_r(R)$ is closed in $\mathrm{GL}_r(R)$. -/
theorem isClosed_mirabolicSubgroup (r : ℕ) [TopologicalSpace R] [T1Space R] :
    IsClosed ((mirabolicSubgroup R r : Subgroup (GL (Fin r) R)) : Set (GL (Fin r) R)) := by
  by_cases hr : 0 < r
  · let i0 : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hset : (mirabolicSubgroup R r : Set (GL (Fin r) R)) =
        ⋂ j : Fin r, (fun g : GL (Fin r) R ↦ g.val i0 j) ⁻¹'
            {if j.1 = r - 1 then (1 : R) else 0} := by
      ext g; simp only [SetLike.mem_coe, mem_mirabolicSubgroup_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h j ↦ h hr j, fun h _ j ↦ h j⟩
    rw [hset]
    refine isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i0).comp
      (Units.continuous_val : Continuous fun g : GL (Fin r) R ↦ g.val))
  · have htop : (mirabolicSubgroup R r : Set (GL (Fin r) R)) = Set.univ := by
      ext g; simp [mem_mirabolicSubgroup_iff, hr]
    rw [htop]; exact isClosed_univ

/-- In rank one, $Q_1(R) = \{1\}$. -/
@[simp, grind =] theorem mirabolicSubgroup_one_eq_bot : mirabolicSubgroup R 1 = ⊥ := by
  ext g; simp only [mem_mirabolicSubgroup_iff, Subgroup.mem_bot]
  constructor
  · intro hg; apply Units.ext; ext i j; fin_cases i; fin_cases j; simpa using hg Nat.one_pos 0
  · rintro rfl _ j; fin_cases j; simp

/-- Duality between $Q_r$ and stabilizers of $e_1$: for $r \ge 1$, $g \in Q_r$ if and only if
$g^\# e_1 = e_1$. -/
theorem mem_mirabolicSubgroup_iff_dual_fixes_e1 {r : ℕ} (hr : 0 < r) {g : GL (Fin r) R} :
    g ∈ mirabolicSubgroup R r ↔
      (antiDiagInvTranspose g).val.mulVec (Pi.single (⟨0, hr⟩ : Fin r) 1) =
        Pi.single (⟨0, hr⟩ : Fin r) 1 := by
  have hinv_mem : g ∈ mirabolicSubgroup R r ↔ g⁻¹ ∈ mirabolicSubgroup R r :=
    ⟨fun h ↦ Subgroup.inv_mem _ h, fun h ↦ by simpa using Subgroup.inv_mem _ h⟩
  have h0rev : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
    ext; simp [Fin.val_rev]
  rw [hinv_mem, mem_mirabolicSubgroup_iff]
  constructor
  · intro hg; ext i; rw [Matrix.mulVec_single_one]
    change (antiDiagInvTranspose g).val i ⟨0, hr⟩ = _
    rw [antiDiagInvTranspose_apply, h0rev]
    have hgi : g.inv ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ i.rev =
        if i.rev.1 = r - 1 then 1 else 0 := hg hr i.rev
    rw [hgi, Pi.single_apply, Fin.val_rev]
    have hiff : r - (i.1 + 1) = r - 1 ↔ i = ⟨0, hr⟩ := by rw [Fin.ext_iff]; dsimp; omega
    by_cases hi : i = ⟨0, hr⟩
    · simp [hi]
    · simp [hi, mt hiff.mp hi]
  · intro hfix _ j
    have hval := congrFun hfix j.rev
    rw [Matrix.mulVec_single_one] at hval
    change (antiDiagInvTranspose g).val j.rev ⟨0, hr⟩ =
      (Pi.single (⟨0, hr⟩ : Fin r) (1 : R) : Fin r → R) j.rev at hval
    rw [antiDiagInvTranspose_apply, Fin.rev_rev, h0rev, Pi.single_apply] at hval
    have hiff : j.rev = ⟨0, hr⟩ ↔ j.1 = r - 1 := by rw [Fin.ext_iff, Fin.val_rev]; dsimp; omega
    by_cases hj : j.1 = r - 1
    · simpa [hj, hiff.mpr hj] using hval
    · simpa [hj, mt hiff.mp hj] using hval

/-- The mirabolic symplectic subgroup
$P(\mathrm{Sp}_{2r}(R)) = \mathrm{Stab}_{\mathrm{Sp}_{2r}}(e_1)$ (and $\top$ when $r = 0$). -/
def symplecticMirabolic (r : ℕ) : Subgroup (GL (Fin (2 * r)) R) where
  carrier := {h : GL (Fin (2 * r)) R | h ∈ antiDiagSymplectic R r ∧
    ∀ (hr : 0 < 2 * r), h.val.mulVec (Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1) =
      Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1}
  mul_mem' {a b} ha hb := by
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, fun hr ↦ ?_⟩
    change (a.val * b.val) *ᵥ Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 =
      Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1
    rw [← Matrix.mulVec_mulVec, hb.2 hr, ha.2 hr]
  one_mem' := ⟨Subgroup.one_mem _, fun _ ↦ Matrix.one_mulVec _⟩
  inv_mem' {h} hh := by
    refine ⟨Subgroup.inv_mem _ hh.1, fun hr ↦ ?_⟩
    have hfix : h.val *ᵥ Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 =
        Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 := hh.2 hr
    calc h.inv *ᵥ Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1
          = h.inv *ᵥ (h.val *ᵥ Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1) := by rw [hfix]
      _ = (h.inv * h.val) *ᵥ Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 := by rw [h.inv_val, Matrix.one_mulVec]

/-- Underlying carrier set of `PadicGL.symplecticMirabolic`. -/
lemma symplecticMirabolic_def (r : ℕ) :
    (symplecticMirabolic R r : Set (GL (Fin (2 * r)) R)) =
      {h : GL (Fin (2 * r)) R | h ∈ antiDiagSymplectic R r ∧
        ∀ (hr : 0 < 2 * r), h.val.mulVec (Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1) =
          Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1} := rfl

@[simp, grind =] lemma mem_symplecticMirabolic_iff {r : ℕ} {h : GL (Fin (2 * r)) R} :
    h ∈ symplecticMirabolic R r ↔
      h ∈ antiDiagSymplectic R r ∧
        ∀ (hr : 0 < 2 * r), h.val.mulVec (Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1) =
          Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1 := Iff.rfl

/-- Inclusion $P(\mathrm{Sp}_{2r}(R)) \le \mathrm{Sp}_{2r}(R)$. -/
theorem symplecticMirabolic_le_antiDiagSymplectic (r : ℕ) :
    symplecticMirabolic R r ≤ antiDiagSymplectic R r := fun _ hh ↦ hh.1

/-- The mirabolic symplectic subgroup $P(\mathrm{Sp}_{2r}(R))$ is closed in
$\mathrm{GL}_{2r}(R)$. -/
theorem isClosed_symplecticMirabolic (r : ℕ) [TopologicalSpace R] [T1Space R]
    [IsTopologicalRing R] :
    IsClosed ((symplecticMirabolic R r : Subgroup (GL (Fin (2 * r)) R)) :
      Set (GL (Fin (2 * r)) R)) := by
  by_cases hr : 0 < 2 * r
  · have hset : (symplecticMirabolic R r : Set (GL (Fin (2 * r)) R)) =
        (antiDiagSymplectic R r : Set (GL (Fin (2 * r)) R)) ∩
          (fun h : GL (Fin (2 * r)) R ↦
            h.val.mulVec (Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1)) ⁻¹'
              {Pi.single (⟨0, hr⟩ : Fin (2 * r)) 1} := by
      ext h; simp only [SetLike.mem_coe, mem_symplecticMirabolic_iff, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hr⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
    rw [hset]
    refine (isClosed_antiDiagSymplectic R r).inter (isClosed_singleton.preimage ?_)
    refine continuous_pi fun i ↦ ?_
    simp_rw [Matrix.mulVec_single_one]
    exact (continuous_apply (⟨0, hr⟩ : Fin (2 * r))).comp
      ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun h : GL (Fin (2 * r)) R ↦ h.val))
  · have hr0 : r = 0 := by omega
    subst hr0
    have htop : (symplecticMirabolic R 0 : Set (GL (Fin (2 * 0)) R)) = Set.univ := by
      ext h; simp only [SetLike.mem_coe, mem_symplecticMirabolic_iff, Set.mem_univ, iff_true,
        antiDiagSymplectic_zero_eq_top, Subgroup.mem_top, true_and]; intro hlt; omega
    rw [htop]; exact isClosed_univ

/-- In rank one, $P(\mathrm{Sp}_2(F)) = N_2(F)$ over any field $F$. -/
theorem symplecticMirabolic_one_eq_maxUnipotent (F : Type*) [Field F] :
    symplecticMirabolic F 1 = AutomorphicForm.maxUnipotentSubgroup F 2 := by
  ext h
  rw [mem_symplecticMirabolic_iff, mem_antiDiagSymplectic_iff,
    AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  have h2 : 0 < 2 * 1 := by omega
  constructor
  · rintro ⟨hsp, hfix⟩
    have h00 : h.val 0 0 = 1 := by simpa [Matrix.mulVec_single_one] using congrFun (hfix h2) 0
    have h10 : h.val 1 0 = 0 := by simpa [Matrix.mulVec_single_one] using congrFun (hfix h2) 1
    have hdet : h.val.det = 1 :=
      det_antiDiagSymplectic_eq_one F ((mem_antiDiagSymplectic_iff F).mpr hsp)
    rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero, one_mul] at hdet
    have hinv10 : h.inv 1 0 = 0 := by
      have hm := congrFun (congrFun h.val_inv 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, hdet] using hm
    have hinv00 : h.inv 0 0 = 1 := by
      have hm := congrFun (congrFun h.val_inv 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, h00, hinv10] at hm
      simpa using hm
    have hinv11 : h.inv 1 1 = 1 := by
      have hm := congrFun (congrFun h.val_inv 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, hdet] using hm
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have heq : i = j := hij; subst heq; fin_cases i <;> simp [h00, hdet]
    · fin_cases i <;> fin_cases j <;> simp_all
    · have heq : i = j := hij; subst heq
      change h.inv i i = (1 : Matrix (Fin 2) (Fin 2) F) i i
      fin_cases i <;> simp [hinv00, hinv11]
    · change h.inv i j = 0; fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨hd, hl, -, -⟩
    have h00 : h.val 0 0 = 1 := hd 0 0 rfl
    have h11 : h.val 1 1 = 1 := hd 1 1 rfl
    have h10 : h.val 1 0 = 0 := hl 1 0 (by decide)
    refine ⟨?_, fun _ ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, antiDiagJ_apply, h00, h11, h10]
    · ext i; fin_cases i <;> simp [h00, h10]

/-- Concrete `[Nontrivial]` witness: over `ℚ`, `antiDiagSymplectic ℚ 1` contains a non-identity
element (the unipotent matrix `[[1, 1], [0, 1]]`), and `GL (Fin 2) ℚ` contains an element outside
`antiDiagSymplectic ℚ 1` (the scalar matrix `2 • 1`). -/
theorem exists_antiDiagSymplectic_nontrivial :
    (∃ h : GL (Fin 2) ℚ, h ∈ antiDiagSymplectic ℚ 1 ∧ h ≠ 1) ∧
    (∃ g : GL (Fin 2) ℚ, g ∉ antiDiagSymplectic ℚ 1) := by
  let uMat : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let uInv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let u : GL (Fin 2) ℚ :=
    { val := uMat, inv := uInv
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [uMat, uInv, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [uMat, uInv, Matrix.mul_apply, Fin.sum_univ_two] }
  let s : GL (Fin 2) ℚ :=
    { val := (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
      inv := (2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
      val_inv := by simp
      inv_val := by simp }
  refine ⟨⟨u, ?_, ?_⟩, ⟨s, ?_⟩⟩
  · rw [mem_antiDiagSymplectic_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, uMat, Matrix.mul_apply, Fin.sum_univ_two, antiDiagJ_apply, Function.swap]
  · intro h; have h01 := congrArg (fun g : GL (Fin 2) ℚ ↦ g.val 0 1) h; norm_num [u, uMat] at h01
  · intro hs; have hdet := det_antiDiagSymplectic_eq_one ℚ hs
    have hdet2 : s.val.det = 4 := by simp [s]; norm_num
    rw [hdet2] at hdet; norm_num at hdet

/-- Concrete `[Nontrivial]` witness: over `ℚ`, `mirabolicSubgroup ℚ 2` contains a non-identity
element (the upper-unipotent matrix `[[1, 1], [0, 1]]`) and excludes `antiDiagUnit ℚ 2`. -/
theorem exists_mirabolicSubgroup_nontrivial :
    (∃ g : GL (Fin 2) ℚ, g ∈ mirabolicSubgroup ℚ 2 ∧ g ≠ 1) ∧
    (∃ g : GL (Fin 2) ℚ, g ∉ mirabolicSubgroup ℚ 2) := by
  let u : GL (Fin 2) ℚ :=
    { val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
      inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  refine ⟨⟨u, ?_, ?_⟩, ⟨antiDiagUnit ℚ 2, ?_⟩⟩
  · intro _ j; fin_cases j <;> simp [u]
  · intro h; have h01 := congrArg (fun g : GL (Fin 2) ℚ ↦ g.val 0 1) h; norm_num [u] at h01
  · intro hw; have h10 := hw (by omega) 0; simp [antiDiagUnit, antiDiagMat_apply] at h10

end Mirabolic
end PadicGL
