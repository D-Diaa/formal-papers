module

public import PaperLib.GroupTheory.Automorphism.SpecialAut
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Int.Units

/-!
# Surjectivity of Free-Group Abelianization onto $\mathrm{GL}_n(\mathbb{Z})$

This module proves Nielsen's surjectivity theorem for the abelianization homomorphism
$\mathrm{ab} : \mathrm{Aut}(F_n) \to \mathrm{GL}_n(\mathbb{Z})$ on finite-rank free groups
$F_n = \mathrm{FreeGroup}(\mathrm{Fin}\,n)$, together with the canonical abelianization
isomorphism and subgroup transport:

- **Surjectivity onto $\mathrm{GL}_n(\mathbb{Z})$**: `FreeGroup.abGLHom_surjective` lifts every
  element of $\mathrm{GL}_n(\mathbb{Z})$ to $\mathrm{Aut}(F_n)$ by combining
  `FreeGroup.specialAutToSL_surjective` with the determinant-$(-1)$ sign-inversion automorphism
  `FreeGroup.flipAut`.
- **Canonical abelianization isomorphism**: `FreeGroup.abelianizationEquivPi` identifies
  $F_n^{\mathrm{ab}}$ with $\mathrm{Multiplicative}(\mathrm{Fin}\,n \to \mathbb{Z})$ via the
  exponent-sum map `FreeGroup.expSum`, with explicit inverse given by products of generator powers.
- **Equivariance**: `FreeGroup.abelianizationEquivPi_map_aut` and
  `FreeGroup.abelianizationEquivPi_conj_aut` intertwine `MulEquiv.abelianizationCongr` with
  matrix-vector multiplication `FreeGroup.glMulAutPi` via `FreeGroup.abMatrix` and
  `FreeGroup.abGLHom`.
- **Subgroup preimage transport**: `FreeGroup.map_comap_abPiHom`,
  `FreeGroup.exists_aut_map_comap_abPiHom`, and `FreeGroup.exists_aut_map_comap_addSubgroup`
  transport preimages of subgroups of $\mathrm{Multiplicative}(\mathrm{Fin}\,n \to \mathbb{Z})$
  (and additive subgroups of $\mathrm{Fin}\,n \to \mathbb{Z}$) under automorphisms lifting elements
  of $\mathrm{GL}_n(\mathbb{Z})$.

All results are proved under standard Lean axioms.
-/

public section

namespace FreeGroup

/-! ### Surjectivity of $\mathrm{ab} : \mathrm{Aut}(F_n) \to \mathrm{GL}_n(\mathbb{Z})$ -/

section Surjectivity

/-- The abelianization matrix of a coordinate sign inversion `flipAut i` has unit determinant
`-1` in $\mathbb{Z}^\times$. -/
@[simp]
theorem det_abGLHom_flipAut {n : ℕ} (i : Fin n) :
    Matrix.GeneralLinearGroup.det (abGLHom n (flipAut i)) = -1 := by
  ext
  change (abMatrix (flipAut i)).det = (-1 : ℤ)
  exact det_abMatrix_flipAut i

/-- Nielsen's theorem: the abelianization homomorphism
`abGLHom n : MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ` is surjective
for every rank `n : ℕ`. -/
theorem abGLHom_surjective (n : ℕ) : Function.Surjective (abGLHom n) := by
  intro A
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    exact Units.ext (Matrix.ext fun i _ ↦ i.elim0)
  | succ m =>
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with hdet | hdet
    · have hA : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).det = 1 := by
        simpa [Matrix.GeneralLinearGroup.det] using congrArg Units.val hdet
      obtain ⟨φ, hφ⟩ := specialAutToSL_surjective (m + 1) ⟨(A : Matrix _ _ ℤ), hA⟩
      refine ⟨φ.1, Units.ext ?_⟩
      simpa [coe_abGLHom, coe_specialAutToSL] using congrArg Subtype.val hφ
    · let f : MulAut (FreeGroup (Fin (m + 1))) := flipAut (0 : Fin (m + 1))
      let B : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ := A * (abGLHom (m + 1) f)⁻¹
      have hBdetU : Matrix.GeneralLinearGroup.det B = 1 := by
        simp [B, f, hdet, det_abGLHom_flipAut]
      have hBdet : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).det = 1 := by
        simpa [Matrix.GeneralLinearGroup.det] using congrArg Units.val hBdetU
      obtain ⟨φ, hφ⟩ := specialAutToSL_surjective (m + 1) ⟨(B : Matrix _ _ ℤ), hBdet⟩
      refine ⟨φ.1 * f, ?_⟩
      have hφGL : abGLHom (m + 1) φ.1 = B := Units.ext <| by
        simpa [coe_abGLHom, coe_specialAutToSL] using congrArg Subtype.val hφ
      rw [MonoidHom.map_mul, hφGL]
      simp [B]

/-- Concrete rank-2 witness that `abGLHom 2` attains determinant `-1` in $\mathbb{Z}^\times$. -/
theorem exists_abGLHom_det_eq_neg_one :
    ∃ φ : MulAut (FreeGroup (Fin 2)),
      Matrix.GeneralLinearGroup.det (abGLHom 2 φ) = -1 :=
  ⟨flipAut (0 : Fin 2), det_abGLHom_flipAut 0⟩

end Surjectivity

/-! ### Canonical Abelianization Isomorphism $F_n^{\mathrm{ab}} \simeq \mathbb{Z}^n$ -/

section AbelianizationEquiv

private noncomputable def expSumPiHom (n : ℕ) :
    FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) where
  toFun w := Multiplicative.ofAdd (fun i ↦ expSum i w)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [expSum_mul]

private noncomputable def piToAbHom (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* Group.Abelianization (FreeGroup (Fin n)) where
  toFun x := ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i)
  map_one' := by
    simp
  map_mul' x y := by
    simp [zpow_add, Finset.prod_mul_distrib]

private lemma piToAbHom_comp_lift_expSumPiHom (n : ℕ) :
    (piToAbHom n).comp (Group.Abelianization.lift (expSumPiHom n)) = MonoidHom.id _ := by
  apply Group.Abelianization.hom_ext
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Group.Abelianization.lift_apply_of]
  change ∏ i : Fin n, Group.Abelianization.of (of i) ^ expSum i (of j) =
    Group.Abelianization.of (of j)
  rw [Finset.prod_eq_single j]
  · simp [expSum_of_self]
  · intro i _ hij
    simp [expSum_of_ne hij.symm]
  · intro h
    exact (h (Finset.mem_univ j)).elim

private lemma lift_expSumPiHom_comp_piToAbHom (n : ℕ) (x : Multiplicative (Fin n → ℤ)) :
    Group.Abelianization.lift (expSumPiHom n) (piToAbHom n x) = x := by
  apply Multiplicative.toAdd.injective
  funext j
  change Multiplicative.toAdd
      (Group.Abelianization.lift (expSumPiHom n)
        (∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i))) j =
    Multiplicative.toAdd x j
  rw [map_prod, toAdd_prod, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [expSumPiHom, expSum_of_self]
  · intro i _ hij
    simp [expSumPiHom, expSum_of_ne hij]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- Canonical abelianization isomorphism
`Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ)` sending the class of a
word `w` to its coordinatewise exponent-sum vector `fun i ↦ expSum i w`. -/
noncomputable def abelianizationEquivPi (n : ℕ) :
    Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ) where
  toFun := Group.Abelianization.lift (expSumPiHom n)
  invFun := piToAbHom n
  left_inv x := by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun (piToAbHom_comp_lift_expSumPiHom n) x
  right_inv := lift_expSumPiHom_comp_piToAbHom n
  map_mul' := (Group.Abelianization.lift (expSumPiHom n)).map_mul

/-- Evaluation of `abelianizationEquivPi` on `Group.Abelianization.of w` via exponent sums. -/
@[simp]
theorem abelianizationEquivPi_of (n : ℕ) (w : FreeGroup (Fin n)) :
    abelianizationEquivPi n (Group.Abelianization.of w) =
      Multiplicative.ofAdd (fun i ↦ expSum i w) := by
  change Group.Abelianization.lift (expSumPiHom n) (Group.Abelianization.of w) = _
  rw [Group.Abelianization.lift_apply_of]
  rfl

/-- Coordinatewise evaluation of `abelianizationEquivPi n (Group.Abelianization.of w)`. -/
theorem abelianizationEquivPi_of_toAdd (n : ℕ) (w : FreeGroup (Fin n)) (i : Fin n) :
    Multiplicative.toAdd (abelianizationEquivPi n (Group.Abelianization.of w)) i = expSum i w := by
  rw [abelianizationEquivPi_of]
  rfl

/-- Evaluation of `abelianizationEquivPi` on a free generator `of i`. -/
theorem abelianizationEquivPi_of_of (n : ℕ) (i : Fin n) :
    abelianizationEquivPi n (Group.Abelianization.of (of i)) =
      Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
  rw [abelianizationEquivPi_of]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [expSum_of_self]
  · simp [expSum_of_ne (Ne.symm h), Pi.single_eq_of_ne h]

/-- Explicit product formula for the inverse of `abelianizationEquivPi`. -/
theorem abelianizationEquivPi_symm_apply (n : ℕ) (x : Multiplicative (Fin n → ℤ)) :
    (abelianizationEquivPi n).symm x =
      ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i) := by
  rfl

/-- Evaluation of `(abelianizationEquivPi n).symm` on a single-coordinate vector. -/
@[simp]
theorem abelianizationEquivPi_symm_ofAdd_single (n : ℕ) (i : Fin n) (k : ℤ) :
    (abelianizationEquivPi n).symm (Multiplicative.ofAdd (Pi.single i k)) =
      Group.Abelianization.of (of i) ^ k := by
  rw [abelianizationEquivPi_symm_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact (h (Finset.mem_univ i)).elim

end AbelianizationEquiv

/-! ### Equivariance with $\mathrm{GL}_n(\mathbb{Z})$ and Matrix-Vector Multiplication -/

section Equivariance

/-- Multiplicative automorphism of `Multiplicative (Fin n → ℤ)` induced by left multiplication
with an invertible integer matrix `γ : Matrix.GeneralLinearGroup (Fin n) ℤ`. -/
noncomputable def glMulAutPi {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    MulAut (Multiplicative (Fin n → ℤ)) where
  toFun x := Multiplicative.ofAdd
    ((γ : Matrix (Fin n) (Fin n) ℤ).mulVec (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd
    (((γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).mulVec
      (Multiplicative.toAdd x))
  left_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec]
    have hmul :
        ((γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
          (γ : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      exact_mod_cast γ.inv_mul
    rw [hmul, Matrix.one_mulVec]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec]
    have hmul :
        (γ : Matrix (Fin n) (Fin n) ℤ) *
          ((γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      exact_mod_cast γ.mul_inv
    rw [hmul, Matrix.one_mulVec]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp [Matrix.mulVec_add]

/-- Formula for applying `glMulAutPi γ`. -/
@[simp]
theorem glMulAutPi_apply {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    glMulAutPi γ x =
      Multiplicative.ofAdd ((γ : Matrix (Fin n) (Fin n) ℤ).mulVec (Multiplicative.toAdd x)) := by
  rfl

/-- Additive coordinates of `glMulAutPi γ x` are given by `Matrix.mulVec`. -/
theorem toAdd_glMulAutPi {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    Multiplicative.toAdd (glMulAutPi γ x) =
      (γ : Matrix (Fin n) (Fin n) ℤ).mulVec (Multiplicative.toAdd x) := by
  rfl

/-- Compatibility of `glMulAutPi` with `Matrix.mulVecLin`. -/
theorem toAdd_glMulAutPi_eq_mulVecLin {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    Multiplicative.toAdd (glMulAutPi γ x) =
      Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ) (Multiplicative.toAdd x) := by
  rfl

/-- Inverse of `glMulAutPi γ` is `glMulAutPi γ⁻¹`. -/
@[simp]
theorem glMulAutPi_symm {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (glMulAutPi γ).symm = glMulAutPi γ⁻¹ := by
  ext x
  rfl

/-- `glMulAutPi 1` is the identity automorphism. -/
@[simp]
theorem glMulAutPi_one (n : ℕ) :
    glMulAutPi (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) = 1 := by
  ext x i
  simp

/-- `glMulAutPi` is multiplicative in `γ`. -/
@[simp]
theorem glMulAutPi_mul {n : ℕ} (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    glMulAutPi (γ₁ * γ₂) = glMulAutPi γ₁ * glMulAutPi γ₂ := by
  ext x i
  change (((γ₁ * γ₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix _ _ ℤ).mulVec
      (Multiplicative.toAdd x)) i = _
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  rfl

/-- Equivariance of `abelianizationEquivPi` with respect to `MulEquiv.abelianizationCongr` and
`abMatrix`: the induced automorphism on $F_n^{\mathrm{ab}} \simeq \mathbb{Z}^n$ acts by left
multiplication with `abMatrix φ`. -/
theorem abelianizationEquivPi_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    abelianizationEquivPi n (φ.abelianizationCongr x) =
      Multiplicative.ofAdd
        ((abMatrix φ).mulVec (Multiplicative.toAdd (abelianizationEquivPi n x))) := by
  refine QuotientGroup.induction_on x fun w ↦ ?_
  change abelianizationEquivPi n (φ.abelianizationCongr (Group.Abelianization.of w)) =
    Multiplicative.ofAdd
      ((abMatrix φ).mulVec
        (Multiplicative.toAdd (abelianizationEquivPi n (Group.Abelianization.of w))))
  rw [Group.abelianizationCongr_of, abelianizationEquivPi_of, abelianizationEquivPi_of]
  congr 1
  funext i
  rw [toAdd_ofAdd, expSum_aut_apply]
  rfl

/-- Additive-coordinate form of `abelianizationEquivPi_map_aut`. -/
theorem toAdd_abelianizationEquivPi_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    Multiplicative.toAdd (abelianizationEquivPi n (φ.abelianizationCongr x)) =
      (abMatrix φ).mulVec (Multiplicative.toAdd (abelianizationEquivPi n x)) := by
  rw [abelianizationEquivPi_map_aut]
  rfl

/-- Equivariance of `abelianizationEquivPi` expressed via `glMulAutPi (abGLHom n φ)`. -/
theorem abelianizationEquivPi_map_aut_eq_glMulAutPi {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    abelianizationEquivPi n (φ.abelianizationCongr x) =
      glMulAutPi (abGLHom n φ) (abelianizationEquivPi n x) :=
  abelianizationEquivPi_map_aut φ x

/-- Conjugating `φ.abelianizationCongr` by `abelianizationEquivPi n` recovers
`glMulAutPi (abGLHom n φ)`. -/
theorem abelianizationEquivPi_conj_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    (abelianizationEquivPi n).symm.trans
        (φ.abelianizationCongr.trans (abelianizationEquivPi n)) =
      glMulAutPi (abGLHom n φ) := by
  apply MulEquiv.ext
  intro x
  simp only [MulEquiv.trans_apply]
  rw [abelianizationEquivPi_map_aut_eq_glMulAutPi, MulEquiv.apply_symm_apply]

end Equivariance

/-! ### Subgroup Preimage Transport Along Abelianization -/

section SubgroupTransport

/-- Composite abelianization homomorphism `FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ)`
given by `abelianizationEquivPi n ∘ Group.Abelianization.of`. -/
noncomputable def abPiHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  (abelianizationEquivPi n).toMonoidHom.comp Group.Abelianization.of

theorem abPiHom_def (n : ℕ) :
    abPiHom n = (abelianizationEquivPi n).toMonoidHom.comp Group.Abelianization.of := by
  rfl

/-- Evaluation of `abPiHom n` on a word `w` via exponent sums. -/
@[simp]
theorem abPiHom_apply (n : ℕ) (w : FreeGroup (Fin n)) :
    abPiHom n w = Multiplicative.ofAdd (fun i ↦ expSum i w) :=
  abelianizationEquivPi_of n w

/-- Evaluation of `abPiHom n` on a free generator `of i`. -/
theorem abPiHom_of (n : ℕ) (i : Fin n) :
    abPiHom n (of i) = Multiplicative.ofAdd (Pi.single i (1 : ℤ)) :=
  abelianizationEquivPi_of_of n i

/-- `abPiHom n` is surjective. -/
theorem abPiHom_surjective (n : ℕ) : Function.Surjective (abPiHom n) := by
  intro y
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective ((abelianizationEquivPi n).symm y)
  refine ⟨w, ?_⟩
  rw [abPiHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change abelianizationEquivPi n (QuotientGroup.mk w) = y
  rw [hw, MulEquiv.apply_symm_apply]

/-- The kernel of `abPiHom n` is the commutator subgroup of `FreeGroup (Fin n)`. -/
theorem ker_abPiHom (n : ℕ) : (abPiHom n).ker = commutator (FreeGroup (Fin n)) := by
  ext w
  rw [MonoidHom.mem_ker, abPiHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_eq_one_iff (abelianizationEquivPi n) (abelianizationEquivPi n).injective]
  exact Group.Abelianization.ker_of (FreeGroup (Fin n)) ▸ Iff.rfl

/-- Equivariance of `abPiHom n` with respect to automorphisms of `FreeGroup (Fin n)`. -/
theorem abPiHom_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (w : FreeGroup (Fin n)) :
    abPiHom n (φ w) = glMulAutPi (abGLHom n φ) (abPiHom n w) := by
  rw [abPiHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← Group.abelianizationCongr_of, abelianizationEquivPi_map_aut_eq_glMulAutPi]
  rfl

/-- Any subgroup of `FreeGroup (Fin n)` containing the commutator subgroup is the preimage
under `abPiHom n` of its image in `Multiplicative (Fin n → ℤ)`. -/
theorem comap_map_abPiHom_of_commutator_le {n : ℕ} {H : Subgroup (FreeGroup (Fin n))}
    (hH : commutator (FreeGroup (Fin n)) ≤ H) :
    (H.map (abPiHom n)).comap (abPiHom n) = H := by
  rw [Subgroup.comap_map_eq_self]
  rwa [ker_abPiHom]

/-- Transport of subgroup preimages along `abPiHom n` under any automorphism
`φ : MulAut (FreeGroup (Fin n))`. -/
theorem map_comap_abPiHom {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (M : Subgroup (Multiplicative (Fin n → ℤ))) :
    (M.comap (abPiHom n)).map φ.toMonoidHom =
      (M.map (glMulAutPi (abGLHom n φ)).toMonoidHom).comap (abPiHom n) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨abPiHom n u, hu, ?_⟩
    exact (abPiHom_map_aut φ u).symm
  · rintro ⟨y, hy, hyw⟩
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    change abPiHom n (φ.symm w) ∈ M
    have hstep : glMulAutPi (abGLHom n φ) (abPiHom n (φ.symm w)) = abPiHom n w := by
      rw [← abPiHom_map_aut φ (φ.symm w), φ.apply_symm_apply]
    have heq : abPiHom n (φ.symm w) = y :=
      (glMulAutPi (abGLHom n φ)).injective (hstep.trans hyw.symm)
    rwa [heq]

/-- Lifting any `γ : GL (Fin n) ℤ` to an automorphism of `FreeGroup (Fin n)` that simultaneously
transports preimages of all subgroups of `Multiplicative (Fin n → ℤ)`. -/
theorem exists_aut_map_comap_abPiHom {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ∃ φ : MulAut (FreeGroup (Fin n)),
      abGLHom n φ = γ ∧
        ∀ M : Subgroup (Multiplicative (Fin n → ℤ)),
          (M.comap (abPiHom n)).map φ.toMonoidHom =
            (M.map (glMulAutPi γ).toMonoidHom).comap (abPiHom n) := by
  obtain ⟨φ, hφ⟩ := abGLHom_surjective n γ
  refine ⟨φ, hφ, fun M ↦ ?_⟩
  rw [map_comap_abPiHom, hφ]

/-- Additive-subgroup version of `exists_aut_map_comap_abPiHom`: any `γ : GL (Fin n) ℤ` lifts to
an automorphism of `FreeGroup (Fin n)` transporting preimages of additive subgroups of
`Fin n → ℤ` according to `Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ)`. -/
theorem exists_aut_map_comap_addSubgroup {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ∃ φ : MulAut (FreeGroup (Fin n)),
      abGLHom n φ = γ ∧
        ∀ L : AddSubgroup (Fin n → ℤ),
          (L.toSubgroup.comap (abPiHom n)).map φ.toMonoidHom =
            (L.map
              (Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ)).toAddMonoidHom).toSubgroup.comap
                (abPiHom n) := by
  obtain ⟨φ, hφ, hmap⟩ := exists_aut_map_comap_abPiHom γ
  refine ⟨φ, hφ, fun L ↦ ?_⟩
  rw [hmap L.toSubgroup]
  congr 1

end SubgroupTransport

end FreeGroup
