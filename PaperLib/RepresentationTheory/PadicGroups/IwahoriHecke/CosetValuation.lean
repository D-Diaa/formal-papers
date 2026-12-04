module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Valuation Uniqueness of Extended Affine Weyl Representatives in Bruhat–Iwahori Double Cosets

This module establishes the entrywise algebraic and valuation-theoretic structure of the Iwahori
subgroup $I_n(F) \le \mathrm{GL}_n(F)$, evaluates multiplication by extended affine Weyl monomial
matrices $\dot{w}_\varpi$ in single-term matrix form, proves uniqueness of the Weyl representative
$w \in \widetilde{W}_n = X_*(T_n) \rtimes S_n$ inside each Bruhat–Iwahori double coset
$I_n(F) \dot{w}_\varpi I_n(F)$, and develops the core invariance API of the double-coset carrier
`PadicGroups.iwahoriDoubleCosetSet` across all ranks $n \in \mathbb{N}$:

1. **Single-term monomial matrix entry formulas and Iwahori entrywise criteria**: exact single-term
   identities `PadicGroups.iwahoriDoubleCoset_mul_monomialGL_apply` and
   `PadicGroups.iwahoriDoubleCoset_monomialGL_mul_apply`, diagonal-unit and subdiagonal
   maximal-ideal properties of elements in `PadicGroups.iwahoriIntSubgroup`, and the converse
   integral matrix-lift criterion
   `PadicGroups.iwahoriDoubleCoset_mem_iwahoriSubgroup_of_matrix_lift`.
2. **Bruhat–Iwahori double-coset uniqueness**: discrete-valuation proof via `Ring.ordFrac 𝒪[F]`
   that $h_1 \dot{w}_{1,\varpi} h_2 = h_1' \dot{w}_{2,\varpi} h_2'$ with
   $h_1, h_2, h_1', h_2' \in I_n(F)$ forces $w_1 = w_2$, both over general discrete valuation rings
   (`PadicGroups.eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible`) and specialized to
   non-archimedean local fields (`PadicGroups.eq_of_iwahori_mul_monomialGL_mul_iwahori_eq`).
3. **Bruhat–Iwahori double-coset carrier and invariance**: the double-coset set
   `PadicGroups.iwahoriDoubleCosetSet`, membership of monomial representatives
   `PadicGroups.monomialGL_mem_iwahoriDoubleCosetSet`, identity evaluation, left and right
   $I_n(F)$-invariance, inversion compatibility `PadicGroups.iwahoriDoubleCosetSet_inv`, and
   equality of overlapping double cosets.

## Main declarations

* `PadicGroups.iwahoriDoubleCoset_mul_monomialGL_apply`,
  `PadicGroups.iwahoriDoubleCoset_monomialGL_mul_apply`,
  `PadicGroups.iwahoriDoubleCoset_isUnit_diag_of_mem_int`,
  `PadicGroups.iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int`,
  `PadicGroups.iwahoriDoubleCoset_mem_iwahoriSubgroup_of_matrix_lift`
* `PadicGroups.eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori_of_irreducible`,
  `PadicGroups.eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible`,
  `PadicGroups.eq_of_iwahori_mul_monomialGL_injective_of_irreducible`,
  `PadicGroups.eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori`,
  `PadicGroups.eq_of_iwahori_mul_monomialGL_mul_iwahori_eq`,
  `PadicGroups.eq_of_iwahori_mul_monomialGL_injective`
* `PadicGroups.iwahoriDoubleCosetSet`, `PadicGroups.monomialGL_mem_iwahoriDoubleCosetSet`,
  `PadicGroups.iwahoriDoubleCosetSet_one`, `PadicGroups.iwahoriDoubleCosetSet_mul_left_iff`,
  `PadicGroups.iwahoriDoubleCosetSet_mul_right_iff`, `PadicGroups.iwahoriDoubleCosetSet_inv`,
  `PadicGroups.iwahoriDoubleCosetSet_eq_of_not_disjoint`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, §2, Propositions 2.2–2.4.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Section 4.7.
-/

@[expose] public section

namespace PadicGroups

open Matrix ValuativeRel IsLocalRing
open scoped Pointwise WithZero

/-! ### 1. Monomial Matrix Entry Formulas and Entrywise Iwahori Structure -/

section MonomialEntries

private lemma monomialGL_eq_diagGL_mul_permutationGL {G : Type*} [Field G] (ϖ : Gˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w =
      TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) * TauCeti.permutationGL w.perm :=
  rfl

/-- Right multiplication by `monomialGL ϖ w` acts on matrix entries by a single term:
`(b * monomialGL ϖ w)_{i, j} = b_{i, w.perm(j)} * ϖ^{w.coweight(w.perm(j))}`. -/
@[simp]
theorem iwahoriDoubleCoset_mul_monomialGL_apply {G : Type*} [Field G] (ϖ : Gˣ) {n : ℕ}
    (b : GL (Fin n) G) (w : ExtendedAffineWeyl n) (i j : Fin n) :
    ((b * monomialGL ϖ w : GL (Fin n) G) : Matrix (Fin n) (Fin n) G) i j =
      b.1 i (w.perm j) * (ϖ : G) ^ (w.coweight (w.perm j)) := by
  rw [monomialGL_eq_diagGL_mul_permutationGL, ← mul_assoc, TauCeti.coe_mul_permutationGL_apply,
    Units.val_mul, TauCeti.diagGL_coe, Matrix.mul_diagonal, Units.val_zpow_eq_zpow_val]

/-- Left multiplication by `monomialGL ϖ w` acts on matrix entries by a single term:
`(monomialGL ϖ w * b)_{i, j} = ϖ^{w.coweight(i)} * b_{w.perm⁻¹(i), j}`. -/
@[simp]
theorem iwahoriDoubleCoset_monomialGL_mul_apply {G : Type*} [Field G] (ϖ : Gˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) (b : GL (Fin n) G) (i j : Fin n) :
    ((monomialGL ϖ w * b : GL (Fin n) G) : Matrix (Fin n) (Fin n) G) i j =
      (ϖ : G) ^ (w.coweight i) * b.1 (w.perm⁻¹ i) j := by
  rw [monomialGL_eq_diagGL_mul_permutationGL, mul_assoc, Units.val_mul, TauCeti.diagGL_coe,
    Matrix.diagonal_mul, Units.val_mul, TauCeti.permutationGL_coe, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq, Units.val_zpow_eq_zpow_val]

end MonomialEntries

section EntrywiseStructure

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma coe_integralGLHom_apply {n : ℕ} (g : GL (Fin n) 𝒪[F]) (i j : Fin n) :
    ((integralGLHom F n g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = (g.1 i j : F) :=
  rfl

private lemma coe_residueGLHom_apply {n : ℕ} (g : GL (Fin n) 𝒪[F]) (i j : Fin n) :
    ((residueGLHom F n g : GL (Fin n) 𝓀[F]) : Matrix (Fin n) (Fin n) 𝓀[F]) i j =
      IsLocalRing.residue 𝒪[F] (g.1 i j) :=
  rfl

private lemma mem_iwahoriSubgroup_iff_exists {n : ℕ} {g : GL (Fin n) F} :
    g ∈ iwahoriSubgroup F n ↔ ∃ g₀ ∈ iwahoriIntSubgroup F n, integralGLHom F n g₀ = g :=
  Iff.rfl

private lemma isUnit_iff_residue_ne_zero {x : 𝒪[F]} :
    IsUnit x ↔ IsLocalRing.residue 𝒪[F] x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact not_congr (IsLocalRing.residue_eq_zero_iff x).symm

/-- Every diagonal entry `g₀.1 i i` of an element `g₀ ∈ iwahoriIntSubgroup F n` is a unit of the
valuation ring `𝒪[F]`. -/
theorem iwahoriDoubleCoset_isUnit_diag_of_mem_int {n : ℕ}
    {g₀ : GL (Fin n) 𝒪[F]} (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) (i : Fin n) :
    IsUnit (g₀.1 i i) := by
  let b : TauCeti.upperTriangularGroup (Fin n) 𝓀[F] :=
    ⟨residueGLHom F n g₀, (mem_iwahoriIntSubgroup_iff F g₀).mp hg₀⟩
  have hdiag : ((TauCeti.UpperTriangularGroup.diag b i : (𝓀[F])ˣ) : 𝓀[F]) =
      IsLocalRing.residue 𝒪[F] (g₀.1 i i) := by
    rw [TauCeti.UpperTriangularGroup.diag_apply_val]
    exact coe_residueGLHom_apply g₀ i i
  apply isUnit_iff_residue_ne_zero.mpr
  rw [← hdiag]
  exact Units.ne_zero (TauCeti.UpperTriangularGroup.diag b i)

/-- Every strictly subdiagonal entry `g₀.1 i j` (`j < i`) of an element
`g₀ ∈ iwahoriIntSubgroup F n` belongs to the maximal ideal `𝓂[F]`. -/
theorem iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int {n : ℕ}
    {g₀ : GL (Fin n) 𝒪[F]} (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) {i j : Fin n} (hji : j < i) :
    g₀.1 i j ∈ 𝓂[F] := by
  have hup : ((residueGLHom F n g₀ : GL (Fin n) 𝓀[F]) :
      Matrix (Fin n) (Fin n) 𝓀[F]).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp ((mem_iwahoriIntSubgroup_iff F g₀).mp hg₀)
  apply (IsLocalRing.residue_eq_zero_iff (g₀.1 i j)).mp
  rw [← coe_residueGLHom_apply g₀ i j]
  exact hup hji

/-- Entrywise criterion for membership in `iwahoriSubgroup F n`: if `g : GL_n(F)` lifts entrywise
to a matrix `A : Matrix (Fin n) (Fin n) 𝒪[F]` whose strictly subdiagonal entries lie in `𝓂[F]` and
whose diagonal entries are units of `𝒪[F]`, then `g ∈ iwahoriSubgroup F n`. -/
theorem iwahoriDoubleCoset_mem_iwahoriSubgroup_of_matrix_lift {n : ℕ} {g : GL (Fin n) F}
    (A : Matrix (Fin n) (Fin n) 𝒪[F])
    (hcoe : ∀ i j : Fin n, (A i j : F) = g.1 i j)
    (hsub : ∀ i j : Fin n, j < i → A i j ∈ 𝓂[F])
    (hdiag : ∀ i : Fin n, IsUnit (A i i)) :
    g ∈ iwahoriSubgroup F n := by
  let B : Matrix (Fin n) (Fin n) 𝓀[F] := (IsLocalRing.residue 𝒪[F]).mapMatrix A
  have hB_upper : B.IsUpperTriangular := fun i j hji ↦
    (IsLocalRing.residue_eq_zero_iff (A i j)).mpr (hsub i j hji)
  have hB_det_ne : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hB_upper]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ isUnit_iff_residue_ne_zero.mp (hdiag i)
  have hA_det_unit : IsUnit A.det := by
    apply isUnit_iff_residue_ne_zero.mpr
    rw [RingHom.map_det (IsLocalRing.residue 𝒪[F]) A]
    exact hB_det_ne
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA_det_unit
  let g₀ : GL (Fin n) 𝒪[F] := hA_unit.unit
  have hg₀_val : g₀.1 = A := IsUnit.unit_spec hA_unit
  have hg₀_mem : g₀ ∈ iwahoriIntSubgroup F n := by
    rw [mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
    intro i j hji
    rw [coe_residueGLHom_apply, hg₀_val]
    exact hB_upper hji
  refine ⟨g₀, hg₀_mem, ?_⟩
  apply Units.ext
  ext i j
  rw [coe_integralGLHom_apply, hg₀_val, hcoe i j]

end EntrywiseStructure

/-! ### 2. Valuation Proof of Bruhat–Iwahori Representative Uniqueness -/

section Uniqueness

private lemma perm_eq_one_of_forall_le {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ j : Fin n, τ j ≤ j) :
    τ = 1 := by
  have hval_le : ∀ j ∈ (Finset.univ : Finset (Fin n)), (τ j).val ≤ j.val :=
    fun j _ ↦ hτ j
  have hsum : ∑ j : Fin n, (τ j).val = ∑ j : Fin n, j.val :=
    Equiv.sum_comp τ (fun j : Fin n ↦ j.val)
  have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), (τ j).val = j.val :=
    (Finset.sum_eq_sum_iff_of_le hval_le).mp hsum
  ext j
  exact heq j (Finset.mem_univ j)

section DiscreteValuationRing

variable {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]

private lemma ordFrac_zpow_of_irreducible {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀)
    (hϖ : (ϖ₀ : F) = (ϖ : F)) (m : ℤ) :
    Ring.ordFrac 𝒪[F] ((ϖ : F) ^ m) = WithZero.exp m := by
  have hord1 : Ring.ordFrac 𝒪[F] (ϖ : F) = WithZero.exp 1 := by
    rw [← hϖ]
    exact Ring.ordFrac_irreducible hϖ₀
  rw [map_zpow₀ (Ring.ordFrac 𝒪[F]) (ϖ : F) m, hord1, ← WithZero.exp_zsmul, smul_eq_mul,
    mul_one]

private lemma coweight_le_of_iwahori_mul_monomialGL_eq_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {b₁ b₂ : GL (Fin n) F}
    (hb₁ : b₁ ∈ iwahoriSubgroup F n) (hb₂ : b₂ ∈ iwahoriSubgroup F n)
    (heq : b₁ * monomialGL ϖ w₁ = monomialGL ϖ w₂ * b₂) (r : Fin n) :
    w₂.coweight r ≤ w₁.coweight r := by
  obtain ⟨b₁₀, hb₁₀, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₁
  obtain ⟨b₂₀, _, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₂
  let j : Fin n := w₁.perm⁻¹ r
  have hj : w₁.perm j = r := w₁.perm.apply_symm_apply r
  have hentry :
      ((integralGLHom F n b₁₀ * monomialGL ϖ w₁ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) (w₁.perm j) j =
        ((monomialGL ϖ w₂ * integralGLHom F n b₂₀ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) (w₁.perm j) j := by
    rw [heq]
  rw [iwahoriDoubleCoset_mul_monomialGL_apply, iwahoriDoubleCoset_monomialGL_mul_apply,
    coe_integralGLHom_apply, coe_integralGLHom_apply, hj] at hentry
  have hord_diag : Ring.ordFrac 𝒪[F] ((b₁₀.1 r r : 𝒪[F]) : F) = 1 :=
    Ring.ordFrac_of_isUnit (iwahoriDoubleCoset_isUnit_diag_of_mem_int hb₁₀ r)
  have hord_lhs :
      Ring.ordFrac 𝒪[F] (((b₁₀.1 r r : 𝒪[F]) : F) * (ϖ : F) ^ (w₁.coweight r)) =
        WithZero.exp (w₁.coweight r) := by
    rw [map_mul, hord_diag, one_mul, ordFrac_zpow_of_irreducible hϖ₀ hϖ]
  have hord_rhs :
      Ring.ordFrac 𝒪[F]
          ((ϖ : F) ^ (w₂.coweight r) * ((b₂₀.1 (w₂.perm⁻¹ r) j : 𝒪[F]) : F)) =
        WithZero.exp (w₂.coweight r) *
          Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ r) j : 𝒪[F]) : F) := by
    rw [map_mul, ordFrac_zpow_of_irreducible hϖ₀ hϖ]
  have hord_eq :
      WithZero.exp (w₁.coweight r) =
        WithZero.exp (w₂.coweight r) *
          Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ r) j : 𝒪[F]) : F) :=
    (hord_lhs.symm.trans (congrArg (Ring.ordFrac 𝒪[F]) hentry)).trans hord_rhs
  have hb₂_ne : b₂₀.1 (w₂.perm⁻¹ r) j ≠ 0 := by
    intro hzero
    rw [hzero] at hord_eq
    simp only [ZeroMemClass.coe_zero, map_zero, mul_zero] at hord_eq
    exact WithZero.coe_ne_zero hord_eq
  have hexp_le : WithZero.exp (w₂.coweight r) ≤ WithZero.exp (w₁.coweight r) := by
    rw [hord_eq]
    exact le_mul_of_one_le_right' (Ring.ordFrac_ge_one_of_ne_zero hb₂_ne)
  exact WithZero.exp_le_exp.mp hexp_le

/-- Intertwining uniqueness over a discrete valuation ring: if `b₁ * monomialGL ϖ w₁ =
monomialGL ϖ w₂ * b₂` with `b₁, b₂ ∈ iwahoriSubgroup F n` and `ϖ` represented by an irreducible
element of `𝒪[F]`, then `w₁ = w₂`. -/
theorem eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {b₁ b₂ : GL (Fin n) F}
    (hb₁ : b₁ ∈ iwahoriSubgroup F n) (hb₂ : b₂ ∈ iwahoriSubgroup F n)
    (heq : b₁ * monomialGL ϖ w₁ = monomialGL ϖ w₂ * b₂) :
    w₁ = w₂ := by
  have hsymm : b₁⁻¹ * monomialGL ϖ w₂ = monomialGL ϖ w₁ * b₂⁻¹ := by
    calc
      b₁⁻¹ * monomialGL ϖ w₂ = b₁⁻¹ * (monomialGL ϖ w₂ * b₂) * b₂⁻¹ := by group
      _ = b₁⁻¹ * (b₁ * monomialGL ϖ w₁) * b₂⁻¹ := by rw [← heq]
      _ = monomialGL ϖ w₁ * b₂⁻¹ := by group
  have hcow : w₁.coweight = w₂.coweight := by
    funext r
    exact le_antisymm
      (coweight_le_of_iwahori_mul_monomialGL_eq_of_irreducible hϖ₀ hϖ
        ((iwahoriSubgroup F n).inv_mem hb₁) ((iwahoriSubgroup F n).inv_mem hb₂) hsymm r)
      (coweight_le_of_iwahori_mul_monomialGL_eq_of_irreducible hϖ₀ hϖ hb₁ hb₂ heq r)
  obtain ⟨b₁₀, hb₁₀, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₁
  obtain ⟨b₂₀, hb₂₀, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₂
  have hle_perm : ∀ j : Fin n, (w₂.perm⁻¹ * w₁.perm) j ≤ j := by
    intro j
    have hentry :
        ((integralGLHom F n b₁₀ * monomialGL ϖ w₁ : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) (w₁.perm j) j =
          ((monomialGL ϖ w₂ * integralGLHom F n b₂₀ : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) (w₁.perm j) j := by
      rw [heq]
    rw [iwahoriDoubleCoset_mul_monomialGL_apply, iwahoriDoubleCoset_monomialGL_mul_apply,
      coe_integralGLHom_apply, coe_integralGLHom_apply] at hentry
    have hord_diag : Ring.ordFrac 𝒪[F] ((b₁₀.1 (w₁.perm j) (w₁.perm j) : 𝒪[F]) : F) = 1 :=
      Ring.ordFrac_of_isUnit (iwahoriDoubleCoset_isUnit_diag_of_mem_int hb₁₀ (w₁.perm j))
    have hord_lhs :
        Ring.ordFrac 𝒪[F]
            (((b₁₀.1 (w₁.perm j) (w₁.perm j) : 𝒪[F]) : F) *
              (ϖ : F) ^ (w₁.coweight (w₁.perm j))) =
          WithZero.exp (w₁.coweight (w₁.perm j)) := by
      rw [map_mul, hord_diag, one_mul, ordFrac_zpow_of_irreducible hϖ₀ hϖ]
    have hord_rhs :
        Ring.ordFrac 𝒪[F]
            ((ϖ : F) ^ (w₂.coweight (w₁.perm j)) *
              ((b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j : 𝒪[F]) : F)) =
          WithZero.exp (w₁.coweight (w₁.perm j)) *
            Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j : 𝒪[F]) : F) := by
      rw [map_mul, ordFrac_zpow_of_irreducible hϖ₀ hϖ, hcow]
    have hord_eq :
        WithZero.exp (w₁.coweight (w₁.perm j)) =
          WithZero.exp (w₁.coweight (w₁.perm j)) *
            Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j : 𝒪[F]) : F) :=
      (hord_lhs.symm.trans (congrArg (Ring.ordFrac 𝒪[F]) hentry)).trans hord_rhs
    have hord_one :
        Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j : 𝒪[F]) : F) = 1 := by
      have hmul :=
        congrArg (fun z : ℤᵐ⁰ ↦ WithZero.exp (-w₁.coweight (w₁.perm j)) * z) hord_eq
      change WithZero.exp (-w₁.coweight (w₁.perm j)) *
          WithZero.exp (w₁.coweight (w₁.perm j)) =
        WithZero.exp (-w₁.coweight (w₁.perm j)) *
          (WithZero.exp (w₁.coweight (w₁.perm j)) *
            Ring.ordFrac 𝒪[F] ((b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j : 𝒪[F]) : F)) at hmul
      rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul] at hmul
      exact hmul.symm
    have hunit_b₂ : IsUnit (b₂₀.1 (w₂.perm⁻¹ (w₁.perm j)) j) :=
      Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.mpr hord_one
    by_contra hnotle
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunit_b₂)
      (iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₂₀ (lt_of_not_ge hnotle))
  have hperm : w₁.perm = w₂.perm :=
    (inv_mul_eq_one.mp (perm_eq_one_of_forall_le hle_perm)).symm
  exact ExtendedAffineWeyl.ext hcow hperm

/-- **Bruhat–Iwahori double-coset representative uniqueness** over a discrete valuation ring:
if `h₁ * monomialGL ϖ w₁ * h₂ = h₁' * monomialGL ϖ w₂ * h₂'` with `h₁, h₂, h₁', h₂'` in
`iwahoriSubgroup F n` and `ϖ` represented by an irreducible element `ϖ₀ : 𝒪[F]`, then `w₁ = w₂`. -/
theorem eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {h₁ h₂ h₁' h₂' : GL (Fin n) F}
    (hh₁ : h₁ ∈ iwahoriSubgroup F n) (hh₂ : h₂ ∈ iwahoriSubgroup F n)
    (hh₁' : h₁' ∈ iwahoriSubgroup F n) (hh₂' : h₂' ∈ iwahoriSubgroup F n)
    (heq : h₁ * monomialGL ϖ w₁ * h₂ = h₁' * monomialGL ϖ w₂ * h₂') :
    w₁ = w₂ := by
  have hb₁ : (h₁')⁻¹ * h₁ ∈ iwahoriSubgroup F n :=
    (iwahoriSubgroup F n).mul_mem ((iwahoriSubgroup F n).inv_mem hh₁') hh₁
  have hb₂ : h₂' * h₂⁻¹ ∈ iwahoriSubgroup F n :=
    (iwahoriSubgroup F n).mul_mem hh₂' ((iwahoriSubgroup F n).inv_mem hh₂)
  have hintertwine : ((h₁')⁻¹ * h₁) * monomialGL ϖ w₁ = monomialGL ϖ w₂ * (h₂' * h₂⁻¹) := by
    calc
      ((h₁')⁻¹ * h₁) * monomialGL ϖ w₁
        = (h₁')⁻¹ * (h₁ * monomialGL ϖ w₁ * h₂) * h₂⁻¹ := by group
      _ = (h₁')⁻¹ * (h₁' * monomialGL ϖ w₂ * h₂') * h₂⁻¹ := by rw [heq]
      _ = monomialGL ϖ w₂ * (h₂' * h₂⁻¹) := by group
  exact eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori_of_irreducible
    hϖ₀ hϖ hb₁ hb₂ hintertwine

/-- When `ϖ` is represented by an irreducible element of `𝒪[F]`, the monomial embedding
`monomialGL ϖ : ExtendedAffineWeyl n →* GL_n(F)` is injective for every `n : ℕ`. -/
theorem eq_of_iwahori_mul_monomialGL_injective_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F)) (n : ℕ) :
    Function.Injective (monomialGL ϖ (n := n)) := by
  intro w₁ w₂ heq
  have heq' : (1 : GL (Fin n) F) * monomialGL ϖ w₁ * 1 = 1 * monomialGL ϖ w₂ * 1 := by
    simpa using heq
  exact eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible hϖ₀ hϖ
    (iwahoriSubgroup F n).one_mem (iwahoriSubgroup F n).one_mem
    (iwahoriSubgroup F n).one_mem (iwahoriSubgroup F n).one_mem heq'

end DiscreteValuationRing

section LocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Intertwining uniqueness over a non-archimedean local field for any uniformizer `ϖ`: if
`b₁ * monomialGL ϖ w₁ = monomialGL ϖ w₂ * b₂` with `b₁, b₂ ∈ iwahoriSubgroup F n`, then
`w₁ = w₂`. -/
theorem eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {b₁ b₂ : GL (Fin n) F}
    (hb₁ : b₁ ∈ iwahoriSubgroup F n) (hb₂ : b₂ ∈ iwahoriSubgroup F n)
    (heq : b₁ * monomialGL ϖ w₁ = monomialGL ϖ w₂ * b₂) :
    w₁ = w₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact eq_of_iwahori_mul_monomialGL_eq_monomialGL_mul_iwahori_of_irreducible
    hϖ₀ hϖ_coe hb₁ hb₂ heq

/-- **Bruhat–Iwahori double-coset representative uniqueness** over a non-archimedean local field:
for any uniformizer `ϖ` (`TauCeti.IsUniformizer F ϖ`), if
`h₁ * monomialGL ϖ w₁ * h₂ = h₁' * monomialGL ϖ w₂ * h₂'` with `h₁, h₂, h₁', h₂'` in
`iwahoriSubgroup F n`, then `w₁ = w₂`. -/
theorem eq_of_iwahori_mul_monomialGL_mul_iwahori_eq
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {h₁ h₂ h₁' h₂' : GL (Fin n) F}
    (hh₁ : h₁ ∈ iwahoriSubgroup F n) (hh₂ : h₂ ∈ iwahoriSubgroup F n)
    (hh₁' : h₁' ∈ iwahoriSubgroup F n) (hh₂' : h₂' ∈ iwahoriSubgroup F n)
    (heq : h₁ * monomialGL ϖ w₁ * h₂ = h₁' * monomialGL ϖ w₂ * h₂') :
    w₁ = w₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible
    hϖ₀ hϖ_coe hh₁ hh₂ hh₁' hh₂' heq

/-- Over a non-archimedean local field with uniformizer `ϖ`, the monomial homomorphism
`monomialGL ϖ : ExtendedAffineWeyl n →* GL_n(F)` is injective for every `n : ℕ`. -/
theorem eq_of_iwahori_mul_monomialGL_injective
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    Function.Injective (monomialGL ϖ (n := n)) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact eq_of_iwahori_mul_monomialGL_injective_of_irreducible hϖ₀ hϖ_coe n

end LocalField

end Uniqueness

/-! ### 3. Bruhat–Iwahori Double-Coset Carrier and Two-Sided Invariance -/

section DoubleCosets

/-- The Bruhat–Iwahori double coset `I_n(F) \dot{w}_ϖ I_n(F) ⊆ GL_n(F)` attached to
`w : ExtendedAffineWeyl n` and `ϖ : Fˣ`. -/
def iwahoriDoubleCosetSet (F : Type*) [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) : Set (Matrix.GeneralLinearGroup (Fin n) F) :=
  {g | ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n,
    g = h₁ * monomialGL ϖ w * h₂}

section BasicAPI

variable {F : Type*} [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ}

@[simp]
theorem mem_iwahoriDoubleCosetSet_iff {w : ExtendedAffineWeyl n} {g : GL (Fin n) F} :
    g ∈ iwahoriDoubleCosetSet F ϖ w ↔
      ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n,
        g = h₁ * monomialGL ϖ w * h₂ :=
  Iff.rfl

/-- Every monomial representative `monomialGL ϖ w` belongs to its own Bruhat–Iwahori double
coset `iwahoriDoubleCosetSet F ϖ w`. -/
theorem monomialGL_mem_iwahoriDoubleCosetSet (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w ∈ iwahoriDoubleCosetSet F ϖ w :=
  ⟨1, (iwahoriSubgroup F n).one_mem, 1, (iwahoriSubgroup F n).one_mem, by simp⟩

/-- Every Bruhat–Iwahori double coset `iwahoriDoubleCosetSet F ϖ w` is nonempty. -/
theorem iwahoriDoubleCosetSet_nonempty (w : ExtendedAffineWeyl n) :
    (iwahoriDoubleCosetSet F ϖ w).Nonempty :=
  ⟨monomialGL ϖ w, monomialGL_mem_iwahoriDoubleCosetSet ϖ w⟩

/-- Agreement with Mathlib's `DoubleCoset.doubleCoset`. -/
theorem iwahoriDoubleCosetSet_eq_doubleCoset (w : ExtendedAffineWeyl n) :
    iwahoriDoubleCosetSet F ϖ w =
      DoubleCoset.doubleCoset (monomialGL ϖ w)
        (iwahoriSubgroup F n : Set (GL (Fin n) F))
        (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  ext g
  rw [mem_iwahoriDoubleCosetSet_iff, DoubleCoset.mem_doubleCoset]
  rfl

/-- At the identity `1 : ExtendedAffineWeyl n`, `iwahoriDoubleCosetSet F ϖ 1` is the underlying
set of `iwahoriSubgroup F n`. -/
@[simp]
theorem iwahoriDoubleCosetSet_one :
    iwahoriDoubleCosetSet F ϖ (1 : ExtendedAffineWeyl n) =
      (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  ext g
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    rw [map_one, mul_one]
    exact (iwahoriSubgroup F n).mul_mem hh₁ hh₂
  · intro hg
    exact ⟨g, hg, 1, (iwahoriSubgroup F n).one_mem, by simp⟩

/-- Left `iwahoriSubgroup`-invariance of `iwahoriDoubleCosetSet F ϖ w`. -/
theorem iwahoriDoubleCosetSet_mul_left_mem {w : ExtendedAffineWeyl n}
    {h g : GL (Fin n) F} (hh : h ∈ iwahoriSubgroup F n)
    (hg : g ∈ iwahoriDoubleCosetSet F ϖ w) :
    h * g ∈ iwahoriDoubleCosetSet F ϖ w := by
  rcases hg with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
  exact ⟨h * h₁, (iwahoriSubgroup F n).mul_mem hh hh₁, h₂, hh₂, by group⟩

/-- Left multiplication by an element of `iwahoriSubgroup F n` preserves membership in
`iwahoriDoubleCosetSet F ϖ w` as an equivalence. -/
theorem iwahoriDoubleCosetSet_mul_left_iff {w : ExtendedAffineWeyl n}
    {h g : GL (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    h * g ∈ iwahoriDoubleCosetSet F ϖ w ↔ g ∈ iwahoriDoubleCosetSet F ϖ w := by
  refine ⟨fun hmem ↦ ?_, iwahoriDoubleCosetSet_mul_left_mem ϖ hh⟩
  simpa using iwahoriDoubleCosetSet_mul_left_mem ϖ ((iwahoriSubgroup F n).inv_mem hh) hmem

/-- Right `iwahoriSubgroup`-invariance of `iwahoriDoubleCosetSet F ϖ w`. -/
theorem iwahoriDoubleCosetSet_mul_right_mem {w : ExtendedAffineWeyl n}
    {g h : GL (Fin n) F} (hg : g ∈ iwahoriDoubleCosetSet F ϖ w)
    (hh : h ∈ iwahoriSubgroup F n) :
    g * h ∈ iwahoriDoubleCosetSet F ϖ w := by
  rcases hg with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
  exact ⟨h₁, hh₁, h₂ * h, (iwahoriSubgroup F n).mul_mem hh₂ hh, by group⟩

/-- Right multiplication by an element of `iwahoriSubgroup F n` preserves membership in
`iwahoriDoubleCosetSet F ϖ w` as an equivalence. -/
theorem iwahoriDoubleCosetSet_mul_right_iff {w : ExtendedAffineWeyl n}
    {g h : GL (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    g * h ∈ iwahoriDoubleCosetSet F ϖ w ↔ g ∈ iwahoriDoubleCosetSet F ϖ w := by
  refine ⟨fun hmem ↦ ?_, fun hg ↦ iwahoriDoubleCosetSet_mul_right_mem ϖ hg hh⟩
  simpa using iwahoriDoubleCosetSet_mul_right_mem ϖ hmem ((iwahoriSubgroup F n).inv_mem hh)

/-- Two-sided `iwahoriSubgroup`-invariance of `iwahoriDoubleCosetSet F ϖ w`. -/
theorem iwahoriDoubleCosetSet_mul_left_right_mem {w : ExtendedAffineWeyl n}
    {h₁ h₂ g : GL (Fin n) F} (hh₁ : h₁ ∈ iwahoriSubgroup F n)
    (hh₂ : h₂ ∈ iwahoriSubgroup F n) (hg : g ∈ iwahoriDoubleCosetSet F ϖ w) :
    h₁ * g * h₂ ∈ iwahoriDoubleCosetSet F ϖ w :=
  iwahoriDoubleCosetSet_mul_right_mem ϖ
    (iwahoriDoubleCosetSet_mul_left_mem ϖ hh₁ hg) hh₂

/-- Inversion reverses the extended affine Weyl index of a Bruhat–Iwahori double coset:
`g⁻¹ ∈ I w I ↔ g ∈ I w⁻¹ I`. -/
theorem iwahoriDoubleCosetSet_inv_mem_iff {w : ExtendedAffineWeyl n} {g : GL (Fin n) F} :
    g⁻¹ ∈ iwahoriDoubleCosetSet F ϖ w ↔ g ∈ iwahoriDoubleCosetSet F ϖ w⁻¹ := by
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, hginv⟩
    refine ⟨h₂⁻¹, (iwahoriSubgroup F n).inv_mem hh₂, h₁⁻¹,
      (iwahoriSubgroup F n).inv_mem hh₁, ?_⟩
    calc
      g = (g⁻¹)⁻¹ := (inv_inv g).symm
      _ = (h₁ * monomialGL ϖ w * h₂)⁻¹ := by rw [hginv]
      _ = h₂⁻¹ * (monomialGL ϖ w)⁻¹ * h₁⁻¹ := by group
      _ = h₂⁻¹ * monomialGL ϖ w⁻¹ * h₁⁻¹ := by rw [← map_inv]
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    refine ⟨h₂⁻¹, (iwahoriSubgroup F n).inv_mem hh₂, h₁⁻¹,
      (iwahoriSubgroup F n).inv_mem hh₁, ?_⟩
    calc
      (h₁ * monomialGL ϖ w⁻¹ * h₂)⁻¹ = h₂⁻¹ * (monomialGL ϖ w⁻¹)⁻¹ * h₁⁻¹ := by group
      _ = h₂⁻¹ * monomialGL ϖ w * h₁⁻¹ := by rw [← map_inv, inv_inv]

/-- Pointwise inversion maps `iwahoriDoubleCosetSet F ϖ w` onto
`iwahoriDoubleCosetSet F ϖ w⁻¹`. -/
theorem iwahoriDoubleCosetSet_inv (w : ExtendedAffineWeyl n) :
    (iwahoriDoubleCosetSet F ϖ w)⁻¹ = iwahoriDoubleCosetSet F ϖ w⁻¹ := by
  ext g
  exact iwahoriDoubleCosetSet_inv_mem_iff ϖ

/-- Two overlapping Bruhat–Iwahori double cosets coincide as sets. -/
theorem iwahoriDoubleCosetSet_eq_of_not_disjoint {w₁ w₂ : ExtendedAffineWeyl n}
    (h : ¬ Disjoint (iwahoriDoubleCosetSet F ϖ w₁) (iwahoriDoubleCosetSet F ϖ w₂)) :
    iwahoriDoubleCosetSet F ϖ w₁ = iwahoriDoubleCosetSet F ϖ w₂ := by
  rw [iwahoriDoubleCosetSet_eq_doubleCoset, iwahoriDoubleCosetSet_eq_doubleCoset] at h ⊢
  exact DoubleCoset.eq_of_not_disjoint h

end BasicAPI

end DoubleCosets

end PadicGroups
