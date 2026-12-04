module

public import PaperLib.NumberTheory.HermitianLattices.FiniteHermitianSphere
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unramified Inert-Place Point Counts of Finite Unitary Groups

Building on `PaperLib.NumberTheory.HermitianLattices.FiniteHermitianSphere`, this module
constructs the finite unitary matrix subgroup `finiteUnitarySubgroup σ n ≤ GL_n(E)`, develops the
characteristic-free Witt orthogonal splitting and orthonormal basis existence theorem for
finite-dimensional nondegenerate Hermitian spaces over `(E, σ)` (including characteristic `2`),
proves transitivity of `finiteUnitarySubgroup σ (n + 1)` on `unitHermitianSphere σ (n + 1)` with
block-diagonal stabilizer isomorphic to `finiteUnitarySubgroup σ n`, and derives the exact group
order and Gross motive inert-place point-count density formulas for all `n : ℕ`.

Following B. H. Gross, *On the motive of a reductive group*, Invent. Math. **130** (1997),
287--313, Section 2, R. Steinberg, *Endomorphisms of Linear Algebraic Groups* (1968), and
L. C. Grove, *Classical Groups and Geometric Algebra*, Amer. Math. Soc. (2002), Chapters 10--11:

* **Finite unitary matrix subgroup (`finiteUnitarySubgroup σ n`)**: subgroup `{g ∈ GL_n(E) |
  conjTransposeMat σ g.1 * g.1 = 1}`, shown equivalent to preserving `stdHermitianForm σ` on all
  pairs of vectors in `Fin n → E`.
* **Characteristic-free Witt orthonormal basis theorem (`HermitianSpaceForm`)**: on any
  nondegenerate Hermitian space `(V, h)` over `(E, σ)`, any unit vector splits off an orthogonal
  complement `V = (E ∙ v) ⊕ (E ∙ v)⊥` without dividing by `2`, every nontrivial nondegenerate space
  represents `1` via polarization, `exists_hermTrace_ne_zero`, and
  `exists_hermNorm_eq_of_mem_fixedSet`, and induction on `Module.finrank E V` produces an
  orthonormal `Module.Basis (Fin m) E V`.
* **Orbit-stabilizer induction, exact order, and Gross motive density**:
  `card_finiteUnitarySubgroup` establishes `#U_n(E, σ) = q ^ (n * (n - 1) / 2) *
  ∏_{j=1}^n (q ^ j - (-1) ^ j)` and `gross_pointCount_density_finiteUnitarySubgroup` establishes
  `#U_n(E, σ) / q ^ (n ^ 2) = ∏_{j=1}^n (1 - (-1) ^ j * q ^ (-j))`, complemented by explicit
  low-rank evaluations over `QuadFieldF4` (`3`, `18`) and `QuadFieldF9` (`4`, `96`) and sharpness
  under the trivial involution `RingEquiv.refl (ZMod 3)` (`2 ≠ 4`).

## Main declarations

* Finite unitary subgroup:
  `NumberTheory.HermitianLattices.finiteUnitarySubgroup`,
  `NumberTheory.HermitianLattices.mem_finiteUnitarySubgroup_iff`,
  `NumberTheory.HermitianLattices.mem_finiteUnitarySubgroup_iff_forall_stdHermitianForm`,
  `NumberTheory.HermitianLattices.mkUnitaryOfConjTransposeMulSelf`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_zero`.
* Hermitian spaces & Witt orthonormal bases:
  `NumberTheory.HermitianLattices.HermitianSpaceForm`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.IsNondegenerate`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.orthogonal`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.restrict`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.IsOrthonormal`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.isCompl_span_singleton_orthogonal`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.exists_apply_self_eq_one`,
  `NumberTheory.HermitianLattices.HermitianSpaceForm.exists_orthonormal_basis_of_finrank`,
  `NumberTheory.HermitianLattices.stdHermitianSpaceForm`,
  `NumberTheory.HermitianLattices.exists_unitary_mulVec_first_basis_eq`.
* Orbit-stabilizer isomorphism, exact order & Gross motive density:
  `NumberTheory.HermitianLattices.firstUnitVector`,
  `NumberTheory.HermitianLattices.isPretransitive_finiteUnitarySubgroup_unitHermitianSphere`,
  `NumberTheory.HermitianLattices.stabilizerFirstBasisMulEquiv`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_succ`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_finiteUnitarySubgroup`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_F4_one`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_F4_two`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_F4_three`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_F9_one`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_F9_two`,
  `NumberTheory.HermitianLattices.card_unitHermitianSphere_F4_two`,
  `NumberTheory.HermitianLattices.card_isotropicCone_F4_two`,
  `NumberTheory.HermitianLattices.card_unitHermitianSphere_F9_two`,
  `NumberTheory.HermitianLattices.card_isotropicCone_F9_two`,
  `NumberTheory.HermitianLattices.gross_density_finiteUnitarySubgroup_F4_two`,
  `NumberTheory.HermitianLattices.gross_density_finiteUnitarySubgroup_F9_two`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_refl_zmod3_one`,
  `NumberTheory.HermitianLattices.card_finiteUnitarySubgroup_refl_zmod3_one_ne_four`.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open scoped QuadFieldF4 QuadFieldF9

/-! ### Part 1: Finite unitary matrix subgroup `finiteUnitarySubgroup σ n` -/

section UnitarySubgroup

variable {E : Type*} [Field E]

private lemma mul_eq_one_comm_mat {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n E} (hBA : B * A = 1) : A * B = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_exists_inv.mpr ⟨B.det, by
    rw [mul_comm, ← Matrix.det_mul, hBA, Matrix.det_one]⟩
  let g : Matrix.GeneralLinearGroup n E := Matrix.GeneralLinearGroup.mk'' A hdet
  have hgR : A * (g⁻¹).1 = 1 := g.mul_inv
  have hB : B = (g⁻¹).1 := by
    calc
      B = B * (A * (g⁻¹).1) := by rw [hgR, Matrix.mul_one]
      _ = (B * A) * (g⁻¹).1 := (Matrix.mul_assoc B A (g⁻¹).1).symm
      _ = (g⁻¹).1 := by rw [hBA, Matrix.one_mul]
  rwa [hB]

/-- Finite unitary subgroup `{g ∈ GL_n(E) | A^* A = 1}` of `Matrix.GeneralLinearGroup (Fin n) E`
(`\label{def:hl-finite-unitary-subgroup}`). -/
def finiteUnitarySubgroup (σ : E ≃+* E) (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) E) where
  carrier := {g | conjTransposeMat σ g.1 * g.1 = 1}
  one_mem' := by
    change conjTransposeMat σ (1 : Matrix (Fin n) (Fin n) E) * 1 = 1
    rw [conjTransposeMat_one, Matrix.mul_one]
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change conjTransposeMat σ (g₁.1 * g₂.1) * (g₁.1 * g₂.1) = 1
    have h₁ : conjTransposeMat σ g₁.1 * g₁.1 = 1 := hg₁
    have h₂ : conjTransposeMat σ g₂.1 * g₂.1 = 1 := hg₂
    calc
      conjTransposeMat σ (g₁.1 * g₂.1) * (g₁.1 * g₂.1) =
          conjTransposeMat σ g₂.1 * ((conjTransposeMat σ g₁.1 * g₁.1) * g₂.1) := by
        rw [conjTransposeMat_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁, Matrix.one_mul, h₂]
  inv_mem' {g} hg := by
    change conjTransposeMat σ (g⁻¹).1 * (g⁻¹).1 = 1
    have hg1 : conjTransposeMat σ g.1 * g.1 = 1 := hg
    have hct_eq : conjTransposeMat σ g.1 = (g⁻¹).1 := by
      calc
        conjTransposeMat σ g.1 = conjTransposeMat σ g.1 * (g.1 * (g⁻¹).1) := by
          rw [g.mul_inv, Matrix.mul_one]
        _ = (conjTransposeMat σ g.1 * g.1) * (g⁻¹).1 := (Matrix.mul_assoc _ _ _).symm
        _ = (g⁻¹).1 := by rw [hg1, Matrix.one_mul]
    have hct_prod : conjTransposeMat σ g.1 * conjTransposeMat σ (g⁻¹).1 = 1 := by
      rw [← conjTransposeMat_mul, g.inv_mul, conjTransposeMat_one]
    rw [hct_eq] at hct_prod
    exact mul_eq_one_comm_mat hct_prod

@[scoped simp]
theorem mem_finiteUnitarySubgroup_iff (σ : E ≃+* E) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) E} :
    g ∈ finiteUnitarySubgroup σ n ↔ conjTransposeMat σ g.1 * g.1 = 1 :=
  Iff.rfl

/-- Characterization of `finiteUnitarySubgroup σ n` as the subgroup preserving `stdHermitianForm σ`
on all pairs of vectors (`\label{def:hl-finite-unitary-subgroup}`). -/
theorem mem_finiteUnitarySubgroup_iff_forall_stdHermitianForm (σ : E ≃+* E) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) E) :
    g ∈ finiteUnitarySubgroup σ n ↔
      ∀ u v : Fin n → E,
        stdHermitianForm σ (g.1.mulVec u) (g.1.mulVec v) = stdHermitianForm σ u v := by
  rw [mem_finiteUnitarySubgroup_iff]
  constructor
  · intro hg u v
    rw [stdHermitianForm_mulVec_left, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
  · intro hpres
    ext i j
    have hij := hpres (Pi.single i 1) (Pi.single j 1)
    rw [stdHermitianForm_mulVec_left, Matrix.mulVec_mulVec] at hij
    have lhs_eq :
        stdHermitianForm σ (Pi.single i 1)
          ((conjTransposeMat σ g.1 * g.1).mulVec (Pi.single j 1)) =
          (conjTransposeMat σ g.1 * g.1) i j := by
      simp [stdHermitianForm_apply, Pi.single_apply]
    have rhs_eq :
        stdHermitianForm σ (Pi.single i (1 : E)) (Pi.single j 1) =
          (1 : Matrix (Fin n) (Fin n) E) i j := by
      simp [stdHermitianForm_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rwa [lhs_eq, rhs_eq] at hij

/-- Constructor lifting a square matrix `A` satisfying `conjTransposeMat σ A * A = 1` into
`finiteUnitarySubgroup σ n` (`\label{def:hl-finite-unitary-subgroup}`). -/
noncomputable def mkUnitaryOfConjTransposeMulSelf (σ : E ≃+* E) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (hA : conjTransposeMat σ A * A = 1) :
    finiteUnitarySubgroup σ n :=
  ⟨Matrix.GeneralLinearGroup.mk'' A (isUnit_iff_exists_inv.mpr ⟨(conjTransposeMat σ A).det, by
    rw [mul_comm, ← Matrix.det_mul, hA, Matrix.det_one]⟩), hA⟩

@[scoped simp]
theorem coe_mkUnitaryOfConjTransposeMulSelf (σ : E ≃+* E) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (hA : conjTransposeMat σ A * A = 1) :
    ((mkUnitaryOfConjTransposeMulSelf σ A hA : finiteUnitarySubgroup σ n) :
      Matrix.GeneralLinearGroup (Fin n) E).1 = A :=
  rfl

/-- At dimension `0`, `finiteUnitarySubgroup σ 0` has cardinality `1`
(`\label{thm:hl-card-finite-unitary}`). -/
theorem card_finiteUnitarySubgroup_zero (σ : E ≃+* E) :
    Nat.card (finiteUnitarySubgroup σ 0) = 1 := by
  let e : finiteUnitarySubgroup σ 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => 1
      left_inv := fun _ => by
        ext i
        exact Fin.elim0 i
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

end UnitarySubgroup

/-! ### Part 2: Nondegenerate Hermitian spaces and Witt orthonormal basis theorem -/

/-- Conjugate-symmetric sesquilinear Hermitian form on an `E`-module `V` with respect to
`σ : E ≃+* E` (`\label{def:hl-hermitian-space-form}`). -/
structure HermitianSpaceForm {E : Type*} [Field E] (σ : E ≃+* E)
    (V : Type*) [AddCommGroup V] [Module E V] where
  /-- Underlying sesquilinear pairing `V → V → E` of the Hermitian form. -/
  toFun : V → V → E
  add_left : ∀ u₁ u₂ v, toFun (u₁ + u₂) v = toFun u₁ v + toFun u₂ v
  smul_left : ∀ (c : E) u v, toFun (c • u) v = σ c * toFun u v
  symm : ∀ u v, σ (toFun u v) = toFun v u

namespace HermitianSpaceForm

section GeneralField

variable {E : Type*} [Field E] {σ : E ≃+* E}
variable {V : Type*} [AddCommGroup V] [Module E V]

instance instCoeFun : CoeFun (HermitianSpaceForm σ V) (fun _ => V → V → E) :=
  ⟨HermitianSpaceForm.toFun⟩

@[simp]
theorem mk_apply (f : V → V → E) (ha hs hsym) (u v : V) :
    (HermitianSpaceForm.mk f ha hs hsym : HermitianSpaceForm σ V) u v = f u v :=
  rfl

@[simp]
theorem zero_left (h : HermitianSpaceForm σ V) (v : V) : h 0 v = 0 := by
  have hz : h (0 + 0) v = h 0 v + h 0 v := h.add_left 0 0 v
  rw [zero_add] at hz
  exact add_left_cancel (hz.symm.trans (add_zero (h 0 v)).symm)

theorem neg_left (h : HermitianSpaceForm σ V) (u v : V) : h (-u) v = -h u v := by
  have hz : h (-u + u) v = h (-u) v + h u v := h.add_left (-u) u v
  rw [neg_add_cancel, h.zero_left] at hz
  exact eq_neg_of_add_eq_zero_left hz.symm

theorem sub_left (h : HermitianSpaceForm σ V) (u₁ u₂ v : V) : h (u₁ - u₂) v = h u₁ v - h u₂ v := by
  rw [sub_eq_add_neg, h.add_left, h.neg_left, sub_eq_add_neg]

theorem add_right (h : HermitianSpaceForm σ V) (u v₁ v₂ : V) :
    h u (v₁ + v₂) = h u v₁ + h u v₂ := by
  apply σ.injective
  rw [map_add, h.symm, h.symm, h.symm, h.add_left]

@[simp]
theorem zero_right (h : HermitianSpaceForm σ V) (u : V) : h u 0 = 0 := by
  apply σ.injective
  rw [map_zero, h.symm, h.zero_left]

theorem smul_right (h : HermitianSpaceForm σ V) (c : E) (u v : V) :
    h u (c • v) = c * h u v := by
  apply σ.injective
  rw [map_mul, h.symm, h.smul_left, h.symm]

theorem neg_right (h : HermitianSpaceForm σ V) (u v : V) : h u (-v) = -h u v := by
  apply σ.injective
  rw [map_neg, h.symm, h.neg_left, h.symm]

theorem sub_right (h : HermitianSpaceForm σ V) (u v₁ v₂ : V) : h u (v₁ - v₂) = h u v₁ - h u v₂ := by
  rw [sub_eq_add_neg, h.add_right, h.neg_right, sub_eq_add_neg]

theorem sum_right (h : HermitianSpaceForm σ V) {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    h u (∑ i ∈ s, f i) = ∑ i ∈ s, h u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, h.add_right, ih, Finset.sum_insert ha]

theorem self_mem_fixedSet (h : HermitianSpaceForm σ V) (u : V) : h u u ∈ fixedSet σ :=
  h.symm u u

/-- Characteristic-free polarization expansion requiring zero division by `2`
(`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem apply_add_self (h : HermitianSpaceForm σ V) (u w : V) :
    h (u + w) (u + w) = h u u + h w w + hermTrace σ (h u w) := by
  rw [h.add_left, h.add_right, h.add_right, ← h.symm u w, hermTrace_apply]
  ring

/-- Nondegeneracy predicate on `HermitianSpaceForm σ V` (`\label{def:hl-hermitian-space-form}`). -/
def IsNondegenerate (h : HermitianSpaceForm σ V) : Prop :=
  ∀ u : V, (∀ v : V, h u v = 0) → u = 0

/-- Orthogonal complement submodule `{w : V | ∀ u ∈ S, h u w = 0}` of `S : Submodule E V`
(`\label{def:hl-hermitian-space-form}`). -/
def orthogonal (h : HermitianSpaceForm σ V) (S : Submodule E V) : Submodule E V where
  carrier := {w : V | ∀ u ∈ S, h u w = 0}
  zero_mem' u _ := h.zero_right u
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by rw [h.add_right, hw₁ u hu, hw₂ u hu, add_zero]
  smul_mem' c {w} hw u hu := by rw [h.smul_right, hw u hu, mul_zero]

@[scoped simp]
theorem mem_orthogonal_iff (h : HermitianSpaceForm σ V) {S : Submodule E V} {w : V} :
    w ∈ h.orthogonal S ↔ ∀ u ∈ S, h u w = 0 :=
  Iff.rfl

/-- Restriction of `h : HermitianSpaceForm σ V` to `W : Submodule E V`
(`\label{def:hl-hermitian-space-form}`). -/
def restrict (h : HermitianSpaceForm σ V) (W : Submodule E V) : HermitianSpaceForm σ W where
  toFun u v := h u.1 v.1
  add_left u₁ u₂ v := h.add_left u₁.1 u₂.1 v.1
  smul_left c u v := h.smul_left c u.1 v.1
  symm u v := h.symm u.1 v.1

@[simp]
theorem restrict_apply (h : HermitianSpaceForm σ V) (W : Submodule E V) (u v : W) :
    h.restrict W u v = h u.1 v.1 :=
  rfl

/-- Orthonormality predicate `h (b i) (b j) = if i = j then 1 else 0`
(`\label{def:hl-hermitian-space-form}`). -/
def IsOrthonormal {ι : Type*} [DecidableEq ι] (h : HermitianSpaceForm σ V) (b : ι → V) : Prop :=
  ∀ i j : ι, h (b i) (b j) = if i = j then 1 else 0

theorem linearIndependent_of_isOrthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    (h : HermitianSpaceForm σ V) {b : ι → V} (hb : h.IsOrthonormal b) :
    LinearIndependent E b := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hpair : h (b i) (∑ j : ι, g j • b j) = 0 := by rw [hg, h.zero_right]
  rw [h.sum_right] at hpair
  have hval : (∑ j : ι, h (b i) (g j • b j)) = g i := by
    trans (∑ j : ι, if i = j then g j else 0)
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [h.smul_right, hb i j]
      split_ifs
      · exact mul_one (g j)
      · exact mul_zero (g j)
    · simp
  rwa [hval] at hpair

/-- Characteristic-free orthogonal direct-sum decomposition `V = (E ∙ v) ⊕ (E ∙ v)⊥` along any
unit vector `v : V` (`h v v = 1`), proved via `u = (h v u) • v + (u - (h v u) • v)`
(`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem isCompl_span_singleton_orthogonal (h : HermitianSpaceForm σ V) {v : V} (hv : h v v = 1) :
    IsCompl (Submodule.span E ({v} : Set V))
      (h.orthogonal (Submodule.span E ({v} : Set V))) := by
  let L : Submodule E V := Submodule.span E ({v} : Set V)
  let W : Submodule E V := h.orthogonal L
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨hxL, hxW⟩
    rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
    have h0 : h v (c • v) = 0 := hxW v (Submodule.subset_span (Set.mem_singleton v))
    rw [h.smul_right, hv, mul_one] at h0
    rw [h0, zero_smul]
    exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]
    intro u _
    have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
    have hprojL : (h v u) • v ∈ L := Submodule.smul_mem L (h v u) hvL
    have hremW : u - (h v u) • v ∈ W := by
      rw [mem_orthogonal_iff]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [h.smul_left, h.sub_right, h.smul_right, hv, mul_one, sub_self, mul_zero]
    rw [← add_sub_cancel ((h v u) • v) u]
    exact Submodule.add_mem_sup hprojL hremW

/-- Nondegeneracy passes to `(E ∙ v)⊥` for every unit vector `v : V` (`h v v = 1`)
(`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem isNondegenerate_restrict_orthogonal_span_singleton (h : HermitianSpaceForm σ V)
    (hnd : h.IsNondegenerate) {v : V} (hv : h v v = 1) :
    (h.restrict (h.orthogonal (Submodule.span E ({v} : Set V)))).IsNondegenerate := by
  let L : Submodule E V := Submodule.span E ({v} : Set V)
  let W : Submodule E V := h.orthogonal L
  intro w hw
  ext
  apply hnd w.1
  intro u
  have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
  have hremW : u - (h v u) • v ∈ W := by
    rw [mem_orthogonal_iff]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [h.smul_left, h.sub_right, h.smul_right, hv, mul_one, sub_self, mul_zero]
  have hw_v : h w.1 v = 0 := σ.injective (by
    rw [map_zero, h.symm]
    exact w.2 v hvL)
  have hw_rem : h w.1 (u - (h v u) • v) = 0 := hw ⟨u - (h v u) • v, hremW⟩
  rw [← add_sub_cancel ((h v u) • v) u, h.add_right, h.smul_right, hw_v, hw_rem, mul_zero,
    add_zero]

theorem isOrthonormal_cons {m : ℕ} (h : HermitianSpaceForm σ V) {v₀ : V} (hv₀ : h v₀ v₀ = 1)
    {bW : Fin m → h.orthogonal (Submodule.span E ({v₀} : Set V))}
    (hbW : (h.restrict (h.orthogonal (Submodule.span E ({v₀} : Set V)))).IsOrthonormal bW) :
    h.IsOrthonormal (Fin.cons v₀ (fun i => (bW i).1)) := by
  have hvL : v₀ ∈ Submodule.span E ({v₀} : Set V) := Submodule.subset_span (Set.mem_singleton v₀)
  intro i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simpa using hv₀
    · intro j'
      have hne : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      exact (bW j').2 v₀ hvL
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.succ_ne_zero i', ↓reduceIte, Fin.cons_succ, Fin.cons_zero]
      apply σ.injective
      rw [map_zero, h.symm]
      exact (bW i').2 v₀ hvL
    · intro j'
      have hij := hbW i' j'
      simpa [Fin.succ_inj] using hij

end GeneralField

section FiniteFieldWitt

variable {E : Type*} [Field E] [Finite E]

/-- Every nontrivial nondegenerate Hermitian space `(V, h)` over `(E, σ)` represents `1` across all
characteristics (including characteristic `2`) (`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem exists_apply_self_eq_one (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {V : Type*} [AddCommGroup V] [Module E V] [Nontrivial V]
    (h : HermitianSpaceForm σ V) (hnd : h.IsNondegenerate) :
    ∃ v : V, h v v = 1 := by
  have hex_ne : ∃ y : V, h y y ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
    by_cases hu₀_self : h u₀ u₀ = 0
    · have hex_w : ∃ w : V, h u₀ w ≠ 0 := by
        by_contra hno
        refine hu₀ (hnd u₀ fun w => ?_)
        by_contra hne
        exact hno ⟨w, hne⟩
      obtain ⟨w₀, hw₀⟩ := hex_w
      by_cases hw₀_self : h w₀ w₀ = 0
      · obtain ⟨z₀, hz₀⟩ := exists_hermTrace_ne_zero σ
        let α : E := (h u₀ w₀)⁻¹ * z₀
        refine ⟨u₀ + α • w₀, ?_⟩
        rw [h.apply_add_self, hu₀_self, h.smul_left, h.smul_right, hw₀_self,
          mul_zero, mul_zero, add_zero, zero_add]
        have hpair : α * h u₀ w₀ = z₀ := by
          dsimp [α]
          rw [mul_comm (h u₀ w₀)⁻¹ z₀, mul_assoc, inv_mul_cancel₀ hw₀, mul_one]
        rwa [h.smul_right, hpair]
      · exact ⟨w₀, hw₀_self⟩
    · exact ⟨u₀, hu₀_self⟩
  obtain ⟨y, hy⟩ := hex_ne
  obtain ⟨x, hx⟩ := exists_hermNorm_eq_of_mem_fixedSet σ (h.self_mem_fixedSet y)
  refine ⟨x⁻¹ • y, ?_⟩
  rw [h.smul_left, h.smul_right, map_inv₀]
  calc
    (σ x)⁻¹ * (x⁻¹ * h y y) = (x * σ x)⁻¹ * h y y := by ring
    _ = (hermNorm σ x)⁻¹ * h y y := rfl
    _ = (h y y)⁻¹ * h y y := by rw [hx]
    _ = 1 := inv_mul_cancel₀ hy

/-- Witt's Orthonormal Basis Theorem for finite-dimensional Hermitian spaces over finite quadratic
extensions `(E, σ)` in arbitrary characteristic (`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem exists_orthonormal_basis_of_finrank (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V],
      Module.finrank E V = m →
      ∀ (h : HermitianSpaceForm σ V), h.IsNondegenerate →
        ∃ b : Module.Basis (Fin m) E V, h.IsOrthonormal b
  | 0, V, _, _, _, hfin, _, _ => by
    have _hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
    exact ⟨Module.Basis.empty V, fun i => Fin.elim0 i⟩
  | m + 1, V, _, _, _, hfin, h, hnd => by
    have hpos : 0 < Module.finrank E V := by omega
    have _hnt : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨v₀, hv₀⟩ := exists_apply_self_eq_one σ h hnd
    have hv₀_ne : v₀ ≠ 0 := fun hv0 => zero_ne_one (by rwa [hv0, h.zero_left] at hv₀)
    let L : Submodule E V := Submodule.span E ({v₀} : Set V)
    let W : Submodule E V := h.orthogonal L
    have hcompl : IsCompl L W := h.isCompl_span_singleton_orthogonal hv₀
    have hdim_sum : Module.finrank E L + Module.finrank E W = Module.finrank E V := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq L W
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
      exact hsup.symm
    have hdimL : Module.finrank E L = 1 := finrank_span_singleton hv₀_ne
    have hdimW : Module.finrank E W = m := by omega
    obtain ⟨bW, hbW⟩ := exists_orthonormal_basis_of_finrank σ m hdimW (h.restrict W)
      (h.isNondegenerate_restrict_orthogonal_span_singleton hnd hv₀)
    let fam : Fin (m + 1) → V := Fin.cons v₀ (fun i => (bW i).1)
    have hfam_orth : h.IsOrthonormal fam := h.isOrthonormal_cons hv₀ hbW
    have hli : LinearIndependent E fam := h.linearIndependent_of_isOrthonormal hfam_orth
    let b : Module.Basis (Fin (m + 1)) E V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
    refine ⟨b, fun i j => ?_⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hfam_orth i j

end FiniteFieldWitt

end HermitianSpaceForm

open scoped HermitianSpaceForm

/-- Standard `HermitianSpaceForm` on `Fin n → E` induced by `stdHermitianForm σ`
(`\label{def:hl-hermitian-space-form}`). -/
def stdHermitianSpaceForm {E : Type*} [Field E] [Finite E]
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    HermitianSpaceForm σ (Fin n → E) where
  toFun := stdHermitianForm σ
  add_left := stdHermitianForm_add_left σ
  smul_left := stdHermitianForm_smul_left σ
  symm := stdHermitianForm_symm σ

@[simp]
theorem stdHermitianSpaceForm_apply {E : Type*} [Field E] [Finite E]
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) (u v : Fin n → E) :
    stdHermitianSpaceForm σ n u v = stdHermitianForm σ u v :=
  rfl

theorem isNondegenerate_stdHermitianSpaceForm {E : Type*} [Field E] [Finite E]
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    (stdHermitianSpaceForm σ n).IsNondegenerate := by
  intro u hu
  ext i
  have hi := hu (Pi.single i 1)
  have hval : (stdHermitianSpaceForm σ n) u (Pi.single i 1) = σ (u i) := by
    simp [stdHermitianSpaceForm_apply, stdHermitianForm_apply, Pi.single_apply]
  rw [hval] at hi
  exact (map_eq_zero_iff σ σ.injective).mp hi

/-- The standard coordinate vectors `Pi.single i 1` form an orthonormal family for
`stdHermitianSpaceForm σ n` (`\label{def:hl-hermitian-space-form}`). -/
theorem isOrthonormal_stdHermitianSpaceForm {E : Type*} [Field E] [Finite E]
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    (stdHermitianSpaceForm σ n).IsOrthonormal (fun i : Fin n => Pi.single i (1 : E)) := by
  intro i j
  let e : Fin n → Fin n → E := fun r => Pi.single r (1 : E)
  change stdHermitianSpaceForm σ n (e i) (e j) = if i = j then 1 else 0
  rw [stdHermitianSpaceForm_apply, stdHermitianForm_apply]
  have hsum : (∑ k : Fin n, σ (e i k) * e j k) = σ (e i j) * 1 := by
    rw [Finset.sum_eq_single j]
    · dsimp [e]
      rw [Pi.single_eq_same]
    · intro k _ hkj
      dsimp [e]
      rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, mul_one]
  dsimp [e]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_eq_same]
  · simp [hij]

/-! ### Part 3: Transitive sphere action, block stabilizer, unitary order, and Gross density -/

section UnitarySphereActionAndStabilizer

variable {E : Type*} [Field E]

/-- Left action of `finiteUnitarySubgroup σ n` on `unitHermitianSphere σ n` by matrix-vector
multiplication (`\label{lem:hl-unitary-orbit-stabilizer}`). -/
@[instance_reducible]
def instMulActionUnitarySphere (σ : E ≃+* E) (n : ℕ) :
    MulAction (finiteUnitarySubgroup σ n) (unitHermitianSphere σ n) where
  smul g v :=
    ⟨g.1.1.mulVec v.1, by
      have hpres := (mem_finiteUnitarySubgroup_iff_forall_stdHermitianForm σ g.1).mp g.2
      change stdHermitianForm σ (g.1.1.mulVec v.1) (g.1.1.mulVec v.1) = 1
      rw [hpres v.1 v.1]
      exact v.2⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.1)
  mul_smul g₁ g₂ v := Subtype.ext (Matrix.mulVec_mulVec v.1 g₁.1.1 g₂.1.1).symm

attribute [local instance] instMulActionUnitarySphere

@[scoped simp]
theorem coe_smul_unitHermitianSphere (σ : E ≃+* E) {n : ℕ}
    (g : finiteUnitarySubgroup σ n) (v : unitHermitianSphere σ n) :
    (g • v).1 = g.1.1.mulVec v.1 :=
  rfl

/-- First standard basis vector `Pi.single 0 1` in `unitHermitianSphere σ (n + 1)`
(`\label{lem:hl-unitary-orbit-stabilizer}`). -/
def firstUnitVector (σ : E ≃+* E) (n : ℕ) : unitHermitianSphere σ (n + 1) :=
  ⟨Pi.single 0 1, by simp [stdHermitianForm_apply, Pi.single_apply]⟩

@[scoped simp]
theorem coe_firstUnitVector (σ : E ≃+* E) (n : ℕ) :
    (firstUnitVector σ n).1 = Pi.single 0 1 :=
  rfl

/-- Block-diagonal matrix `1 ⊕ B` (`\label{lem:hl-unitary-orbit-stabilizer}`). -/
def blockDiagSucc {n : ℕ} (B : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

@[simp]
theorem blockDiagSucc_zero_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) E) :
    blockDiagSucc B 0 0 = 1 :=
  rfl

@[simp]
theorem blockDiagSucc_zero_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (j : Fin n) :
    blockDiagSucc B 0 j.succ = 0 :=
  rfl

@[simp]
theorem blockDiagSucc_succ_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (i : Fin n) :
    blockDiagSucc B i.succ 0 = 0 :=
  rfl

@[simp]
theorem blockDiagSucc_succ_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    blockDiagSucc B i.succ j.succ = B i j :=
  rfl

theorem blockDiagSucc_one {n : ℕ} : blockDiagSucc (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  ext i j
  refine Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun _ => Fin.cases rfl (fun _ => ?_) j) i
  simp [Matrix.one_apply]

theorem blockDiagSucc_mul {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) E) :
    blockDiagSucc (B₁ * B₂) = blockDiagSucc B₁ * blockDiagSucc B₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases (by simp) (fun _ => by simp) j
  · intro _
    refine Fin.cases (by simp) (fun _ => by simp [Matrix.mul_apply]) j

theorem conjTransposeMat_blockDiagSucc (σ : E ≃+* E) {n : ℕ} (B : Matrix (Fin n) (Fin n) E) :
    conjTransposeMat σ (blockDiagSucc B) = blockDiagSucc (conjTransposeMat σ B) := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases (by simp) (fun _ => by simp) j
  · intro _
    refine Fin.cases (by simp) (fun _ => by simp) j

theorem stabilizer_matrix_block_eq (σ : E ≃+* E) {n : ℕ}
    (g : finiteUnitarySubgroup σ (n + 1)) (hg : g • firstUnitVector σ n = firstUnitVector σ n) :
    g.1.1 = blockDiagSucc (Matrix.of fun i j : Fin n => g.1.1 i.succ j.succ) ∧
      conjTransposeMat σ (Matrix.of fun i j : Fin n => g.1.1 i.succ j.succ) *
        (Matrix.of fun i j : Fin n => g.1.1 i.succ j.succ) = 1 := by
  let M := g.1.1
  have hcol0 : ∀ i : Fin (n + 1), M i 0 = (Pi.single 0 (1 : E) : Fin (n + 1) → E) i := fun i => by
    have hvec := congrFun (congrArg Subtype.val hg) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hvec
  have hM00 : M 0 0 = 1 := by simpa using hcol0 0
  have hM_succ0 : ∀ i' : Fin n, M i'.succ 0 = 0 := fun i' => by simpa using hcol0 i'.succ
  have hunit : conjTransposeMat σ M * M = 1 := g.2
  have hM0_succ : ∀ j' : Fin n, M 0 j'.succ = 0 := fun j' => by
    have hentry := congrFun (congrFun hunit 0) j'.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply_ne (Fin.succ_ne_zero j').symm] at hentry
    simpa [conjTransposeMat_apply, hM00, hM_succ0] using hentry
  refine ⟨?_, ?_⟩
  · ext i j
    refine Fin.cases (Fin.cases hM00 hM0_succ j) (fun i' => Fin.cases (hM_succ0 i')
      (fun _ => rfl) j) i
  · ext i' j'
    have hentry := congrFun (congrFun hunit i'.succ) j'.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hentry
    simp only [conjTransposeMat_apply, hM0_succ, map_zero, zero_mul, zero_add] at hentry
    rw [Matrix.mul_apply]
    simpa [Matrix.one_apply, Fin.succ_inj] using hentry

/-- Multiplicative group isomorphism identifying the stabilizer of `firstUnitVector σ n` in
`finiteUnitarySubgroup σ (n + 1)` with `finiteUnitarySubgroup σ n` via `1 ⊕ B`
(`\label{lem:hl-unitary-orbit-stabilizer}`). -/
noncomputable def stabilizerFirstBasisMulEquiv (σ : E ≃+* E) (n : ℕ) :
    MulAction.stabilizer (finiteUnitarySubgroup σ (n + 1)) (firstUnitVector σ n) ≃*
      finiteUnitarySubgroup σ n where
  toFun s :=
    mkUnitaryOfConjTransposeMulSelf σ
      (Matrix.of fun i j : Fin n => s.1.1.1 i.succ j.succ)
      (stabilizer_matrix_block_eq σ s.1 s.2).2
  invFun h :=
    ⟨mkUnitaryOfConjTransposeMulSelf σ (blockDiagSucc h.1.1) (by
      rw [conjTransposeMat_blockDiagSucc, ← blockDiagSucc_mul, h.2, blockDiagSucc_one]),
      by
        ext i
        change ((blockDiagSucc h.1.1).mulVec (Pi.single 0 1)) i =
          (Pi.single 0 (1 : E) : Fin (n + 1) → E) i
        exact Fin.cases (by simp [Matrix.mulVec, dotProduct, Pi.single_apply])
          (fun _ => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]) i⟩
  left_inv s := by
    ext i j
    exact congrFun (congrFun (stabilizer_matrix_block_eq σ s.1 s.2).1.symm i) j
  right_inv _ := by
    ext i j
    rfl
  map_mul' s₁ s₂ := by
    ext i j
    have hb₁ := (stabilizer_matrix_block_eq σ s₁.1 s₁.2).1
    have hb₂ := (stabilizer_matrix_block_eq σ s₂.1 s₂.2).1
    change (s₁.1.1.1 * s₂.1.1.1) i.succ j.succ =
      ((Matrix.of fun a b : Fin n => s₁.1.1.1 a.succ b.succ) *
        (Matrix.of fun a b : Fin n => s₂.1.1.1 a.succ b.succ)) i j
    have hprod : s₁.1.1.1 * s₂.1.1.1 =
        blockDiagSucc
          ((Matrix.of fun a b : Fin n => s₁.1.1.1 a.succ b.succ) *
            (Matrix.of fun a b : Fin n => s₂.1.1.1 a.succ b.succ)) := by
      rw [blockDiagSucc_mul, ← hb₁, ← hb₂]
    rw [hprod, blockDiagSucc_succ_succ]

end UnitarySphereActionAndStabilizer

private lemma choose_two_succ (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨d, hd⟩ := heven
    have h1 : (m + 1) * (m + 1 - 1) / 2 = d := by
      simp only [Nat.add_sub_cancel, hd]
      exact Nat.mul_div_right d two_pos
    have h2 : (m + 1 + 1) * (m + 1) = 2 * (m + 1 + d) := by linear_combination hd
    rw [h1, h2, Nat.mul_div_right _ two_pos]

private lemma choose_two_add_sum_Icc_eq_sq (n : ℕ) :
    n * (n - 1) / 2 + (∑ j ∈ Finset.Icc 1 n, j) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum : (∑ j ∈ Finset.Icc 1 (m + 1), j) = (∑ j ∈ Finset.Icc 1 m, j) + (m + 1) := by
      simpa using Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun j => j)
    have hch : (m + 1) * (m + 1 - 1) / 2 = m + m * (m - 1) / 2 := by
      simpa using (choose_two_succ m).symm
    rw [hch, hsum]
    calc
      m + m * (m - 1) / 2 + ((∑ j ∈ Finset.Icc 1 m, j) + (m + 1)) =
          (m * (m - 1) / 2 + ∑ j ∈ Finset.Icc 1 m, j) + 2 * m + 1 := by ring
      _ = m ^ 2 + 2 * m + 1 := by rw [ih]
      _ = (m + 1) ^ 2 := by ring

section UnitaryOrderAndGrossDensity

variable {E : Type*} [Field E] [Finite E]

attribute [local instance] instMulActionUnitarySphere

/-- Orthonormal basis extension on `Fin (n + 1) → E`: every unit vector
`v ∈ unitHermitianSphere σ (n + 1)` equals `g.1.mulVec (Pi.single 0 1)` for some
`g ∈ finiteUnitarySubgroup σ (n + 1)` (`\label{thm:hl-orthonormal-basis-extension}`). -/
theorem exists_unitary_mulVec_first_basis_eq
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] {n : ℕ}
    (v : unitHermitianSphere σ (n + 1)) :
    ∃ g : finiteUnitarySubgroup σ (n + 1), g.1.1.mulVec (Pi.single 0 1) = v.1 := by
  let h := stdHermitianSpaceForm σ (n + 1)
  have hnd : h.IsNondegenerate := isNondegenerate_stdHermitianSpaceForm σ (n + 1)
  have hv : h v.1 v.1 = 1 := v.2
  have hv_ne : v.1 ≠ 0 := fun hv0 => zero_ne_one (by
    have hv1 : stdHermitianForm σ v.1 v.1 = 1 := v.2
    rwa [hv0, stdHermitianForm_zero_left] at hv1)
  let L : Submodule E (Fin (n + 1) → E) := Submodule.span E ({v.1} : Set (Fin (n + 1) → E))
  let W : Submodule E (Fin (n + 1) → E) := h.orthogonal L
  have hcompl : IsCompl L W := h.isCompl_span_singleton_orthogonal hv
  have hdim_sum : Module.finrank E L + Module.finrank E W = n + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun E] at hsup
    exact hsup.symm
  have hdimL : Module.finrank E L = 1 := finrank_span_singleton hv_ne
  have hdimW : Module.finrank E W = n := by omega
  obtain ⟨bW, hbW⟩ := HermitianSpaceForm.exists_orthonormal_basis_of_finrank σ n hdimW
    (h.restrict W) (h.isNondegenerate_restrict_orthogonal_span_singleton hnd hv)
  let cols : Fin (n + 1) → (Fin (n + 1) → E) := Fin.cons v.1 (fun i => (bW i).1)
  have hcols_orth : h.IsOrthonormal cols := h.isOrthonormal_cons hv hbW
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E := Matrix.of fun i j => cols j i
  have hA : conjTransposeMat σ A * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hcols_orth i j
  refine ⟨mkUnitaryOfConjTransposeMulSelf σ A hA, ?_⟩
  ext i
  simp [A, cols, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Transitivity of `finiteUnitarySubgroup σ (n + 1)` on `unitHermitianSphere σ (n + 1)`
(`\label{lem:hl-unitary-orbit-stabilizer}`). -/
theorem isPretransitive_finiteUnitarySubgroup_unitHermitianSphere
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    MulAction.IsPretransitive (finiteUnitarySubgroup σ (n + 1))
      (unitHermitianSphere σ (n + 1)) := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨gu, hgu⟩ := exists_unitary_mulVec_first_basis_eq σ u
  obtain ⟨gv, hgv⟩ := exists_unitary_mulVec_first_basis_eq σ v
  refine ⟨gv * gu⁻¹, ?_⟩
  have he₀_u : gu • firstUnitVector σ n = u := Subtype.ext hgu
  have he₀_v : gv • firstUnitVector σ n = v := Subtype.ext hgv
  rw [mul_smul, ← he₀_u, inv_smul_smul, he₀_v]

/-- Orbit-stabilizer inductive order relation `#U_{n+1}(E, σ) = #S(E^{n+1}) * #U_n(E, σ)`
(`\label{lem:hl-unitary-orbit-stabilizer}`). -/
theorem card_finiteUnitarySubgroup_succ
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    Nat.card (finiteUnitarySubgroup σ (n + 1)) =
      Nat.card (unitHermitianSphere σ (n + 1)) * Nat.card (finiteUnitarySubgroup σ n) := by
  let G := finiteUnitarySubgroup σ (n + 1)
  let e₀ := firstUnitVector σ n
  have htrans := isPretransitive_finiteUnitarySubgroup_unitHermitianSphere σ n
  have horbit_univ : MulAction.orbit G e₀ = Set.univ :=
    Set.eq_univ_of_forall (fun v => htrans.exists_smul_eq e₀ v)
  have hcard_quot :
      Nat.card (G ⧸ MulAction.stabilizer G e₀) = Nat.card (unitHermitianSphere σ (n + 1)) := by
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G e₀), horbit_univ]
    exact Nat.card_congr (Equiv.Set.univ (unitHermitianSphere σ (n + 1)))
  have hcard_stab :
      Nat.card (MulAction.stabilizer G e₀) = Nat.card (finiteUnitarySubgroup σ n) :=
    Nat.card_congr (stabilizerFirstBasisMulEquiv σ n).toEquiv
  have hlagrange := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G e₀)
  rwa [hcard_quot, hcard_stab] at hlagrange

/-- Exact order formula for `finiteUnitarySubgroup σ n` for all `n : ℕ` (Steinberg 1968,
Grove 2002, Theorem 11.28, `\label{thm:hl-card-finite-unitary}`):
`#U_n(E, σ) = q ^ (n * (n - 1) / 2) * ∏_{j=1}^n (q ^ j - (-1) ^ j)`. -/
theorem card_finiteUnitarySubgroup
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    (Nat.card (finiteUnitarySubgroup σ n) : ℤ) =
      (q : ℤ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) := by
  induction n with
  | zero =>
    rw [card_finiteUnitarySubgroup_zero]
    simp
  | succ m ih =>
    rw [card_finiteUnitarySubgroup_succ σ m, Nat.cast_mul, ih,
      card_unitHermitianSphere σ (Nat.le_add_left 1 m)]
    have hprod :=
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) (fun j => (q : ℤ) ^ j - (-1 : ℤ) ^ j)
    simp only [Nat.add_sub_cancel] at *
    rw [hprod, ← choose_two_succ m, pow_add]
    ring

/-- Gross motive inert-place point-count density of `finiteUnitarySubgroup σ n` (Gross 1997,
Section 2, `\label{cor:hl-gross-unitary-density}`):
`#U_n(E, σ) / q ^ (n ^ 2) = ∏_{j=1}^n (1 - (-1) ^ j * q ^ (-j))`. -/
theorem gross_pointCount_density_finiteUnitarySubgroup
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    ((Nat.card (finiteUnitarySubgroup σ n) : ℚ) / (q : ℚ) ^ (n ^ 2)) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ))) := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (IsFrobeniusInvolution.q_pos σ).ne'
  have hcard_rat :
      (Nat.card (finiteUnitarySubgroup σ n) : ℚ) =
        (q : ℚ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, ((q : ℚ) ^ j - (-1 : ℚ) ^ j) := by
    exact_mod_cast card_finiteUnitarySubgroup σ n
  have hfactor :
      (∏ j ∈ Finset.Icc 1 n, ((q : ℚ) ^ j - (-1 : ℚ) ^ j)) =
        (∏ j ∈ Finset.Icc 1 n, (q : ℚ) ^ j) *
          ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hzpow : (q : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero j hq_ne)]
    calc
      (q : ℚ) ^ j - (-1 : ℚ) ^ j =
          (q : ℚ) ^ j * 1 - (-1 : ℚ) ^ j * ((q : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ))) := by
        rw [mul_one, hzpow, mul_one]
      _ = (q : ℚ) ^ j * (1 - (-1 : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ))) := by ring
  have hprod_pow :
      (∏ j ∈ Finset.Icc 1 n, (q : ℚ) ^ j) = (q : ℚ) ^ (∑ j ∈ Finset.Icc 1 n, j) :=
    (Finset.Icc 1 n).prod_pow_eq_pow_sum (fun j => j) (q : ℚ)
  rw [hcard_rat, hfactor, hprod_pow, ← mul_assoc, ← pow_add, choose_two_add_sum_Icc_eq_sq n]
  exact mul_div_cancel_left₀ _ (pow_ne_zero (n ^ 2) hq_ne)

end UnitaryOrderAndGrossDensity

/-! ### Part 4: Explicit low-rank evaluations and sharpness under trivial involution -/

/-- Explicit order `#U_1(𝔽₄ / 𝔽₂) = 3` in characteristic `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_F4_one : Nat.card (finiteUnitarySubgroup sigmaF4 1) = 3 := by
  have hval : (Nat.card (finiteUnitarySubgroup sigmaF4 1) : ℤ) = 3 := by
    rw [card_finiteUnitarySubgroup sigmaF4 1]
    decide
  exact_mod_cast hval

/-- Explicit order `#U_2(𝔽₄ / 𝔽₂) = 18` in characteristic `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_F4_two : Nat.card (finiteUnitarySubgroup sigmaF4 2) = 18 := by
  have hval : (Nat.card (finiteUnitarySubgroup sigmaF4 2) : ℤ) = 18 := by
    rw [card_finiteUnitarySubgroup sigmaF4 2]
    decide
  exact_mod_cast hval

/-- Explicit order `#U_1(𝔽₉ / 𝔽₃) = 4` in characteristic `3`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_F9_one : Nat.card (finiteUnitarySubgroup sigmaF9 1) = 4 := by
  have hval : (Nat.card (finiteUnitarySubgroup sigmaF9 1) : ℤ) = 4 := by
    rw [card_finiteUnitarySubgroup sigmaF9 1]
    decide
  exact_mod_cast hval

/-- Explicit order `#U_2(𝔽₉ / 𝔽₃) = 96` in characteristic `3`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_F9_two : Nat.card (finiteUnitarySubgroup sigmaF9 2) = 96 := by
  have hval : (Nat.card (finiteUnitarySubgroup sigmaF9 2) : ℤ) = 96 := by
    rw [card_finiteUnitarySubgroup sigmaF9 2]
    decide
  exact_mod_cast hval

/-- Explicit unit Hermitian sphere count `#S_2(𝔽₄, sigmaF4) = 6` in characteristic `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_unitHermitianSphere_F4_two : Nat.card (unitHermitianSphere sigmaF4 2) = 6 := by
  have hval : (Nat.card (unitHermitianSphere sigmaF4 2) : ℤ) = 6 := by
    rw [card_unitHermitianSphere sigmaF4 (by norm_num)]
    decide
  exact_mod_cast hval

/-- Explicit isotropic cone count `#C_2(𝔽₄, sigmaF4) = 10` in characteristic `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_isotropicCone_F4_two : Nat.card (isotropicCone sigmaF4 2) = 10 := by
  have hval : (Nat.card (isotropicCone sigmaF4 2) : ℤ) = 10 := by
    rw [card_isotropicCone sigmaF4 (by norm_num)]
    decide
  exact_mod_cast hval

/-- Explicit order `#U_3(𝔽₄ / 𝔽₂) = 648` in characteristic `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_F4_three :
    Nat.card (finiteUnitarySubgroup sigmaF4 3) = 648 := by
  have hval : (Nat.card (finiteUnitarySubgroup sigmaF4 3) : ℤ) = 648 := by
    rw [card_finiteUnitarySubgroup sigmaF4 3]
    decide
  exact_mod_cast hval

/-- Explicit unit Hermitian sphere count `#S_2(𝔽₉, sigmaF9) = 24` in characteristic `3`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_unitHermitianSphere_F9_two : Nat.card (unitHermitianSphere sigmaF9 2) = 24 := by
  have hval : (Nat.card (unitHermitianSphere sigmaF9 2) : ℤ) = 24 := by
    rw [card_unitHermitianSphere sigmaF9 (by norm_num)]
    decide
  exact_mod_cast hval

/-- Explicit isotropic cone count `#C_2(𝔽₉, sigmaF9) = 33` in characteristic `3`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_isotropicCone_F9_two : Nat.card (isotropicCone sigmaF9 2) = 33 := by
  have hval : (Nat.card (isotropicCone sigmaF9 2) : ℤ) = 33 := by
    rw [card_isotropicCone sigmaF9 (by norm_num)]
    decide
  exact_mod_cast hval

/-- Explicit Gross inert-place rational density `#U_2(𝔽₄ / 𝔽₂) / 2^4 = 9 / 8`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem gross_density_finiteUnitarySubgroup_F4_two :
    (Nat.card (finiteUnitarySubgroup sigmaF4 2) : ℚ) / (2 : ℚ) ^ (2 ^ 2) = 9 / 8 := by
  rw [card_finiteUnitarySubgroup_F4_two]
  norm_num

/-- Explicit Gross inert-place rational density `#U_2(𝔽₉ / 𝔽₃) / 3^4 = 32 / 27`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem gross_density_finiteUnitarySubgroup_F9_two :
    (Nat.card (finiteUnitarySubgroup sigmaF9 2) : ℚ) / (3 : ℚ) ^ (2 ^ 2) = 32 / 27 := by
  rw [card_finiteUnitarySubgroup_F9_two]
  norm_num

/-- Under the trivial ring automorphism `RingEquiv.refl (ZMod 3)`,
`finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1` is `{±1}` of cardinality `2`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_refl_zmod3_one :
    Nat.card (finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1) = 2 := by
  let toUnitSqOne :
      finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1 ≃ {u : ZMod 3 // u * u = 1} :=
    { toFun := fun g =>
        ⟨g.1.1 0 0, by
          have hg := congrFun (congrFun g.2 0) 0
          simpa [Matrix.mul_apply, conjTransposeMat_apply] using hg⟩
      invFun := fun u =>
        mkUnitaryOfConjTransposeMulSelf (RingEquiv.refl (ZMod 3)) (Matrix.of fun _ _ => u.1)
          (by
            ext i j
            fin_cases i
            fin_cases j
            simpa [Matrix.mul_apply, conjTransposeMat_apply] using u.2)
      left_inv := fun _ => by
        ext i j
        fin_cases i
        fin_cases j
        rfl
      right_inv := fun _ => by
        ext
        rfl }
  rw [Nat.card_congr toUnitSqOne, Nat.card_eq_fintype_card]
  decide

/-- Sharpness of the nontrivial quadratic Frobenius hypothesis: for `RingEquiv.refl (ZMod 3)`,
`Nat.card (finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1) = 2 ≠ 3 + 1`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem card_finiteUnitarySubgroup_refl_zmod3_one_ne_four :
    Nat.card (finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1) ≠ 3 + 1 := by
  rw [card_finiteUnitarySubgroup_refl_zmod3_one]
  decide

/-- Concrete ground orthonormal basis witness for `stdHermitianSpaceForm sigmaF4 2` over `𝔽₄`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem isOrthonormal_stdHermitianSpaceForm_F4_two :
    (stdHermitianSpaceForm sigmaF4 2).IsOrthonormal
      (fun i : Fin 2 => Pi.single i (1 : QuadFieldF4)) :=
  isOrthonormal_stdHermitianSpaceForm sigmaF4 2

/-- Concrete ground orthonormal basis witness for `stdHermitianSpaceForm sigmaF9 2` over `𝔽₉`
(`\label{prop:hl-explicit-orders-sharpness}`). -/
theorem isOrthonormal_stdHermitianSpaceForm_F9_two :
    (stdHermitianSpaceForm sigmaF9 2).IsOrthonormal
      (fun i : Fin 2 => Pi.single i (1 : QuadFieldF9)) :=
  isOrthonormal_stdHermitianSpaceForm sigmaF9 2

end NumberTheory.HermitianLattices
