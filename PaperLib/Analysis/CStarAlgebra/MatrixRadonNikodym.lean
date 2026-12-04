module

public import PaperLib.Analysis.CStarAlgebra.MatrixCompletelyPositive
public import PaperLib.Analysis.CStarAlgebra.RepresentationTypes
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Order Relations and Arveson's Radon–Nikodym Theorem for Matrix CP Maps

This module develops order-theoretic comparison relations and Arveson's Radon–Nikodym theorem
for matrix-valued completely positive maps `WeakMatrixMap A k` on a unital complex $C^*$-algebra
`A`:

* `CStarAlgebra.diagScalarCP` and `CStarAlgebra.constScalarCP`: diagonal (`φ ⊗ I_k`) and constant
  (`φ ⊗ J_k`) matrix-valued completely positive maps associated to positive linear functionals;
* `CStarAlgebra.CPLe`, `CStarAlgebra.CPAbsCont`, and `CStarAlgebra.CPSingular`: the completely
  positive cone order, absolute continuity (`RepContained` in the infinite inflation of the
  minimal dilation), and singularity (`RepDisjoint` of minimal dilations);
* `CStarAlgebra.cpLe_smul_iff_exists_commutant_sq` and `CStarAlgebra.cpRadonNikodym_unique`:
  Arveson's Radon–Nikodym theorem characterizing domination `φ ≤ c • Φ^π_v` by positive
  commutant operators `T ∈ π(A)'` with `T^2 ≤ c • 1`, together with sharpness counterexamples.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.diagScalarCP`, `CStarAlgebra.constScalarCP`,
  `CStarAlgebra.repContained_of_repType_eq`: diagonal and constant matrix CP maps and cyclic
  containment.
* `CStarAlgebra.CPLe`, `CStarAlgebra.CPAbsCont`, `CStarAlgebra.CPSingular`: order, absolute
  continuity, and singularity on `cpCone A k`.
* `CStarAlgebra.cpLe_smul_iff_exists_commutant_sq`,
  `CStarAlgebra.cpLe_smul_iff_exists_commutant_le_sqrt`,
  `CStarAlgebra.cpLe_smul_iff_matrixPairing_le_inner`,
  `CStarAlgebra.cpRadonNikodym_unique`, `CStarAlgebra.cpAbsCont_of_cpLe_smul`,
  `CStarAlgebra.repContained_of_cpLe_smul`: Radon–Nikodym theorem for matrix CP maps.
* `CStarAlgebra.cpRadonNikodym_linear_bound_fails`,
  `CStarAlgebra.cpRadonNikodym_unscaled_pairing_fails`: sharpness counterexamples on `ℂ`.
-/

open scoped ComplexOrder InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u v w

/-! ### Section 1: Diagonal and Constant Matrix Completely Positive Maps -/

section DiagConst

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private noncomputable def weakDualToPositiveLinearMap {B : Type u}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ω : WeakDual ℂ B} (hω : ω ∈ posFunctionalCone B) : B →ₚ[ℂ] ℂ where
  toLinearMap := (WeakDual.toStrongDual ω).toLinearMap
  monotone' a b hab := by
    have hpos : 0 ≤ ω (b - a) := (mem_posFunctionalCone_iff.mp hω) (b - a) (sub_nonneg.mpr hab)
    have hlin : ω (b - a) = ω b - ω a := map_sub (WeakDual.toStrongDual ω) b a
    rw [hlin] at hpos; exact sub_nonneg.mp hpos

private lemma cstarMatrix_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → CStarMatrix (Fin k) (Fin k) ℂ) (r c : Fin k) :
    (∑ x ∈ s, f x) r c = ∑ x ∈ s, (f x) r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]

/-- The diagonal matrix-valued map `φ ⊗ I_k ∈ WeakMatrixMap A k` sending `a` to the diagonal
matrix with diagonal entries `φ a` and off-diagonal entries `0`. -/
noncomputable def diagScalarCP (k : ℕ) (φ : WeakDual ℂ A) : WeakMatrixMap A k :=
  toWeakMatrixMap
    (∑ i : Fin k, (WeakDual.toStrongDual φ).smulRight
      (CStarMatrix.ofMatrix (Matrix.single i i (1 : ℂ))))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.diagScalarCP`. -/
theorem diagScalarCP_def (k : ℕ) (φ : WeakDual ℂ A) :
    diagScalarCP k φ = toWeakMatrixMap
      (∑ i : Fin k, (WeakDual.toStrongDual φ).smulRight
        (CStarMatrix.ofMatrix (Matrix.single i i (1 : ℂ)))) := by rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `CStarAlgebra.diagScalarCP`. -/
@[simp] theorem diagScalarCP_apply_entry (k : ℕ) (φ : WeakDual ℂ A) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagScalarCP k φ) a)) i j =
      if i = j then φ a else 0 := by
  rw [diagScalarCP_def, ofWeakMatrixMap_toWeakMatrixMap, FunLike.coe_sum,
    Finset.sum_apply]
  have heval : (CStarMatrix.ofMatrix.symm
      (∑ r : Fin k, (WeakDual.toStrongDual φ).smulRight
        (CStarMatrix.ofMatrix (Matrix.single r r (1 : ℂ))) a)) i j =
      (∑ r : Fin k, (WeakDual.toStrongDual φ).smulRight
        (CStarMatrix.ofMatrix (Matrix.single r r (1 : ℂ))) a) i j := rfl
  rw [heval, cstarMatrix_sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single i]
    · simp
    · intro r _ hr
      simp [CStarMatrix.smul_apply, hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply, smul_eq_mul]
    have hne : ¬ (r = i ∧ r = j) := fun h ↦ hij (h.1.symm.trans h.2)
    have h0 : (CStarMatrix.ofMatrix (Matrix.single r r (1 : ℂ))) i j = 0 := by
      simp [hne]
    rw [h0, mul_zero]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Evaluation of `diagScalarCP k φ` at `1` when `φ 1 = 1`. -/
theorem diagScalarCP_one (k : ℕ) (φ : WeakDual ℂ A) (h1 : φ 1 = 1) :
    ofWeakMatrixMap (diagScalarCP k φ) 1 = 1 := by
  ext i j
  change (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagScalarCP k φ) 1)) i j =
    (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) ℂ)) i j
  rw [diagScalarCP_apply_entry, h1]
  by_cases hij : i = j
  · subst hij; simp [CStarMatrix.one_apply_eq]
  · simp [hij, CStarMatrix.one_apply_ne hij]

/-- Association of `diagScalarCP k φ` to the finite inflation `π.finInflation k` via the
orthogonal coordinate family `i ↦ PiLp.single 2 i ξ`. -/
theorem repType_finInflation_single {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℕ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (φ : WeakDual ℂ A)
    (hφ : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a) :
    repType (π.finInflation k) (WithLp.toLp 2 (fun i : Fin k ↦ PiLp.single 2 i ξ)) =
      diagScalarCP k φ := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, diagScalarCP_apply_entry]
  change ⟪PiLp.single 2 i ξ, π.finInflation k a (PiLp.single 2 j ξ)⟫_ℂ = _
  have hact : π.finInflation k a (PiLp.single 2 j ξ) = PiLp.single 2 j (π a ξ) := by
    ext r
    rw [StarAlgHom.finInflation_apply, PiLp.single_apply, PiLp.single_apply]
    split_ifs <;> simp
  rw [hact, PiLp.inner_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp [hφ a]
    · simp [hij]
  · intro r _ hr; simp [hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If `φ ∈ posFunctionalCone A`, then `diagScalarCP k φ ∈ cpCone A k`. -/
theorem diagScalarCP_mem_cpCone {k : ℕ} {φ : WeakDual ℂ A} (hφ : φ ∈ posFunctionalCone A) :
    diagScalarCP k φ ∈ cpCone A k := by
  let ω := weakDualToPositiveLinearMap hφ
  have hvec : ∀ a : A, ⟪ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ = φ a := fun a ↦ by
    have h1 := ω.inner_gnsStarAlgHom_gnsVector 1 a
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h1
  rw [← repType_finInflation_single k ω.gnsStarAlgHom ω.gnsVector φ hvec]
  exact repType_mem_cpCone _ _

/-- If `φ` is a state (`φ ∈ posFunctionalCone A` and `φ 1 = 1`), then `diagScalarCP k φ` is
unital completely positive. -/
theorem diagScalarCP_mem_ucpSpace {k : ℕ} {φ : WeakDual ℂ A}
    (hφ : φ ∈ posFunctionalCone A) (h1 : φ 1 = 1) :
    diagScalarCP k φ ∈ ucpSpace A k := by
  rw [mem_ucpSpace_iff]
  exact ⟨diagScalarCP_mem_cpCone hφ, diagScalarCP_one k φ h1⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- Pairing identity for `diagScalarCP k φ`: pairing against `a ∈ M_k(A)` averages `φ` over the
diagonal entries of `a`. -/
theorem matrixPairing_diagScalarCP (k : ℕ) (φ : WeakDual ℂ A)
    (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairing k (ofWeakMatrixMap (diagScalarCP k φ)) a =
      ((k : ℂ)⁻¹) * ∑ i : Fin k, φ (CStarMatrix.ofMatrix.symm a i i) := by
  rw [matrixPairing_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [diagScalarCP_apply_entry, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro j _ hj; rw [diagScalarCP_apply_entry, ite_eq_right_iff.mpr (fun h ↦ absurd h hj.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The constant-entry matrix-valued map `φ ⊗ J_k ∈ WeakMatrixMap A k` sending `a` to the
`k × k` matrix with every entry equal to `φ a`. -/
noncomputable def constScalarCP (k : ℕ) (φ : WeakDual ℂ A) : WeakMatrixMap A k :=
  toWeakMatrixMap
    ((WeakDual.toStrongDual φ).smulRight
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin k ↦ (1 : ℂ))))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.constScalarCP`. -/
theorem constScalarCP_def (k : ℕ) (φ : WeakDual ℂ A) :
    constScalarCP k φ = toWeakMatrixMap
      ((WeakDual.toStrongDual φ).smulRight
        (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin k ↦ (1 : ℂ)))) := by rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `CStarAlgebra.constScalarCP`. -/
@[simp] theorem constScalarCP_apply_entry (k : ℕ) (φ : WeakDual ℂ A) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (constScalarCP k φ) a)) i j = φ a := by
  rw [constScalarCP_def, ofWeakMatrixMap_toWeakMatrixMap]
  change ((WeakDual.toStrongDual φ).smulRight
    (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin k ↦ (1 : ℂ))) a) i j = φ a
  simp

/-- Association of `constScalarCP k φ` to a representation `π` via the constant tuple
`WithLp.toLp 2 (fun _ : Fin k ↦ ξ)`. -/
theorem repType_constTuple {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℕ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (φ : WeakDual ℂ A)
    (hφ : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a) :
    repType π (WithLp.toLp 2 (fun _ : Fin k ↦ ξ)) = constScalarCP k φ := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, constScalarCP_apply_entry]
  exact hφ a

/-- If `φ ∈ posFunctionalCone A`, then `constScalarCP k φ ∈ cpCone A k`. -/
theorem constScalarCP_mem_cpCone {k : ℕ} {φ : WeakDual ℂ A} (hφ : φ ∈ posFunctionalCone A) :
    constScalarCP k φ ∈ cpCone A k := by
  let ω := weakDualToPositiveLinearMap hφ
  have hvec : ∀ a : A, ⟪ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ = φ a := fun a ↦ by
    have h1 := ω.inner_gnsStarAlgHom_gnsVector 1 a
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h1
  rw [← repType_constTuple k ω.gnsStarAlgHom ω.gnsVector φ hvec]
  exact repType_mem_cpCone _ _

/-- If a representation `π` realizes `φ ∈ cpCone A k` as `repType π v = φ`, then the minimal
dilation representation `minDilationRep hφ` is unitarily contained in `π`. -/
theorem repContained_of_repType_eq {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (hrep : repType π v = φ) :
    StarAlgHom.RepContained (minDilationRep hφ) π := by
  let S : Set H := Set.range v.ofLp
  let M : Submodule ℂ H := π.cyclicSubmodule S
  have hMc : IsClosed (M : Set H) := π.cyclicSubmodule_isClosed S
  have : CompleteSpace M := hMc.completeSpace_coe
  have hMinv : π.IsInvariant M := π.cyclicSubmodule_isInvariant S
  let v₀ : PiLp 2 (fun _ : Fin k ↦ M) :=
    WithLp.toLp 2 fun i : Fin k ↦ ⟨v i, π.subset_cyclicSubmodule S ⟨i, rfl⟩⟩
  have hrep₀ : repType (π.subrep M hMinv) v₀ = φ := by
    rw [← hrep]
    apply weakMatrixMap_ext; intro a i j
    rw [repType_apply_entry, repType_apply_entry]
    change ⟪(v₀ i : H), (π.subrep M hMinv a (v₀ j) : H)⟫_ℂ = ⟪v i, π a (v j)⟫_ℂ
    rw [StarAlgHom.subrep_apply_coe]
  have hcyc₀ : (π.subrep M hMinv).IsCyclicSet (Set.range v₀.ofLp) := by
    have hsub : ((Subtype.val : M → H) ⁻¹' S) ⊆ Set.range v₀.ofLp := by
      rintro x ⟨i, hi⟩
      refine ⟨i, Subtype.ext hi⟩
    have hcycS := π.isCyclicSet_subrep_cyclicSubmodule S
    rw [StarAlgHom.isCyclicSet_iff] at hcycS ⊢
    refine hcycS.mono (Submodule.span_mono (Set.iUnion_mono fun a ↦ Set.image_mono hsub))
  obtain ⟨U, hU, _⟩ := minDilation_unique hφ (π.subrep M hMinv) v₀ hrep₀ hcyc₀
  exact (StarAlgHom.RepContained.of_repEquiv
    (StarAlgHom.repEquiv_iff.mpr ⟨U, hU⟩)).trans (π.subrep_repContained M hMinv)

end DiagConst

/-! ### Section 2: Comparison Relations on Completely Positive Maps -/

section OrderRelations

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma smul_mem_cpCone {k : ℕ} {r : ℝ} (hr : 0 ≤ r) {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) : r • φ ∈ cpCone A k := by
  rw [mem_cpCone_iff] at hφ ⊢
  rcases hφ with ⟨ψ, rfl⟩
  let ψ' : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
    { toLinearMap := (r : ℂ) • ψ.toLinearMap
      map_cstarMatrix_nonneg' := fun n M hM ↦ by
        have heq : M.map ((r : ℂ) • ψ.toLinearMap) = (r : ℂ) • (M.map ψ) := by ext i j; rfl
        rw [heq, CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
        have hsum : ∑ i, ∑ j, star (x i) * ((r : ℂ) • M.map ψ) i j * x j =
            r • ∑ i, ∑ j, star (x i) * (M.map ψ) i j * x j := by
          simp only [CStarMatrix.smul_apply, ← Complex.coe_algebraMap, algebraMap_smul,
            mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
        rw [hsum]
        exact smul_nonneg hr
          ((CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (ψ.map_cstarMatrix_nonneg M hM)) x) }
  refine ⟨ψ', weakMatrixMap_ext fun x i j ↦ ?_⟩
  rw [ofWeakMatrixMap_real_smul, ofWeakMatrixMap_toWeakMatrixMap,
    ofWeakMatrixMap_toWeakMatrixMap]
  change ((r : ℂ) • ψ x) i j = (r • ψ x) i j
  simp [CStarMatrix.smul_apply, ← Complex.coe_algebraMap]

private lemma add_mem_cpCone {k : ℕ} {φ ψ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (hψ : ψ ∈ cpCone A k) : φ + ψ ∈ cpCone A k := by
  have hmid : ((1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ) ∈ cpCone A k :=
    convex_cpCone k hφ hψ (by norm_num) (by norm_num) (by norm_num)
  have h2 := smul_mem_cpCone (show (0 : ℝ) ≤ 2 by norm_num) hmid
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    one_smul, one_smul] at h2

/-- The completely positive cone order `φ ≤_cp ψ` on `WeakMatrixMap A k`, defined by
`ψ - φ ∈ cpCone A k`. -/
def CPLe {k : ℕ} (φ ψ : WeakMatrixMap A k) : Prop :=
  ψ - φ ∈ cpCone A k

/-- Definitional unfolding of `CStarAlgebra.CPLe`. -/
theorem cpLe_def {k : ℕ} (φ ψ : WeakMatrixMap A k) :
    CPLe φ ψ = (ψ - φ ∈ cpCone A k) := by rfl

/-- Characterization of `CStarAlgebra.CPLe`. -/
@[simp, grind =] theorem cpLe_iff {k : ℕ} {φ ψ : WeakMatrixMap A k} :
    CPLe φ ψ ↔ ψ - φ ∈ cpCone A k := Iff.rfl

/-- Reflexivity of `CStarAlgebra.CPLe`. -/
theorem cpLe_refl {k : ℕ} (φ : WeakMatrixMap A k) : CPLe φ φ := by
  rw [cpLe_iff, sub_self, mem_cpCone_iff]
  let ψ0 : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
    { toLinearMap := 0
      map_cstarMatrix_nonneg' := fun _ M _ ↦ by
        have h0 : M.map (0 : A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) = 0 := by ext i j; rfl
        rw [h0] }
  exact ⟨ψ0, weakMatrixMap_ext fun _ _ _ ↦ by
    rw [ofWeakMatrixMap_toWeakMatrixMap, map_zero]
    rfl⟩

/-- Transitivity of `CStarAlgebra.CPLe`. -/
theorem cpLe_trans {k : ℕ} {φ₁ φ₂ φ₃ : WeakMatrixMap A k}
    (h₁₂ : CPLe φ₁ φ₂) (h₂₃ : CPLe φ₂ φ₃) : CPLe φ₁ φ₃ := by
  rw [cpLe_iff] at h₁₂ h₂₃ ⊢
  have heq : φ₃ - φ₁ = (φ₃ - φ₂) + (φ₂ - φ₁) := by abel
  rw [heq]; exact add_mem_cpCone h₂₃ h₁₂

/-- Antisymmetry of `CStarAlgebra.CPLe`. -/
theorem cpLe_antisymm {k : ℕ} {φ ψ : WeakMatrixMap A k}
    (h₁ : CPLe φ ψ) (h₂ : CPLe ψ φ) : φ = ψ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact weakMatrixMap_ext fun _ i _ ↦ Fin.elim0 i
  · have hpos1 : matrixPairingHomeo hk (ψ - φ) ∈
        posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
      rw [← matrixPairingHomeo_image_cpCone hk]; exact ⟨ψ - φ, h₁, rfl⟩
    have hpos2 : matrixPairingHomeo hk (φ - ψ) ∈
        posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
      rw [← matrixPairingHomeo_image_cpCone hk]; exact ⟨φ - ψ, h₂, rfl⟩
    have hzero_nonneg : ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a →
        matrixPairingHomeo hk (ψ - φ) a = 0 := by
      intro a ha
      have ha1 : 0 ≤ matrixPairingHomeo hk (ψ - φ) a :=
        (mem_posFunctionalCone_iff.mp hpos1) a ha
      have ha2 : 0 ≤ matrixPairingHomeo hk (φ - ψ) a :=
        (mem_posFunctionalCone_iff.mp hpos2) a ha
      have hneg : matrixPairingHomeo hk (φ - ψ) a = - matrixPairingHomeo hk (ψ - φ) a := by
        rw [matrixPairingHomeo_apply, matrixPairingHomeo_apply,
          show φ - ψ = - (ψ - φ) by abel, map_neg, ← matrixPairingLinearEquiv_apply hk,
          map_neg, matrixPairingLinearEquiv_apply]
        rfl
      rw [hneg] at ha2
      exact le_antisymm (neg_nonneg.mp ha2) ha1
    let ω := weakDualToPositiveLinearMap hpos1
    have hω0 : ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a → ω a = 0 := hzero_nonneg
    have heq0 : matrixPairingHomeo hk (ψ - φ) = 0 := by
      rw [← WeakDual.toStrongDual_inj]
      ext a
      have hgns := ω.inner_gnsStarAlgHom_gnsVector 1 a
      rw [map_one, one_apply_eq_self, star_one, one_mul] at hgns
      have hnorm : ‖ω.gnsVector‖ ^ 2 = 0 := by
        have h1 : (‖ω.gnsVector‖ ^ 2 : ℂ) = ω 1 := ω.norm_gnsVector_sq
        rw [hω0 1 zero_le_one] at h1
        exact_mod_cast h1
      have hv0 : ω.gnsVector = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      change ω a = 0
      rw [← hgns, hv0, inner_zero_left]
    have hsub0 : ψ - φ = 0 :=
      (matrixPairingHomeo hk).injective (heq0.trans (matrixPairingHomeo_zero hk).symm)
    exact (sub_eq_zero.mp hsub0).symm

/-- Additivity of `CStarAlgebra.CPLe`. -/
theorem cpLe_add {k : ℕ} {φ₁ ψ₁ φ₂ ψ₂ : WeakMatrixMap A k}
    (h₁ : CPLe φ₁ ψ₁) (h₂ : CPLe φ₂ ψ₂) : CPLe (φ₁ + φ₂) (ψ₁ + ψ₂) := by
  rw [cpLe_iff] at h₁ h₂ ⊢
  have heq : (ψ₁ + ψ₂) - (φ₁ + φ₂) = (ψ₁ - φ₁) + (ψ₂ - φ₂) := by abel
  rw [heq]; exact add_mem_cpCone h₁ h₂

/-- Nonnegative real scalar multiplication preserves `CStarAlgebra.CPLe`. -/
theorem cpLe_smul {k : ℕ} {r : ℝ} (hr : 0 ≤ r) {φ ψ : WeakMatrixMap A k}
    (h : CPLe φ ψ) : CPLe (r • φ) (r • ψ) := by
  rw [cpLe_iff, ← smul_sub]
  exact smul_mem_cpCone hr h

/-- For `k > 0`, `CPLe φ ψ` holds if and only if the paired linear functionals satisfy
`matrixPairing k (ofWeakMatrixMap φ) a ≤ matrixPairing k (ofWeakMatrixMap ψ) a` on all positive
elements `0 ≤ a` of `CStarMatrix (Fin k) (Fin k) A`. -/
theorem cpLe_iff_matrixPairing_le {k : ℕ} (hk : 0 < k) {φ ψ : WeakMatrixMap A k} :
    CPLe φ ψ ↔ ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a →
      matrixPairing k (ofWeakMatrixMap φ) a ≤ matrixPairing k (ofWeakMatrixMap ψ) a := by
  rw [cpLe_iff]
  constructor
  · intro h a ha
    have hmem : matrixPairingHomeo hk (ψ - φ) ∈
        posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
      rw [← matrixPairingHomeo_image_cpCone hk]; exact ⟨ψ - φ, h, rfl⟩
    have hpos : 0 ≤ matrixPairingHomeo hk (ψ - φ) a :=
      (mem_posFunctionalCone_iff.mp hmem) a ha
    rw [matrixPairingHomeo_apply, map_sub, ← matrixPairingLinearEquiv_apply hk, map_sub,
      FunLike.coe_sub, Pi.sub_apply, matrixPairingLinearEquiv_apply,
      matrixPairingLinearEquiv_apply] at hpos
    exact sub_nonneg.mp hpos
  · intro h
    have hmem : matrixPairingHomeo hk (ψ - φ) ∈
        posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
      rw [mem_posFunctionalCone_iff]; intro a ha
      rw [matrixPairingHomeo_apply, map_sub, ← matrixPairingLinearEquiv_apply hk, map_sub,
        FunLike.coe_sub, Pi.sub_apply, matrixPairingLinearEquiv_apply,
        matrixPairingLinearEquiv_apply]
      exact sub_nonneg.mpr (h a ha)
    rw [← matrixPairingHomeo_image_cpCone hk] at hmem
    rcases hmem with ⟨η, hη, heq⟩
    have hsub : η = ψ - φ := (matrixPairingHomeo hk).injective heq
    rwa [← hsub]

/-- Absolute continuity `φ ≪ ψ` for matrix-valued completely positive maps: the minimal dilation
representation of `φ` is contained in the countably infinite inflation of the minimal dilation
representation of `ψ`. -/
def CPAbsCont {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) : Prop :=
  StarAlgHom.RepContained (minDilationRep hφ) ((minDilationRep hψ).inflation ℕ)

/-- Definitional unfolding of `CStarAlgebra.CPAbsCont`. -/
theorem cpAbsCont_def {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPAbsCont hφ hψ =
      StarAlgHom.RepContained (minDilationRep hφ) ((minDilationRep hψ).inflation ℕ) := by rfl

/-- Characterization of `CStarAlgebra.CPAbsCont`. -/
@[simp, grind =] theorem cpAbsCont_iff {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPAbsCont hφ hψ ↔
      StarAlgHom.RepContained (minDilationRep hφ) ((minDilationRep hψ).inflation ℕ) := Iff.rfl

/-- Reflexivity of `CStarAlgebra.CPAbsCont`. -/
theorem cpAbsCont_refl {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    CPAbsCont hφ hφ :=
  StarAlgHom.repContained_inflation_of_nonempty ℕ (minDilationRep hφ)

/-- Transitivity of `CStarAlgebra.CPAbsCont`. -/
theorem cpAbsCont_trans {k ℓ m : ℕ}
    {φ₁ : WeakMatrixMap A k} (h₁ : φ₁ ∈ cpCone A k)
    {φ₂ : WeakMatrixMap A ℓ} (h₂ : φ₂ ∈ cpCone A ℓ)
    {φ₃ : WeakMatrixMap A m} (h₃ : φ₃ ∈ cpCone A m)
    (h₁₂ : CPAbsCont h₁ h₂) (h₂₃ : CPAbsCont h₂ h₃) :
    CPAbsCont h₁ h₃ :=
  h₁₂.trans ((h₂₃.inflation ℕ).trans
    (StarAlgHom.inflation_inflation_nat_repContained (minDilationRep h₃)))

/-- Singularity `φ ⊥ ψ` for matrix-valued completely positive maps: the minimal dilation
representations of `φ` and `ψ` are disjoint. -/
def CPSingular {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) : Prop :=
  StarAlgHom.RepDisjoint (minDilationRep hφ) (minDilationRep hψ)

/-- Definitional unfolding of `CStarAlgebra.CPSingular`. -/
theorem cpSingular_def {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPSingular hφ hψ = StarAlgHom.RepDisjoint (minDilationRep hφ) (minDilationRep hψ) := by rfl

/-- Characterization of `CStarAlgebra.CPSingular`. -/
@[simp, grind =] theorem cpSingular_iff {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPSingular hφ hψ ↔ StarAlgHom.RepDisjoint (minDilationRep hφ) (minDilationRep hψ) := Iff.rfl

/-- Symmetry of `CStarAlgebra.CPSingular`. -/
theorem cpSingular_symm {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) (h : CPSingular hφ hψ) :
    CPSingular hψ hφ :=
  h.symm

end OrderRelations

/-! ### Section 3: Radon–Nikodym Theorem for Matrix-Valued Completely Positive Maps -/

section RadonNikodym

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma denseRange_apply_singleton {B : Type u} [CStarAlgebra B]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) (hcyc : ρ.IsCyclicSet {ξ}) :
    DenseRange (fun b : B ↦ ρ b ξ) := by
  rw [StarAlgHom.isCyclicSet_iff] at hcyc
  have hset : (Submodule.span ℂ (⋃ b : B, ρ b '' {ξ}) : Set K) =
      Set.range (fun b : B ↦ ρ b ξ) := by
    let f : B →ₗ[ℂ] K := ⟨⟨fun b ↦ ρ b ξ, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    change _ = (LinearMap.range f : Set K); apply le_antisymm
    · rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨b, z, hz, rfl⟩
      rcases Set.mem_singleton_iff.mp hz with rfl; exact ⟨b, rfl⟩
    · rintro y ⟨b, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨b, ξ, Set.mem_singleton ξ, rfl⟩)
  rwa [DenseRange, ← hset]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma matrixPairing_real_smul {k : ℕ} (hk : 0 < k) (r : ℝ) (φ : WeakMatrixMap A k)
    (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairing k (ofWeakMatrixMap (r • φ)) a =
      (r : ℂ) * matrixPairing k (ofWeakMatrixMap φ) a := by
  rw [ofWeakMatrixMap_real_smul, ← algebraMap_smul ℂ r (ofWeakMatrixMap φ),
    ← matrixPairingLinearEquiv_apply hk, map_smul, smul_apply, matrixPairingLinearEquiv_apply,
    Complex.coe_algebraMap, smul_eq_mul]

private lemma positiveLinearMap_norm_sq_le {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) (a b : B) :
    ‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  have hinner : ⟪ω.gnsStarAlgHom a ω.gnsVector, ω.gnsStarAlgHom b ω.gnsVector⟫_ℂ =
      ω (star a * b) := ω.inner_gnsStarAlgHom_gnsVector a b
  have hna : ((‖ω.gnsStarAlgHom a ω.gnsVector‖ ^ 2 : ℝ) : ℂ) = ω (star a * a) := by
    rw [← ω.inner_gnsStarAlgHom_gnsVector, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hnb : ((‖ω.gnsStarAlgHom b ω.gnsVector‖ ^ 2 : ℝ) : ℂ) = ω (star b * b) := by
    rw [← ω.inner_gnsStarAlgHom_gnsVector, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hna_re : ‖ω.gnsStarAlgHom a ω.gnsVector‖ ^ 2 = (ω (star a * a)).re :=
    congrArg Complex.re hna
  have hnb_re : ‖ω.gnsStarAlgHom b ω.gnsVector‖ ^ 2 = (ω (star b * b)).re :=
    congrArg Complex.re hnb
  rw [← hinner, ← hna_re, ← hnb_re, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private lemma cyclic_radon_nikodym_existsUnique {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) (hcyc : ρ.IsCyclicSet {ξ})
    (ω : B →ₚ[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ b : B, 0 ≤ b → ω b ≤ (c : ℂ) * ⟪ξ, ρ b ξ⟫_ℂ) :
    ∃! T : K →L[ℂ] K,
      T ∈ ρ.toNonUnitalStarAlgHom.commutant ∧
      0 ≤ T ∧
      T ^ 2 ≤ (c : ℂ) • 1 ∧
      ∀ b : B, ω b = ⟪T ξ, ρ b (T ξ)⟫_ℂ := by
  let evalB : B →ₗ[ℂ] K :=
    { toFun := fun b ↦ ρ b ξ
      map_add' := fun a b ↦ by rw [map_add, add_apply]
      map_smul' := fun z b ↦ by rw [map_smul, smul_apply, RingHom.id_apply] }
  have hdense : DenseRange evalB := denseRange_apply_singleton ρ ξ hcyc
  have hdom_sq : ∀ b : B, (ω (star b * b)).re ≤ c * ‖ρ b ξ‖ ^ 2 := by
    intro b
    have h0 := hdom (star b * b) (star_mul_self_nonneg b)
    have hre : (ω (star b * b)).re ≤ ((c : ℂ) * ⟪ξ, ρ (star b * b) ξ⟫_ℂ).re :=
      (Complex.le_def.mp h0).1
    have hinner : ⟪ξ, ρ (star b * b) ξ⟫_ℂ = ((‖ρ b ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
      change ⟪ξ, (ρ b).adjoint (ρ b ξ)⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  have hbound : ∀ a b : B, ‖ω (star a * b)‖ ≤ c * ‖ρ a ξ‖ * ‖ρ b ξ‖ := by
    intro a b
    have hcs := positiveLinearMap_norm_sq_le ω a b
    have hb0 : 0 ≤ (ω (star b * b)).re :=
      (Complex.le_def.mp (ω.map_nonneg (star_mul_self_nonneg b))).1
    have hprod : ‖ω (star a * b)‖ ^ 2 ≤ (c * ‖ρ a ξ‖ * ‖ρ b ξ‖) ^ 2 := by
      calc ‖ω (star a * b)‖ ^ 2
          ≤ (ω (star a * a)).re * (ω (star b * b)).re := hcs
        _ ≤ (c * ‖ρ a ξ‖ ^ 2) * (c * ‖ρ b ξ‖ ^ 2) :=
          mul_le_mul (hdom_sq a) (hdom_sq b) hb0 (mul_nonneg hc (sq_nonneg _))
        _ = (c * ‖ρ a ξ‖ * ‖ρ b ξ‖) ^ 2 := by ring
    nlinarith [norm_nonneg (ω (star a * b)),
      mul_nonneg (mul_nonneg hc (norm_nonneg (ρ a ξ))) (norm_nonneg (ρ b ξ))]
  let ℓB (a : B) : B →ₗ[ℂ] ℂ :=
    { toFun := fun b ↦ ω (star a * b)
      map_add' := fun b₁ b₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun z b ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  let ΛB_fun (a : B) : StrongDual ℂ K := (ℓB a).extendOfNorm evalB
  have hΛB_apply : ∀ a b : B, ΛB_fun a (ρ b ξ) = ω (star a * b) := fun a b ↦
    LinearMap.extendOfNorm_eq hdense ⟨c * ‖ρ a ξ‖, fun x ↦ hbound a x⟩ b
  have hΛB_norm : ∀ a : B, ‖ΛB_fun a‖ ≤ c * ‖evalB a‖ := fun a ↦
    LinearMap.opNorm_extendOfNorm_le hdense (mul_nonneg hc (norm_nonneg _)) (hbound a)
  let ΛB : B →ₛₗ[starRingEnd ℂ] StrongDual ℂ K :=
    { toFun := ΛB_fun
      map_add' := fun a₁ a₂ ↦ by
        apply ContinuousLinearMap.ext
        exact isClosed_property hdense (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by
          change ΛB_fun (a₁ + a₂) (ρ b ξ) = (ΛB_fun a₁ + ΛB_fun a₂) (ρ b ξ)
          rw [add_apply, hΛB_apply, hΛB_apply, hΛB_apply, star_add, add_mul, map_add]
      map_smul' := fun z a ↦ by
        apply ContinuousLinearMap.ext
        exact isClosed_property hdense (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by
          change ΛB_fun (z • a) (ρ b ξ) = (starRingEnd ℂ z • ΛB_fun a) (ρ b ξ)
          rw [smul_apply, hΛB_apply, hΛB_apply, star_smul, smul_mul_assoc, map_smul,
            smul_eq_mul, smul_eq_mul, starRingEnd_apply] }
  let Λ : K →SL[starRingEnd ℂ] StrongDual ℂ K := ΛB.extendOfNorm evalB
  have hΛ_apply : ∀ a b : B, Λ (ρ a ξ) (ρ b ξ) = ω (star a * b) := fun a b ↦ by
    have h1 : Λ (evalB a) = ΛB a := LinearMap.extendOfNorm_eq hdense ⟨c, hΛB_norm⟩ a
    change Λ (evalB a) (ρ b ξ) = _
    rw [h1]
    exact hΛB_apply a b
  have hΛ_norm : ∀ x : K, ‖Λ x‖ ≤ c * ‖x‖ :=
    LinearMap.norm_extendOfNorm_apply_le hdense c hΛB_norm
  let Slin : K →ₗ[ℂ] K :=
    { toFun := fun x ↦ (InnerProductSpace.toDual ℂ K).symm (Λ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun z x ↦ by
        rw [map_smulₛₗ, map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
  let S : K →L[ℂ] K := Slin.mkContinuous c fun x ↦ by
    change ‖(InnerProductSpace.toDual ℂ K).symm (Λ x)‖ ≤ c * ‖x‖
    rw [LinearIsometryEquiv.norm_map]
    exact hΛ_norm x
  have hS_inner : ∀ x y : K, ⟪S x, y⟫_ℂ = Λ x y := fun x y ↦ by
    change InnerProductSpace.toDual ℂ K ((InnerProductSpace.toDual ℂ K).symm (Λ x)) y = Λ x y
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hS_apply : ∀ a b : B, ⟪S (ρ a ξ), ρ b ξ⟫_ℂ = ω (star a * b) := fun a b ↦ by
    rw [hS_inner, hΛ_apply]
  have hS_symm : (S : K →ₗ[ℂ] K).IsSymmetric := by
    intro x y
    change ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ
    refine isClosed_property hdense (p := fun x ↦ ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a ↦ ?_) x
    refine isClosed_property hdense
      (p := fun y ↦ ⟪S (evalB a), y⟫_ℂ = ⟪evalB a, S y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun b ↦ ?_) y
    change ⟪S (ρ a ξ), ρ b ξ⟫_ℂ = ⟪ρ a ξ, S (ρ b ξ)⟫_ℂ
    rw [hS_apply, ← inner_conj_symm, hS_apply, ← ω.inner_gnsStarAlgHom_gnsVector a b,
      ← ω.inner_gnsStarAlgHom_gnsVector b a, inner_conj_symm]
  have hS_nonneg : 0 ≤ S := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨hS_symm, fun x ↦ ?_⟩
    have hd : ∀ b : B, 0 ≤ ⟪S (ρ b ξ), ρ b ξ⟫_ℂ := fun b ↦ by
      rw [hS_apply]; exact ω.map_nonneg (star_mul_self_nonneg b)
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · exact isClosed_property hdense
        (p := fun x ↦ Complex.re 0 ≤ (⟪S x, x⟫_ℂ).re)
        (isClosed_le continuous_const (by fun_prop))
        (fun b ↦ (Complex.le_def.mp (hd b)).1) x
    · exact isClosed_property hdense
        (p := fun x ↦ Complex.im 0 = (⟪S x, x⟫_ℂ).im)
        (isClosed_eq continuous_const (by fun_prop))
        (fun b ↦ (Complex.le_def.mp (hd b)).2) x
  have hS_le : S ≤ (c : ℂ) • 1 := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hsym_sub : (((c : ℂ) • (1 : K →L[ℂ] K)) - S : K →ₗ[ℂ] K).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        ((IsSelfAdjoint.smul (Complex.conj_ofReal c) (IsSelfAdjoint.one (K →L[ℂ] K))).sub
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hS_symm))
    refine ⟨hsym_sub, fun x ↦ ?_⟩
    have hd : ∀ b : B, 0 ≤ ⟪(((c : ℂ) • (1 : K →L[ℂ] K)) - S) (ρ b ξ), ρ b ξ⟫_ℂ := fun b ↦ by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, hS_apply, sub_nonneg]
      have h1 := hdom (star b * b) (star_mul_self_nonneg b)
      have h2 : ⟪ξ, ρ (star b * b) ξ⟫_ℂ = ⟪ρ b ξ, ρ b ξ⟫_ℂ := by
        rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
        change ⟪ξ, (ρ b).adjoint (ρ b ξ)⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right]
      rwa [h2] at h1
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · exact isClosed_property hdense
        (p := fun x ↦ Complex.re 0 ≤ (⟪(((c : ℂ) • (1 : K →L[ℂ] K)) - S) x, x⟫_ℂ).re)
        (isClosed_le continuous_const (by fun_prop))
        (fun b ↦ (Complex.le_def.mp (hd b)).1) x
    · exact isClosed_property hdense
        (p := fun x ↦ Complex.im 0 = (⟪(((c : ℂ) • (1 : K →L[ℂ] K)) - S) x, x⟫_ℂ).im)
        (isClosed_eq continuous_const (by fun_prop))
        (fun b ↦ (Complex.le_def.mp (hd b)).2) x
  have hS_comm : S ∈ ρ.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro d
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    refine isClosed_property hdense
      (p := fun x ↦ ⟪(S * ρ d) x, y⟫_ℂ = ⟪(ρ d * S) x, y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a ↦ ?_) x
    refine isClosed_property hdense
      (p := fun y ↦ ⟪(S * ρ d) (evalB a), y⟫_ℂ = ⟪(ρ d * S) (evalB a), y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun b ↦ ?_) y
    change ⟪S (ρ d (ρ a ξ)), ρ b ξ⟫_ℂ = ⟪ρ d (S (ρ a ξ)), ρ b ξ⟫_ℂ
    have h1 : ρ d (ρ a ξ) = ρ (d * a) ξ := by rw [map_mul]; rfl
    have h2 : ⟪ρ d (S (ρ a ξ)), ρ b ξ⟫_ℂ = ⟪S (ρ a ξ), ρ (star d * b) ξ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, map_mul]; rfl
    rw [h1, h2, hS_apply, hS_apply, star_mul, mul_assoc]
  let T : K →L[ℂ] K := CFC.sqrt S
  have hT_nonneg : 0 ≤ T := CFC.sqrt_nonneg S
  have hT_sq : T ^ 2 = S := CFC.sq_sqrt S
  have hT_comm : T ∈ ρ.toNonUnitalStarAlgHom.commutant :=
    StarAlgHom.cfc_sqrt_mem_commutant hS_comm
  have hT_adj : T.adjoint = T := (IsSelfAdjoint.of_nonneg hT_nonneg).adjoint_eq
  have hT_rep : ∀ b : B, ω b = ⟪T ξ, ρ b (T ξ)⟫_ℂ := by
    intro b
    have h1 : ⟪S (ρ 1 ξ), ρ b ξ⟫_ℂ = ω (star 1 * b) := hS_apply 1 b
    rw [map_one, one_apply_eq_self, star_one, one_mul] at h1
    rw [← h1, ← hT_sq, sq]
    change ⟪T (T ξ), ρ b ξ⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, hT_adj]
    have hcomm_b : T (ρ b ξ) = ρ b (T ξ) :=
      DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hT_comm) b) ξ
    rw [hcomm_b]
  refine ⟨T, ⟨hT_comm, hT_nonneg, hT_sq.symm ▸ hS_le, hT_rep⟩, ?_⟩
  rintro T' ⟨hT'comm, hT'nonneg, _, hT'rep⟩
  have hT'adj : T'.adjoint = T' := (IsSelfAdjoint.of_nonneg hT'nonneg).adjoint_eq
  have hsq_eq : T' ^ 2 = S := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    refine isClosed_property hdense
      (p := fun x ↦ ⟪(T' ^ 2) x, y⟫_ℂ = ⟪S x, y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a ↦ ?_) x
    refine isClosed_property hdense
      (p := fun y ↦ ⟪(T' ^ 2) (evalB a), y⟫_ℂ = ⟪S (evalB a), y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun b ↦ ?_) y
    change ⟪(T' ^ 2) (ρ a ξ), ρ b ξ⟫_ℂ = ⟪S (ρ a ξ), ρ b ξ⟫_ℂ
    rw [hS_apply, hT'rep (star a * b)]
    have hcomm_a : T' (ρ a ξ) = ρ a (T' ξ) :=
      DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hT'comm) a) ξ
    have hcomm_b : T' (ρ b ξ) = ρ b (T' ξ) :=
      DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hT'comm) b) ξ
    calc ⟪(T' ^ 2) (ρ a ξ), ρ b ξ⟫_ℂ
        = ⟪T'.adjoint (T' (ρ a ξ)), ρ b ξ⟫_ℂ := by rw [hT'adj, sq]; rfl
      _ = ⟪T' (ρ a ξ), T' (ρ b ξ)⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪ρ a (T' ξ), ρ b (T' ξ)⟫_ℂ := by rw [hcomm_a, hcomm_b]
      _ = ⟪(ρ (star a)).adjoint (T' ξ), ρ b (T' ξ)⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
      _ = ⟪T' ξ, ρ (star a) (ρ b (T' ξ))⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪T' ξ, ρ (star a * b) (T' ξ)⟫_ℂ := by rw [map_mul]; rfl
  rw [← CFC.sqrt_sq T', hsq_eq]

/-- Arveson's Radon–Nikodym theorem for matrix-valued completely positive maps (`k > 0`):
given a representation `π`, cyclic `k`-tuple `v`, and completely positive map `φ ∈ cpCone A k`,
`CPLe φ (c • repType π v)` holds (for `0 < c`) if and only if
`φ = repType π (StarAlgHom.finDiagOp k T v)` for a positive operator `T ∈ π(A)'` satisfying
`T ^ 2 ≤ (c : ℂ) • 1`. -/
theorem cpLe_smul_iff_exists_commutant_sq {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcyc : π.IsCyclicSet (Set.range v.ofLp)) {c : ℝ} (hc : 0 < c)
    (φ : WeakMatrixMap A k) (hφ : φ ∈ cpCone A k) :
    CPLe φ (c • repType π v) ↔
      ∃ T : H →L[ℂ] H,
        T ∈ π.toNonUnitalStarAlgHom.commutant ∧
        0 ≤ T ∧
        T ^ 2 ≤ (c : ℂ) • 1 ∧
        repType π (StarAlgHom.finDiagOp k T v) = φ := by
  let w : PiLp 2 (fun _ : Fin k ↦ H) := ((Real.sqrt k : ℂ)⁻¹) • v
  have hdil := dilation_matrix_dilation hk π v hcyc
  constructor
  · intro hle
    let ω := pairingPosLinearMap hk hφ
    have hdom : ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a →
        ω a ≤ (c : ℂ) * ⟪w, π.matrixRep k a w⟫_ℂ := by
      intro a ha
      have hp := (cpLe_iff_matrixPairing_le hk).mp hle a ha
      rw [matrixPairing_real_smul hk, hdil.2.1 a] at hp
      rw [pairingPosLinearMap_apply]
      exact hp
    obtain ⟨Tmat, ⟨hTmat_comm, hTmat_pos, hTmat_sq, hTmat_rep⟩, _⟩ :=
      cyclic_radon_nikodym_existsUnique (π.matrixRep k) w hdil.1 ω hc.le hdom
    obtain ⟨T, ⟨hT_comm, hT_eq⟩, _⟩ :=
      StarAlgHom.existsUnique_mem_commutant_eq_finDiagOp hk hTmat_comm
    have hT_pos : 0 ≤ T := (StarAlgHom.finDiagOp_nonneg_iff hk).mp (hT_eq.symm ▸ hTmat_pos)
    have hT_sq : T ^ 2 ≤ (c : ℂ) • 1 := by
      rw [← StarAlgHom.finDiagOp_le_iff hk, sq, StarAlgHom.finDiagOp_mul, ← sq,
        StarAlgHom.finDiagOp_smul, StarAlgHom.finDiagOp_one, ← hT_eq]
      exact hTmat_sq
    have hrep : repType π (StarAlgHom.finDiagOp k T v) = φ := by
      apply (matrixPairingHomeo hk).injective
      rw [← WeakDual.toStrongDual_inj]
      ext a
      change matrixPairingHomeo hk (repType π (StarAlgHom.finDiagOp k T v)) a =
        matrixPairingHomeo hk φ a
      rw [matrixPairingHomeo_apply, matrixPairingHomeo_apply,
        matrixPairing_repType_eq_inner_scaled]
      have hwT : ((Real.sqrt k : ℂ)⁻¹) • (StarAlgHom.finDiagOp k T v) = Tmat w := by
        rw [hT_eq, map_smul]
      rw [hwT, ← hTmat_rep a]
      exact pairingPosLinearMap_apply hk hφ a
    exact ⟨T, hT_comm, hT_pos, hT_sq, hrep⟩
  · rintro ⟨T, hT_comm, hT_pos, hT_sq, rfl⟩
    rw [cpLe_iff_matrixPairing_le hk]; intro a ha
    let Tmat := StarAlgHom.finDiagOp k T
    have hTmat_comm : Tmat ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant :=
      (StarAlgHom.mem_commutant_matrixRep_iff hk).mpr ⟨T, hT_comm, rfl⟩
    have hTmat_pos : 0 ≤ Tmat := (StarAlgHom.finDiagOp_nonneg_iff hk).mpr hT_pos
    have hTmat_adj : Tmat.adjoint = Tmat := (IsSelfAdjoint.of_nonneg hTmat_pos).adjoint_eq
    have hTmat_sq : Tmat ^ 2 ≤ (c : ℂ) • 1 := by
      have h := (StarAlgHom.finDiagOp_le_iff hk).mpr hT_sq
      rwa [sq, StarAlgHom.finDiagOp_mul, ← sq, StarAlgHom.finDiagOp_smul,
        StarAlgHom.finDiagOp_one] at h
    rw [matrixPairing_repType_eq_inner_scaled, matrixPairing_real_smul hk, hdil.2.1 a]
    have hwT : ((Real.sqrt k : ℂ)⁻¹) • (StarAlgHom.finDiagOp k T v) = Tmat w := by
      rw [map_smul]
    rw [hwT]
    have ha_mem := StarOrderedRing.nonneg_iff.mp ha
    clear ha
    induction ha_mem using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩
      have hcomm_b : Tmat (π.matrixRep k b w) = π.matrixRep k b (Tmat w) :=
        DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hTmat_comm) b) w
      have hinner_eq : ⟪Tmat w, π.matrixRep k (star b * b) (Tmat w)⟫_ℂ =
          ⟪(Tmat ^ 2) (π.matrixRep k b w), π.matrixRep k b w⟫_ℂ := by
        calc ⟪Tmat w, π.matrixRep k (star b * b) (Tmat w)⟫_ℂ
            = ⟪Tmat w, π.matrixRep k (star b) (π.matrixRep k b (Tmat w))⟫_ℂ := by
              rw [map_mul]; rfl
          _ = ⟪(π.matrixRep k (star b)).adjoint (Tmat w), π.matrixRep k b (Tmat w)⟫_ℂ := by
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪π.matrixRep k b (Tmat w), π.matrixRep k b (Tmat w)⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
          _ = ⟪Tmat (π.matrixRep k b w), Tmat (π.matrixRep k b w)⟫_ℂ := by rw [← hcomm_b]
          _ = ⟪Tmat.adjoint (Tmat (π.matrixRep k b w)), π.matrixRep k b w⟫_ℂ := by
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪(Tmat ^ 2) (π.matrixRep k b w), π.matrixRep k b w⟫_ℂ := by
              rw [hTmat_adj, sq]; rfl
      rw [hinner_eq]
      let z := π.matrixRep k b w
      have hpos_diff := ((ContinuousLinearMap.isPositive_iff _).mp
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hTmat_sq))).2 z
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, sub_nonneg] at hpos_diff
      have hz_norm : ⟪z, z⟫_ℂ = ⟪w, π.matrixRep k (star b * b) w⟫_ℂ := by
        dsimp only [z]
        rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
        change ⟪π.matrixRep k b w, π.matrixRep k b w⟫_ℂ =
          ⟪w, (π.matrixRep k b).adjoint (π.matrixRep k b w)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
      rwa [hz_norm] at hpos_diff
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_apply, inner_add_right, add_apply, inner_add_right, mul_add]
      exact add_le_add hx hy

/-- Equivalent operator-norm formulation of Arveson's Radon–Nikodym theorem for
`φ ∈ cpCone A k` using the bound `T ≤ (Real.sqrt c : ℂ) • 1`. -/
theorem cpLe_smul_iff_exists_commutant_le_sqrt {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcyc : π.IsCyclicSet (Set.range v.ofLp)) {c : ℝ} (hc : 0 < c)
    (φ : WeakMatrixMap A k) (hφ : φ ∈ cpCone A k) :
    CPLe φ (c • repType π v) ↔
      ∃ T : H →L[ℂ] H,
        T ∈ π.toNonUnitalStarAlgHom.commutant ∧
        0 ≤ T ∧
        T ≤ (Real.sqrt c : ℂ) • 1 ∧
        repType π (StarAlgHom.finDiagOp k T v) = φ := by
  rw [cpLe_smul_iff_exists_commutant_sq hk π v hcyc hc φ hφ]
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ and_congr_right fun hT_pos ↦
    and_congr_left fun _ ↦ ?_
  have hsc_sa : IsSelfAdjoint ((Real.sqrt c : ℂ) • (1 : H →L[ℂ] H)) :=
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one (H →L[ℂ] H))
  have hsc_pos : (0 : H →L[ℂ] H) ≤ (Real.sqrt c : ℂ) • 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsc_sa, fun x ↦ ?_⟩
    rw [smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    have hcast : (Real.sqrt c : ℂ) * (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2 =
        ((Real.sqrt c * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg c) (sq_nonneg _))
  have hsc_sq : ((Real.sqrt c : ℂ) • (1 : H →L[ℂ] H)) ^ 2 = (c : ℂ) • 1 := by
    rw [sq, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hc.le
  constructor
  · intro hsq
    have hmono := CFC.sqrt_le_sqrt _ _ hsq
    rw [CFC.sqrt_sq T, (CFC.sqrt_eq_iff _ _
      (hsc_sq ▸ hsc_sa.sq_nonneg) hsc_pos).mpr hsc_sq] at hmono
    exact hmono
  · intro hle
    let S : H →L[ℂ] H := (Real.sqrt c : ℂ) • 1
    have hcomm : Commute T S := (Commute.one_right T).smul_right _
    have hdiff_pos : (0 : H →L[ℂ] H) ≤ S ^ 2 - T ^ 2 := by
      have hfac : S ^ 2 - T ^ 2 = (S - T) * (S + T) := by
        rw [sq, sq]
        calc S * S - T * T = S * S - T * S + (T * S - T * T) := by abel
          _ = (S - T) * S + T * (S - T) := by rw [sub_mul, mul_sub]
          _ = (S - T) * S + (S - T) * T := by
              congr 1; exact (hcomm.sub_right (Commute.refl T)).eq
          _ = (S - T) * (S + T) := by rw [mul_add]
      have h1 : 0 ≤ S - T := sub_nonneg.mpr hle
      have h2 : 0 ≤ S + T := add_nonneg hsc_pos hT_pos
      have hcomm12 : Commute (S - T) (S + T) :=
        (Commute.refl S).sub_left hcomm |>.add_right (hcomm.symm.sub_left (Commute.refl T))
      rw [hfac]
      exact hcomm12.mul_nonneg h1 h2
    have hsq_le : T ^ 2 ≤ S ^ 2 := sub_nonneg.mp hdiff_pos
    exact hsq_le.trans_eq hsc_sq

/-- Pairing formulation of domination `CPLe φ (c • repType π v)` (`k > 0`) with the exact
`(k : ℂ)⁻¹` normalization factor. -/
theorem cpLe_smul_iff_matrixPairing_le_inner {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (c : ℝ) (φ : WeakMatrixMap A k) :
    CPLe φ (c • repType π v) ↔
      ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a →
        matrixPairing k (ofWeakMatrixMap φ) a ≤
          (c : ℂ) * ((k : ℂ)⁻¹) * ⟪v, π.matrixRep k a v⟫_ℂ := by
  rw [cpLe_iff_matrixPairing_le hk]
  refine forall₂_congr fun a _ ↦ ?_
  rw [matrixPairing_real_smul hk, matrixPairing_repType, mul_assoc]

/-- Uniqueness of the positive Radon–Nikodym derivative `T ∈ π(A)'` for a cyclic tuple `v`
(`k > 0`). -/
theorem cpRadonNikodym_unique {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcyc : π.IsCyclicSet (Set.range v.ofLp))
    {T₁ T₂ : H →L[ℂ] H}
    (hT₁comm : T₁ ∈ π.toNonUnitalStarAlgHom.commutant) (hT₁pos : 0 ≤ T₁)
    (hT₂comm : T₂ ∈ π.toNonUnitalStarAlgHom.commutant) (hT₂pos : 0 ≤ T₂)
    (heq : repType π (StarAlgHom.finDiagOp k T₁ v) =
      repType π (StarAlgHom.finDiagOp k T₂ v)) :
    T₁ = T₂ := by
  let w : PiLp 2 (fun _ : Fin k ↦ H) := ((Real.sqrt k : ℂ)⁻¹) • v
  have hdil := dilation_matrix_dilation hk π v hcyc
  let φ := repType π (StarAlgHom.finDiagOp k T₁ v)
  let ω := pairingPosLinearMap hk (repType_mem_cpCone π (StarAlgHom.finDiagOp k T₁ v))
  let c : ℝ := ‖T₁‖ ^ 2 + 1
  have hc : 0 ≤ c := by positivity
  have hle1 : CPLe φ (c • repType π v) := by
    rw [cpLe_smul_iff_exists_commutant_sq hk π v hcyc (by positivity) φ
      (repType_mem_cpCone π (StarAlgHom.finDiagOp k T₁ v))]
    refine ⟨T₁, hT₁comm, hT₁pos, ?_, rfl⟩
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      ((IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one (H →L[ℂ] H))).sub
        ((IsSelfAdjoint.of_nonneg hT₁pos).pow 2)), fun x ↦ ?_⟩
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, sub_nonneg]
    have hsym : ((T₁ ^ 2 : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        ((IsSelfAdjoint.of_nonneg hT₁pos).pow 2)
    have hnorm : Complex.re ⟪(T₁ ^ 2) x, x⟫_ℂ ≤ c * ‖x‖ ^ 2 := by
      have hsq_norm : ‖T₁ ^ 2‖ ≤ ‖T₁‖ ^ 2 := by
        rw [sq, sq]; exact ContinuousLinearMap.opNorm_comp_le T₁ T₁
      calc Complex.re ⟪(T₁ ^ 2) x, x⟫_ℂ ≤ ‖⟪(T₁ ^ 2) x, x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(T₁ ^ 2) x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖T₁ ^ 2‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((T₁ ^ 2).le_opNorm x) (norm_nonneg x)
        _ ≤ (‖T₁‖ ^ 2 * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq_norm (norm_nonneg x)) (norm_nonneg x)
        _ ≤ c * ‖x‖ ^ 2 := by dsimp only [c]; nlinarith [sq_nonneg ‖x‖]
    have him : Complex.im ⟪(T₁ ^ 2) x, x⟫_ℂ = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hsym x x).symm)
    rw [Complex.le_def, inner_self_eq_norm_sq_to_K]
    have hcast : (c : ℂ) * (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2 = ((c * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hnorm, him⟩
  have hdom : ∀ a : CStarMatrix (Fin k) (Fin k) A, 0 ≤ a →
      ω a ≤ (c : ℂ) * ⟪w, π.matrixRep k a w⟫_ℂ := by
    intro a ha
    have hp := (cpLe_iff_matrixPairing_le hk).mp hle1 a ha
    rw [matrixPairing_real_smul hk, hdil.2.1 a] at hp
    rw [pairingPosLinearMap_apply]
    exact hp
  obtain ⟨_, _, huniq⟩ := cyclic_radon_nikodym_existsUnique (π.matrixRep k) w hdil.1 ω hc hdom
  have hprop : ∀ T : H →L[ℂ] H, T ∈ π.toNonUnitalStarAlgHom.commutant → 0 ≤ T →
      repType π (StarAlgHom.finDiagOp k T v) = φ →
      StarAlgHom.finDiagOp k T ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant ∧
        0 ≤ StarAlgHom.finDiagOp k T ∧
        (StarAlgHom.finDiagOp k T) ^ 2 ≤ (c : ℂ) • 1 ∧
        ∀ a : CStarMatrix (Fin k) (Fin k) A,
          ω a = ⟪StarAlgHom.finDiagOp k T w, π.matrixRep k a (StarAlgHom.finDiagOp k T w)⟫_ℂ := by
    intro T hTc hTp hr
    have hrep_a : ∀ a : CStarMatrix (Fin k) (Fin k) A,
        ω a = ⟪StarAlgHom.finDiagOp k T w, π.matrixRep k a (StarAlgHom.finDiagOp k T w)⟫_ℂ := by
      intro a
      rw [pairingPosLinearMap_apply]
      change matrixPairing k (ofWeakMatrixMap φ) a = _
      rw [← hr, matrixPairing_repType_eq_inner_scaled]
      have hwT : ((Real.sqrt k : ℂ)⁻¹) • (StarAlgHom.finDiagOp k T v) =
          StarAlgHom.finDiagOp k T w := by rw [map_smul]
      rw [hwT]
    have hcomm_mat : StarAlgHom.finDiagOp k T ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant :=
      (StarAlgHom.mem_commutant_matrixRep_iff hk).mpr ⟨T, hTc, rfl⟩
    have hpos_mat : 0 ≤ StarAlgHom.finDiagOp k T := (StarAlgHom.finDiagOp_nonneg_iff hk).mpr hTp
    have hadj_mat : (StarAlgHom.finDiagOp k T).adjoint = StarAlgHom.finDiagOp k T :=
      (IsSelfAdjoint.of_nonneg hpos_mat).adjoint_eq
    have hsq_mat : (StarAlgHom.finDiagOp k T) ^ 2 ≤ (c : ℂ) • 1 := by
      rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
        ContinuousLinearMap.isPositive_iff]
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        ((IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one _)).sub
          ((IsSelfAdjoint.of_nonneg hpos_mat).pow 2)), fun x ↦ ?_⟩
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, sub_nonneg]
      have hdense_w := denseRange_apply_singleton (π.matrixRep k) w hdil.1
      have hd : ∀ a : CStarMatrix (Fin k) (Fin k) A,
          ⟪((StarAlgHom.finDiagOp k T) ^ 2) (π.matrixRep k a w), π.matrixRep k a w⟫_ℂ ≤
            (c : ℂ) * ⟪π.matrixRep k a w, π.matrixRep k a w⟫_ℂ := by
        intro a
        have h1 := hdom (star a * a) (star_mul_self_nonneg a)
        rw [hrep_a (star a * a)] at h1
        have hcomm_a' : StarAlgHom.finDiagOp k T (π.matrixRep k a w) =
            π.matrixRep k a (StarAlgHom.finDiagOp k T w) :=
          DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hcomm_mat) a) w
        have hlhs : ⟪StarAlgHom.finDiagOp k T w,
            π.matrixRep k (star a * a) (StarAlgHom.finDiagOp k T w)⟫_ℂ =
            ⟪((StarAlgHom.finDiagOp k T) ^ 2) (π.matrixRep k a w), π.matrixRep k a w⟫_ℂ := by
          calc ⟪StarAlgHom.finDiagOp k T w,
                π.matrixRep k (star a * a) (StarAlgHom.finDiagOp k T w)⟫_ℂ
              = ⟪StarAlgHom.finDiagOp k T w,
                  π.matrixRep k (star a) (π.matrixRep k a (StarAlgHom.finDiagOp k T w))⟫_ℂ := by
                rw [map_mul]; rfl
            _ = ⟪(π.matrixRep k (star a)).adjoint (StarAlgHom.finDiagOp k T w),
                  π.matrixRep k a (StarAlgHom.finDiagOp k T w)⟫_ℂ := by
                rw [ContinuousLinearMap.adjoint_inner_left]
            _ = ⟪π.matrixRep k a (StarAlgHom.finDiagOp k T w),
                  π.matrixRep k a (StarAlgHom.finDiagOp k T w)⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
            _ = ⟪StarAlgHom.finDiagOp k T (π.matrixRep k a w),
                  StarAlgHom.finDiagOp k T (π.matrixRep k a w)⟫_ℂ := by
                rw [hcomm_a']
            _ = ⟪(StarAlgHom.finDiagOp k T).adjoint
                  (StarAlgHom.finDiagOp k T (π.matrixRep k a w)),
                  π.matrixRep k a w⟫_ℂ := by
                rw [ContinuousLinearMap.adjoint_inner_left]
            _ = ⟪((StarAlgHom.finDiagOp k T) ^ 2) (π.matrixRep k a w),
                  π.matrixRep k a w⟫_ℂ := by
                rw [hadj_mat, sq]; rfl
        have hrhs : ⟪w, π.matrixRep k (star a * a) w⟫_ℂ =
            ⟪π.matrixRep k a w, π.matrixRep k a w⟫_ℂ := by
          rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
          change ⟪w, (π.matrixRep k a).adjoint (π.matrixRep k a w)⟫_ℂ = _
          rw [ContinuousLinearMap.adjoint_inner_right]
        rwa [hlhs, hrhs] at h1
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · exact isClosed_property hdense_w
          (p := fun x ↦ (⟪((StarAlgHom.finDiagOp k T) ^ 2) x, x⟫_ℂ).re ≤
            ((c : ℂ) * ⟪x, x⟫_ℂ).re)
          (isClosed_le (by fun_prop) (by fun_prop))
          (fun a ↦ (Complex.le_def.mp (hd a)).1) x
      · exact isClosed_property hdense_w
          (p := fun x ↦ (⟪((StarAlgHom.finDiagOp k T) ^ 2) x, x⟫_ℂ).im =
            ((c : ℂ) * ⟪x, x⟫_ℂ).im)
          (isClosed_eq (by fun_prop) (by fun_prop))
          (fun a ↦ (Complex.le_def.mp (hd a)).2) x
    exact ⟨hcomm_mat, hpos_mat, hsq_mat, hrep_a⟩
  have hmat_eq : StarAlgHom.finDiagOp k T₁ = StarAlgHom.finDiagOp k T₂ :=
    (huniq _ (hprop T₁ hT₁comm hT₁pos rfl)).trans
      (huniq _ (hprop T₂ hT₂comm hT₂pos heq.symm)).symm
  exact StarAlgHom.finDiagOp_injective hk hmat_eq

/-- If `CPLe φ (c • ψ)` with `0 < c` and `k > 0`, then `minDilationRep hφ` is unitarily
contained in `minDilationRep hψ`. -/
theorem repContained_of_cpLe_smul {k : ℕ} (hk : 0 < k)
    {φ ψ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (hψ : ψ ∈ cpCone A k)
    {c : ℝ} (hc : 0 < c) (hle : CPLe φ (c • ψ)) :
    StarAlgHom.RepContained (minDilationRep hφ) (minDilationRep hψ) := by
  have hle' : CPLe φ (c • repType (minDilationRep hψ) (minDilationTuple hψ)) := by
    rwa [repType_minDilation hψ]
  obtain ⟨T, _, _, _, hrep⟩ := (cpLe_smul_iff_exists_commutant_sq hk
    (minDilationRep hψ) (minDilationTuple hψ) (isCyclicSet_minDilation hψ) hc φ hφ).mp hle'
  exact repContained_of_repType_eq hφ (minDilationRep hψ)
    (StarAlgHom.finDiagOp k T (minDilationTuple hψ)) hrep

/-- If `CPLe φ (c • ψ)` with `0 < c` and `k > 0`, then `CPAbsCont hφ hψ`. -/
theorem cpAbsCont_of_cpLe_smul {k : ℕ} (hk : 0 < k)
    {φ ψ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (hψ : ψ ∈ cpCone A k)
    {c : ℝ} (hc : 0 < c) (hle : CPLe φ (c • ψ)) :
    CPAbsCont hφ hψ :=
  (repContained_of_cpLe_smul hk hφ hψ hc hle).trans
    (StarAlgHom.repContained_inflation_of_nonempty ℕ (minDilationRep hψ))

private noncomputable def scalarMulStarAlgHom : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun z := z • (1 : ℂ →L[ℂ] ℂ)
  map_one' := one_smul ℂ _
  map_mul' z w := by ext; simp [mul_comm]
  map_zero' := zero_smul ℂ _
  map_add' z w := add_smul z w (1 : ℂ →L[ℂ] ℂ)
  commutes' _ := rfl
  map_star' z := by simp [star_smul]

/-- Sharpness witness for the quadratic bound `T ^ 2 ≤ c • 1` in
`cpLe_smul_iff_exists_commutant_sq`: on `A = ℂ`, `k = 1`, `c = 4`, replacing `T ^ 2 ≤ c • 1` by the
linear operator bound `T ≤ c • 1` fails in the converse direction (`T = 4 • 1` satisfies `0 ≤ T`
and `T ≤ 4 • 1` but produces `φ = 16 • ψ`, which does not satisfy `CPLe φ (4 • ψ)`). -/
theorem cpRadonNikodym_linear_bound_fails :
    ∃ (π : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)) (v : PiLp 2 (fun _ : Fin 1 ↦ ℂ)) (T : ℂ →L[ℂ] ℂ),
      π.IsCyclicSet (Set.range v.ofLp) ∧
      T ∈ π.toNonUnitalStarAlgHom.commutant ∧
      0 ≤ T ∧
      T ≤ (4 : ℂ) • 1 ∧
      ¬ CPLe (repType π (StarAlgHom.finDiagOp 1 T v)) ((4 : ℝ) • repType π v) := by
  let π := scalarMulStarAlgHom
  let v : PiLp 2 (fun _ : Fin 1 ↦ ℂ) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  let T : ℂ →L[ℂ] ℂ := (4 : ℂ) • 1
  have hcyc : π.IsCyclicSet (Set.range v.ofLp) := by
    rw [StarAlgHom.isCyclicSet_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    exact subset_closure (Submodule.subset_span (Set.mem_iUnion.mpr ⟨z, 1, ⟨0, rfl⟩, by
      simp [π, scalarMulStarAlgHom]⟩))
  have hT_comm : T ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
    ext; simp [T, π, scalarMulStarAlgHom]; ring
  have hT_pos : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (IsSelfAdjoint.smul (Complex.conj_ofReal 4) (IsSelfAdjoint.one (ℂ →L[ℂ] ℂ))),
      fun x ↦ ?_⟩
    simp only [T, smul_apply, one_apply_eq_self, inner_smul_left, map_ofNat,
      inner_self_eq_norm_sq_to_K]
    have hcast : (4 : ℂ) * (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2 = ((4 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    exact Complex.zero_le_real.mpr (mul_nonneg (by norm_num) (sq_nonneg _))
  have hT_le : T ≤ (4 : ℂ) • 1 := le_rfl
  refine ⟨π, v, T, hcyc, hT_comm, hT_pos, hT_le, fun hle ↦ ?_⟩
  have hpair := (cpLe_iff_matrixPairing_le Nat.zero_lt_one).mp hle
    (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) zero_le_one
  rw [matrixPairing_repType, matrixPairing_real_smul Nat.zero_lt_one,
    matrixPairing_repType] at hpair
  have hv1 : ⟪v, π.matrixRep 1 1 v⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self, PiLp.inner_apply]
    simp [v]
  have hTv : ⟪StarAlgHom.finDiagOp 1 T v,
      π.matrixRep 1 1 (StarAlgHom.finDiagOp 1 T v)⟫_ℂ = 16 := by
    rw [map_one, one_apply_eq_self, PiLp.inner_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, StarAlgHom.finDiagOp_apply]
    simp [v, T]
    norm_num
  rw [hTv, hv1] at hpair
  simp only [Nat.cast_one, inv_one, one_mul, mul_one] at hpair
  have hre := (Complex.le_def.mp hpair).1
  norm_num at hre

/-- Sharpness witness for the `(k : ℂ)⁻¹` factor in `matrixPairing`: on `A = ℂ`, `k = 2`,
`c = 1`, `CPLe φ (1 • φ)` holds while the unscaled inner product `⟪v, π.matrixRep 2 1 v⟫_ℂ = 2`
exceeds `1 * matrixPairing 2 (ofWeakMatrixMap φ) 1 = 1`. -/
theorem cpRadonNikodym_unscaled_pairing_fails :
    ∃ (π : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)) (v : PiLp 2 (fun _ : Fin 2 ↦ ℂ)),
      π.IsCyclicSet (Set.range v.ofLp) ∧
      CPLe (repType π v) ((1 : ℝ) • repType π v) ∧
      ¬ (⟪v, π.matrixRep 2 1 v⟫_ℂ ≤
        (1 : ℂ) * matrixPairing 2 (ofWeakMatrixMap (repType π v)) 1) := by
  let π := scalarMulStarAlgHom
  let v : PiLp 2 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
  have hcyc : π.IsCyclicSet (Set.range v.ofLp) := by
    rw [StarAlgHom.isCyclicSet_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    exact subset_closure (Submodule.subset_span (Set.mem_iUnion.mpr ⟨z, 1, ⟨0, rfl⟩, by
      simp [π, scalarMulStarAlgHom]⟩))
  refine ⟨π, v, hcyc, by rw [one_smul]; exact cpLe_refl _, fun hle ↦ ?_⟩
  rw [matrixPairing_repType] at hle
  have hv2 : ⟪v, π.matrixRep 2 1 v⟫_ℂ = 2 := by
    rw [map_one, one_apply_eq_self, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v]
    norm_num
  rw [hv2] at hle
  have hre := (Complex.le_def.mp hle).1
  norm_num at hre

end RadonNikodym

end CStarAlgebra
