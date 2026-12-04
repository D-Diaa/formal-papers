module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# Unitary Frame Potentials and Superoperator Design Characterization

Unitary `k`-th frame potentials for finite matrix ensembles and the normalized Haar probability
measure on `Matrix.unitaryGroup d ℂ`, together with the Hilbert--Schmidt superoperator
decomposition showing `haarFramePotential k d ≤ unitaryFramePotential k S` with equality if and only
if `S` is a unitary `k`-design (Gross--Audenaert--Eisert, Roy--Scott, Zhu).

All results are proved under the standard Lean axioms.

## Main declarations

* `Matrix.unitaryFramePotential`, `Matrix.unitaryFramePotential_subgroup`,
  `Matrix.haarFramePotential`: `k`-th frame potentials for finite ensembles, finite unitary
  subgroups, and Haar measure.
* `Matrix.conjOp`, `Matrix.empiricalTensorTwirlLM`, `Matrix.haarTensorTwirlLM`,
  `Matrix.unitaryTensorCommutant`: `k`-fold superoperators and the unitary commutant subalgebra.
* `Matrix.haarFramePotential_eq_finrank_commutant`,
  `Matrix.unitaryFramePotential_sub_haarFramePotential`,
  `Matrix.haarFramePotential_le_unitaryFramePotential`,
  `Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign`: frame-potential
  identity, sharp lower bound, and exact unitary `k`-design characterization.
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Matrix

/-! ### 1. Frame potentials for finite ensembles, subgroups, and Haar measure -/

section FramePotentialDef

variable {d : Type*} [Fintype d]

/-- The `k`-th unitary frame potential of a finite ensemble `S : Finset (Matrix d d ℂ)`, defined
with the convention `0⁻¹ = 0` when `S = ∅` as
`(S.card : ℝ)⁻¹ ^ 2 * ∑ U ∈ S, ∑ V ∈ S, ‖(U * Vᴴ).trace‖ ^ (2 * k)`. -/
def unitaryFramePotential (k : ℕ) (S : Finset (Matrix d d ℂ)) : ℝ :=
  (S.card : ℝ)⁻¹ ^ 2 * ∑ U ∈ S, ∑ V ∈ S, ‖(U * Vᴴ).trace‖ ^ (2 * k)

/-- Definitional expansion of `Matrix.unitaryFramePotential`. -/
theorem unitaryFramePotential_def (k : ℕ) (S : Finset (Matrix d d ℂ)) :
    unitaryFramePotential k S =
      (S.card : ℝ)⁻¹ ^ 2 * ∑ U ∈ S, ∑ V ∈ S, ‖(U * Vᴴ).trace‖ ^ (2 * k) := by rfl

/-- The unitary frame potential of the empty ensemble is `0`. -/
@[simp, grind =]
theorem unitaryFramePotential_empty (k : ℕ) :
    unitaryFramePotential k (∅ : Finset (Matrix d d ℂ)) = 0 := by simp [unitaryFramePotential_def]

/-- Every finite ensemble has nonnegative `k`-th unitary frame potential. -/
theorem unitaryFramePotential_nonneg (k : ℕ) (S : Finset (Matrix d d ℂ)) :
    0 ≤ unitaryFramePotential k S := by rw [unitaryFramePotential_def]; positivity

end FramePotentialDef

section FramePotentialGroup

/-- For a finite subgroup `G ≤ Matrix.unitaryGroup d ℂ`, the `k`-th unitary frame potential of the
image of `G` collapses by right-translation invariance to a single group average of
`‖Tr(g)‖ ^ (2 * k)`. -/
theorem unitaryFramePotential_subgroup {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (G : Subgroup (Matrix.unitaryGroup d ℂ)) [Fintype G] :
    unitaryFramePotential k
        (Finset.univ.image (fun g : G ↦ ((g : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ))) =
      (Nat.card G : ℝ)⁻¹ *
        ∑ g : G, ‖((g : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ).trace‖ ^ (2 * k) := by
  let emb : G → Matrix d d ℂ := fun g ↦ ((g : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)
  have hemb : Function.Injective emb := Subtype.val_injective.comp Subtype.val_injective
  have hsum (f : Matrix d d ℂ → ℝ) :
      ∑ M ∈ Finset.univ.image emb, f M = ∑ g : G, f (emb g) :=
    Finset.sum_image fun _ _ _ _ h ↦ hemb h
  rw [unitaryFramePotential_def]
  change ((Finset.univ.image emb).card : ℝ)⁻¹ ^ 2 *
      ∑ U ∈ Finset.univ.image emb, ∑ V ∈ Finset.univ.image emb, ‖(U * Vᴴ).trace‖ ^ (2 * k) = _
  rw [Finset.card_image_of_injective _ hemb, Finset.card_univ, Nat.card_eq_fintype_card, hsum]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  have hinner (v : G) :
      ∑ u : G, ‖(emb u * (emb v)ᴴ).trace‖ ^ (2 * k) = ∑ g : G, ‖(emb g).trace‖ ^ (2 * k) := by
    refine Fintype.sum_equiv (Equiv.mulRight v⁻¹) _ _ fun u ↦ ?_
    have hv : (emb v)ᴴ = emb v⁻¹ := by
      change ((v : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ =
        (((v⁻¹ : G) : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)
      rw [← star_eq_conjTranspose, Subgroup.coe_inv, ← Unitary.coe_star]; rfl
    have huv : emb u * emb v⁻¹ = emb (u * v⁻¹) := rfl
    rw [hv, huv]; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sq, mul_assoc, ← mul_assoc _ (Fintype.card G : ℝ), inv_mul_cancel₀ hcard, one_mul]

/-- The `k`-th Haar frame potential of `Matrix.unitaryGroup d ℂ`, defined as the normalized Haar
expectation `∫ U, ‖(U : Matrix d d ℂ).trace‖ ^ (2 * k) ∂haarProb (unitaryGroup d ℂ)`. -/
def haarFramePotential (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] : ℝ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    ‖(U : Matrix d d ℂ).trace‖ ^ (2 * k) ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

/-- Definitional expansion of `Matrix.haarFramePotential`. -/
theorem haarFramePotential_def (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    haarFramePotential k d =
      ∫ U : Matrix.unitaryGroup d ℂ,
        ‖(U : Matrix d d ℂ).trace‖ ^ (2 * k) ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by rfl

/-- The `k`-th Haar frame potential is nonnegative. -/
theorem haarFramePotential_nonneg (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    0 ≤ haarFramePotential k d := by
  rw [haarFramePotential_def]; exact integral_nonneg fun _ ↦ by positivity

end FramePotentialGroup

/-! ### 2. Superoperator theory, Haar projection, and the frame-potential gap -/

section Superoperator

open scoped Matrix.Norms.L2Operator

/-- Conjugation superoperator `O ↦ A * O * Aᴴ` as a `ℂ`-linear endomorphism of `Matrix m m ℂ`.
-/
def conjOp {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun O := A * O * Aᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

/-- Definitional expansion of `Matrix.conjOp`. -/
theorem conjOp_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ⇑(conjOp A) = fun O ↦ A * O * Aᴴ := by rfl

/-- Pointwise evaluation of `Matrix.conjOp`. -/
@[simp]
theorem conjOp_apply {m : Type*} [Fintype m] [DecidableEq m] (A O : Matrix m m ℂ) :
    conjOp A O = A * O * Aᴴ := by rfl

private lemma conjOp_mul {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    conjOp (A * B) = conjOp A ∘ₗ conjOp B := by
  ext1 O; simp [conjOp_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- The linear-map trace of `conjOp A` equals `A.trace * star A.trace`. -/
@[simp]
theorem trace_conjOp {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    LinearMap.trace ℂ (Matrix m m ℂ) (conjOp A) = A.trace * star A.trace := by
  have hcomp : conjOp A = LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ Aᴴ := by
    ext1 O; simp [conjOp_apply, Matrix.mul_assoc]
  rw [hcomp, trace_mulLeft_comp_mulRight, trace_conjTranspose]

/-- The linear-map trace of `conjOp (piKronecker (fun _ : Fin k ↦ A))` equals
`((‖A.trace‖ ^ (2 * k) : ℝ) : ℂ)`. -/
theorem trace_conjOp_piKronecker {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (A : Matrix d d ℂ) :
    LinearMap.trace ℂ (Matrix (Fin k → d) (Fin k → d) ℂ)
        (conjOp (piKronecker (fun _ : Fin k ↦ A))) =
      ((‖A.trace‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [trace_conjOp, trace_piKronecker, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    star_pow, ← mul_pow]
  change (A.trace * (starRingEnd ℂ) A.trace) ^ k = _
  rw [Complex.mul_conj']
  norm_cast
  rw [← pow_mul]

/-- The `k`-fold empirical twirl `empiricalTensorTwirl S k` bundled as a `ℂ`-linear endomorphism of
`Matrix (Fin k → d) (Fin k → d) ℂ`. -/
def empiricalTensorTwirlLM {d : Type*} [Fintype d] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (k : ℕ) :
    Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℂ] Matrix (Fin k → d) (Fin k → d) ℂ where
  toFun := empiricalTensorTwirl S k
  map_add' X Y := by
    simp only [empiricalTensorTwirl_def, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [empiricalTensorTwirl_def, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.smul_sum, smul_comm c]

/-- Definitional expansion of `Matrix.empiricalTensorTwirlLM`. -/
theorem empiricalTensorTwirlLM_def {d : Type*} [Fintype d] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (k : ℕ) :
    ⇑(empiricalTensorTwirlLM S k) = empiricalTensorTwirl S k := by rfl

/-- Pointwise evaluation of `Matrix.empiricalTensorTwirlLM`. -/
@[simp]
theorem empiricalTensorTwirlLM_apply {d : Type*} [Fintype d] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    empiricalTensorTwirlLM S k O = empiricalTensorTwirl S k O := by rfl

private lemma empiricalTensorTwirlLM_eq_smul_sum {d : Type*} [Fintype d] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (k : ℕ) :
    empiricalTensorTwirlLM S k =
      (S.card : ℂ)⁻¹ • ∑ V ∈ S, conjOp (piKronecker (fun _ : Fin k ↦ V)) := by
  ext1 O
  simp [empiricalTensorTwirlLM_apply, empiricalTensorTwirl_def, LinearMap.smul_apply,
    LinearMap.sum_apply, conjOp_apply]

/-- The `k`-fold Haar twirl `haarTensorTwirl k` bundled as a `ℂ`-linear endomorphism of
`Matrix (Fin k → d) (Fin k → d) ℂ`. -/
def haarTensorTwirlLM {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℂ] Matrix (Fin k → d) (Fin k → d) ℂ where
  toFun := haarTensorTwirl k
  map_add' X Y := by
    simp only [haarTensorTwirl_def, mul_add, add_mul]
    exact integral_add (integrable_unitaryGroup_piKronecker_conj k X)
      (integrable_unitaryGroup_piKronecker_conj k Y)
  map_smul' c X := by
    simp only [haarTensorTwirl_def, Matrix.mul_smul, Matrix.smul_mul, integral_smul,
      RingHom.id_apply]

/-- Definitional expansion of `Matrix.haarTensorTwirlLM`. -/
theorem haarTensorTwirlLM_def {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    ⇑(haarTensorTwirlLM (d := d) k) = haarTensorTwirl k := by rfl

/-- Pointwise evaluation of `Matrix.haarTensorTwirlLM`. -/
@[simp]
theorem haarTensorTwirlLM_apply {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirlLM k O = haarTensorTwirl k O := by rfl

/-- The unitary tensor commutant subalgebra in `Matrix (Fin k → d) (Fin k → d) ℂ`, consisting of
operators commuting with `piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))` for every
`U : Matrix.unitaryGroup d ℂ`. -/
def unitaryTensorCommutant (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    Subalgebra ℂ (Matrix (Fin k → d) (Fin k → d) ℂ) :=
  Subalgebra.centralizer ℂ
    (Set.range fun U : Matrix.unitaryGroup d ℂ ↦ piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))

/-- Definitional expansion of `Matrix.unitaryTensorCommutant`. -/
theorem unitaryTensorCommutant_def (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    unitaryTensorCommutant k d =
      Subalgebra.centralizer ℂ
        (Set.range fun U : Matrix.unitaryGroup d ℂ ↦
          piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) := by rfl

/-- Membership characterization for `Matrix.unitaryTensorCommutant`. -/
@[simp]
theorem mem_unitaryTensorCommutant_iff {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (T : Matrix (Fin k → d) (Fin k → d) ℂ) :
    T ∈ unitaryTensorCommutant k d ↔
      ∀ U : Matrix.unitaryGroup d ℂ,
        Commute T (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) := by
  rw [unitaryTensorCommutant_def, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h U ↦ (h _ ⟨U, rfl⟩).symm, fun h _ ⟨U, hU⟩ ↦ hU ▸ (h U).symm⟩

private lemma piKronecker_unitary_mul_conjTranspose {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ = 1 := by
  rw [piKronecker_conjTranspose, piKronecker_mul]
  have h1 : (fun _ : Fin k ↦ (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) = fun _ ↦ 1 :=
    funext fun _ ↦ by rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  rw [h1, piKronecker_one]

private lemma piKronecker_unitary_conjTranspose_mul {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ *
        piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) = 1 := by
  rw [piKronecker_conjTranspose, piKronecker_mul]
  have h1 : (fun _ : Fin k ↦ (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) = fun _ ↦ 1 :=
    funext fun _ ↦ by rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  rw [h1, piKronecker_one]

private def tensorConjContRep (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    ContRepresentation ℂ (Matrix.unitaryGroup d ℂ) (Matrix (Fin k → d) (Fin k → d) ℂ) :=
  ContRepresentation.ofMonoidHom
    { toFun U := (conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))).toContinuousLinearMap
      map_one' := by ext1 O; simp [conjOp_apply, piKronecker_one]
      map_mul' U V := by
        ext1 O
        change conjOp (piKronecker
            (fun _ : Fin k ↦ ((U * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ))) O =
          conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))
            (conjOp (piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ))) O)
        simp only [Submonoid.coe_mul, ← piKronecker_mul]
        exact congrArg (fun f ↦ f O) (conjOp_mul _ _) }

private lemma continuous_tensorConjContRep (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    Continuous (tensorConjContRep k d) :=
  continuous_clm_apply.mpr fun O ↦ continuous_unitaryGroup_piKronecker_conj k O

private lemma haarAverageMap_tensorConjContRep {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    ((ContRepresentation.haarAverageMap (tensorConjContRep k d)
        (continuous_tensorConjContRep k d) :
        Matrix (Fin k → d) (Fin k → d) ℂ →L[ℂ] Matrix (Fin k → d) (Fin k → d) ℂ) :
        Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℂ] Matrix (Fin k → d) (Fin k → d) ℂ) =
      haarTensorTwirlLM k := by
  ext1 O
  rw [ContinuousLinearMap.coe_coe, ContRepresentation.haarAverageMap_apply,
    haarTensorTwirlLM_apply, haarTensorTwirl_def]; rfl

private lemma invariants_tensorConjContRep {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    (tensorConjContRep k d).invariants = (unitaryTensorCommutant k d).toSubmodule := by
  ext T
  rw [ContRepresentation.mem_invariants, Subalgebra.mem_toSubmodule, mem_unitaryTensorCommutant_iff]
  refine forall_congr' fun U ↦ ?_
  change conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) T = T ↔
    Commute T (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))
  rw [conjOp_apply]
  constructor
  · intro h; symm
    calc piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * T
        = piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * T *
            ((piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ *
              piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) := by
            rw [piKronecker_unitary_conjTranspose_mul, Matrix.mul_one]
      _ = T * piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) := by
            simp only [← Matrix.mul_assoc, h]
  · intro h
    calc piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * T *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ
        = T * (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) *
            (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) := by
            rw [h.symm.eq, Matrix.mul_assoc]
      _ = T := by rw [piKronecker_unitary_mul_conjTranspose, Matrix.mul_one]

/-- The `k`-fold Haar twirl of any operator lies in `Matrix.unitaryTensorCommutant`. -/
theorem haarTensorTwirlLM_mem_unitaryTensorCommutant {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirlLM k O ∈ unitaryTensorCommutant k d := by
  have hmem := ContRepresentation.haarAverageMap_invariant (tensorConjContRep k d)
    (continuous_tensorConjContRep k d) O
  rw [invariants_tensorConjContRep, Subalgebra.mem_toSubmodule] at hmem
  have happ := LinearMap.congr_fun (haarAverageMap_tensorConjContRep (d := d) k) O
  simpa only [ContinuousLinearMap.coe_coe] using happ ▸ hmem

/-- `Matrix.haarTensorTwirlLM` fixes every element of `Matrix.unitaryTensorCommutant`. -/
theorem haarTensorTwirlLM_eq_self_of_mem_unitaryTensorCommutant {d : Type*} [Fintype d]
    [DecidableEq d] (k : ℕ) {T : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hT : T ∈ unitaryTensorCommutant k d) :
    haarTensorTwirlLM k T = T := by
  have : CompleteSpace (Matrix (Fin k → d) (Fin k → d) ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [← Subalgebra.mem_toSubmodule, ← invariants_tensorConjContRep] at hT
  have hid := ContRepresentation.haarAverageMap_id (tensorConjContRep k d)
    (continuous_tensorConjContRep k d) hT
  have happ := LinearMap.congr_fun (haarAverageMap_tensorConjContRep (d := d) k) T
  simpa only [ContinuousLinearMap.coe_coe] using happ ▸ hid

/-- `Matrix.haarTensorTwirlLM` is idempotent. -/
@[simp]
theorem haarTensorTwirlLM_comp_self {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    haarTensorTwirlLM (d := d) k ∘ₗ haarTensorTwirlLM (d := d) k =
      haarTensorTwirlLM (d := d) k := by
  ext1 O
  exact haarTensorTwirlLM_eq_self_of_mem_unitaryTensorCommutant k
    (haarTensorTwirlLM_mem_unitaryTensorCommutant k O)

/-- The linear-map trace of `Matrix.haarTensorTwirlLM k` equals the `k`-th Haar frame potential.
-/
theorem trace_haarTensorTwirlLM {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin k → d) (Fin k → d) ℂ) (haarTensorTwirlLM (d := d) k) =
      (haarFramePotential k d : ℂ) := by
  have htr := ContRepresentation.trace_haarAverageMap (tensorConjContRep k d)
    (continuous_tensorConjContRep k d)
  rw [haarAverageMap_tensorConjContRep] at htr; rw [htr]
  have hchar : (fun U : Matrix.unitaryGroup d ℂ ↦
      ContRepresentation.character (tensorConjContRep k d) (continuous_tensorConjContRep k d) U) =
      fun U : Matrix.unitaryGroup d ℂ ↦ ((‖(U : Matrix d d ℂ).trace‖ ^ (2 * k) : ℝ) : ℂ) := by
    funext U; rw [ContRepresentation.character_apply]; exact trace_conjOp_piKronecker k _
  rw [hchar, haarFramePotential_def]
  have hint : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦ ‖(U : Matrix d d ℂ).trace‖ ^ (2 * k))
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    TauCeti.integrable_continuousMap _ ⟨_, ((continuous_finsetSum _ fun i _ ↦
      continuous_subtype_val.matrix_elem i i).norm).pow (2 * k)⟩
  change ∫ U, Complex.ofRealCLM (‖(U : Matrix d d ℂ).trace‖ ^ (2 * k))
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) = _
  rw [Complex.ofRealCLM.integral_comp_comm hint]; rfl

/-- **Dimension interpretation of the Haar frame potential:** `haarFramePotential k d` equals the
`ℂ`-vector-space dimension of the unitary tensor commutant `Matrix.unitaryTensorCommutant k d`. -/
theorem haarFramePotential_eq_finrank_commutant (k : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    haarFramePotential k d = (Module.finrank ℂ (unitaryTensorCommutant k d) : ℝ) := by
  have hint := ContRepresentation.integral_character_eq_finrank_invariants
    (tensorConjContRep k d) (continuous_tensorConjContRep k d)
  rw [← ContRepresentation.trace_haarAverageMap, haarAverageMap_tensorConjContRep,
    trace_haarTensorTwirlLM, invariants_tensorConjContRep] at hint
  exact Complex.ofReal_injective (by simpa using hint)

private lemma trace_single_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    (a b : m) (M : Matrix m m ℂ) : ((single a b (1 : ℂ))ᴴ * M).trace = M a b := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, single_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.mem_univ]
  · intro x _ hxb; simp [hxb.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma sum_trace_conjTranspose_mul_eq_trace {m : Type*} [Fintype m] [DecidableEq m]
    (f fAdj g : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hadj : ∀ X Y : Matrix m m ℂ, ((f X)ᴴ * Y).trace = (Xᴴ * fAdj Y).trace) :
    ∑ a : m, ∑ b : m, ((f (single a b (1 : ℂ)))ᴴ * g (single a b (1 : ℂ))).trace =
      LinearMap.trace ℂ (Matrix m m ℂ) (fAdj ∘ₗ g) := by
  simp_rw [hadj, trace_single_conjTranspose_mul]
  exact (LinearMap.trace_eq_sum_apply_single_apply (fAdj ∘ₗ g)).symm

private lemma conjOp_adjoint {m : Type*} [Fintype m] [DecidableEq m] (A X Y : Matrix m m ℂ) :
    ((conjOp A X)ᴴ * Y).trace = (Xᴴ * conjOp Aᴴ Y).trace := by
  simp only [conjOp_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm A]; simp only [Matrix.mul_assoc]

private lemma haarTensorTwirlLM_adjoint {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (X Y : Matrix (Fin k → d) (Fin k → d) ℂ) :
    ((haarTensorTwirlLM k X)ᴴ * Y).trace = (Xᴴ * haarTensorTwirlLM k Y).trace := by
  let l₁ : Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℝ] ℂ :=
    { toFun M := (Mᴴ * Y).trace
      map_add' A B := by simp [conjTranspose_add, add_mul, trace_add]
      map_smul' r A := by simp }
  let L₁ : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℝ] ℂ :=
    ⟨l₁, l₁.continuous_of_finiteDimensional⟩
  let l₂ : Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℂ] ℂ :=
    { toFun M := (Xᴴ * M).trace
      map_add' A B := by simp [mul_add, trace_add]
      map_smul' c A := by simp }
  let L₂ : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℂ] ℂ :=
    ⟨l₂, l₂.continuous_of_finiteDimensional⟩
  have h1 : ((haarTensorTwirlLM k X)ᴴ * Y).trace =
      ∫ U : Matrix.unitaryGroup d ℂ,
        ((conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) X)ᴴ * Y).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    change L₁ (haarTensorTwirl k X) = _
    rw [haarTensorTwirl_def, ← L₁.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj k X)]
    rfl
  have h2 : (Xᴴ * haarTensorTwirlLM k Y).trace =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (Xᴴ * conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) Y).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    change L₂ (haarTensorTwirl k Y) = _
    rw [haarTensorTwirl_def, ← L₂.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj k Y)]
    rfl
  rw [h1, h2]
  have hinv : (fun U : Matrix.unitaryGroup d ℂ ↦
      ((conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) X)ᴴ * Y).trace) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        (Xᴴ * conjOp (piKronecker
          (fun _ : Fin k ↦ ((U⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ))) Y).trace := by
    funext U; rw [conjOp_adjoint, piKronecker_conjTranspose]
    congr 3
  rw [hinv]
  exact integral_unitaryGroup_inv fun U : Matrix.unitaryGroup d ℂ ↦
    (Xᴴ * conjOp (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) Y).trace

private lemma haarTensorTwirlLM_comp_conjOp_of_mem_unitaryGroup
    {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    haarTensorTwirlLM k ∘ₗ conjOp (piKronecker (fun _ : Fin k ↦ V)) = haarTensorTwirlLM k := by
  ext1 O
  simp only [LinearMap.comp_apply, haarTensorTwirlLM_apply, haarTensorTwirl_def]
  let VU : Matrix.unitaryGroup d ℂ := ⟨V, hV⟩
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * conjOp (piKronecker (fun _ ↦ V)) O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        piKronecker (fun _ : Fin k ↦ ((U * VU : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)) * O *
          (piKronecker
            (fun _ : Fin k ↦ ((U * VU : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)))ᴴ := by
    funext U
    simp only [conjOp_apply, VU, Submonoid.coe_mul, ← piKronecker_mul, piKronecker_conjTranspose,
      conjTranspose_mul, Matrix.mul_assoc]
  rw [hfun]
  exact integral_unitaryGroup_mul_right (fun U : Matrix.unitaryGroup d ℂ ↦
    piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
      (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) VU

private lemma conjOp_conjTranspose_comp_haarTensorTwirlLM_of_mem_unitaryGroup
    {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    conjOp ((piKronecker (fun _ : Fin k ↦ V))ᴴ) ∘ₗ haarTensorTwirlLM k =
      haarTensorTwirlLM k := by
  ext1 O
  simp only [LinearMap.comp_apply, haarTensorTwirlLM_apply]
  have hinv := unitary_piKronecker_conj_haarTensorTwirl k O (⟨V, hV⟩ : Matrix.unitaryGroup d ℂ)⁻¹
  have hVU : (((⟨V, hV⟩ : Matrix.unitaryGroup d ℂ)⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
      Vᴴ := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star
  rw [hVU] at hinv
  simpa [conjOp_apply, piKronecker_conjTranspose, conjTranspose_conjTranspose] using hinv

private lemma comp_sum_lm {ι M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ι)
    (g : M →ₗ[ℂ] M) (f : ι → M →ₗ[ℂ] M) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by ext1 x; simp

private lemma sum_comp_lm {ι M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ι)
    (f : ι → M →ₗ[ℂ] M) (g : M →ₗ[ℂ] M) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by ext1 x; simp

/-- **Hilbert--Schmidt frame-potential gap:** for any nonempty finite subset `S` of
`Matrix.unitaryGroup d ℂ`, the excess `unitaryFramePotential k S - haarFramePotential k d` equals
the squared Hilbert--Schmidt norm of `empiricalTensorTwirl S k - haarTensorTwirl k` evaluated on
matrix units. -/
theorem unitaryFramePotential_sub_haarFramePotential {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) :
    unitaryFramePotential k S - haarFramePotential k d =
      ∑ a : Fin k → d, ∑ b : Fin k → d, ∑ c : Fin k → d, ∑ e : Fin k → d,
        ‖(empiricalTensorTwirl S k (single a b 1) -
          haarTensorTwirl k (single a b 1)) c e‖ ^ 2 := by
  let SAdj : Matrix (Fin k → d) (Fin k → d) ℂ →ₗ[ℂ] Matrix (Fin k → d) (Fin k → d) ℂ :=
    (S.card : ℂ)⁻¹ • ∑ V ∈ S, conjOp ((piKronecker (fun _ : Fin k ↦ V))ᴴ)
  let hLM := haarTensorTwirlLM (d := d) k
  have hS_adj (X Y : Matrix (Fin k → d) (Fin k → d) ℂ) :
      ((empiricalTensorTwirlLM S k X)ᴴ * Y).trace = (Xᴴ * SAdj Y).trace := by
    rw [empiricalTensorTwirlLM_eq_smul_sum]
    simp only [SAdj, LinearMap.smul_apply, LinearMap.sum_apply, conjTranspose_smul,
      conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
      trace_smul, trace_sum, star_inv₀, star_natCast]
    congr 1; exact Finset.sum_congr rfl fun V _ ↦ conjOp_adjoint _ X Y
  have hdiff_adj (X Y : Matrix (Fin k → d) (Fin k → d) ℂ) :
      (((empiricalTensorTwirlLM S k - hLM) X)ᴴ * Y).trace = (Xᴴ * (SAdj - hLM) Y).trace := by
    simp only [LinearMap.sub_apply, conjTranspose_sub, sub_mul, mul_sub, trace_sub]
    rw [hS_adj X Y, haarTensorTwirlLM_adjoint k X Y]
  have hRHS_complex :
      ((∑ a : Fin k → d, ∑ b : Fin k → d, ∑ c : Fin k → d, ∑ e : Fin k → d,
          ‖(empiricalTensorTwirl S k (single a b 1) -
            haarTensorTwirl k (single a b 1)) c e‖ ^ 2 : ℝ) : ℂ) =
        LinearMap.trace ℂ (Matrix (Fin k → d) (Fin k → d) ℂ)
          ((SAdj - hLM) ∘ₗ (empiricalTensorTwirlLM S k - hLM)) := by
    push_cast
    rw [← sum_trace_conjTranspose_mul_eq_trace (empiricalTensorTwirlLM S k - hLM) (SAdj - hLM)
      (empiricalTensorTwirlLM S k - hLM) hdiff_adj]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, LinearMap.sub_apply,
      empiricalTensorTwirlLM_apply, hLM, haarTensorTwirlLM_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [mul_comm]
    change _ =
      (empiricalTensorTwirl S k (single a b 1) c e -
        haarTensorTwirl k (single a b 1) c e) *
      (starRingEnd ℂ) (empiricalTensorTwirl S k (single a b 1) c e -
        haarTensorTwirl k (single a b 1) c e)
    rw [Complex.mul_conj', ← Matrix.sub_apply]
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hcross1 : hLM ∘ₗ empiricalTensorTwirlLM S k = hLM := by
    rw [empiricalTensorTwirlLM_eq_smul_sum, LinearMap.comp_smul, comp_sum_lm,
      Finset.sum_congr rfl (fun V hV ↦
        haarTensorTwirlLM_comp_conjOp_of_mem_unitaryGroup k (hU V hV)),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ S.card hLM, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hcross2 : SAdj ∘ₗ hLM = hLM := by
    simp only [SAdj, LinearMap.smul_comp, sum_comp_lm]
    rw [Finset.sum_congr rfl (fun V hV ↦
        conjOp_conjTranspose_comp_haarTensorTwirlLM_of_mem_unitaryGroup k (hU V hV)),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ S.card hLM, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hS_sq :
      LinearMap.trace ℂ (Matrix (Fin k → d) (Fin k → d) ℂ) (SAdj ∘ₗ empiricalTensorTwirlLM S k) =
        (unitaryFramePotential k S : ℂ) := by
    rw [empiricalTensorTwirlLM_eq_smul_sum]
    simp only [SAdj, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp_lm, comp_sum_lm,
      map_smul, map_sum, smul_eq_mul]
    have hterm (U V : Matrix d d ℂ) :
        LinearMap.trace ℂ (Matrix (Fin k → d) (Fin k → d) ℂ)
          (conjOp ((piKronecker (fun _ : Fin k ↦ U))ᴴ) ∘ₗ
            conjOp (piKronecker (fun _ : Fin k ↦ V))) =
          ((‖(U * Vᴴ).trace‖ ^ (2 * k) : ℝ) : ℂ) := by
      rw [← conjOp_mul, piKronecker_conjTranspose, piKronecker_mul, trace_conjOp_piKronecker]
      have h : (Uᴴ * V).trace = star ((U * Vᴴ).trace) := by
        rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
      rw [h, norm_star]
    simp_rw [hterm]; rw [unitaryFramePotential_def]; push_cast
    rw [sq, mul_assoc]; congr 2; exact Finset.sum_comm
  have hcomp :
      (SAdj - hLM) ∘ₗ (empiricalTensorTwirlLM S k - hLM) =
        SAdj ∘ₗ empiricalTensorTwirlLM S k - hLM := by
    have hidem : hLM ∘ₗ hLM = hLM := haarTensorTwirlLM_comp_self k
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, hcross1, hcross2, hidem]; abel
  rw [hcomp, map_sub, hS_sq, trace_haarTensorTwirlLM] at hRHS_complex
  exact Complex.ofReal_injective (by simpa using hRHS_complex.symm)

/-- **Frame-potential lower bound:** every nonempty finite subset `S ⊆ Matrix.unitaryGroup d ℂ`
satisfies `haarFramePotential k d ≤ unitaryFramePotential k S`. -/
theorem haarFramePotential_le_unitaryFramePotential {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) :
    haarFramePotential k d ≤ unitaryFramePotential k S := by
  rw [← sub_nonneg, unitaryFramePotential_sub_haarFramePotential k hS hU]; positivity

private lemma fintype_sum_eq_zero_iff {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i = 0) ↔ ∀ i, f i = 0 := by
  simp [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]

/-- **Frame-potential characterization of unitary `k`-designs:** for any nonempty finite subset
`S ⊆ Matrix.unitaryGroup d ℂ`, `unitaryFramePotential k S = haarFramePotential k d` if and only if
`S` is a unitary `k`-design. -/
theorem unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign
    {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) {S : Finset (Matrix d d ℂ)}
    (hS : S.Nonempty) (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) :
    unitaryFramePotential k S = haarFramePotential k d ↔ IsUnitaryDesign k S := by
  rw [isUnitaryDesign_def, ← sub_eq_zero, unitaryFramePotential_sub_haarFramePotential k hS hU]
  have hzero :
      (∑ a : Fin k → d, ∑ b : Fin k → d, ∑ c : Fin k → d, ∑ e : Fin k → d,
        ‖(empiricalTensorTwirl S k (single a b 1) -
          haarTensorTwirl k (single a b 1)) c e‖ ^ 2 = 0) ↔
      ∀ a b c e : Fin k → d,
        (empiricalTensorTwirl S k (single a b 1) -
          haarTensorTwirl k (single a b 1)) c e = 0 := by
    rw [fintype_sum_eq_zero_iff fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    simp_rw [fintype_sum_eq_zero_iff fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      fintype_sum_eq_zero_iff fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      fintype_sum_eq_zero_iff fun _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]
  rw [hzero]
  constructor
  · intro h
    refine ⟨hS, hU, fun O ↦ ?_⟩
    have hO : O = ∑ a : Fin k → d, ∑ b : Fin k → d, O a b • single a b (1 : ℂ) := by
      ext c e; simp [Matrix.sum_apply, single_apply, ite_and]
    rw [hO, ← empiricalTensorTwirlLM_apply, ← haarTensorTwirlLM_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, empiricalTensorTwirlLM_apply, haarTensorTwirlLM_apply]
    congr 1; ext c e; exact sub_eq_zero.mp (h a b c e)
  · rintro ⟨_, _, htw⟩ a b c e; rw [htw (single a b 1), sub_self, Matrix.zero_apply]

end Superoperator

end Matrix
