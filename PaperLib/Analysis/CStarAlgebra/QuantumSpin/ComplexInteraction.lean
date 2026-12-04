module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Labeled Quantum Spin Interactions

This module develops finite-volume complex (not necessarily Hermitian) labeled quantum spin
interactions on a finite lattice region `Λ`, equipped with the `L²` operator (C\*-algebra) norm on
local matrix algebras, an exponentially weighted local interaction norm, a labeled interaction
commutator, its iterated adjoint derivation and exponential conjugation, and componentwise patch
restrictions via the normalized partial trace. All results are proved under standard Lean axioms.

## Main declarations

- `QuantumSpin.norm_inclusion`, `QuantumSpin.norm_inclusion_le`,
  `QuantumSpin.norm_partialTrace_le`, `QuantumSpin.norm_expectation_le`: operator-norm isometry
  and contractivity properties for `TauCeti.QuantumSpin.inclusion`, `partialTrace`, and
  `expectation`.
- `QuantumSpin.LabeledInteraction`: complex matrix-valued interactions supported on subsets of a
  finite region `Λ` satisfying an admissibility predicate `P`, with `AddCommGroup`, `Module ℂ`,
  and `FiniteDimensional ℂ` instances.
- `QuantumSpin.LabeledInteraction.toOp`, `QuantumSpin.LabeledInteraction.toOpLinearMap`,
  `QuantumSpin.LabeledInteraction.toTauCetiInteraction`: assembly into a total operator on `Λ` and
  bridge to `TauCeti.QuantumSpin.Interaction`.
- `QuantumSpin.localNorm`: exponentially weighted local interaction norm `‖Z‖_κ`, its seminorm
  and monotonicity properties, definiteness, and global operator-norm bounds
  `QuantumSpin.norm_toOp_le_card_mul_localNorm_of_not_disjoint` and
  `QuantumSpin.norm_toOp_le_card_mul_localNorm`.
- `QuantumSpin.comm`, `QuantumSpin.adLinearMap`, `QuantumSpin.conjExp`: labeled interaction
  commutator, adjoint derivation, and exponential conjugation satisfying
  `QuantumSpin.toOp_comm`, `QuantumSpin.toOp_ad_pow`, `QuantumSpin.toOp_conjExp`, and
  `QuantumSpin.localNorm_conjExp_le`.
- `QuantumSpin.patchRestrict`, `QuantumSpin.patchRestrictLinearMap`,
  `QuantumSpin.localNorm_patchRestrict_le`: componentwise conditional-expectation restriction to a
  patch `B` and its contractivity in `localNorm`.
- `QuantumSpin.exists_nontrivial_two_site_spin_system`: non-vacuity witness on a two-site
  spin-1/2 system.
-/

public section

namespace QuantumSpin

open scoped Matrix.Norms.L2Operator

/-! ### Operator-norm properties of local inclusions and expectations -/

section OperatorNorms

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {X Λ : Finset L}

/-- When the local state space `S` is nonempty, the inclusion of local spin algebras
`A_X → A_Λ` is an isometry for the `L²` operator norm. -/
theorem norm_inclusion [Nonempty S] (h : X ⊆ Λ) (A : Matrix (X → S) (X → S) ℂ) :
    ‖TauCeti.QuantumSpin.inclusion h A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (TauCeti.QuantumSpin.inclusion h)
    (TauCeti.QuantumSpin.inclusion_injective h) A

/-- The inclusion of local spin algebras `A_X → A_Λ` is contractive for the `L²` operator norm
without requiring `S` to be nonempty. -/
theorem norm_inclusion_le (h : X ⊆ Λ) (A : Matrix (X → S) (X → S) ℂ) :
    ‖TauCeti.QuantumSpin.inclusion h A‖ ≤ ‖A‖ := by
  by_cases hS : Nonempty S
  · exact le_of_eq (norm_inclusion h A)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    by_cases hX : X = Λ
    · subst hX
      simp [TauCeti.QuantumSpin.inclusion_self]
    · have hne : Λ.Nonempty := by
        by_contra hΛ
        rw [Finset.not_nonempty_iff_eq_empty] at hΛ
        subst hΛ
        exact hX (Finset.subset_empty.mp h)
      have : IsEmpty (Λ → S) := ⟨fun f ↦ IsEmpty.false (f ⟨hne.choose, hne.choose_spec⟩)⟩
      have hzero : TauCeti.QuantumSpin.inclusion h A = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact norm_nonneg A

private lemma norm_configurationSlice_le (h : X ⊆ Λ) (A : Matrix (Λ → S) (Λ → S) ℂ)
    (ζ : {i : Λ // (i : L) ∉ X} → S) :
    ‖(Matrix.of fun σ₀ τ₀ : X → S ↦
      A ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
        ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ)))‖ ≤ ‖A‖ := by
  set B : Matrix (X → S) (X → S) ℂ :=
    Matrix.of fun σ₀ τ₀ ↦
      A ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
        ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ))
  rw [Matrix.cstar_norm_def B]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let y : EuclideanSpace ℂ (Λ → S) :=
    WithLp.toLp 2 fun σ ↦ if (e σ).2 = ζ then x.ofLp (e σ).1 else 0
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
      rw [Finset.sum_eq_single ζ]
      · simp [y, e]
      · intro ζ' _ hζ'
        simp [y, e, hζ']
      · simp
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hmul : ∀ σ₀ : X → S,
      Matrix.mulVec B x.ofLp σ₀ = Matrix.mulVec A y.ofLp (e.symm (σ₀, ζ)) := by
    intro σ₀
    simp only [Matrix.mulVec, dotProduct]
    symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
    rw [Finset.sum_eq_single ζ]
    · simp [B, y, e]
    · intro ζ' _ hζ'
      simp [y, e, hζ']
    · simp
  have hsq_le :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B x‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm,
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun σ₀ _ ↦ ?_
    have hsingle :
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B x).ofLp σ₀‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A y).ofLp (e.symm (σ₀, ζ))‖ ^ 2 := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, hmul σ₀]
    rw [hsingle]
    exact Finset.single_le_sum (f := fun ζ' ↦
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A y).ofLp (e.symm (σ₀, ζ'))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ζ)
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) B x),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A y)]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ := hle
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖y‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm y
    _ = ‖A‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def, hy_norm]

/-- The partial trace `A_Λ → A_X` satisfies the operator-norm bound
`‖Tr_{Λ \ X}(A)‖ ≤ |S|^{|Λ \ X|} ‖A‖`. -/
theorem norm_partialTrace_le (h : X ⊆ Λ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖TauCeti.QuantumSpin.partialTrace h A‖ ≤
      (Fintype.card ({i : Λ // (i : L) ∉ X} → S) : ℝ) * ‖A‖ := by
  have hsum : TauCeti.QuantumSpin.partialTrace h A =
      ∑ ζ : {i : Λ // (i : L) ∉ X} → S, Matrix.of fun σ₀ τ₀ : X → S ↦
        A ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
          ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ)) := by
    ext σ₀ τ₀
    simp [TauCeti.QuantumSpin.partialTrace_apply, Matrix.sum_apply]
  rw [hsum]
  calc
    ‖∑ ζ : {i : Λ // (i : L) ∉ X} → S, Matrix.of fun σ₀ τ₀ : X → S ↦
        A ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
          ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ))‖
      ≤ ∑ ζ : {i : Λ // (i : L) ∉ X} → S,
        ‖Matrix.of fun σ₀ τ₀ : X → S ↦
          A ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
            ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ζ : {i : Λ // (i : L) ∉ X} → S, ‖A‖ :=
        Finset.sum_le_sum fun ζ _ ↦ norm_configurationSlice_le h A ζ
    _ = (Fintype.card ({i : Λ // (i : L) ∉ X} → S) : ℝ) * ‖A‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The normalized conditional expectation `expectation h : A_Λ → A_X` is contractive for the
`L²` operator norm. -/
theorem norm_expectation_le (h : X ⊆ Λ) (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖TauCeti.QuantumSpin.expectation h A‖ ≤ ‖A‖ := by
  rw [TauCeti.QuantumSpin.expectation_apply, norm_smul, norm_inv, Complex.norm_natCast]
  set d : ℕ := Fintype.card ({i : Λ // (i : L) ∉ X} → S)
  by_cases hd : d = 0
  · simp [hd, norm_nonneg A]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    calc
      (d : ℝ)⁻¹ * ‖TauCeti.QuantumSpin.partialTrace h A‖
        ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ‖A‖) :=
          mul_le_mul_of_nonneg_left (norm_partialTrace_le h A) (inv_nonneg.mpr hd_pos.le)
      _ = ‖A‖ := by field_simp [hd_pos.ne']

end OperatorNorms

/-! ### Complex labeled interactions -/

/-- A complex labeled quantum spin interaction on a finite region `Λ` with admissibility predicate
`P`: it assigns to every finite subset `X` of sites a local complex matrix on `X → S`, vanishing
whenever `¬ (X ⊆ Λ ∧ P X)`. -/
structure LabeledInteraction (L S : Type*) (Λ : Finset L) (P : Finset L → Prop) where
  /-- The local matrix component assigned to each finite subset of sites. -/
  toFun : (X : Finset L) → Matrix (X → S) (X → S) ℂ
  /-- Components vanish outside admissible subsets of `Λ`. -/
  support_subset' : ∀ X, ¬ (X ⊆ Λ ∧ P X) → toFun X = 0

namespace LabeledInteraction

section Basic

variable {L S : Type*} {Λ : Finset L} {P : Finset L → Prop}

/-- Function-like coercion for `LabeledInteraction`. -/
instance instDFunLike :
    DFunLike (LabeledInteraction L S Λ P) (Finset L) (fun X ↦ Matrix (X → S) (X → S) ℂ) where
  coe Z := Z.toFun
  coe_injective Z W h := by
    cases Z
    cases W
    congr

@[simp]
theorem toFun_eq_coe (Z : LabeledInteraction L S Λ P) : Z.toFun = Z := by rfl

@[simp]
theorem coe_mk (f : (X : Finset L) → Matrix (X → S) (X → S) ℂ)
    (hf : ∀ X, ¬ (X ⊆ Λ ∧ P X) → f X = 0) :
    ⇑(LabeledInteraction.mk (Λ := Λ) (P := P) f hf) = f := by rfl

@[ext]
theorem ext {Z W : LabeledInteraction L S Λ P} (h : ∀ X, Z X = W X) : Z = W :=
  DFunLike.ext Z W h

/-- Components of a labeled interaction vanish on subsets failing `X ⊆ Λ ∧ P X`. -/
theorem apply_eq_zero_of_not_mem (Z : LabeledInteraction L S Λ P) {X : Finset L}
    (hX : ¬ (X ⊆ Λ ∧ P X)) : Z X = 0 :=
  Z.support_subset' X hX

/-- Components of a labeled interaction vanish outside `Λ`. -/
theorem apply_eq_zero_of_not_subset (Z : LabeledInteraction L S Λ P) {X : Finset L}
    (hX : ¬ X ⊆ Λ) : Z X = 0 :=
  Z.apply_eq_zero_of_not_mem (fun h ↦ hX h.1)

/-- Components of a labeled interaction vanish on inadmissible subsets. -/
theorem apply_eq_zero_of_not_pred (Z : LabeledInteraction L S Λ P) {X : Finset L}
    (hX : ¬ P X) : Z X = 0 :=
  Z.apply_eq_zero_of_not_mem (fun h ↦ hX h.2)

/-- Any subset carrying a nonzero component of `Z` is contained in `Λ`. -/
theorem subset_of_apply_ne_zero {Z : LabeledInteraction L S Λ P} {X : Finset L}
    (hX : Z X ≠ 0) : X ⊆ Λ := by
  by_contra h
  exact hX (Z.apply_eq_zero_of_not_subset h)

/-- Any subset carrying a nonzero component of `Z` satisfies the admissibility predicate `P`. -/
theorem pred_of_apply_ne_zero {Z : LabeledInteraction L S Λ P} {X : Finset L}
    (hX : Z X ≠ 0) : P X := by
  by_contra h
  exact hX (Z.apply_eq_zero_of_not_pred h)

/-- Pointwise `AddCommGroup` structure on `LabeledInteraction L S Λ P`. -/
instance instAddCommGroup : AddCommGroup (LabeledInteraction L S Λ P) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩
  add Z W := ⟨fun X ↦ Z X + W X, fun X hX ↦ by
    rw [Z.apply_eq_zero_of_not_mem hX, W.apply_eq_zero_of_not_mem hX, add_zero]⟩
  neg Z := ⟨fun X ↦ -Z X, fun X hX ↦ by rw [Z.apply_eq_zero_of_not_mem hX, neg_zero]⟩
  sub Z W := ⟨fun X ↦ Z X - W X, fun X hX ↦ by
    rw [Z.apply_eq_zero_of_not_mem hX, W.apply_eq_zero_of_not_mem hX, sub_zero]⟩
  nsmul n Z := ⟨fun X ↦ n • Z X, fun X hX ↦ by rw [Z.apply_eq_zero_of_not_mem hX, smul_zero]⟩
  zsmul n Z := ⟨fun X ↦ n • Z X, fun X hX ↦ by rw [Z.apply_eq_zero_of_not_mem hX, smul_zero]⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n Z := ext fun X ↦ SubNegMonoid.zsmul_succ' n (Z X)
  zsmul_neg' n Z := ext fun X ↦ SubNegMonoid.zsmul_neg' n (Z X)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

@[simp]
theorem zero_apply (X : Finset L) : (0 : LabeledInteraction L S Λ P) X = 0 := by rfl

@[simp]
theorem add_apply (Z W : LabeledInteraction L S Λ P) (X : Finset L) :
    (Z + W) X = Z X + W X := by rfl

@[simp]
theorem neg_apply (Z : LabeledInteraction L S Λ P) (X : Finset L) : (-Z) X = -Z X := by rfl

@[simp]
theorem sub_apply (Z W : LabeledInteraction L S Λ P) (X : Finset L) :
    (Z - W) X = Z X - W X := by rfl

/-- Pointwise `ℂ`-module structure on `LabeledInteraction L S Λ P`. -/
instance instModule : Module ℂ (LabeledInteraction L S Λ P) where
  smul c Z := ⟨fun X ↦ c • Z X, fun X hX ↦ by rw [Z.apply_eq_zero_of_not_mem hX, smul_zero]⟩
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

@[simp]
theorem smul_apply (c : ℂ) (Z : LabeledInteraction L S Λ P) (X : Finset L) :
    (c • Z) X = c • Z X := by rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → LabeledInteraction L S Λ P)
    (X : Finset L) : (∑ i ∈ s, f i) X = ∑ i ∈ s, f i X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A labeled interaction is Hermitian if every local matrix component is Hermitian. -/
def IsHermitian (Z : LabeledInteraction L S Λ P) : Prop :=
  ∀ X, (Z X).IsHermitian

theorem isHermitian_def (Z : LabeledInteraction L S Λ P) :
    Z.IsHermitian = ∀ X, (Z X).IsHermitian := by rfl

@[simp]
theorem isHermitian_iff (Z : LabeledInteraction L S Λ P) :
    Z.IsHermitian ↔ ∀ X, (Z X).IsHermitian := by rfl

/-- View a Hermitian labeled interaction whose admissibility predicate excludes the empty set as a
`TauCeti.QuantumSpin.Interaction`. -/
def toTauCetiInteraction (Z : LabeledInteraction L S Λ P) (hH : Z.IsHermitian)
    (hP : ¬ P ∅) : TauCeti.QuantumSpin.Interaction ℂ L S where
  toFun := Z
  isHermitian' := (isHermitian_iff Z).mp hH
  apply_empty' := Z.apply_eq_zero_of_not_pred hP

theorem toTauCetiInteraction_def (Z : LabeledInteraction L S Λ P) (hH : Z.IsHermitian)
    (hP : ¬ P ∅) :
    Z.toTauCetiInteraction hH hP =
      ⟨Z, (isHermitian_iff Z).mp hH, Z.apply_eq_zero_of_not_pred hP⟩ := by rfl

@[simp]
theorem toTauCetiInteraction_apply (Z : LabeledInteraction L S Λ P) (hH : Z.IsHermitian)
    (hP : ¬ P ∅) (X : Finset L) :
    Z.toTauCetiInteraction hH hP X = Z X := by rfl

private def toPiLinearMap :
    LabeledInteraction L S Λ P →ₗ[ℂ] (∀ X : Λ.powerset, Matrix (X.1 → S) (X.1 → S) ℂ) where
  toFun Z X := Z X.1
  map_add' _ _ := by ext X; simp
  map_smul' _ _ := by ext X; simp

private theorem toPiLinearMap_injective :
    Function.Injective (toPiLinearMap (L := L) (S := S) (Λ := Λ) (P := P)) := by
  intro Z W hZW
  refine ext fun X ↦ ?_
  by_cases hX : X ⊆ Λ
  · exact congrFun hZW ⟨X, Finset.mem_powerset.mpr hX⟩
  · rw [Z.apply_eq_zero_of_not_subset hX, W.apply_eq_zero_of_not_subset hX]

/-- When the local state space `S` is finite, `LabeledInteraction L S Λ P` is a
finite-dimensional complex vector space. -/
instance instFiniteDimensional [Finite S] :
    FiniteDimensional ℂ (LabeledInteraction L S Λ P) := by
  have := Fintype.ofFinite S
  exact Module.Finite.of_injective toPiLinearMap toPiLinearMap_injective

end Basic

/-! ### Total operator assembly -/

section TotalOperator

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
variable {Λ : Finset L} {P : Finset L → Prop}

/-- The total observable on `Λ` obtained by summing the local-algebra inclusions of all
components of `Z`. -/
def toOp (Z : LabeledInteraction L S Λ P) : Matrix (Λ → S) (Λ → S) ℂ :=
  ∑ X ∈ Λ.powerset.attach,
    TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (Z X.1)

theorem toOp_def (Z : LabeledInteraction L S Λ P) :
    Z.toOp = ∑ X ∈ Λ.powerset.attach,
      TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (Z X.1) := by rfl

@[simp]
theorem toOp_zero : (0 : LabeledInteraction L S Λ P).toOp = 0 := by
  simp [toOp_def]

@[simp]
theorem toOp_add (Z W : LabeledInteraction L S Λ P) : (Z + W).toOp = Z.toOp + W.toOp := by
  simp [toOp_def, Finset.sum_add_distrib]

@[simp]
theorem toOp_neg (Z : LabeledInteraction L S Λ P) : (-Z).toOp = -Z.toOp := by
  simp [toOp_def, Finset.sum_neg_distrib]

@[simp]
theorem toOp_sub (Z W : LabeledInteraction L S Λ P) : (Z - W).toOp = Z.toOp - W.toOp := by
  simp [toOp_def, Finset.sum_sub_distrib]

@[simp]
theorem toOp_smul (c : ℂ) (Z : LabeledInteraction L S Λ P) : (c • Z).toOp = c • Z.toOp := by
  simp [toOp_def, Finset.smul_sum]

theorem toOp_sum {ι : Type*} (s : Finset ι) (f : ι → LabeledInteraction L S Λ P) :
    (∑ i ∈ s, f i).toOp = ∑ i ∈ s, (f i).toOp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The total operator of a Hermitian labeled interaction is Hermitian. -/
theorem isHermitian_toOp {Z : LabeledInteraction L S Λ P} (hZ : Z.IsHermitian) :
    Z.toOp.IsHermitian := by
  rw [toOp_def]
  refine Finset.sum_induction _ (fun M : Matrix (Λ → S) (Λ → S) ℂ ↦ M.IsHermitian)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero fun X _ ↦ ?_
  exact (((isHermitian_iff Z).mp hZ X.1).isSelfAdjoint.map
    (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2))).isHermitian

/-- Assembly `Z ↦ Z.toOp` as a `ℂ`-linear map. -/
def toOpLinearMap : LabeledInteraction L S Λ P →ₗ[ℂ] Matrix (Λ → S) (Λ → S) ℂ where
  toFun := toOp
  map_add' := toOp_add
  map_smul' := toOp_smul

theorem toOpLinearMap_def :
    (toOpLinearMap (L := L) (S := S) (Λ := Λ) (P := P) :
      LabeledInteraction L S Λ P → Matrix (Λ → S) (Λ → S) ℂ) = toOp := by rfl

@[simp]
theorem toOpLinearMap_apply (Z : LabeledInteraction L S Λ P) :
    toOpLinearMap Z = Z.toOp := by rfl

/-- The total operator of a Hermitian labeled interaction agrees with the local Hamiltonian of its
corresponding `TauCeti.QuantumSpin.Interaction`. -/
theorem localHamiltonian_toTauCetiInteraction (Z : LabeledInteraction L S Λ P)
    (hH : Z.IsHermitian) (hP : ¬ P ∅) :
    (Z.toTauCetiInteraction hH hP).localHamiltonian Λ = Z.toOp := by
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def, toOp_def]
  rfl

end TotalOperator

end LabeledInteraction

/-! ### Exponentially weighted local interaction norm -/

section LocalNorm

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
variable {Λ : Finset L} {P : Finset L → Prop}

/-- The exponentially weighted local interaction norm
`‖Z‖_κ = max_{x ∈ Λ} ∑_{X ⊆ Λ, x ∈ X} exp(κ |X|) ‖Z(X)‖` (and `0` when `Λ = ∅`). -/
noncomputable def localNorm (κ : ℝ) (Z : LabeledInteraction L S Λ P) : ℝ :=
  if h : Λ.Nonempty then
    Λ.sup' h fun x ↦
      ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖Z X‖
  else 0

theorem localNorm_def (κ : ℝ) (Z : LabeledInteraction L S Λ P) :
    localNorm κ Z =
      if h : Λ.Nonempty then
        Λ.sup' h fun x ↦
          ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖Z X‖
      else 0 := by rfl

@[simp]
theorem localNorm_empty (κ : ℝ) (Z : LabeledInteraction L S ∅ P) :
    localNorm κ Z = 0 := by
  simp [localNorm_def]

theorem localNorm_of_nonempty (h : Λ.Nonempty) (κ : ℝ) (Z : LabeledInteraction L S Λ P) :
    localNorm κ Z =
      Λ.sup' h fun x ↦
        ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ := by
  simp [localNorm_def, h]

/-- The exponentially weighted local interaction norm is nonnegative. -/
theorem localNorm_nonneg (κ : ℝ) (Z : LabeledInteraction L S Λ P) :
    0 ≤ localNorm κ Z := by
  by_cases h : Λ.Nonempty
  · rw [localNorm_of_nonempty h]
    obtain ⟨x, hx⟩ := h
    calc
      (0 : ℝ) ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      _ ≤ _ := Finset.le_sup'
        (f := fun y ↦ ∑ X ∈ Λ.powerset.filter (fun X ↦ y ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖) hx
  · simp [localNorm_def, h]

/-- The weighted site sum at every site `x ∈ Λ` is bounded by `localNorm κ Z`. -/
theorem sum_exp_mul_norm_le_localNorm (κ : ℝ) (Z : LabeledInteraction L S Λ P)
    {x : L} (hx : x ∈ Λ) :
    ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ ≤
      localNorm κ Z := by
  rw [localNorm_of_nonempty ⟨x, hx⟩]
  exact Finset.le_sup'
    (f := fun y ↦ ∑ X ∈ Λ.powerset.filter (fun X ↦ y ∈ X),
      Real.exp (κ * (X.card : ℝ)) * ‖Z X‖) hx

/-- Characterization of upper bounds on `localNorm κ Z` by sitewise weighted sums. -/
theorem localNorm_le_iff {κ r : ℝ} (hr : 0 ≤ r) (Z : LabeledInteraction L S Λ P) :
    localNorm κ Z ≤ r ↔
      ∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
        Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ ≤ r := by
  by_cases h : Λ.Nonempty
  · rw [localNorm_of_nonempty h, Finset.sup'_le_iff]
  · simp [localNorm_def, hr, Finset.not_nonempty_iff_eq_empty.mp h]

@[simp]
theorem localNorm_zero (κ : ℝ) : localNorm κ (0 : LabeledInteraction L S Λ P) = 0 := by
  refine le_antisymm ?_ (localNorm_nonneg κ 0)
  rw [localNorm_le_iff le_rfl]
  intro x _
  simp

@[simp]
theorem localNorm_neg (κ : ℝ) (Z : LabeledInteraction L S Λ P) :
    localNorm κ (-Z) = localNorm κ Z := by
  by_cases h : Λ.Nonempty
  · simp [localNorm_of_nonempty h]
  · simp [localNorm_def, h]

/-- Positive homogeneity of `localNorm` under complex scalar multiplication. -/
theorem localNorm_smul (κ : ℝ) (c : ℂ) (Z : LabeledInteraction L S Λ P) :
    localNorm κ (c • Z) = ‖c‖ * localNorm κ Z := by
  by_cases h : Λ.Nonempty
  · apply le_antisymm
    · rw [localNorm_le_iff (mul_nonneg (norm_nonneg c) (localNorm_nonneg κ Z))]
      intro x hx
      calc
        ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
            Real.exp (κ * (X.card : ℝ)) * ‖(c • Z) X‖
          = ‖c‖ * ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
              Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [LabeledInteraction.smul_apply, norm_smul]
            ring
        _ ≤ ‖c‖ * localNorm κ Z :=
          mul_le_mul_of_nonneg_left (sum_exp_mul_norm_le_localNorm κ Z hx) (norm_nonneg c)
    · rw [localNorm_of_nonempty h]
      obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' h
        (fun y ↦ ∑ X ∈ Λ.powerset.filter (fun X ↦ y ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖)
      rw [hmax]
      calc
        ‖c‖ * ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
            Real.exp (κ * (X.card : ℝ)) * ‖Z X‖
          = ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
              Real.exp (κ * (X.card : ℝ)) * ‖(c • Z) X‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [LabeledInteraction.smul_apply, norm_smul]
            ring
        _ ≤ localNorm κ (c • Z) := sum_exp_mul_norm_le_localNorm κ (c • Z) hx
  · simp [localNorm_def, h]

/-- Triangle inequality for `localNorm`. -/
theorem localNorm_add_le (κ : ℝ) (Z W : LabeledInteraction L S Λ P) :
    localNorm κ (Z + W) ≤ localNorm κ Z + localNorm κ W := by
  rw [localNorm_le_iff (add_nonneg (localNorm_nonneg κ Z) (localNorm_nonneg κ W))]
  intro x hx
  calc
    ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
        Real.exp (κ * (X.card : ℝ)) * ‖(Z + W) X‖
      ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          (Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ + Real.exp (κ * (X.card : ℝ)) * ‖W X‖) := by
        refine Finset.sum_le_sum fun X _ ↦ ?_
        rw [LabeledInteraction.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le (Z X) (W X)) (Real.exp_pos _).le
    _ = (∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖Z X‖) +
        (∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ * (X.card : ℝ)) * ‖W X‖) :=
      Finset.sum_add_distrib
    _ ≤ localNorm κ Z + localNorm κ W :=
      add_le_add (sum_exp_mul_norm_le_localNorm κ Z hx) (sum_exp_mul_norm_le_localNorm κ W hx)

/-- Triangle inequality for differences in `localNorm`. -/
theorem localNorm_sub_le (κ : ℝ) (Z W : LabeledInteraction L S Λ P) :
    localNorm κ (Z - W) ≤ localNorm κ Z + localNorm κ W := by
  rw [sub_eq_add_neg]
  simpa [localNorm_neg] using localNorm_add_le κ Z (-W)

/-- Triangle inequality for finite sums in `localNorm`. -/
theorem localNorm_sum_le {ι : Type*} (s : Finset ι) (κ : ℝ)
    (f : ι → LabeledInteraction L S Λ P) :
    localNorm κ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, localNorm κ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [localNorm_add_le κ (f a) (∑ i ∈ s, f i), ih]

/-- Monotonicity of `localNorm` in the exponential weight parameter `κ`. -/
theorem localNorm_mono_kappa {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (Z : LabeledInteraction L S Λ P) :
    localNorm κ₁ Z ≤ localNorm κ₂ Z := by
  rw [localNorm_le_iff (localNorm_nonneg κ₂ Z)]
  intro x hx
  calc
    ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ₁ * (X.card : ℝ)) * ‖Z X‖
      ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X), Real.exp (κ₂ * (X.card : ℝ)) * ‖Z X‖ := by
        refine Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _))
    _ ≤ localNorm κ₂ Z := sum_exp_mul_norm_le_localNorm κ₂ Z hx

/-- When every admissible subset is nonempty, `localNorm κ` is definite. -/
theorem localNorm_eq_zero_iff (hP : ∀ X, P X → X.Nonempty) (κ : ℝ)
    (Z : LabeledInteraction L S Λ P) :
    localNorm κ Z = 0 ↔ Z = 0 := by
  constructor
  · intro h0
    refine LabeledInteraction.ext fun X ↦ ?_
    rw [LabeledInteraction.zero_apply]
    by_cases hX : X ⊆ Λ ∧ P X
    · obtain ⟨x, hx⟩ := hP X hX.2
      have hterm_le : Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ ≤ 0 := by
        calc
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖
            ≤ ∑ Y ∈ Λ.powerset.filter (fun Y ↦ x ∈ Y),
                Real.exp (κ * (Y.card : ℝ)) * ‖Z Y‖ :=
              Finset.single_le_sum
                (f := fun Y ↦ Real.exp (κ * (Y.card : ℝ)) * ‖Z Y‖)
                (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
                (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX.1, hx⟩)
          _ ≤ localNorm κ Z := sum_exp_mul_norm_le_localNorm κ Z (hX.1 hx)
          _ = 0 := h0
      have hterm_eq : Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ = 0 :=
        le_antisymm hterm_le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      exact norm_eq_zero.mp ((mul_eq_zero.mp hterm_eq).resolve_left (Real.exp_pos _).ne')
    · exact Z.apply_eq_zero_of_not_mem hX
  · rintro rfl
    exact localNorm_zero κ

/-- Global operator-norm bound for an interaction whose nonzero components all intersect a subset
`B`: `‖Z.toOp‖ ≤ |B| ‖Z‖_κ` whenever `0 ≤ κ`. -/
theorem norm_toOp_le_card_mul_localNorm_of_not_disjoint {κ : ℝ} (hκ : 0 ≤ κ) (B : Finset L)
    {Z : LabeledInteraction L S Λ P} (hB : ∀ X, Z X ≠ 0 → ¬ Disjoint X B) :
    ‖Z.toOp‖ ≤ (B.card : ℝ) * localNorm κ Z := by
  have h1 : ‖Z.toOp‖ ≤ ∑ X ∈ Λ.powerset, ‖Z X‖ := by
    rw [LabeledInteraction.toOp_def]
    calc
      ‖∑ X ∈ Λ.powerset.attach,
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (Z X.1)‖
        ≤ ∑ X ∈ Λ.powerset.attach,
            ‖TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (Z X.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ X ∈ Λ.powerset.attach, ‖Z X.1‖ :=
          Finset.sum_le_sum fun X _ ↦ norm_inclusion_le _ _
      _ = ∑ X ∈ Λ.powerset, ‖Z X‖ := Finset.sum_attach Λ.powerset (fun X ↦ ‖Z X‖)
  have h2 : ∑ X ∈ Λ.powerset, ‖Z X‖ ≤
      ∑ X ∈ Λ.powerset, ∑ x ∈ B ∩ Λ,
        if x ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ else 0 := by
    refine Finset.sum_le_sum fun X hX ↦ ?_
    by_cases hZX : Z X = 0
    · simp [hZX]
    · obtain ⟨x, hxX, hxB⟩ := Finset.not_disjoint_iff.mp (hB X hZX)
      have hxΛ : x ∈ Λ := Finset.mem_powerset.mp hX hxX
      have hexp : (1 : ℝ) ≤ Real.exp (κ * (X.card : ℝ)) :=
        Real.one_le_exp (mul_nonneg hκ (Nat.cast_nonneg _))
      calc
        ‖Z X‖ ≤ Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ := by
          simpa using mul_le_mul_of_nonneg_right hexp (norm_nonneg (Z X))
        _ = (if x ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ else 0) := by simp [hxX]
        _ ≤ ∑ y ∈ B ∩ Λ, if y ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ else 0 :=
          Finset.single_le_sum
            (f := fun y ↦ if y ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ else 0)
            (fun y _ ↦ by split_ifs <;> positivity)
            (Finset.mem_inter.mpr ⟨hxB, hxΛ⟩)
  calc
    ‖Z.toOp‖ ≤ ∑ X ∈ Λ.powerset, ‖Z X‖ := h1
    _ ≤ ∑ X ∈ Λ.powerset, ∑ x ∈ B ∩ Λ,
          if x ∈ X then Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ else 0 := h2
    _ = ∑ x ∈ B ∩ Λ, ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
    _ ≤ ∑ _x ∈ B ∩ Λ, localNorm κ Z :=
        Finset.sum_le_sum fun x hx ↦
          sum_exp_mul_norm_le_localNorm κ Z (Finset.mem_inter.mp hx).2
    _ = ((B ∩ Λ).card : ℝ) * localNorm κ Z := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B.card : ℝ) * localNorm κ Z := by
        refine mul_le_mul_of_nonneg_right ?_ (localNorm_nonneg κ Z)
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Global operator-norm bound on the full region `Λ`: `‖Z.toOp‖ ≤ |Λ| ‖Z‖_κ` whenever `0 ≤ κ`
and every admissible subset is nonempty. -/
theorem norm_toOp_le_card_mul_localNorm {κ : ℝ} (hκ : 0 ≤ κ)
    (hP : ∀ X, P X → X.Nonempty) (Z : LabeledInteraction L S Λ P) :
    ‖Z.toOp‖ ≤ (Λ.card : ℝ) * localNorm κ Z := by
  refine norm_toOp_le_card_mul_localNorm_of_not_disjoint hκ Λ fun X hZX ↦ ?_
  obtain ⟨x, hx⟩ := hP X (Z.pred_of_apply_ne_zero hZX)
  exact Finset.not_disjoint_iff.mpr ⟨x, hx, Z.subset_of_apply_ne_zero hZX hx⟩

end LocalNorm

/-! ### Interaction commutator, adjoint derivation, and exponential conjugation -/

section Commutator

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
variable {Λ : Finset L} {P : Finset L → Prop}
variable (hP : ∀ {X Y : Finset L}, P X → P Y → ¬ Disjoint X Y → P (X ∪ Y))

/-- The labeled interaction commutator `[A, W]` for an admissibility predicate `P` closed under
overlapping unions. Its component at `U` sums the commutators of all pairs `(X, Y)` with
`X ∪ Y = U`. -/
def comm (A W : LabeledInteraction L S Λ P) : LabeledInteraction L S Λ P where
  toFun U :=
    ∑ X ∈ U.powerset.attach, ∑ Y ∈ U.powerset.attach,
      if X.1 ∪ Y.1 = U then
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1) *
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) -
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) *
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1)
      else 0
  support_subset' U hU := by
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
    split_ifs with hXY
    · by_cases hX : X.1 ⊆ Λ ∧ P X.1
      · by_cases hY : Y.1 ⊆ Λ ∧ P Y.1
        · have hUsub : U ⊆ Λ := hXY ▸ Finset.union_subset hX.1 hY.1
          have hnotP : ¬ P (X.1 ∪ Y.1) := by
            rw [hXY]
            exact fun hPU ↦ hU ⟨hUsub, hPU⟩
          have hdisj : Disjoint X.1 Y.1 := by
            by_contra hnd
            exact hnotP (hP hX.2 hY.2 hnd)
          have hcomm := TauCeti.QuantumSpin.commute_inclusion_inclusion
            (Finset.mem_powerset.1 X.2) (Finset.mem_powerset.1 Y.2) hdisj (A X.1) (W Y.1)
          exact sub_eq_zero.mpr hcomm.eq
        · rw [W.apply_eq_zero_of_not_mem hY, map_zero, mul_zero, zero_mul, sub_self]
      · rw [A.apply_eq_zero_of_not_mem hX, map_zero, zero_mul, mul_zero, sub_self]
    · rfl

theorem comm_def (A W : LabeledInteraction L S Λ P) :
    (comm hP A W : (U : Finset L) → Matrix (U → S) (U → S) ℂ) = fun U ↦
      ∑ X ∈ U.powerset.attach, ∑ Y ∈ U.powerset.attach,
        if X.1 ∪ Y.1 = U then
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1) *
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) -
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) *
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1)
        else 0 := by rfl

@[simp]
theorem comm_apply (A W : LabeledInteraction L S Λ P) (U : Finset L) :
    comm hP A W U =
      ∑ X ∈ U.powerset.attach, ∑ Y ∈ U.powerset.attach,
        if X.1 ∪ Y.1 = U then
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1) *
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) -
          TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) *
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1)
        else 0 := by rfl

@[simp]
theorem comm_zero_left (W : LabeledInteraction L S Λ P) : comm hP 0 W = 0 :=
  LabeledInteraction.ext fun _ ↦ by simp

@[simp]
theorem comm_zero_right (A : LabeledInteraction L S Λ P) : comm hP A 0 = 0 :=
  LabeledInteraction.ext fun _ ↦ by simp

theorem comm_add_left (A B W : LabeledInteraction L S Λ P) :
    comm hP (A + B) W = comm hP A W + comm hP B W := by
  refine LabeledInteraction.ext fun U ↦ ?_
  simp only [comm_apply, LabeledInteraction.add_apply, map_add, add_mul, mul_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · abel
  · simp

theorem comm_add_right (A W₁ W₂ : LabeledInteraction L S Λ P) :
    comm hP A (W₁ + W₂) = comm hP A W₁ + comm hP A W₂ := by
  refine LabeledInteraction.ext fun U ↦ ?_
  simp only [comm_apply, LabeledInteraction.add_apply, map_add, add_mul, mul_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · abel
  · simp

theorem comm_smul_left (c : ℂ) (A W : LabeledInteraction L S Λ P) :
    comm hP (c • A) W = c • comm hP A W := by
  refine LabeledInteraction.ext fun U ↦ ?_
  simp only [comm_apply, LabeledInteraction.smul_apply, map_smul, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [smul_sub]
  · simp

theorem comm_smul_right (c : ℂ) (A W : LabeledInteraction L S Λ P) :
    comm hP A (c • W) = c • comm hP A W := by
  refine LabeledInteraction.ext fun U ↦ ?_
  simp only [comm_apply, LabeledInteraction.smul_apply, map_smul, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [smul_sub]
  · simp

theorem comm_neg_left (A W : LabeledInteraction L S Λ P) :
    comm hP (-A) W = -comm hP A W := by
  simpa using comm_smul_left hP (-1) A W

theorem comm_neg_right (A W : LabeledInteraction L S Λ P) :
    comm hP A (-W) = -comm hP A W := by
  simpa using comm_smul_right hP (-1) A W

/-- Skew-symmetry of the labeled interaction commutator. -/
theorem comm_skew (A W : LabeledInteraction L S Λ P) :
    comm hP A W = -comm hP W A := by
  refine LabeledInteraction.ext fun U ↦ ?_
  simp only [comm_apply, LabeledInteraction.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [Finset.union_comm Y.1 X.1]
  split_ifs
  · rw [neg_sub]
  · simp

private def incOrZero (Z : LabeledInteraction L S Λ P) (X : Finset L) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  if hX : X ⊆ Λ then TauCeti.QuantumSpin.inclusion hX (Z X) else 0

private lemma toOp_eq_sum_incOrZero (Z : LabeledInteraction L S Λ P) :
    Z.toOp = ∑ X ∈ Λ.powerset, incOrZero Z X := by
  rw [LabeledInteraction.toOp_def, ← Finset.sum_attach Λ.powerset]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp [incOrZero, Finset.mem_powerset.1 X.2]

private lemma inclusion_comm_apply (A W : LabeledInteraction L S Λ P) {U : Finset L}
    (hU : U ⊆ Λ) :
    TauCeti.QuantumSpin.inclusion hU (comm hP A W U) =
      ∑ X ∈ Λ.powerset, ∑ Y ∈ Λ.powerset,
        if X ∪ Y = U then
          incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
        else 0 := by
  rw [comm_apply, map_sum]
  have hinner : ∀ X : U.powerset,
      TauCeti.QuantumSpin.inclusion hU
        (∑ Y ∈ U.powerset.attach,
          if X.1 ∪ Y.1 = U then
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1) *
              TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) -
            TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) *
              TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1)
          else 0) =
      ∑ Y ∈ U.powerset,
        if X.1 ∪ Y = U then
          incOrZero A X.1 * incOrZero W Y - incOrZero W Y * incOrZero A X.1
        else 0 := by
    intro X
    rw [map_sum, ← Finset.sum_attach U.powerset]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hXΛ : X.1 ⊆ Λ := (Finset.mem_powerset.1 X.2).trans hU
    have hYΛ : Y.1 ⊆ Λ := (Finset.mem_powerset.1 Y.2).trans hU
    split_ifs
    · simp [incOrZero, hXΛ, hYΛ, TauCeti.QuantumSpin.inclusion_inclusion]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_attach U.powerset (fun X ↦
    ∑ Y ∈ U.powerset,
      if X ∪ Y = U then
        incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
      else 0)]
  calc
    ∑ X ∈ U.powerset, ∑ Y ∈ U.powerset,
        (if X ∪ Y = U then
          incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
        else 0)
      = ∑ X ∈ U.powerset, ∑ Y ∈ Λ.powerset,
          (if X ∪ Y = U then
            incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
          else 0) := by
        refine Finset.sum_congr rfl fun X _ ↦
          Finset.sum_subset (Finset.powerset_mono.mpr hU) fun Y _ hYnot ↦ ?_
        refine ite_eq_right_iff.mpr fun hEq ↦ ?_
        exact absurd (Finset.mem_powerset.mpr (hEq ▸ Finset.subset_union_right)) hYnot
    _ = ∑ X ∈ Λ.powerset, ∑ Y ∈ Λ.powerset,
          (if X ∪ Y = U then
            incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
          else 0) := by
        refine Finset.sum_subset (Finset.powerset_mono.mpr hU) fun X _ hXnot ↦
          Finset.sum_eq_zero fun Y _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hEq ↦ ?_
        exact absurd (Finset.mem_powerset.mpr (hEq ▸ Finset.subset_union_left)) hXnot

/-- The total operator of the labeled interaction commutator equals the matrix commutator of the
total operators. -/
theorem toOp_comm (A W : LabeledInteraction L S Λ P) :
    (comm hP A W).toOp = A.toOp * W.toOp - W.toOp * A.toOp := by
  rw [LabeledInteraction.toOp_def]
  have h1 :
      ∑ U ∈ Λ.powerset.attach,
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 U.2) (comm hP A W U.1) =
      ∑ U ∈ Λ.powerset, ∑ X ∈ Λ.powerset, ∑ Y ∈ Λ.powerset,
        if X ∪ Y = U then
          incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
        else 0 := by
    rw [← Finset.sum_attach Λ.powerset]
    exact Finset.sum_congr rfl fun U _ ↦
      inclusion_comm_apply hP A W (Finset.mem_powerset.1 U.2)
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ X ∈ Λ.powerset, ∑ U ∈ Λ.powerset, ∑ Y ∈ Λ.powerset,
        (if X ∪ Y = U then
          incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X
        else 0) =
      ∑ X ∈ Λ.powerset, ∑ Y ∈ Λ.powerset,
        (incOrZero A X * incOrZero W Y - incOrZero W Y * incOrZero A X) := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    have hXY : X ∪ Y ∈ Λ.powerset :=
      Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.1 hX) (Finset.mem_powerset.1 hY))
    rw [Finset.sum_eq_single (X ∪ Y)]
    · simp
    · intro U _ hUne
      exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hUne
    · intro hnot
      exact absurd hXY hnot
  rw [h2]
  simp_rw [Finset.sum_sub_distrib]
  rw [toOp_eq_sum_incOrZero A, toOp_eq_sum_incOrZero W, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hcomm_sum :
      ∑ X ∈ Λ.powerset, ∑ Y ∈ Λ.powerset, incOrZero W Y * incOrZero A X =
      ∑ Y ∈ Λ.powerset, ∑ X ∈ Λ.powerset, incOrZero W Y * incOrZero A X :=
    Finset.sum_comm
  rw [hcomm_sum]

/-- The adjoint derivation `ad_A(W) = [A, W]` as a `ℂ`-linear endomorphism of
`LabeledInteraction L S Λ P`. -/
def adLinearMap (A : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P →ₗ[ℂ] LabeledInteraction L S Λ P where
  toFun := comm hP A
  map_add' := comm_add_right hP A
  map_smul' := fun c W ↦ comm_smul_right hP c A W

theorem adLinearMap_def (A : LabeledInteraction L S Λ P) :
    (adLinearMap hP A : LabeledInteraction L S Λ P → LabeledInteraction L S Λ P) =
      comm hP A := by rfl

@[simp]
theorem adLinearMap_apply (A W : LabeledInteraction L S Λ P) :
    adLinearMap hP A W = comm hP A W := by rfl

/-- Iterated adjoint derivations intertwine `toOp` with the continuous commutator on matrices. -/
theorem toOp_ad_pow (A W : LabeledInteraction L S Λ P) (m : ℕ) :
    ((adLinearMap hP A ^ m) W).toOp =
      (TauCeti.Lie.continuousCommutator ℂ A.toOp ^ m) W.toOp := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, adLinearMap_apply, toOp_comm, ih, pow_succ',
      mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]

private lemma exists_bound_ad_pow (A W : LabeledInteraction L S Λ P) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ m : ℕ, ∀ X : Finset L,
      ‖((adLinearMap hP A ^ m) W) X‖ ≤ C ^ m * M := by
  let f := LabeledInteraction.toPiLinearMap (L := L) (S := S) (Λ := Λ) (P := P)
  let e : LabeledInteraction L S Λ P ≃ₗ[ℂ] LinearMap.range f :=
    LinearEquiv.ofInjective f LabeledInteraction.toPiLinearMap_injective
  let T : LinearMap.range f →ₗ[ℂ] LinearMap.range f :=
    e.toLinearMap.comp ((adLinearMap hP A).comp e.symm.toLinearMap)
  let Tclm : LinearMap.range f →L[ℂ] LinearMap.range f := T.toContinuousLinearMap
  have he_pow : ∀ m : ℕ, e ((adLinearMap hP A ^ m) W) = (Tclm ^ m) (e W) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      change e (adLinearMap hP A ((adLinearMap hP A ^ m) W)) =
        T (e ((adLinearMap hP A ^ m) W))
      simp [T]
  have hpow_norm : ∀ m : ℕ, ‖(Tclm ^ m) (e W)‖ ≤ ‖Tclm‖ ^ m * ‖e W‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (Tclm.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  refine ⟨‖Tclm‖, ‖e W‖, norm_nonneg _, norm_nonneg _, fun m X ↦ ?_⟩
  by_cases hX : X ⊆ Λ
  · let Xp : Λ.powerset := ⟨X, Finset.mem_powerset.mpr hX⟩
    have hcoord : ((adLinearMap hP A ^ m) W) X = (e ((adLinearMap hP A ^ m) W)).1 Xp := rfl
    rw [hcoord, he_pow m]
    calc
      ‖((Tclm ^ m) (e W)).1 Xp‖ ≤ ‖((Tclm ^ m) (e W)).1‖ := norm_le_pi_norm _ Xp
      _ = ‖(Tclm ^ m) (e W)‖ := rfl
      _ ≤ ‖Tclm‖ ^ m * ‖e W‖ := hpow_norm m
  · rw [((adLinearMap hP A ^ m) W).apply_eq_zero_of_not_subset hX, norm_zero]
    positivity

private lemma summable_norm_conjExp_term (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    Summable fun m : ℕ ↦ ‖(m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X‖ := by
  obtain ⟨C, M, _, _, hbound⟩ := exists_bound_ad_pow hP A W
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial C).mul_right M)
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound m X) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The Taylor series defining each local component of `conjExp hP A W` is summable. -/
theorem summable_conjExp_term (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X :=
  (summable_norm_conjExp_term hP A W X).of_norm

/-- Exponential conjugation `e^{\mathrm{ad}_A}(W) = ∑_{m=0}^∞ (1/m!) \mathrm{ad}_A^m(W)` on
labeled interactions, defined componentwise by its convergent Taylor series. -/
noncomputable def conjExp (A W : LabeledInteraction L S Λ P) : LabeledInteraction L S Λ P where
  toFun X := ∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X
  support_subset' X hX := by
    have hzero : ∀ m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X = 0 := fun m ↦ by
      rw [((adLinearMap hP A ^ m) W).apply_eq_zero_of_not_mem hX, smul_zero]
    simp [hzero]

theorem conjExp_def (A W : LabeledInteraction L S Λ P) :
    (conjExp hP A W : (X : Finset L) → Matrix (X → S) (X → S) ℂ) = fun X ↦
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X := by rfl

@[simp]
theorem conjExp_apply (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    conjExp hP A W X =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X := by rfl

@[simp]
theorem conjExp_zero_left (W : LabeledInteraction L S Λ P) : conjExp hP 0 W = W := by
  refine LabeledInteraction.ext fun X ↦ ?_
  rw [conjExp_apply, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have had : adLinearMap hP (0 : LabeledInteraction L S Λ P) = 0 := by
      ext1 U
      simp
    rw [had, zero_pow (Nat.succ_ne_zero k)]
    simp

@[simp]
theorem conjExp_zero_right (A : LabeledInteraction L S Λ P) : conjExp hP A 0 = 0 :=
  LabeledInteraction.ext fun _ ↦ by simp

theorem conjExp_add_right (A W₁ W₂ : LabeledInteraction L S Λ P) :
    conjExp hP A (W₁ + W₂) = conjExp hP A W₁ + conjExp hP A W₂ := by
  refine LabeledInteraction.ext fun X ↦ ?_
  simp only [conjExp_apply, LabeledInteraction.add_apply, map_add, smul_add]
  exact (summable_conjExp_term hP A W₁ X).tsum_add (summable_conjExp_term hP A W₂ X)

theorem conjExp_smul_right (c : ℂ) (A W : LabeledInteraction L S Λ P) :
    conjExp hP A (c • W) = c • conjExp hP A W := by
  refine LabeledInteraction.ext fun X ↦ ?_
  simp only [conjExp_apply, LabeledInteraction.smul_apply, map_smul, smul_comm _ c]
  exact ((summable_conjExp_term hP A W X).hasSum.const_smul c).tsum_eq

theorem conjExp_neg_right (A W : LabeledInteraction L S Λ P) :
    conjExp hP A (-W) = -conjExp hP A W := by
  simpa using conjExp_smul_right hP (-1) A W

theorem conjExp_sub_right (A W₁ W₂ : LabeledInteraction L S Λ P) :
    conjExp hP A (W₁ - W₂) = conjExp hP A W₁ - conjExp hP A W₂ := by
  rw [sub_eq_add_neg, conjExp_add_right, conjExp_neg_right, ← sub_eq_add_neg]

/-- Exponential conjugation `W ↦ conjExp hP A W` as a `ℂ`-linear endomorphism. -/
noncomputable def conjExpLinearMap (A : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P →ₗ[ℂ] LabeledInteraction L S Λ P where
  toFun := conjExp hP A
  map_add' := conjExp_add_right hP A
  map_smul' := fun c W ↦ conjExp_smul_right hP c A W

theorem conjExpLinearMap_def (A : LabeledInteraction L S Λ P) :
    (conjExpLinearMap hP A : LabeledInteraction L S Λ P → LabeledInteraction L S Λ P) =
      conjExp hP A := by rfl

@[simp]
theorem conjExpLinearMap_apply (A W : LabeledInteraction L S Λ P) :
    conjExpLinearMap hP A W = conjExp hP A W := by rfl

/-- The total operator of `conjExp hP A W` equals the matrix exponential conjugation
`exp(A.toOp) * W.toOp * exp(-A.toOp)`. -/
theorem toOp_conjExp (A W : LabeledInteraction L S Λ P) :
    (conjExp hP A W).toOp =
      NormedSpace.exp A.toOp * W.toOp * NormedSpace.exp (-A.toOp) := by
  have htsum_toOp : (conjExp hP A W).toOp =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W).toOp := by
    rw [LabeledInteraction.toOp_def]
    have hmap : ∀ X : Λ.powerset,
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (conjExp hP A W X.1) =
          ∑' m : ℕ, TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2)
            ((m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X.1) := fun X ↦ by
      rw [conjExp_apply]
      exact ((summable_conjExp_term hP A W X.1).hasSum.map
        (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2))
        (TauCeti.QuantumSpin.continuous_inclusion _)).tsum_eq.symm
    simp_rw [hmap]
    rw [← Summable.tsum_finsetSum]
    · exact tsum_congr fun m ↦ by simp [LabeledInteraction.toOp_def, map_smul, Finset.smul_sum]
    · intro X _
      exact (summable_conjExp_term hP A W X.1).map
        (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2))
        (TauCeti.QuantumSpin.continuous_inclusion _)
  let _ : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcomm_eq : ∀ m : ℕ,
      (TauCeti.Lie.continuousCommutator ℂ A.toOp ^ m) W.toOp =
        (TauCeti.Lie.continuousCommutator ℝ A.toOp ^ m) W.toOp := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply, ih,
        pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
  rw [htsum_toOp]
  simp_rw [toOp_ad_pow, hcomm_eq]
  rw [← TauCeti.Lie.exp_continuousCommutator_apply (x := A.toOp) (y := W.toOp)]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hexp_sum : Summable fun m : ℕ ↦
      (m.factorial : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ A.toOp ^ m := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (TauCeti.Lie.continuousCommutator ℝ A.toOp))
  let heval := ContinuousLinearMap.apply ℝ (Matrix (Λ → S) (Λ → S) ℂ) W.toOp
  have htsum_apply :
      (∑' m : ℕ, (m.factorial : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ A.toOp ^ m) W.toOp =
        ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ •
          (TauCeti.Lie.continuousCommutator ℝ A.toOp ^ m)) W.toOp :=
    (hexp_sum.hasSum.map heval heval.continuous).tsum_eq.symm
  rw [htsum_apply]
  refine tsum_congr fun m ↦ ?_
  rw [smul_apply, ← algebraMap_smul ℂ ((m.factorial : ℝ)⁻¹ : ℝ)]
  congr 1
  simp

/-- The weighted local-norm Taylor series of `adLinearMap hP A` is summable. -/
theorem summable_localNorm_ad_pow_div_factorial (κ : ℝ)
    (A W : LabeledInteraction L S Λ P) :
    Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W) := by
  obtain ⟨C, M, hC, hM, hbound⟩ := exists_bound_ad_pow hP A W
  let K : ℝ := ∑ X ∈ Λ.powerset, Real.exp (κ * (X.card : ℝ))
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (localNorm_nonneg κ _))
    (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial C).mul_right (K * M))
  have hloc : localNorm κ ((adLinearMap hP A ^ m) W) ≤ K * (C ^ m * M) := by
    rw [localNorm_le_iff (by positivity)]
    intro x _
    calc
      ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖((adLinearMap hP A ^ m) W) X‖
        ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
            Real.exp (κ * (X.card : ℝ)) * (C ^ m * M) :=
          Finset.sum_le_sum fun X _ ↦
            mul_le_mul_of_nonneg_left (hbound m X) (Real.exp_pos _).le
      _ ≤ ∑ X ∈ Λ.powerset, Real.exp (κ * (X.card : ℝ)) * (C ^ m * M) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = K * (C ^ m * M) := by rw [← Finset.sum_mul]
  calc
    (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W)
      ≤ (m.factorial : ℝ)⁻¹ * (K * (C ^ m * M)) :=
        mul_le_mul_of_nonneg_left hloc (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = C ^ m / (m.factorial : ℝ) * (K * M) := by ring

/-- Local-norm series bound for exponential conjugation:
`‖e^{\mathrm{ad}_A}(W)‖_κ ≤ ∑_{m=0}^∞ (1/m!) ‖\mathrm{ad}_A^m(W)‖_κ`. -/
theorem localNorm_conjExp_le (κ : ℝ) (A W : LabeledInteraction L S Λ P) :
    localNorm κ (conjExp hP A W) ≤
      ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W) := by
  have hsum_loc := summable_localNorm_ad_pow_div_factorial hP κ A W
  have hnonneg : 0 ≤ ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W) :=
    tsum_nonneg fun m ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (localNorm_nonneg κ _)
  rw [localNorm_le_iff hnonneg]
  intro x hx
  have hterm : ∀ X : Finset L,
      Summable fun m : ℕ ↦
        Real.exp (κ * (X.card : ℝ)) * ((m.factorial : ℝ)⁻¹ * ‖((adLinearMap hP A ^ m) W) X‖) :=
    fun X ↦ ((summable_norm_conjExp_term hP A W X).mul_left (Real.exp (κ * (X.card : ℝ)))).congr
      fun m ↦ by rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
        Real.exp (κ * (X.card : ℝ)) * ‖conjExp hP A W X‖
      ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          ∑' m : ℕ, Real.exp (κ * (X.card : ℝ)) *
            ((m.factorial : ℝ)⁻¹ * ‖((adLinearMap hP A ^ m) W) X‖) := by
        refine Finset.sum_le_sum fun X _ ↦ ?_
        rw [conjExp_apply, tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc
          ‖∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X‖
            ≤ ∑' m : ℕ, ‖(m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X‖ :=
              norm_tsum_le_tsum_norm (summable_norm_conjExp_term hP A W X)
          _ = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * ‖((adLinearMap hP A ^ m) W) X‖ :=
              tsum_congr fun m ↦ by rw [norm_smul, norm_inv, Complex.norm_natCast]
    _ = ∑' m : ℕ, ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          Real.exp (κ * (X.card : ℝ)) *
            ((m.factorial : ℝ)⁻¹ * ‖((adLinearMap hP A ^ m) W) X‖) := by
        rw [← Summable.tsum_finsetSum (fun X _ ↦ hterm X)]
    _ ≤ ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W) := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_)
          (summable_sum fun X _ ↦ hterm X) hsum_loc
        calc
          ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
              Real.exp (κ * (X.card : ℝ)) *
                ((m.factorial : ℝ)⁻¹ * ‖((adLinearMap hP A ^ m) W) X‖)
            = (m.factorial : ℝ)⁻¹ *
                ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
                  Real.exp (κ * (X.card : ℝ)) * ‖((adLinearMap hP A ^ m) W) X‖ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun X _ ↦ by ring
          _ ≤ (m.factorial : ℝ)⁻¹ * localNorm κ ((adLinearMap hP A ^ m) W) :=
              mul_le_mul_of_nonneg_left
                (sum_exp_mul_norm_le_localNorm κ ((adLinearMap hP A ^ m) W) hx)
                (inv_nonneg.mpr (Nat.cast_nonneg _))

end Commutator

/-! ### Patch restriction -/

section PatchRestrict

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
variable {Λ : Finset L} {P : Finset L → Prop}

/-- The componentwise conditional-expectation restriction `E_B(Z)` of a labeled interaction to a
patch `B`, sending each component `Z(X)` to `ι_{X ∩ B ⊆ X}(E_{X ∩ B ⊆ X}(Z(X)))`. -/
noncomputable def patchRestrict (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P where
  toFun X :=
    TauCeti.QuantumSpin.inclusion (Finset.inter_subset_left (s₁ := X) (s₂ := B))
      (TauCeti.QuantumSpin.expectation (Finset.inter_subset_left (s₁ := X) (s₂ := B)) (Z X))
  support_subset' X hX := by
    rw [Z.apply_eq_zero_of_not_mem hX, map_zero, map_zero]

theorem patchRestrict_def (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    (patchRestrict B Z : (X : Finset L) → Matrix (X → S) (X → S) ℂ) = fun X ↦
      TauCeti.QuantumSpin.inclusion (Finset.inter_subset_left (s₁ := X) (s₂ := B))
        (TauCeti.QuantumSpin.expectation (Finset.inter_subset_left (s₁ := X) (s₂ := B)) (Z X)) :=
  by rfl

@[simp]
theorem patchRestrict_apply (B : Finset L) (Z : LabeledInteraction L S Λ P) (X : Finset L) :
    patchRestrict B Z X =
      TauCeti.QuantumSpin.inclusion (Finset.inter_subset_left (s₁ := X) (s₂ := B))
        (TauCeti.QuantumSpin.expectation (Finset.inter_subset_left (s₁ := X) (s₂ := B)) (Z X)) :=
  by rfl

@[simp]
theorem patchRestrict_zero (B : Finset L) :
    patchRestrict B (0 : LabeledInteraction L S Λ P) = 0 :=
  LabeledInteraction.ext fun _ ↦ by simp

@[simp]
theorem patchRestrict_add (B : Finset L) (Z W : LabeledInteraction L S Λ P) :
    patchRestrict B (Z + W) = patchRestrict B Z + patchRestrict B W :=
  LabeledInteraction.ext fun _ ↦ by simp

@[simp]
theorem patchRestrict_neg (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    patchRestrict B (-Z) = -patchRestrict B Z :=
  LabeledInteraction.ext fun _ ↦ by simp

@[simp]
theorem patchRestrict_sub (B : Finset L) (Z W : LabeledInteraction L S Λ P) :
    patchRestrict B (Z - W) = patchRestrict B Z - patchRestrict B W :=
  LabeledInteraction.ext fun _ ↦ by simp

@[simp]
theorem patchRestrict_smul (B : Finset L) (c : ℂ) (Z : LabeledInteraction L S Λ P) :
    patchRestrict B (c • Z) = c • patchRestrict B Z :=
  LabeledInteraction.ext fun _ ↦ by simp

/-- Patch restriction `Z ↦ patchRestrict B Z` as a `ℂ`-linear endomorphism. -/
noncomputable def patchRestrictLinearMap (B : Finset L) :
    LabeledInteraction L S Λ P →ₗ[ℂ] LabeledInteraction L S Λ P where
  toFun := patchRestrict B
  map_add' := patchRestrict_add B
  map_smul' := patchRestrict_smul B

theorem patchRestrictLinearMap_def (B : Finset L) :
    (patchRestrictLinearMap (L := L) (S := S) (Λ := Λ) (P := P) B :
      LabeledInteraction L S Λ P → LabeledInteraction L S Λ P) = patchRestrict B := by rfl

@[simp]
theorem patchRestrictLinearMap_apply (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    patchRestrictLinearMap B Z = patchRestrict B Z := by rfl

/-- When the local state space `S` is nonempty, patch restriction is idempotent. -/
theorem patchRestrict_idem [Nonempty S] (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    patchRestrict B (patchRestrict B Z) = patchRestrict B Z :=
  LabeledInteraction.ext fun _ ↦ by simp [TauCeti.QuantumSpin.expectation_inclusion]

/-- Patch restriction is contractive in the exponentially weighted local interaction norm. -/
theorem localNorm_patchRestrict_le (κ : ℝ) (B : Finset L) (Z : LabeledInteraction L S Λ P) :
    localNorm κ (patchRestrict B Z) ≤ localNorm κ Z := by
  rw [localNorm_le_iff (localNorm_nonneg κ Z)]
  intro x hx
  calc
    ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
        Real.exp (κ * (X.card : ℝ)) * ‖patchRestrict B Z X‖
      ≤ ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
          Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ := by
        refine Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [patchRestrict_apply]
        exact (norm_inclusion_le _ _).trans (norm_expectation_le _ _)
    _ ≤ localNorm κ Z := sum_exp_mul_norm_le_localNorm κ Z hx

end PatchRestrict

/-! ### Non-vacuity on a two-site spin-1/2 system -/

/-- Non-vacuity witness on a two-site spin-1/2 system (`L = Fin 2`, `S = Fin 2`,
`Λ = Finset.univ`, `P = Finset.Nonempty`): there exist nonzero Hermitian labeled interactions
with nonzero commutator and strictly positive local norm. -/
theorem exists_nontrivial_two_site_spin_system :
    ∃ A W : LabeledInteraction (Fin 2) (Fin 2) Finset.univ Finset.Nonempty,
      A.IsHermitian ∧ W.IsHermitian ∧ A ≠ 0 ∧ W ≠ 0 ∧
        comm (fun {_ _} hX _ _ ↦ hX.mono Finset.subset_union_left) A W ≠ 0 ∧
        0 < localNorm 1 A := by
  let X₀ : Finset (Fin 2) := {0}
  let σx : Matrix (X₀ → Fin 2) (X₀ → Fin 2) ℂ :=
    Matrix.of fun σ τ ↦ if σ ≠ τ then 1 else 0
  let σz : Matrix (X₀ → Fin 2) (X₀ → Fin 2) ℂ :=
    Matrix.of fun σ τ ↦ if σ = τ then (if σ ⟨0, by simp [X₀]⟩ = 0 then 1 else -1) else 0
  let A : LabeledInteraction (Fin 2) (Fin 2) Finset.univ Finset.Nonempty :=
    ⟨fun X ↦ if h : X = X₀ then h ▸ σx else 0, fun X hX ↦ by
      have hne : X ≠ X₀ := by
        rintro rfl
        exact hX ⟨Finset.subset_univ _, Finset.singleton_nonempty 0⟩
      simp [hne]⟩
  let W : LabeledInteraction (Fin 2) (Fin 2) Finset.univ Finset.Nonempty :=
    ⟨fun X ↦ if h : X = X₀ then h ▸ σz else 0, fun X hX ↦ by
      have hne : X ≠ X₀ := by
        rintro rfl
        exact hX ⟨Finset.subset_univ _, Finset.singleton_nonempty 0⟩
      simp [hne]⟩
  have hAX₀ : A X₀ = σx := by simp [A]
  have hWX₀ : W X₀ = σz := by simp [W]
  let c0 : X₀ → Fin 2 := fun _ ↦ 0
  let c1 : X₀ → Fin 2 := fun _ ↦ 1
  have hc01 : c0 ≠ c1 := fun h ↦ by
    have := congrFun h ⟨0, by simp [X₀]⟩
    norm_num [c0, c1] at this
  have hA_herm : A.IsHermitian := by
    rw [LabeledInteraction.isHermitian_iff]
    intro X
    by_cases hX : X = X₀
    · subst hX
      rw [hAX₀]
      ext σ τ
      simp only [Matrix.conjTranspose_apply, σx, Matrix.of_apply]
      by_cases h : σ = τ
      · simp [h]
      · simp [h, Ne.symm h]
    · simp [A, hX]
  have hW_herm : W.IsHermitian := by
    rw [LabeledInteraction.isHermitian_iff]
    intro X
    by_cases hX : X = X₀
    · subst hX
      rw [hWX₀]
      ext σ τ
      simp only [Matrix.conjTranspose_apply, σz, Matrix.of_apply]
      by_cases h : σ = τ
      · subst h
        split_ifs <;> simp
      · simp [h, Ne.symm h]
    · simp [W, hX]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrArg (fun Z : LabeledInteraction _ _ _ _ ↦ Z X₀) h0) c0) c1
    simp [hAX₀, σx, hc01] at h1
  have hW_ne : W ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrArg (fun Z : LabeledInteraction _ _ _ _ ↦ Z X₀) h0) c0) c0
    simp [hWX₀, σz, c0] at h1
  have hcomm_ne :
      comm (fun {X Y} hX _ _ ↦ hX.mono Finset.subset_union_left) A W ≠ 0 := by
    intro h0
    have hcommX₀ :
        comm (fun {X Y} hX _ _ ↦ hX.mono Finset.subset_union_left) A W X₀ =
          σx * σz - σz * σx := by
      rw [comm_apply]
      rw [Finset.sum_eq_single (⟨X₀, Finset.mem_powerset.mpr (subset_refl X₀)⟩ : X₀.powerset)]
      · rw [Finset.sum_eq_single (⟨X₀, Finset.mem_powerset.mpr (subset_refl X₀)⟩ : X₀.powerset)]
        · simp [hAX₀, hWX₀, TauCeti.QuantumSpin.inclusion_self]
        · intro Y _ hYne
          have hY : Y.1 ≠ X₀ := fun h ↦ hYne (Subtype.ext h)
          simp [W, hY]
        · intro hnot
          exact absurd (Finset.mem_attach _ _) hnot
      · intro X _ hXne
        have hX : X.1 ≠ X₀ := fun h ↦ hXne (Subtype.ext h)
        simp [A, hX]
      · intro hnot
        exact absurd (Finset.mem_attach _ _) hnot
    have hmat : σx * σz - σz * σx = 0 := by
      rw [← hcommX₀, h0, LabeledInteraction.zero_apply]
    have hentry := congrFun (congrFun hmat c0) c1
    have hmul1 : (σx * σz) c0 c1 = -1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c1]
      · simp [σx, σz, hc01, c1]
      · intro ρ _ hρ
        simp [σz, hρ]
      · simp
    have hmul2 : (σz * σx) c0 c1 = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c0]
      · simp [σx, σz, hc01, c0]
      · intro ρ _ hρ
        simp [σz, hρ.symm]
      · simp
    simp only [Matrix.sub_apply, Matrix.zero_apply, hmul1, hmul2] at hentry
    norm_num at hentry
  have hnorm_pos : 0 < localNorm 1 A := by
    have hne : localNorm 1 A ≠ 0 := fun h0 ↦
      hA_ne ((localNorm_eq_zero_iff (fun _ h ↦ h) 1 A).mp h0)
    exact lt_of_le_of_ne (localNorm_nonneg 1 A) hne.symm
  exact ⟨A, W, hA_herm, hW_herm, hA_ne, hW_ne, hcomm_ne, hnorm_pos⟩

end QuantumSpin

end
