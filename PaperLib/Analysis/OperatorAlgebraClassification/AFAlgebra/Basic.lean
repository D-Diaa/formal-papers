module

public import PaperLib.Analysis.OperatorAlgebraClassification.ElliottClassification
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Intertwining
public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Algebra.Order.Star.Pi
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# Concrete Bratteli AF $C^*$-Algebras, Inductive Limit Cocones, and Tracial States

Constructs the canonical concrete approximately finite-dimensional (AF) $C^*$-algebra
`CStarAlgebra.BratteliAFAlgebra B` associated to a Bratteli diagram `B : Order.BratteliDiagram`
as the separated $C^*$-completion of the algebraic direct limit `CStarAlgebra.BratteliAlgLimit B`
of finite-dimensional multi-matrix stages `CStarAlgebra.BratteliStage B n` equipped with the
asymptotic $C^*$-seminorm `⨅ k ≥ n, ‖bratteliConnect B h x‖`.

## Main declarations

- **Stage system**: `BratteliStage`, `bratteliStep`, `bratteliConnect`, `norm_bratteliConnect_le`,
  `bratteliStep_isometry`, `bratteliConnect_isometry`.
- **Algebraic limit**: `BratteliAlgLimit`, `BratteliAlgLimit.ofStage`, `bratteliStageSeminorm`.
- **AF $C^*$-algebra & cocone**: `BratteliAFAlgebra`, `bratteliEmbed`, `norm_bratteliEmbed`,
  `bratteliEmbed_isometry`, `dense_iUnion_range_bratteliEmbed`,
  `isInductiveLimitCocone_bratteliAFAlgebra`, `nontrivial_bratteliAFAlgebra_iff`, `bratteliLift`,
  `existsUnique_bratteliLift`.
- **Tracial states $\simeq$ dimension states**: `bratteliMinProj`, `tracialStateOfWeightSeq`,
  `tracialStateSpaceEquivWeightSeq`, `tracialStateSpaceEquivDimensionState`,
  `nonempty_unique_tracialStateSpace_iff`, `instUniqueTracialStateSpaceStationaryAllOnes`,
  `exists_ne_tracialStateSpace_decoupledDyadic`.
-/

@[expose] public section
noncomputable section

open Filter UniformSpace
open scoped ComplexOrder Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Stage Multi-Matrix Algebras and Connecting Homomorphisms -/

section StageSystem

/-- The $n$-th finite-dimensional multi-matrix $C^*$-algebra stage of a Bratteli diagram `B`. -/
abbrev BratteliStage (B : Order.BratteliDiagram) (n : ℕ) : Type :=
  CStarMatrix.MultiMatrixCStar (B.stageDim n)

/-- Single-step Bratteli block-diagonal unital $*$-homomorphism from stage `k` to stage `k + 1`. -/
def bratteliStep (B : Order.BratteliDiagram) (k : ℕ) :
    BratteliStage B k →⋆ₐ[ℂ] BratteliStage B (k + 1) :=
  CStarMatrix.bratteliMultiMatrixHom (B.mult k) fun _ ↦ rfl

/-- Definitional unfolding of `CStarAlgebra.bratteliStep`. -/
lemma bratteliStep_def (B : Order.BratteliDiagram) (k : ℕ) :
    bratteliStep B k = CStarMatrix.bratteliMultiMatrixHom (B.mult k) (fun _ ↦ rfl) := rfl

/-- Coordinatewise evaluation of `CStarAlgebra.bratteliStep`. -/
@[simp, grind =] lemma bratteliStep_apply (B : Order.BratteliDiagram) (k : ℕ)
    (x : BratteliStage B k) (i : Fin (B.rank (k + 1))) :
    bratteliStep B k x i = CStarMatrix.bratteliRowHom (B.mult k i) (B.stageDim k) rfl x := rfl

/-- Iterated connecting unital $*$-homomorphism `BratteliStage B m →⋆ₐ[ℂ] BratteliStage B n`. -/
def bratteliConnect (B : Order.BratteliDiagram) :
    ∀ {m n : ℕ}, m ≤ n → (BratteliStage B m →⋆ₐ[ℂ] BratteliStage B n)
  | _, 0, h => (Nat.le_zero.mp h) ▸ StarAlgHom.id ℂ (BratteliStage B 0)
  | m, n + 1, h =>
    if hmn : m = n + 1 then hmn ▸ StarAlgHom.id ℂ (BratteliStage B (n + 1))
    else (bratteliStep B n).comp
      (bratteliConnect B (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)))

/-- Self-connecting Bratteli homomorphism `bratteliConnect B le_rfl` is the identity. -/
@[simp] lemma bratteliConnect_refl (B : Order.BratteliDiagram) (m : ℕ) :
    bratteliConnect B (le_refl m) = StarAlgHom.id ℂ (BratteliStage B m) := by
  cases m <;> simp [bratteliConnect]

/-- One-step connecting Bratteli homomorphism equals `bratteliStep B k`. -/
@[simp] lemma bratteliConnect_succ (B : Order.BratteliDiagram) (k : ℕ) :
    bratteliConnect B (Nat.le_succ k) = bratteliStep B k := by ext x i; simp [bratteliConnect]

/-- Functoriality of Bratteli connecting homomorphisms under composition. -/
lemma bratteliConnect_trans (B : Order.BratteliDiagram) {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (bratteliConnect B hnk).comp (bratteliConnect B hmn) = bratteliConnect B (hmn.trans hnk) := by
  induction k generalizing m n with
  | zero => obtain rfl := Nat.le_zero.mp hnk; obtain rfl := Nat.le_zero.mp hmn; rfl
  | succ k ih =>
    by_cases hnk' : n = k + 1
    · subst hnk'; rw [bratteliConnect_refl]; ext; rfl
    · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hnk hnk')
      have hmk' : m ≠ k + 1 := by omega
      simp only [bratteliConnect, hnk', ↓reduceDIte, hmk']
      exact StarAlgHom.ext fun x ↦ congrArg (bratteliStep B k) (DFunLike.congr_fun (ih hmn hle) x)

/-- Evaluation form of `CStarAlgebra.bratteliConnect_trans`. -/
@[simp] lemma bratteliConnect_apply_bratteliConnect (B : Order.BratteliDiagram) {m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k) (x : BratteliStage B m) :
    bratteliConnect B hnk (bratteliConnect B hmn x) = bratteliConnect B (hmn.trans hnk) x :=
  DFunLike.congr_fun (bratteliConnect_trans B hmn hnk) x

/-- The Bratteli connecting homomorphisms form a `DirectedSystem`. -/
instance instDirectedSystemBratteliConnect (B : Order.BratteliDiagram) :
    DirectedSystem (BratteliStage B) (fun _ _ h ↦ ⇑(bratteliConnect B h)) where
  map_self _ x := by simp [bratteliConnect_refl]
  map_map _ _ _ h₁ h₂ x := bratteliConnect_apply_bratteliConnect B h₁ h₂ x

/-- Every Bratteli connecting homomorphism is contractive. -/
theorem norm_bratteliConnect_le (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n)
    (x : BratteliStage B m) : ‖bratteliConnect B hmn x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bratteliConnect B hmn).toNonUnitalStarAlgHom x

/-- If every column of `B.mult k` has a positive entry, then `bratteliStep B k` is injective. -/
theorem bratteliStep_injective {B : Order.BratteliDiagram} {k : ℕ}
    (hcol : ∀ j : Fin (B.rank k), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j) :
    Function.Injective (bratteliStep B k) := by
  intro x y hxy; funext j; obtain ⟨i, hij⟩ := hcol j
  let e := CStarMatrix.bratteliBlockIndexEquiv (B.mult k i) (B.stageDim k) rfl
  let p : Σ j' : Fin (B.rank k), Fin (B.mult k i j') := ⟨j, ⟨0, hij⟩⟩
  refine CStarMatrix.ext fun a b ↦ ?_
  have hab := congrArg (fun M ↦ M (e ⟨p, a⟩) (e ⟨p, b⟩)) (congrFun hxy i)
  change Matrix.blockDiagonal' (fun q : (Σ j' : Fin (B.rank k), Fin (B.mult k i j')) ↦
      CStarMatrix.ofMatrix.symm (x q.1)) (e.symm (e ⟨p, a⟩)) (e.symm (e ⟨p, b⟩)) =
    Matrix.blockDiagonal' (fun q : (Σ j' : Fin (B.rank k), Fin (B.mult k i j')) ↦
      CStarMatrix.ofMatrix.symm (y q.1)) (e.symm (e ⟨p, a⟩)) (e.symm (e ⟨p, b⟩)) at hab
  simpa [p, Matrix.blockDiagonal'_apply_eq] using hab

/-- If every column of `B.mult k` has a positive entry, then `bratteliStep B k` is an isometry. -/
theorem bratteliStep_isometry {B : Order.BratteliDiagram} {k : ℕ}
    (hcol : ∀ j : Fin (B.rank k), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j) :
    Isometry (bratteliStep B k) :=
  NonUnitalStarAlgHom.isometry (bratteliStep B k).toNonUnitalStarAlgHom
    (bratteliStep_injective hcol)

/-- If no multiplicity matrix has a zero column, every `bratteliConnect B hmn` is injective. -/
theorem bratteliConnect_injective {B : Order.BratteliDiagram}
    (hcol : ∀ (k : ℕ) (j : Fin (B.rank k)), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j)
    {m n : ℕ} (hmn : m ≤ n) : Function.Injective (bratteliConnect B hmn) := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; simpa using Function.injective_id
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simpa using Function.injective_id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [← bratteliConnect_trans B hle (Nat.le_succ n), bratteliConnect_succ]
      exact (bratteliStep_injective (hcol n)).comp (ih hle)

/-- If no multiplicity matrix has a zero column, every `bratteliConnect B hmn` is an isometry. -/
theorem bratteliConnect_isometry {B : Order.BratteliDiagram}
    (hcol : ∀ (k : ℕ) (j : Fin (B.rank k)), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j)
    {m n : ℕ} (hmn : m ≤ n) : Isometry (bratteliConnect B hmn) :=
  NonUnitalStarAlgHom.isometry (bratteliConnect B hmn).toNonUnitalStarAlgHom
    (bratteliConnect_injective hcol hmn)

end StageSystem

/-! ### Section 2: Algebraic Direct Limit and Asymptotic $C^*$-Seminorm -/

section AlgebraicLimit

/-- The algebraic direct limit $\varinjlim_n A_n$ of the Bratteli multi-matrix stages, built on
Mathlib's `DirectLimit` and carrying the asymptotic $C^*$-seminorm prior to completion. -/
abbrev BratteliAlgLimit (B : Order.BratteliDiagram) : Type :=
  DirectLimit (BratteliStage B) (fun _ _ h ↦ bratteliConnect B h)

/-- Asymptotic $C^*$-seminorm `⨅ k ≥ n, ‖bratteliConnect B h x‖` on stage `n` of `B`. -/
def bratteliStageSeminorm (B : Order.BratteliDiagram) {n : ℕ} (x : BratteliStage B n) : ℝ :=
  ⨅ k : {k : ℕ // n ≤ k}, ‖bratteliConnect B k.2 x‖

/-- Definitional unfolding of `CStarAlgebra.bratteliStageSeminorm`. -/
lemma bratteliStageSeminorm_def (B : Order.BratteliDiagram) {n : ℕ} (x : BratteliStage B n) :
    bratteliStageSeminorm B x = ⨅ k : {k : ℕ // n ≤ k}, ‖bratteliConnect B k.2 x‖ := rfl

private lemma bddBelow_stageNorm (B : Order.BratteliDiagram) {n : ℕ} (x : BratteliStage B n) :
    BddBelow (Set.range fun k : {k : ℕ // n ≤ k} ↦ ‖bratteliConnect B k.2 x‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

/-- The asymptotic seminorm is bounded above by the stage operator norm. -/
lemma bratteliStageSeminorm_le_norm (B : Order.BratteliDiagram) {n : ℕ} (x : BratteliStage B n) :
    bratteliStageSeminorm B x ≤ ‖x‖ := by
  simpa [bratteliStageSeminorm, bratteliConnect_refl] using
    ciInf_le (bddBelow_stageNorm B x) ⟨n, le_rfl⟩

private lemma tendsto_stageNormSeq (B : Order.BratteliDiagram) {n : ℕ} (x : BratteliStage B n) :
    Tendsto (fun k : ℕ ↦ if h : n ≤ k then ‖bratteliConnect B h x‖ else 0) atTop
      (𝓝 (bratteliStageSeminorm B x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
  obtain ⟨⟨k₀, hk₀⟩, hk₀_lt⟩ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (bratteliStageSeminorm B x) hε)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hnk : n ≤ k := hk₀.trans hk
  have hlo : bratteliStageSeminorm B x ≤ ‖bratteliConnect B hnk x‖ :=
    ciInf_le (bddBelow_stageNorm B x) ⟨k, hnk⟩
  have hhi : ‖bratteliConnect B hnk x‖ ≤ ‖bratteliConnect B hk₀ x‖ := by
    rw [← bratteliConnect_apply_bratteliConnect B hk₀ hk x]; exact norm_bratteliConnect_le B hk _
  simp only [hnk, ↓reduceDIte, Real.dist_eq]; rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

/-- The asymptotic seminorm is invariant under Bratteli connecting homomorphisms. -/
@[simp] lemma bratteliStageSeminorm_connect (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n)
    (x : BratteliStage B m) :
    bratteliStageSeminorm B (bratteliConnect B hmn x) = bratteliStageSeminorm B x :=
  tendsto_nhds_unique (tendsto_stageNormSeq B (bratteliConnect B hmn x)) <|
    (tendsto_stageNormSeq B x).congr' <|
      eventually_atTop.mpr ⟨n, fun _ hnk ↦ by simp [hnk, hmn.trans hnk]⟩

/-- The asymptotic seminorm of `0` vanishes. -/
lemma bratteliStageSeminorm_zero (B : Order.BratteliDiagram) (n : ℕ) :
    bratteliStageSeminorm B (0 : BratteliStage B n) = 0 :=
  tendsto_nhds_unique (tendsto_stageNormSeq B (0 : BratteliStage B n)) <|
    tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨n, fun _ hnk ↦ by simp [hnk]⟩

namespace BratteliAlgLimit

/-- Canonical stage inclusion `BratteliStage B n →⋆ₐ[ℂ] BratteliAlgLimit B`. -/
def ofStage (B : Order.BratteliDiagram) (n : ℕ) :
    BratteliStage B n →⋆ₐ[ℂ] BratteliAlgLimit B where
  __ := DirectLimit.Algebra.of (BratteliStage B) (fun _ _ h ↦ bratteliConnect B h) n
  map_star' _ := rfl

/-- Stage inclusions commute with Bratteli connecting homomorphisms. -/
@[simp] lemma ofStage_connect (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n)
    (x : BratteliStage B m) : ofStage B n (bratteliConnect B hmn x) = ofStage B m x :=
  DirectLimit.mk_apply (f := fun _ _ h ↦ bratteliConnect B h) m n x hmn

/-- Additive group seminorm on `BratteliAlgLimit B` induced by `bratteliStageSeminorm`. -/
def addGroupSeminorm (B : Order.BratteliDiagram) : AddGroupSeminorm (BratteliAlgLimit B) where
  toFun := DirectLimit.lift (fun _ _ h ↦ bratteliConnect B h) (fun _ ↦ bratteliStageSeminorm B)
    fun _ _ h x ↦ (bratteliStageSeminorm_connect B h x).symm
  map_zero' := by
    rw [DirectLimit.zero_def (f := fun _ _ h ↦ bratteliConnect B h) 0, DirectLimit.lift_def]
    exact bratteliStageSeminorm_zero B 0
  add_le' := DirectLimit.induction₂ _ fun n a b ↦ by
    rw [DirectLimit.add_def, DirectLimit.lift_def, DirectLimit.lift_def, DirectLimit.lift_def]
    exact le_of_tendsto_of_tendsto (tendsto_stageNormSeq B (a + b))
      ((tendsto_stageNormSeq B a).add (tendsto_stageNormSeq B b)) <|
      eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_add_le]⟩
  neg' := DirectLimit.induction _ fun n a ↦ by
    rw [DirectLimit.neg_def, DirectLimit.lift_def, DirectLimit.lift_def]
    exact tendsto_nhds_unique (tendsto_stageNormSeq B (-a)) <|
      (tendsto_stageNormSeq B a).congr' <| eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h]⟩

/-- Seminormed additive commutative group structure on `BratteliAlgLimit B`. -/
instance instSeminormedAddCommGroup (B : Order.BratteliDiagram) :
    SeminormedAddCommGroup (BratteliAlgLimit B) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (BratteliAlgLimit B) _ (addGroupSeminorm B)

/-- Norm of a stage element in `BratteliAlgLimit B` equals its asymptotic seminorm. -/
@[simp] lemma norm_ofStage (B : Order.BratteliDiagram) (n : ℕ) (x : BratteliStage B n) :
    ‖ofStage B n x‖ = bratteliStageSeminorm B x := rfl

/-- Seminormed ring structure on `BratteliAlgLimit B`. -/
instance instSeminormedRing (B : Order.BratteliDiagram) :
    SeminormedRing (BratteliAlgLimit B) where
  __ : SeminormedAddCommGroup (BratteliAlgLimit B) := inferInstance
  __ : Ring (BratteliAlgLimit B) := inferInstance
  norm_mul_le := DirectLimit.induction₂ _ fun n a b ↦ by
    rw [DirectLimit.mul_def]
    exact le_of_tendsto_of_tendsto (tendsto_stageNormSeq B (a * b))
      ((tendsto_stageNormSeq B a).mul (tendsto_stageNormSeq B b)) <|
      eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_mul_le]⟩

/-- Complex normed space structure on `BratteliAlgLimit B`. -/
instance instNormedSpace (B : Order.BratteliDiagram) : NormedSpace ℂ (BratteliAlgLimit B) where
  __ : Module ℂ (BratteliAlgLimit B) := inferInstance
  norm_smul_le c := DirectLimit.induction _ fun n a ↦ by
    rw [DirectLimit.smul_def]
    exact (tendsto_nhds_unique (tendsto_stageNormSeq B (c • a)) <|
      ((tendsto_stageNormSeq B a).const_mul ‖c‖).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_smul]⟩).le

/-- Uniform continuity of scalar multiplication by constants on `BratteliAlgLimit B`. -/
instance instUniformContinuousConstSMul (B : Order.BratteliDiagram) :
    UniformContinuousConstSMul ℂ (BratteliAlgLimit B) where
  uniformContinuous_const_smul c := (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]; exact norm_smul_le c (x - y)).uniformContinuous

/-- Isometric star operation on `BratteliAlgLimit B`. -/
instance instNormedStarGroup (B : Order.BratteliDiagram) :
    NormedStarGroup (BratteliAlgLimit B) where
  norm_star_le := DirectLimit.induction _ fun n a ↦ by
    rw [DirectLimit.star_def]
    exact (tendsto_nhds_unique (tendsto_stageNormSeq B (star a)) <|
      (tendsto_stageNormSeq B a).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, map_star]⟩).le

/-- The asymptotic seminorm on `BratteliAlgLimit B` satisfies the $C^*$-identity. -/
lemma norm_star_mul_self (B : Order.BratteliDiagram) (x : BratteliAlgLimit B) :
    ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  induction x using DirectLimit.induction with
  | ih n a =>
    rw [DirectLimit.star_def, DirectLimit.mul_def]
    exact tendsto_nhds_unique (tendsto_stageNormSeq B (star a * a)) <|
      ((tendsto_stageNormSeq B a).mul (tendsto_stageNormSeq B a)).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by
          simp only [h, ↓reduceDIte, map_mul, map_star, CStarRing.norm_star_mul_self]⟩

end BratteliAlgLimit
end AlgebraicLimit

/-! ### Section 3: Concrete Bratteli AF $C^*$-Algebra, Cocone, and Universal Property -/

section AFAlgebra

/-- The canonical unital AF $C^*$-algebra associated to a Bratteli diagram `B`, constructed as the
separated completion of `BratteliAlgLimit B` in its asymptotic $C^*$-seminorm. -/
abbrev BratteliAFAlgebra (B : Order.BratteliDiagram) : Type :=
  UniformSpace.Completion (BratteliAlgLimit B)

/-- Normed complex algebra structure on `BratteliAFAlgebra B`. -/
instance instNormedAlgebraBratteliAFAlgebra (B : Order.BratteliDiagram) :
    NormedAlgebra ℂ (BratteliAFAlgebra B) where
  __ : Algebra ℂ (BratteliAFAlgebra B) := inferInstance
  norm_smul_le := norm_smul_le

/-- $C^*$-ring structure on `BratteliAFAlgebra B`. -/
instance instCStarRingBratteliAFAlgebra (B : Order.BratteliDiagram) :
    CStarRing (BratteliAFAlgebra B) :=
  Completion.cstarRing fun x ↦ (BratteliAlgLimit.norm_star_mul_self B x).ge

/-- Complex $*$-module structure on `BratteliAFAlgebra B`. -/
instance instStarModuleBratteliAFAlgebra (B : Order.BratteliDiagram) :
    StarModule ℂ (BratteliAFAlgebra B) where
  star_smul c x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star)
    | ih a =>
      rw [← Completion.coe_smul, ← Completion.coe_star, ← Completion.coe_star,
        ← Completion.coe_smul, star_smul]

/-- Unital complex $C^*$-algebra structure on `BratteliAFAlgebra B`. -/
instance instCStarAlgebraBratteliAFAlgebra (B : Order.BratteliDiagram) :
    CStarAlgebra (BratteliAFAlgebra B) where

/-- Spectral partial order on `BratteliAFAlgebra B`. -/
instance instPartialOrderBratteliAFAlgebra (B : Order.BratteliDiagram) :
    PartialOrder (BratteliAFAlgebra B) := CStarAlgebra.spectralOrder (BratteliAFAlgebra B)

/-- Spectral star-ordered ring structure on `BratteliAFAlgebra B`. -/
instance instStarOrderedRingBratteliAFAlgebra (B : Order.BratteliDiagram) :
    StarOrderedRing (BratteliAFAlgebra B) := CStarAlgebra.spectralOrderedRing (BratteliAFAlgebra B)

private lemma completion_ext_un {B : Order.BratteliDiagram} {Y : Type*} [UniformSpace Y]
    [T2Space Y] [CompleteSpace Y] {f : BratteliAlgLimit B → Y} (hf : UniformContinuous f)
    {op₁ : BratteliAFAlgebra B → BratteliAFAlgebra B} {op₂ : Y → Y} (h1 : Continuous op₁)
    (h2 : Continuous op₂)
    (hfg : ∀ u : BratteliAlgLimit B, Completion.extension f (op₁ u) = op₂ (f u))
    (x : BratteliAFAlgebra B) :
    Completion.extension f (op₁ x) = op₂ (Completion.extension f x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp Completion.continuous_extension)
  | ih u => rw [hfg u, Completion.extension_coe hf]

private lemma completion_ext_bin {B : Order.BratteliDiagram} {Y : Type*} [UniformSpace Y]
    [T2Space Y] [CompleteSpace Y] {f : BratteliAlgLimit B → Y} (hf : UniformContinuous f)
    {op₁ : BratteliAFAlgebra B → BratteliAFAlgebra B → BratteliAFAlgebra B} {op₂ : Y → Y → Y}
    (h1 : Continuous fun p : BratteliAFAlgebra B × BratteliAFAlgebra B ↦ op₁ p.1 p.2)
    (h2 : Continuous fun p : Y × Y ↦ op₂ p.1 p.2)
    (hfg : ∀ u v : BratteliAlgLimit B, Completion.extension f (op₁ u v) = op₂ (f u) (f v))
    (x y : BratteliAFAlgebra B) : Completion.extension f (op₁ x y) =
      op₂ (Completion.extension f x) (Completion.extension f y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp ((Completion.continuous_extension.comp continuous_fst).prodMk
        (Completion.continuous_extension.comp continuous_snd)))
  | ih u v => rw [hfg u v, Completion.extension_coe hf, Completion.extension_coe hf]

/-- Canonical stage-$n$ unital $*$-homomorphism `BratteliStage B n →⋆ₐ[ℂ] BratteliAFAlgebra B`. -/
def bratteliEmbed (B : Order.BratteliDiagram) (n : ℕ) :
    BratteliStage B n →⋆ₐ[ℂ] BratteliAFAlgebra B where
  toFun x := (BratteliAlgLimit.ofStage B n x : BratteliAFAlgebra B)
  map_one' := by rw [map_one]; exact Completion.coe_one (α := BratteliAlgLimit B)
  map_mul' _ _ := by rw [map_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [map_zero]; exact Completion.coe_zero (α := BratteliAlgLimit B)
  map_add' _ _ := by rw [map_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Completion.coe_smul, Completion.coe_one (α := BratteliAlgLimit B)]
  map_star' _ := by rw [map_star]; exact Completion.coe_star _

/-- Definitional unfolding of `CStarAlgebra.bratteliEmbed`. -/
lemma bratteliEmbed_def (B : Order.BratteliDiagram) (n : ℕ) (x : BratteliStage B n) :
    bratteliEmbed B n x = (BratteliAlgLimit.ofStage B n x : BratteliAFAlgebra B) := rfl

/-- Stage embeddings commute with the Bratteli connecting homomorphisms. -/
@[simp, grind =] lemma bratteliEmbed_bratteliConnect (B : Order.BratteliDiagram) {m n : ℕ}
    (hmn : m ≤ n) (x : BratteliStage B m) :
    bratteliEmbed B n (bratteliConnect B hmn x) = bratteliEmbed B m x :=
  congrArg ((↑) : BratteliAlgLimit B → BratteliAFAlgebra B)
    (BratteliAlgLimit.ofStage_connect B hmn x)

/-- Norm formula for a stage element inside `BratteliAFAlgebra B`. -/
lemma norm_bratteliEmbed (B : Order.BratteliDiagram) (n : ℕ) (x : BratteliStage B n) :
    ‖bratteliEmbed B n x‖ = ⨅ k : {k : ℕ // n ≤ k}, ‖bratteliConnect B k.2 x‖ :=
  Completion.norm_coe (BratteliAlgLimit.ofStage B n x)

/-- Every stage embedding `bratteliEmbed B n` is contractive. -/
lemma norm_bratteliEmbed_le (B : Order.BratteliDiagram) (n : ℕ) (x : BratteliStage B n) :
    ‖bratteliEmbed B n x‖ ≤ ‖x‖ :=
  (norm_bratteliEmbed B n x).le.trans (bratteliStageSeminorm_le_norm B x)

/-- If no multiplicity matrix has a zero column, every `bratteliEmbed B n` is an isometry. -/
theorem bratteliEmbed_isometry {B : Order.BratteliDiagram}
    (hcol : ∀ (k : ℕ) (j : Fin (B.rank k)), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j)
    (n : ℕ) : Isometry (bratteliEmbed B n) := by
  refine AddMonoidHomClass.isometry_of_norm (bratteliEmbed B n) fun x ↦ ?_
  rw [norm_bratteliEmbed]
  have hconst : ∀ k : {k : ℕ // n ≤ k}, ‖bratteliConnect B k.2 x‖ = ‖x‖ := fun k ↦
    NonUnitalStarAlgHom.norm_map (bratteliConnect B k.2).toNonUnitalStarAlgHom
      (bratteliConnect_injective hcol k.2) x
  have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩; simp_rw [hconst, ciInf_const]

/-- If no multiplicity matrix has a zero column, every `bratteliEmbed B n` is injective. -/
theorem bratteliEmbed_injective {B : Order.BratteliDiagram}
    (hcol : ∀ (k : ℕ) (j : Fin (B.rank k)), ∃ i : Fin (B.rank (k + 1)), 1 ≤ B.mult k i j)
    (n : ℕ) : Function.Injective (bratteliEmbed B n) := (bratteliEmbed_isometry hcol n).injective

/-- The union of the images of all finite stages is norm-dense in `BratteliAFAlgebra B`. -/
theorem dense_iUnion_range_bratteliEmbed (B : Order.BratteliDiagram) :
    Dense (⋃ n : ℕ, Set.range (bratteliEmbed B n)) := by
  rw [show (⋃ n : ℕ, Set.range (bratteliEmbed B n)) =
      Set.range ((↑) : BratteliAlgLimit B → BratteliAFAlgebra B) from Set.ext fun _ ↦ by
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨n, x, hx⟩ ↦ ⟨BratteliAlgLimit.ofStage B n x, hx⟩,
      fun ⟨w, hw⟩ ↦ by obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ w; exact ⟨n, x, hw⟩⟩]
  exact Completion.denseRange_coe

/-- `(BratteliStage B, bratteliConnect B, BratteliAFAlgebra B, bratteliEmbed B)` is a canonical
$C^*$-inductive limit cocone in the sense of `PaperLib.CStarAlgebra.IsInductiveLimitCocone`. -/
theorem isInductiveLimitCocone_bratteliAFAlgebra (B : Order.BratteliDiagram) :
    PaperLib.CStarAlgebra.IsInductiveLimitCocone
      (fun _ _ h ↦ (bratteliConnect B h).toNonUnitalStarAlgHom)
      (fun n ↦ (bratteliEmbed B n).toNonUnitalStarAlgHom) :=
  ⟨fun _ _ h a ↦ bratteliEmbed_bratteliConnect B h a,
   fun n a ↦ norm_bratteliEmbed B n a, dense_iUnion_range_bratteliEmbed B⟩

/-- Exact characterization of nontriviality of `BratteliAFAlgebra B`: it is nontrivial iff every
stage has at least one nonzero matrix block. -/
theorem nontrivial_bratteliAFAlgebra_iff (B : Order.BratteliDiagram) :
    Nontrivial (BratteliAFAlgebra B) ↔ ∀ k : ℕ, ∃ i : Fin (B.rank k), 1 ≤ B.stageDim k i := by
  refine ⟨fun _ k ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have : Subsingleton (BratteliStage B k) := ⟨fun _ _ ↦ funext fun i ↦
      CStarMatrix.ext fun a _ ↦ (Nat.not_lt_zero a.1 (by have := hnot i; omega)).elim⟩
    exact one_ne_zero (α := BratteliAFAlgebra B) <| by
      rw [← map_one (bratteliEmbed B k), ← map_zero (bratteliEmbed B k),
        Subsingleton.elim (1 : BratteliStage B k) 0]
  · have hnorm1 : ∀ k : ℕ, ‖(1 : BratteliStage B k)‖ = 1 := fun k ↦ by
      obtain ⟨i, hi⟩ := hpos k
      have hne : (1 : BratteliStage B k) ≠ 0 := fun h10 ↦ by
        have h00 := congrArg (fun x : BratteliStage B k ↦ x i ⟨0, hi⟩ ⟨0, hi⟩) h10; simp at h00
      have hsq : ‖(1 : BratteliStage B k)‖ * ‖(1 : BratteliStage B k)‖ =
          ‖(1 : BratteliStage B k)‖ := by
        simpa using (CStarRing.norm_star_mul_self (x := (1 : BratteliStage B k))).symm
      nlinarith [norm_pos_iff.mpr hne]
    have h1 : ‖(1 : BratteliAFAlgebra B)‖ = 1 := by
      rw [← map_one (bratteliEmbed B 0), norm_bratteliEmbed]
      have : Nonempty {k : ℕ // 0 ≤ k} := ⟨⟨0, le_rfl⟩⟩; simp [hnorm1]
    exact ⟨⟨1, 0, fun h10 ↦ by rw [h10, norm_zero] at h1; norm_num at h1⟩⟩

/-- Every unital Bratteli diagram with nonempty stages yields a nontrivial `BratteliAFAlgebra B`. -/
theorem nontrivial_bratteliAFAlgebra_of_isUnital {B : Order.BratteliDiagram} (hB : B.IsUnital)
    (hr : ∀ k : ℕ, 0 < B.rank k) : Nontrivial (BratteliAFAlgebra B) :=
  (nontrivial_bratteliAFAlgebra_iff B).mpr fun k ↦ ⟨⟨0, hr k⟩, B.one_le_stageDim hB k ⟨0, hr k⟩⟩

/-- Unital $*$-homomorphisms out of `BratteliAFAlgebra B` are uniquely determined on stages. -/
theorem bratteliAFAlgebra_hom_ext {B : Order.BratteliDiagram} {A : Type*} [CStarAlgebra A]
    {ψ₁ ψ₂ : BratteliAFAlgebra B →⋆ₐ[ℂ] A}
    (h : ∀ (n : ℕ) (x : BratteliStage B n), ψ₁ (bratteliEmbed B n x) = ψ₂ (bratteliEmbed B n x)) :
    ψ₁ = ψ₂ := StarAlgHom.ext fun z ↦ by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)
  | ih w => obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ w; exact h n x

/-- Non-unital $*$-homomorphisms out of `BratteliAFAlgebra B` are uniquely determined on stages. -/
theorem bratteliAFAlgebra_nonUnitalHom_ext {B : Order.BratteliDiagram} {A : Type*}
    [NonUnitalCStarAlgebra A] {ψ₁ ψ₂ : BratteliAFAlgebra B →⋆ₙₐ[ℂ] A}
    (h : ∀ (n : ℕ) (x : BratteliStage B n), ψ₁ (bratteliEmbed B n x) = ψ₂ (bratteliEmbed B n x)) :
    ψ₁ = ψ₂ := NonUnitalStarAlgHom.ext fun z ↦ by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)
  | ih w => obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ w; exact h n x

section UniversalProperty
variable (B : Order.BratteliDiagram) {A : Type*} [CStarAlgebra A]
  (φ : ∀ n : ℕ, BratteliStage B n →⋆ₐ[ℂ] A)
  (hφ : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : BratteliStage B m), φ n (bratteliConnect B hmn x) = φ m x)

/-- Algebraic direct-limit descent of a compatible family of stage $*$-homomorphisms. -/
def bratteliAlgLift : BratteliAlgLimit B →⋆ₐ[ℂ] A where
  __ := DirectLimit.Algebra.lift (BratteliStage B) (fun _ _ h ↦ bratteliConnect B h) A
    (fun n ↦ (φ n).toAlgHom) (fun _ _ h x ↦ hφ h x)
  map_star' := DirectLimit.lift_star (f := fun _ _ h ↦ bratteliConnect B h) φ
    fun _ _ h x ↦ (hφ h x).symm

private lemma lipschitzWith_bratteliAlgLift : LipschitzWith 1 (bratteliAlgLift B φ hφ) := by
  refine LipschitzWith.of_dist_le_mul <| DirectLimit.induction₂ _ fun m a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, DirectLimit.sub_def]
  change ‖φ m (a - b)‖ ≤ bratteliStageSeminorm B (a - b)
  rw [bratteliStageSeminorm_def]; have : Nonempty {k : ℕ // m ≤ k} := ⟨⟨m, le_rfl⟩⟩
  refine le_ciInf fun k ↦ ?_
  rw [← hφ k.2 (a - b)]; exact NonUnitalStarAlgHom.norm_apply_le (φ k.1).toNonUnitalStarAlgHom _

/-- **Universal property of `BratteliAFAlgebra B`**: any compatible family of unital
$*$-homomorphisms `φ n : BratteliStage B n →⋆ₐ[ℂ] A` into a unital $C^*$-algebra `A` extends
uniquely to a unital $*$-homomorphism `BratteliAFAlgebra B →⋆ₐ[ℂ] A`. -/
def bratteliLift : BratteliAFAlgebra B →⋆ₐ[ℂ] A :=
  { toFun := Completion.extension (bratteliAlgLift B φ hφ)
    map_one' := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      rw [← Completion.coe_one (α := BratteliAlgLimit B), Completion.extension_coe huc, map_one]
    map_zero' := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      rw [← Completion.coe_zero (α := BratteliAlgLimit B), Completion.extension_coe huc, map_zero]
    map_add' x y := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      exact completion_ext_bin huc continuous_add continuous_add
        (fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]) x y
    map_mul' x y := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      exact completion_ext_bin huc continuous_mul continuous_mul
        (fun _ _ ↦ by rw [← Completion.coe_mul, Completion.extension_coe huc, map_mul]) x y
    commutes' c := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      rw [Algebra.algebraMap_eq_smul_one, ← Completion.coe_one (α := BratteliAlgLimit B),
        ← Completion.coe_smul, Completion.extension_coe huc, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    map_star' x := by
      have huc := (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
      exact completion_ext_un huc continuous_star continuous_star
        (fun _ ↦ by rw [← Completion.coe_star, Completion.extension_coe huc, map_star]) x }

/-- Evaluation of `bratteliLift` on a stage embedding recovers `φ n`. -/
@[simp, grind =] lemma bratteliLift_bratteliEmbed (n : ℕ) (x : BratteliStage B n) :
    bratteliLift B φ hφ (bratteliEmbed B n x) = φ n x :=
  Completion.extension_coe (lipschitzWith_bratteliAlgLift B φ hφ).uniformContinuous
    (BratteliAlgLimit.ofStage B n x)

/-- Composition of `bratteliLift` with `bratteliEmbed B n` equals `φ n`. -/
lemma bratteliLift_comp_bratteliEmbed (n : ℕ) :
    (bratteliLift B φ hφ).comp (bratteliEmbed B n) = φ n :=
  StarAlgHom.ext fun x ↦ bratteliLift_bratteliEmbed B φ hφ n x

include hφ in
/-- Existence and uniqueness of the universal extension `BratteliAFAlgebra B →⋆ₐ[ℂ] A`. -/
theorem existsUnique_bratteliLift :
    ∃! Ψ : BratteliAFAlgebra B →⋆ₐ[ℂ] A, ∀ n : ℕ, Ψ.comp (bratteliEmbed B n) = φ n :=
  ⟨bratteliLift B φ hφ, bratteliLift_comp_bratteliEmbed B φ hφ, fun Ψ hΨ ↦
    bratteliAFAlgebra_hom_ext fun n x ↦ by rw [bratteliLift_bratteliEmbed, ← hΨ n]; rfl⟩

end UniversalProperty
end AFAlgebra

/-! ### Section 4: Tracial States ↔ Dimension States Isomorphism and Concrete Witnesses -/

section TracialStates

private lemma trace_bratteliRowHom {m : ℕ} (row c : Fin m → ℕ) {B : ℕ}
    (hrow : ∑ j, row j * c j = B) (x : CStarMatrix.MultiMatrixCStar c) :
    (CStarMatrix.ofMatrix.symm (CStarMatrix.bratteliRowHom row c hrow x)).trace =
      ∑ j : Fin m, (row j : ℂ) * (CStarMatrix.ofMatrix.symm (x j)).trace := by
  let e := CStarMatrix.bratteliBlockIndexEquiv row c hrow
  simp only [Matrix.trace, Matrix.diag_apply]
  calc ∑ b : Fin B, CStarMatrix.bratteliRowHom row c hrow x b b
      = ∑ s : (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1)),
          Matrix.blockDiagonal' (fun p : (Σ j : Fin m, Fin (row j)) ↦
            CStarMatrix.ofMatrix.symm (x p.1)) s s := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ j : Fin m, ∑ _ : Fin (row j), ∑ l : Fin (c j), x j l l := by
        simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply_eq,
          CStarMatrix.ofMatrix_symm_apply]
    _ = ∑ j : Fin m, (row j : ℂ) * ∑ l : Fin (c j), CStarMatrix.ofMatrix.symm (x j) l l :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

private lemma trace_nonneg_of_nonneg {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) ℂ} (hM : 0 ≤ M) :
    0 ≤ (CStarMatrix.ofMatrix.symm M).trace := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_nonneg fun a _ ↦ ?_
  change 0 ≤ ∑ b : Fin k, star (R b a) * R b a
  exact Finset.sum_nonneg fun b _ ↦ star_mul_self_nonneg (R b a)

section WeightToTrace
variable {B : Order.BratteliDiagram} (w : Order.SimplicialWeightSeq B.rank B.intMult B.intInitDim)

private lemma sum_weight_mul_stageDim (k : ℕ) :
    ∑ i : Fin (B.rank k), w.1 k i * (B.stageDim k i : ℝ) = 1 := by
  induction k with
  | zero => simpa using w.2.2.2
  | succ k ih =>
    calc ∑ i : Fin (B.rank (k + 1)), w.1 (k + 1) i * (B.stageDim (k + 1) i : ℝ)
        = ∑ i, ∑ j, (w.1 (k + 1) i * (B.mult k i j : ℝ)) * (B.stageDim k j : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Order.BratteliDiagram.stageDim_succ, Matrix.mulVec, dotProduct,
              Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, (B.mult k i j : ℝ) * w.1 (k + 1) i) * (B.stageDim k j : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j, w.1 k j * (B.stageDim k j : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          have hw := congrFun (w.2.2.1 k) j
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
            Order.BratteliDiagram.intMult_apply, Int.cast_natCast] at hw; rw [hw]
      _ = 1 := ih

/-- Stage-$k$ tracial state on `BratteliStage B k` induced by a projective weight sequence `w`. -/
def stageTraceOfWeight (k : ℕ) : BratteliStage B k →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun x := ∑ i : Fin (B.rank k), (w.1 k i : ℂ) * (CStarMatrix.ofMatrix.symm (x i)).trace
      map_add' x y := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (w.1 k i : ℂ) *
            (CStarMatrix.ofMatrix.symm (x i) + CStarMatrix.ofMatrix.symm (y i)).trace = _
        rw [Matrix.trace_add, mul_add]
      map_smul' c x := by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (w.1 k i : ℂ) * (c • CStarMatrix.ofMatrix.symm (x i)).trace = _
        rw [Matrix.trace_smul, smul_eq_mul]; ring }
    fun x hx ↦ by
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Complex.nonneg_iff.mpr ⟨w.2.1 k i, rfl⟩) (trace_nonneg_of_nonneg (hx i))

private lemma stageTraceOfWeight_isTracialState (k : ℕ) :
    (stageTraceOfWeight w k).IsTracialState :=
  ⟨by change ∑ i : Fin (B.rank k), (w.1 k i : ℂ) *
        (1 : Matrix (Fin (B.stageDim k i)) (Fin (B.stageDim k i)) ℂ).trace = 1
      simp only [Matrix.trace_one, Fintype.card_fin]; exact_mod_cast sum_weight_mul_stageDim w k,
   fun x y ↦ by
     change ∑ i, (w.1 k i : ℂ) *
         (CStarMatrix.ofMatrix.symm (x i) * CStarMatrix.ofMatrix.symm (y i)).trace =
       ∑ i, (w.1 k i : ℂ) *
         (CStarMatrix.ofMatrix.symm (y i) * CStarMatrix.ofMatrix.symm (x i)).trace
     exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Matrix.trace_mul_comm _ _)⟩

private lemma stageTraceOfWeight_connect {m n : ℕ} (hmn : m ≤ n) (x : BratteliStage B m) :
    stageTraceOfWeight w n (bratteliConnect B hmn x) = stageTraceOfWeight w m x := by
  have hstep : ∀ (k : ℕ) (a : BratteliStage B k),
      stageTraceOfWeight w (k + 1) (bratteliStep B k a) = stageTraceOfWeight w k a := fun k a ↦ by
    change ∑ i : Fin (B.rank (k + 1)), (w.1 (k + 1) i : ℂ) *
        (CStarMatrix.ofMatrix.symm
          (CStarMatrix.bratteliRowHom (B.mult k i) (B.stageDim k) rfl a)).trace =
      ∑ j : Fin (B.rank k), (w.1 k j : ℂ) * (CStarMatrix.ofMatrix.symm (a j)).trace
    simp_rw [trace_bratteliRowHom, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw := congrFun (w.2.2.1 k) j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Order.BratteliDiagram.intMult_apply, Int.cast_natCast] at hw
    have hwc : (∑ i : Fin (B.rank (k + 1)), (B.mult k i j : ℂ) * (w.1 (k + 1) i : ℂ)) =
        (w.1 k j : ℂ) := by exact_mod_cast hw
    rw [← hwc, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; simp
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [← bratteliConnect_apply_bratteliConnect B hle (Nat.le_succ n), bratteliConnect_succ,
        hstep, ih hle]

/-- Algebraic direct-limit trace linear functional induced by a projective weight sequence `w`. -/
def algTraceOfWeight : BratteliAlgLimit B →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ (BratteliStage B) (fun _ _ h ↦ bratteliConnect B h)
    (fun k ↦ (stageTraceOfWeight w k).toLinearMap)
    (fun _ _ h x ↦ by exact stageTraceOfWeight_connect w h x)

private lemma lipschitzWith_algTraceOfWeight : LipschitzWith 1 (algTraceOfWeight w) := by
  refine LipschitzWith.of_dist_le_mul <| DirectLimit.induction₂ _ fun m a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, DirectLimit.sub_def]
  change ‖stageTraceOfWeight w m (a - b)‖ ≤ bratteliStageSeminorm B (a - b)
  rw [bratteliStageSeminorm_def]; have : Nonempty {k : ℕ // m ≤ k} := ⟨⟨m, le_rfl⟩⟩
  refine le_ciInf fun k ↦ ?_
  rw [← stageTraceOfWeight_connect w k.2 (a - b)]
  let φ : BratteliStage B k.1 →P[ℂ] ℂ :=
    PositiveContinuousLinearMap.ofClass (stageTraceOfWeight w k.1)
  have hnorm : ‖(φ : BratteliStage B k.1 →L[ℂ] ℂ)‖ = 1 :=
    Complex.ofReal_injective (φ.ofReal_opNorm_eq_map_one.trans
      (stageTraceOfWeight_isTracialState w k.1).map_one)
  simpa [φ, hnorm] using (φ : BratteliStage B k.1 →L[ℂ] ℂ).le_opNorm (bratteliConnect B k.2 (a - b))

/-- Canonical tracial state on `BratteliAFAlgebra B` induced by a projective weight sequence `w`. -/
def tracialStateOfWeightSeq : TracialStateSpace (BratteliAFAlgebra B) :=
  let φ : BratteliAFAlgebra B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    { toFun := Completion.extension (algTraceOfWeight w)
      map_add' x y := by
        have huc := (lipschitzWith_algTraceOfWeight w).uniformContinuous
        exact completion_ext_bin huc continuous_add continuous_add
          (fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]) x y
      map_smul' c x := by
        have huc := (lipschitzWith_algTraceOfWeight w).uniformContinuous
        exact completion_ext_un huc (continuous_const_smul c) (continuous_const_smul c)
          (fun _ ↦ by rw [← Completion.coe_smul, Completion.extension_coe huc, map_smul]) x }
    fun a ha ↦ by
      have huc := (lipschitzWith_algTraceOfWeight w).uniformContinuous
      obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha; clear ha
      change 0 ≤ Completion.extension (algTraceOfWeight w) (star x * x)
      induction x using Completion.induction_on with
      | hp =>
        have hcl : IsClosed {z : ℂ | 0 ≤ z} := by
          rw [show {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} from
            Set.ext fun z ↦ by simp [Complex.nonneg_iff, eq_comm]]
          exact (isClosed_Ici.preimage Complex.continuous_re).inter
            (isClosed_singleton.preimage Complex.continuous_im)
        exact hcl.preimage (Completion.continuous_extension.comp
          (continuous_star.mul (continuous_id (X := BratteliAFAlgebra B))))
      | ih u =>
        obtain ⟨k, b, rfl⟩ := DirectLimit.exists_eq_mk _ u
        rw [← Completion.coe_star, ← Completion.coe_mul, DirectLimit.star_def, DirectLimit.mul_def,
          Completion.extension_coe huc]
        exact (stageTraceOfWeight w k).map_nonneg (star_mul_self_nonneg b)
  TracialStateSpace.ofTracialState φ
    ⟨by change Completion.extension (algTraceOfWeight w) (1 : BratteliAFAlgebra B) = 1
        rw [← Completion.coe_one (α := BratteliAlgLimit B),
          Completion.extension_coe (lipschitzWith_algTraceOfWeight w).uniformContinuous,
          DirectLimit.one_def (f := fun _ _ h ↦ bratteliConnect B h) 0]
        exact (stageTraceOfWeight_isTracialState w 0).map_one,
     fun x y ↦ by
       have huc := (lipschitzWith_algTraceOfWeight w).uniformContinuous
       change Completion.extension (algTraceOfWeight w) (x * y) =
         Completion.extension (algTraceOfWeight w) (y * x)
       induction x, y using Completion.induction_on₂ with
       | hp =>
         exact isClosed_eq (Completion.continuous_extension.comp continuous_mul)
           (Completion.continuous_extension.comp (continuous_snd.mul continuous_fst))
       | ih u v =>
         obtain ⟨k, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ u v
         rw [← Completion.coe_mul, ← Completion.coe_mul, DirectLimit.mul_def, DirectLimit.mul_def,
           Completion.extension_coe huc, Completion.extension_coe huc]
         exact (stageTraceOfWeight_isTracialState w k).map_mul_comm a b⟩

/-- Evaluating `tracialStateOfWeightSeq w` on an embedded stage element recovers the weighted
matrix trace sum. -/
@[simp, grind =] lemma tracialStateOfWeightSeq_apply_embed (k : ℕ) (x : BratteliStage B k) :
    (tracialStateOfWeightSeq w : WeakDual ℂ (BratteliAFAlgebra B)) (bratteliEmbed B k x) =
      ∑ i : Fin (B.rank k), (w.1 k i : ℂ) * (CStarMatrix.ofMatrix.symm (x i)).trace := by
  change Completion.extension (algTraceOfWeight w) (BratteliAlgLimit.ofStage B k x) = _
  exact Completion.extension_coe (lipschitzWith_algTraceOfWeight w).uniformContinuous _

end WeightToTrace

/-- Minimal rank-`1` $*$-projection in the `i`-th matrix summand of stage `k`. -/
def bratteliMinProj {B : Order.BratteliDiagram} (hB : B.IsUnital) (k : ℕ)
    (i : Fin (B.rank k)) : BratteliStage B k :=
  Pi.single i (CStarMatrix.stdBasis ⟨0, B.one_le_stageDim hB k i⟩ ⟨0, B.one_le_stageDim hB k i⟩)

/-- Every `bratteliMinProj hB k i` is a $*$-projection in `BratteliStage B k`. -/
lemma isStarProjection_bratteliMinProj {B : Order.BratteliDiagram} (hB : B.IsUnital) (k : ℕ)
    (i : Fin (B.rank k)) : IsStarProjection (bratteliMinProj hB k i) :=
  ⟨funext fun j ↦ by
     by_cases h : j = i
     · subst h; simp [bratteliMinProj, CStarMatrix.stdBasis_mul]
     · simp [bratteliMinProj, h],
   funext fun j ↦ by
     by_cases h : j = i
     · subst h; simp [bratteliMinProj, CStarMatrix.star_stdBasis]
     · simp [bratteliMinProj, h]⟩

private lemma trace_bratteliMinProj {B : Order.BratteliDiagram} (hB : B.IsUnital) (k : ℕ)
    (i j : Fin (B.rank k)) :
    (CStarMatrix.ofMatrix.symm (bratteliMinProj hB k i j)).trace = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single ⟨0, B.one_le_stageDim hB k j⟩
      (fun _ _ hb ↦ by simp [bratteliMinProj, hb.symm]) (by simp)]
    simp [bratteliMinProj]
  · simp only [hji, ↓reduceIte, bratteliMinProj, Pi.single_eq_of_ne hji]
    change (0 : Matrix (Fin (B.stageDim k j)) (Fin (B.stageDim k j)) ℂ).trace = 0; simp

private lemma trace_bratteliStep_minProj {B : Order.BratteliDiagram} (hB : B.IsUnital) (k : ℕ)
    (i : Fin (B.rank (k + 1))) (j : Fin (B.rank k)) :
    (CStarMatrix.ofMatrix.symm (bratteliStep B k (bratteliMinProj hB k j) i)).trace =
      (B.mult k i j : ℂ) :=
  (trace_bratteliRowHom (B.mult k i) (B.stageDim k) rfl (bratteliMinProj hB k j)).trans <| by
    simp only [trace_bratteliMinProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

private lemma multiMatrix_tracial_eq_sum {m : ℕ} {c : Fin m → ℕ} (hc : ∀ i, 1 ≤ c i)
    (φ : CStarMatrix.MultiMatrixCStar c →ₚ[ℂ] ℂ) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (x : CStarMatrix.MultiMatrixCStar c) :
    φ x = ∑ i : Fin m,
      ((φ (Pi.single i (CStarMatrix.stdBasis ⟨0, hc i⟩ ⟨0, hc i⟩))).re : ℂ) *
        (CStarMatrix.ofMatrix.symm (x i)).trace := by
  let E : ∀ i : Fin m, Fin (c i) → Fin (c i) → CStarMatrix.MultiMatrixCStar c :=
    fun i a b ↦ Pi.single i (CStarMatrix.stdBasis a b)
  have hE_mul : ∀ (i : Fin m) (a b d e : Fin (c i)),
      E i a b * E i d e = if b = d then E i a e else 0 := fun i a b d e ↦ funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; by_cases hbd : b = d <;> simp [E, hbd, CStarMatrix.stdBasis_mul]
    · by_cases hbd : b = d <;> simp [E, hbd, Pi.single_eq_of_ne hji]
  have hE_eval : ∀ (i : Fin m) (a b : Fin (c i)),
      φ (E i a b) = if a = b then φ (E i ⟨0, hc i⟩ ⟨0, hc i⟩) else 0 := fun i a b ↦ by
    rw [show E i a b = E i a ⟨0, hc i⟩ * E i ⟨0, hc i⟩ b by simp [hE_mul], hφ, hE_mul]
    by_cases hab : a = b <;> simp [hab, Ne.symm]
  have hdecomp : x = ∑ i : Fin m, ∑ a : Fin (c i), ∑ b : Fin (c i), (x i a b) • E i a b := by
    funext j; simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [E, Pi.single_eq_of_ne hij.symm]) (by simp)]
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis (x j)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [E]
  have hreal (i : Fin m) :
      φ (E i ⟨0, hc i⟩ ⟨0, hc i⟩) = ((φ (E i ⟨0, hc i⟩ ⟨0, hc i⟩)).re : ℂ) := by
    have hself : E i ⟨0, hc i⟩ ⟨0, hc i⟩ =
        star (E i ⟨0, hc i⟩ ⟨0, hc i⟩) * E i ⟨0, hc i⟩ ⟨0, hc i⟩ := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [E, CStarMatrix.star_stdBasis, CStarMatrix.stdBasis_mul]
      · simp [E, hji]
    exact Complex.ext rfl (by
      simp [(Complex.nonneg_iff.mp (φ.map_nonneg (hself ▸ star_mul_self_nonneg _))).2])
  conv_lhs => rw [hdecomp]; simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hreal i]; simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hE_eval i a b, Ne.symm hba]) (by simp)]
  simp [hE_eval i a a, mul_comm]

private def pullbackStageTrace {B : Order.BratteliDiagram}
    (τ : TracialStateSpace (BratteliAFAlgebra B)) (k : ℕ) : BratteliStage B k →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    (τ.toPositiveLinearMap.toLinearMap.comp (bratteliEmbed B k).toAlgHom.toLinearMap)
    fun x hx ↦ by
      choose y hy using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hx i)
      rw [show x = star y * y from funext hy]
      change 0 ≤ τ.toPositiveLinearMap (bratteliEmbed B k (star y * y))
      rw [map_mul, map_star]; exact τ.toPositiveLinearMap.map_nonneg (star_mul_self_nonneg _)

private lemma pullbackStageTrace_mul_comm {B : Order.BratteliDiagram}
    (τ : TracialStateSpace (BratteliAFAlgebra B)) (k : ℕ) (x y : BratteliStage B k) :
    pullbackStageTrace τ k (x * y) = pullbackStageTrace τ k (y * x) := by
  change τ.toPositiveLinearMap (bratteliEmbed B k (x * y)) =
    τ.toPositiveLinearMap (bratteliEmbed B k (y * x))
  rw [map_mul (bratteliEmbed B k), map_mul (bratteliEmbed B k),
    τ.toPositiveLinearMap_isTracialState.map_mul_comm]

/-- Weight sequence extracted from a tracial state `τ` on `BratteliAFAlgebra B`. -/
def weightSeqOfTracialState {B : Order.BratteliDiagram} (hB : B.IsUnital)
    (τ : TracialStateSpace (BratteliAFAlgebra B)) :
    Order.SimplicialWeightSeq B.rank B.intMult B.intInitDim :=
  ⟨fun k i ↦ (τ.toPositiveLinearMap (bratteliEmbed B k (bratteliMinProj hB k i))).re,
   ⟨fun k i ↦ by
      have hp := (isStarProjection_bratteliMinProj hB k i).map (bratteliEmbed B k)
      exact (Complex.nonneg_iff.mp (τ.toPositiveLinearMap.map_nonneg hp.nonneg)).1,
    fun k ↦ funext fun j ↦ by
      have hstep : pullbackStageTrace τ (k + 1) (bratteliStep B k (bratteliMinProj hB k j)) =
          pullbackStageTrace τ k (bratteliMinProj hB k j) := by
        change τ.toPositiveLinearMap (bratteliEmbed B (k + 1) (bratteliStep B k _)) =
          τ.toPositiveLinearMap (bratteliEmbed B k _)
        rw [← bratteliConnect_succ, bratteliEmbed_bratteliConnect]
      have hre := congrArg Complex.re <| hstep.symm.trans <|
        multiMatrix_tracial_eq_sum (B.one_le_stageDim hB (k + 1)) (pullbackStageTrace τ (k + 1))
          (pullbackStageTrace_mul_comm τ (k + 1)) (bratteliStep B k (bratteliMinProj hB k j))
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      change ∑ i : Fin (B.rank (k + 1)), (B.mult k i j : ℝ) *
          (τ.toPositiveLinearMap (bratteliEmbed B (k + 1) (bratteliMinProj hB (k + 1) i))).re =
        (pullbackStageTrace τ k (bratteliMinProj hB k j)).re
      rw [hre]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_bratteliStep_minProj hB k i j, Complex.natCast_re, mul_comm]; rfl,
    by
      have h1 : pullbackStageTrace τ 0 1 = 1 := by
        change τ.toPositiveLinearMap (bratteliEmbed B 0 1) = 1
        rw [map_one, τ.toPositiveLinearMap_isTracialState.map_one]
      have hre := congrArg Complex.re <|
        (multiMatrix_tracial_eq_sum (B.one_le_stageDim hB 0) (pullbackStageTrace τ 0)
          (pullbackStageTrace_mul_comm τ 0) 1).symm.trans h1
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.one_re] at hre
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hre
      have htri : (CStarMatrix.ofMatrix.symm ((1 : BratteliStage B 0) i)).trace =
          (B.initDim i : ℂ) := by
        change (1 : Matrix (Fin (B.initDim i)) (Fin (B.initDim i)) ℂ).trace = _; simp
      rw [htri, Complex.natCast_re]; rfl⟩⟩

/-- Canonical bijection between `TracialStateSpace (BratteliAFAlgebra B)` and projective
nonnegative weight sequences `Order.SimplicialWeightSeq B.rank B.intMult B.intInitDim`. -/
def tracialStateSpaceEquivWeightSeq {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    TracialStateSpace (BratteliAFAlgebra B) ≃
      Order.SimplicialWeightSeq B.rank B.intMult B.intInitDim where
  toFun := weightSeqOfTracialState hB
  invFun := tracialStateOfWeightSeq
  left_inv τ := TracialStateSpace.ext fun z ↦ by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (map_continuous _) (map_continuous _)
    | ih u =>
      obtain ⟨k, x, rfl⟩ := DirectLimit.exists_eq_mk _ u
      change (tracialStateOfWeightSeq (weightSeqOfTracialState hB τ) :
          WeakDual ℂ (BratteliAFAlgebra B)) (bratteliEmbed B k x) =
        (τ : WeakDual ℂ (BratteliAFAlgebra B)) (bratteliEmbed B k x)
      rw [tracialStateOfWeightSeq_apply_embed, ← TracialStateSpace.toPositiveLinearMap_apply]
      exact (multiMatrix_tracial_eq_sum (B.one_le_stageDim hB k)
        (pullbackStageTrace τ k) (pullbackStageTrace_mul_comm τ k) x).symm
  right_inv w := Subtype.ext <| funext fun k ↦ funext fun i ↦ by
    change ((tracialStateOfWeightSeq w).toPositiveLinearMap
      (bratteliEmbed B k (bratteliMinProj hB k i))).re = w.1 k i
    rw [TracialStateSpace.toPositiveLinearMap_apply, tracialStateOfWeightSeq_apply_embed]
    simp only [trace_bratteliMinProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Complex.ofReal_re]

/-- Forward evaluation of `tracialStateSpaceEquivWeightSeq hB` at stage `k` and vertex `i`. -/
@[simp, grind =] lemma tracialStateSpaceEquivWeightSeq_apply {B : Order.BratteliDiagram}
    (hB : B.IsUnital) (τ : TracialStateSpace (BratteliAFAlgebra B)) (k : ℕ) (i : Fin (B.rank k)) :
    (tracialStateSpaceEquivWeightSeq hB τ).1 k i =
      ((τ : WeakDual ℂ (BratteliAFAlgebra B)) (bratteliEmbed B k (bratteliMinProj hB k i))).re :=
  congrArg Complex.re (TracialStateSpace.toPositiveLinearMap_apply τ _)

/-- Inverse evaluation of `tracialStateSpaceEquivWeightSeq hB` on an embedded stage element. -/
@[simp, grind =] lemma tracialStateSpaceEquivWeightSeq_symm_apply_embed {B : Order.BratteliDiagram}
    (hB : B.IsUnital) (w : Order.SimplicialWeightSeq B.rank B.intMult B.intInitDim) (k : ℕ)
    (x : BratteliStage B k) :
    ((tracialStateSpaceEquivWeightSeq hB).symm w : WeakDual ℂ (BratteliAFAlgebra B))
        (bratteliEmbed B k x) =
      ∑ i : Fin (B.rank k), (w.1 k i : ℂ) * (CStarMatrix.ofMatrix.symm (x i)).trace :=
  tracialStateOfWeightSeq_apply_embed w k x

/-- **Tracial states ↔ Dimension states isomorphism**: `TracialStateSpace (BratteliAFAlgebra B)`
is in canonical bijection with `Order.DimensionState B.orderUnit`. -/
def tracialStateSpaceEquivDimensionState {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    TracialStateSpace (BratteliAFAlgebra B) ≃ Order.DimensionState B.orderUnit :=
  (tracialStateSpaceEquivWeightSeq hB).trans B.dimensionStateEquivWeightSeq.symm

/-- Evaluation of `tracialStateSpaceEquivDimensionState hB τ` on a stage-`k` basis generator. -/
@[simp, grind =] lemma tracialStateSpaceEquivDimensionState_apply_single
    {B : Order.BratteliDiagram} (hB : B.IsUnital)
    (τ : TracialStateSpace (BratteliAFAlgebra B)) (k : ℕ) (i : Fin (B.rank k)) :
    (tracialStateSpaceEquivDimensionState hB τ).1 (B.stageOrderHom k (Pi.single i 1)) =
      ((τ : WeakDual ℂ (BratteliAFAlgebra B)) (bratteliEmbed B k (bratteliMinProj hB k i))).re := by
  dsimp [tracialStateSpaceEquivDimensionState]
  rw [B.dimensionStateEquivWeightSeq_symm_apply,
    Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
  simp

/-- Subsingleton tracial state space $\iff$ subsingleton dimension state space. -/
theorem subsingleton_tracialStateSpace_iff {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    Subsingleton (TracialStateSpace (BratteliAFAlgebra B)) ↔
      Subsingleton (Order.DimensionState B.orderUnit) :=
  (tracialStateSpaceEquivDimensionState hB).subsingleton_congr

/-- Nonempty tracial state space $\iff$ nonempty dimension state space. -/
theorem nonempty_tracialStateSpace_iff {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    Nonempty (TracialStateSpace (BratteliAFAlgebra B)) ↔
      Nonempty (Order.DimensionState B.orderUnit) :=
  (tracialStateSpaceEquivDimensionState hB).nonempty_congr

/-- `BratteliAFAlgebra B` admits a unique tracial state iff `(B.DimensionGroup, B.orderUnit)`
admits a unique dimension state. -/
theorem nonempty_unique_tracialStateSpace_iff {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    Nonempty (Unique (TracialStateSpace (BratteliAFAlgebra B))) ↔
      Nonempty (Unique (Order.DimensionState B.orderUnit)) :=
  (tracialStateSpaceEquivDimensionState hB).uniqueCongr.nonempty_congr

/-! ### Concrete `[Nontrivial]` Witnesses -/

/-- `BratteliAFAlgebra Order.stationaryAllOnesBratteli` is nontrivial. -/
instance instNontrivialStationaryAllOnesAFAlgebra :
    Nontrivial (BratteliAFAlgebra Order.stationaryAllOnesBratteli) :=
  nontrivial_bratteliAFAlgebra_of_isUnital Order.isUnital_stationaryAllOnesBratteli fun _ ↦
    Nat.zero_lt_two

/-- Positive witness: `BratteliAFAlgebra Order.stationaryAllOnesBratteli` admits a unique tracial
state (with weight sequence `w k i = (1 / 2) ^ (k + 1)`). -/
instance instUniqueTracialStateSpaceStationaryAllOnes :
    Unique (TracialStateSpace (BratteliAFAlgebra Order.stationaryAllOnesBratteli)) := by
  let w₀ : Order.SimplicialWeightSeq Order.stationaryAllOnesBratteli.rank
      Order.stationaryAllOnesBratteli.intMult Order.stationaryAllOnesBratteli.intInitDim :=
    ⟨fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1),
     ⟨fun _ _ ↦ by positivity,
      fun k ↦ funext fun _ ↦ by
        change ∑ _ : Fin 2, (((1 : ℕ) : ℤ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1)
        rw [Fin.sum_univ_two, pow_succ]; norm_num; ring,
      by change ∑ _ : Fin 2, (1 / 2 : ℝ) ^ 1 * (((1 : ℕ) : ℤ) : ℝ) = 1
         rw [Fin.sum_univ_two]; norm_num⟩⟩
  let e := tracialStateSpaceEquivWeightSeq Order.isUnital_stationaryAllOnesBratteli
  refine ⟨⟨e.symm w₀⟩, fun τ ↦ e.injective ?_⟩
  change e τ = e (e.symm w₀); rw [Equiv.apply_symm_apply]; set w := e τ
  let i0 (k : ℕ) : Fin (Order.stationaryAllOnesBratteli.rank k) := ⟨0, Nat.zero_lt_two⟩
  let i1 (k : ℕ) : Fin (Order.stationaryAllOnesBratteli.rank k) := ⟨1, Nat.one_lt_two⟩
  have heq (k : ℕ) : w.1 k (i0 k) = w.1 k (i1 k) :=
    (congrFun (w.2.2.1 k) (i0 k)).symm.trans (congrFun (w.2.2.1 k) (i1 k))
  have hval (k : ℕ) : w.1 k (i0 k) = (1 / 2 : ℝ) ^ (k + 1) := by
    induction k with
    | zero =>
      have h := w.2.2.2; change ∑ j : Fin 2, w.1 0 j * (((1 : ℕ) : ℤ) : ℝ) = 1 at h
      rw [Fin.sum_univ_two] at h; norm_num at h
      change w.1 0 (i0 0) + w.1 0 (i1 0) = 1 at h; linarith [heq 0]
    | succ k ih =>
      have h := congrFun (w.2.2.1 k) (i0 k)
      change ∑ j : Fin 2, (((1 : ℕ) : ℤ) : ℝ) * w.1 (k + 1) j = w.1 k (i0 k) at h
      rw [Fin.sum_univ_two] at h; norm_num at h
      change w.1 (k + 1) (i0 (k + 1)) + w.1 (k + 1) (i1 (k + 1)) = w.1 k (i0 k) at h
      rw [pow_succ]; linarith [heq (k + 1)]
  refine Subtype.ext <| funext fun k ↦ funext fun i ↦ ?_
  fin_cases i
  · exact hval k
  · exact (heq k).symm.trans (hval k)

/-- `BratteliAFAlgebra Order.decoupledDyadicBratteli` is nontrivial. -/
instance instNontrivialDecoupledDyadicAFAlgebra :
    Nontrivial (BratteliAFAlgebra Order.decoupledDyadicBratteli) :=
  nontrivial_bratteliAFAlgebra_of_isUnital Order.isUnital_decoupledDyadicBratteli fun _ ↦
    Nat.zero_lt_two

private def decoupledWeightSeq (idx : ℕ) (hidx : idx = 0 ∨ idx = 1) :
    Order.SimplicialWeightSeq Order.decoupledDyadicBratteli.rank
      Order.decoupledDyadicBratteli.intMult Order.decoupledDyadicBratteli.intInitDim :=
  ⟨fun k i ↦ if i.1 = idx then (1 / 2 : ℝ) ^ k else 0,
   ⟨fun _ i ↦ by by_cases hi : i.1 = idx <;> simp [hi],
    fun k ↦ funext fun i ↦ by
      change ∑ j : Fin 2, (((if j.1 = i.1 then (2 : ℕ) else 0 : ℕ) : ℤ) : ℝ) *
        (if j.1 = idx then (1 / 2 : ℝ) ^ (k + 1) else 0) = if i.1 = idx then (1 / 2 : ℝ) ^ k else 0
      rw [Fin.sum_univ_two]
      have h2pow : (2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
      rcases hidx with rfl | rfl <;> fin_cases i <;> norm_num <;> exact h2pow,
    by change ∑ j : Fin 2, (if j.1 = idx then (1 / 2 : ℝ) ^ 0 else 0) * (((1 : ℕ) : ℤ) : ℝ) = 1
       rw [Fin.sum_univ_two]; rcases hidx with rfl | rfl <;> norm_num⟩⟩

/-- Negative uniqueness witness: `BratteliAFAlgebra Order.decoupledDyadicBratteli` admits two
distinct tracial states. -/
theorem exists_ne_tracialStateSpace_decoupledDyadic :
    ∃ τ₁ τ₂ : TracialStateSpace (BratteliAFAlgebra Order.decoupledDyadicBratteli), τ₁ ≠ τ₂ := by
  let e := tracialStateSpaceEquivWeightSeq Order.isUnital_decoupledDyadicBratteli
  refine ⟨e.symm (decoupledWeightSeq 0 (Or.inl rfl)),
    e.symm (decoupledWeightSeq 1 (Or.inr rfl)), fun h ↦ ?_⟩
  have hw := congrArg (fun w : Order.SimplicialWeightSeq _ _ _ ↦ w.1 0 ⟨0, Nat.zero_lt_two⟩)
    (e.symm.injective h)
  change (1 / 2 : ℝ) ^ 0 = 0 at hw; norm_num at hw

/-- `TracialStateSpace (BratteliAFAlgebra Order.decoupledDyadicBratteli)` is not a subsingleton. -/
theorem not_subsingleton_tracialStateSpace_decoupledDyadic :
    ¬ Subsingleton (TracialStateSpace (BratteliAFAlgebra Order.decoupledDyadicBratteli)) := by
  intro hsub; obtain ⟨τ₁, τ₂, hne⟩ := exists_ne_tracialStateSpace_decoupledDyadic
  exact hne (hsub.elim τ₁ τ₂)

end TracialStates
end CStarAlgebra
