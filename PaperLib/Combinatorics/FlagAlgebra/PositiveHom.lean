module

public import PaperLib.Combinatorics.FlagAlgebra.Algebra
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Flag Algebras: Positive Homomorphisms, Compact Topology, and Razborov's Limit Characterization

Positive algebra homomorphisms $\mathrm{Hom}^+(\mathcal{A}^\sigma, \mathbb{R})$ on Razborov's flag
algebra $\mathcal{A}^\sigma$, their compact Hausdorff second-countable profile topology,
Razborov's bijective correspondence between positive homomorphisms and limits of convergent
$\sigma$-flag sequences, and the semantic non-negativity cone and preorder on $\mathcal{A}^\sigma$,
proved under standard Lean axioms.

## Main declarations

- Positive homomorphisms and simplex bounds: `FlagAlgebra.PositiveHom`,
  `FlagAlgebra.PositiveHom.instFunLike`, `FlagAlgebra.PositiveHom.instRingHomClass`,
  `FlagAlgebra.PositiveHom.instAlgHomClass`, `FlagAlgebra.PositiveHom.ext`,
  `FlagAlgebra.PositiveHom.map_ofFlag_nonneg`, `FlagAlgebra.PositiveHom.sum_map_ofFlag_eq_one`,
  `FlagAlgebra.PositiveHom.map_ofFlag_le_one`, `FlagAlgebra.PositiveHom.map_ofFlag_mem_Icc`.
- Compact Hausdorff second-countable topology and evaluation algebra homomorphism:
  `FlagAlgebra.PositiveHom.toProfile`, `FlagAlgebra.PositiveHom.toProfile_injective`,
  `FlagAlgebra.isClosed_range_toProfile`, `FlagAlgebra.instTopologicalSpacePositiveHom`,
  `FlagAlgebra.instT2SpacePositiveHom`, `FlagAlgebra.instCompactSpacePositiveHom`,
  `FlagAlgebra.instSecondCountableTopologyPositiveHom`, `FlagAlgebra.PositiveHom.evalAlgHom`,
  `FlagAlgebra.evalAlgHom_range_separatesPoints`.
- Convergent flag sequences and Razborov's characterization:
  `FlagAlgebra.FlagSeq`, `FlagAlgebra.FlagSeq.Increases`, `FlagAlgebra.FlagSeq.flagDensitySeq`,
  `FlagAlgebra.FlagSeq.ConvergesTo`, `FlagAlgebra.flagSeq_limit_mem_positiveHom`,
  `FlagAlgebra.positiveHom_as_flagSeq_limit`, `FlagAlgebra.exists_convergent_subseq`.
- Semantic cone, semantic preorder, and semidefinite quadratic forms:
  `FlagAlgebra.semanticCone`, `FlagAlgebra.instLEFlagAlg`, `FlagAlgebra.instPreorderFlagAlg`,
  `FlagAlgebra.ofFlag_mem_semanticCone`, `FlagAlgebra.sq_mem_semanticCone`,
  `FlagAlgebra.add_mem_semanticCone`, `FlagAlgebra.smul_mem_semanticCone`,
  `FlagAlgebra.mul_mem_semanticCone`, `FlagAlgebra.quadraticForm_mem_semanticCone`.
- Non-vacuity and separation witnesses:
  `FlagAlgebra.instNonemptyPositiveHom`, `FlagAlgebra.neg_one_notMem_semanticCone`,
  `FlagAlgebra.exists_ne_positiveHom_emptyType`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph Topology

namespace FlagAlgebra

/-! ### 1. Positive algebra homomorphisms $\mathrm{Hom}^+(\mathcal{A}^\sigma, \mathbb{R})$ -/

/-- A positive algebra homomorphism $\varphi \in \mathrm{Hom}^+(\mathcal{A}^\sigma, \mathbb{R})$:
an $\mathbb{R}$-algebra homomorphism $\mathcal{A}^\sigma \to \mathbb{R}$ taking non-negative values
on every $\sigma$-flag basis element `ofFlag F`. -/
@[expose] def PositiveHom {k : ℕ} (σ : SimpleGraph (Fin k)) : Type :=
  { φ : FlagAlg σ →ₐ[ℝ] ℝ // ∀ {n : ℕ} (F : FlagClass σ n), 0 ≤ φ (ofFlag F) }

namespace PositiveHom

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- Coercion of a positive homomorphism to a function `FlagAlg σ → ℝ`. -/
instance instFunLike : FunLike (PositiveHom σ) (FlagAlg σ) ℝ where
  coe φ := φ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `PositiveHom σ` is a class of ring homomorphisms `FlagAlg σ →+* ℝ`. -/
instance instRingHomClass : RingHomClass (PositiveHom σ) (FlagAlg σ) ℝ where
  map_mul φ := φ.1.map_mul'
  map_one φ := φ.1.map_one'
  map_add φ := φ.1.map_add'
  map_zero φ := φ.1.map_zero'

/-- `PositiveHom σ` is a class of `ℝ`-algebra homomorphisms `FlagAlg σ →ₐ[ℝ] ℝ`. -/
instance instAlgHomClass : AlgHomClass (PositiveHom σ) ℝ (FlagAlg σ) ℝ where
  commutes φ r := φ.1.commutes' r

@[simp] lemma coe_mk (φ : FlagAlg σ →ₐ[ℝ] ℝ)
    (hφ : ∀ {n : ℕ} (F : FlagClass σ n), 0 ≤ φ (ofFlag F)) (f : FlagAlg σ) :
    ((⟨φ, hφ⟩ : PositiveHom σ) : FlagAlg σ → ℝ) f = φ f := rfl

@[simp] lemma coe_val (φ : PositiveHom σ) (f : FlagAlg σ) : φ.1 f = φ f := rfl

/-- Two positive homomorphisms are equal if they agree on all elements of `FlagAlg σ`. -/
@[ext]
theorem ext {φ ψ : PositiveHom σ} (h : ∀ f : FlagAlg σ, φ f = ψ f) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Two positive homomorphisms are equal if they agree on all flag basis elements `ofFlag F`. -/
theorem ext_ofFlag {φ ψ : PositiveHom σ}
    (h : ∀ {n : ℕ} (F : FlagClass σ n), φ (ofFlag F) = ψ (ofFlag F)) : φ = ψ := by
  ext f
  have hlin : φ.1.toLinearMap = ψ.1.toLinearMap := FlagAlg.linearMap_ext h
  exact LinearMap.congr_fun hlin f

/-- Every positive homomorphism maps flag basis elements `ofFlag F` into `[0, ∞)`. -/
theorem map_ofFlag_nonneg (φ : PositiveHom σ) {n : ℕ} (F : FlagClass σ n) :
    0 ≤ φ (ofFlag F) :=
  φ.2 F

/-- At every level `n : ℕ`, the values `φ (ofFlag F)` over `F : FlagClass σ n` form a probability
distribution summing to `1`. -/
theorem sum_map_ofFlag_eq_one (φ : PositiveHom σ) (n : ℕ) :
    ∑ F : FlagClass σ n, φ (ofFlag F) = 1 := by
  have hone : (1 : FlagAlg σ) = ∑ F : FlagClass σ n, ofFlag F := by
    rw [one_def, ofFlag_eq_sum_density (typeFlagClass σ) (Nat.zero_le n)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [FlagAlg.density_typeFlagClass F, one_smul]
  calc
    ∑ F : FlagClass σ n, φ (ofFlag F) = φ (∑ F : FlagClass σ n, ofFlag F) := (map_sum φ _ _).symm
    _ = φ 1 := by rw [← hone]
    _ = 1 := map_one φ

/-- Every positive homomorphism is bounded above by `1` on flag basis elements `ofFlag F`. -/
theorem map_ofFlag_le_one (φ : PositiveHom σ) {n : ℕ} (F : FlagClass σ n) :
    φ (ofFlag F) ≤ 1 := by
  rw [← φ.sum_map_ofFlag_eq_one n]
  exact Finset.single_le_sum (fun G _ ↦ φ.map_ofFlag_nonneg G) (Finset.mem_univ F)

/-- Every positive homomorphism maps flag basis elements `ofFlag F` into `[0, 1]`. -/
theorem map_ofFlag_mem_Icc (φ : PositiveHom σ) {n : ℕ} (F : FlagClass σ n) :
    φ (ofFlag F) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨φ.map_ofFlag_nonneg F, φ.map_ofFlag_le_one F⟩

end PositiveHom

/-! ### 2. Compact Hausdorff second-countable topology on `PositiveHom σ` -/

section ProfileTopology

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Construct a `PositiveHom σ` from a coordinate evaluation `a : FormalFlag σ → ℝ` satisfying
non-negativity, one-step chain-rule compatibility, normalization on `typeFlagClass σ`, and
pair-density multiplicativity. -/
private def mkPositiveHomOfEval (a : FormalFlag σ → ℝ)
    (ha_nonneg : ∀ p : FormalFlag σ, 0 ≤ a p)
    (ha_chain : ∀ {n : ℕ} (F : FlagClass σ n),
      a ⟨n, F⟩ = ∑ H : FlagClass σ (n + 1), F.density H * a ⟨n + 1, H⟩)
    (ha_one : a ⟨0, typeFlagClass σ⟩ = 1)
    (ha_mul : ∀ {n₁ n₂ : ℕ} (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂),
      a ⟨n₁, F₁⟩ * a ⟨n₂, F₂⟩ =
        ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * a ⟨n₁ + n₂, G⟩) :
    PositiveHom σ := by
  have heval : ∀ {n : ℕ} (F : FlagClass σ n),
      a ⟨n, F⟩ = ∑ H : FlagClass σ (n + 1), F.density H • a ⟨n + 1, H⟩ := fun F ↦ by
    simpa [smul_eq_mul] using ha_chain F
  let L : FlagAlg σ →ₗ[ℝ] ℝ := FlagAlg.lift (fun {n} F ↦ a ⟨n, F⟩) heval
  have hL : ∀ {n : ℕ} (F : FlagClass σ n), L (ofFlag F) = a ⟨n, F⟩ := fun F ↦
    FlagAlg.lift_ofFlag (fun {n} F ↦ a ⟨n, F⟩) heval F
  have hL_one : L 1 = 1 := by rw [one_def, hL, ha_one]
  have hL_mul : ∀ x y : FlagAlg σ, L (x * y) = L x * L y := fun x y ↦ by
    rcases FlagAlg.exists_rep_level x with ⟨n₁, cx, rfl⟩
    rcases FlagAlg.exists_rep_level y with ⟨n₂, cy, rfl⟩
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun F₂ _ ↦ Finset.sum_congr rfl fun F₁ _ ↦ ?_
    rw [ofFlag_mul_ofFlag, map_sum]
    have hsum : ∑ G : FlagClass σ (n₁ + n₂), L (F₁.pairDensity F₂ G • ofFlag G) =
        a ⟨n₁, F₁⟩ * a ⟨n₂, F₂⟩ := by
      rw [ha_mul F₁ F₂]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [map_smul, smul_eq_mul, hL]
    rw [hsum, hL, hL]
    ring
  refine ⟨AlgHom.ofLinearMap L hL_one hL_mul, fun F ↦ ?_⟩
  change L (ofFlag F) ≥ 0
  rw [hL]
  exact ha_nonneg ⟨_, F⟩

private lemma mkPositiveHomOfEval_ofFlag (a : FormalFlag σ → ℝ)
    (ha_nonneg : ∀ p : FormalFlag σ, 0 ≤ a p)
    (ha_chain : ∀ {n : ℕ} (F : FlagClass σ n),
      a ⟨n, F⟩ = ∑ H : FlagClass σ (n + 1), F.density H * a ⟨n + 1, H⟩)
    (ha_one : a ⟨0, typeFlagClass σ⟩ = 1)
    (ha_mul : ∀ {n₁ n₂ : ℕ} (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂),
      a ⟨n₁, F₁⟩ * a ⟨n₂, F₂⟩ =
        ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * a ⟨n₁ + n₂, G⟩)
    {n : ℕ} (F : FlagClass σ n) :
    mkPositiveHomOfEval a ha_nonneg ha_chain ha_one ha_mul (ofFlag F) = a ⟨n, F⟩ := by
  have heval : ∀ {m : ℕ} (G : FlagClass σ m),
      a ⟨m, G⟩ = ∑ H : FlagClass σ (m + 1), G.density H • a ⟨m + 1, H⟩ := fun G ↦ by
    simpa [smul_eq_mul] using ha_chain G
  exact FlagAlg.lift_ofFlag (fun {m} G ↦ a ⟨m, G⟩) heval F

/-- The flag-density profile of a positive homomorphism, embedding `PositiveHom σ` into the
compact cube `FormalFlag σ → unitInterval`. -/
def PositiveHom.toProfile (φ : PositiveHom σ) : FormalFlag σ → unitInterval :=
  fun p ↦ ⟨φ (ofFlag p.2), φ.map_ofFlag_nonneg p.2, φ.map_ofFlag_le_one p.2⟩

lemma PositiveHom.toProfile_def (φ : PositiveHom σ) :
    φ.toProfile = fun p ↦ ⟨φ (ofFlag p.2), φ.map_ofFlag_nonneg p.2, φ.map_ofFlag_le_one p.2⟩ := by
  rfl

@[simp] lemma PositiveHom.coe_toProfile_apply (φ : PositiveHom σ) (p : FormalFlag σ) :
    (φ.toProfile p : ℝ) = φ (ofFlag p.2) := by
  rfl

/-- A positive homomorphism is uniquely determined by its flag-density profile. -/
theorem PositiveHom.toProfile_injective :
    Function.Injective (PositiveHom.toProfile (σ := σ)) := by
  intro φ ψ h
  refine PositiveHom.ext_ofFlag fun {n} F ↦ ?_
  simpa using congrArg Subtype.val (congrFun h ⟨n, F⟩)

/-- The image of `PositiveHom.toProfile` inside `FormalFlag σ → unitInterval` is closed, cut out
by linear kernel relations, unitality, and pair-density multiplicativity. -/
theorem isClosed_range_toProfile :
    IsClosed (Set.range (PositiveHom.toProfile (σ := σ))) := by
  let S_lin : Set (FormalFlag σ → unitInterval) :=
    ⋂ (n₁ : ℕ) (n₂ : ℕ) (_ : n₁ ≤ n₂) (F : FlagClass σ n₁),
      { x | Finsupp.linearCombination ℝ (fun p : FormalFlag σ ↦ (x p : ℝ))
          (flagKernelGen F n₂) = 0 }
  let S_one : Set (FormalFlag σ → unitInterval) :=
    { x | (x ⟨0, typeFlagClass σ⟩ : ℝ) = 1 }
  let S_mul : Set (FormalFlag σ → unitInterval) :=
    ⋂ (n₁ : ℕ) (n₂ : ℕ) (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂),
      { x | (x ⟨n₁, F₁⟩ : ℝ) * (x ⟨n₂, F₂⟩ : ℝ) =
          ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * (x ⟨n₁ + n₂, G⟩ : ℝ) }
  have hcont_eval : ∀ p : FormalFlag σ,
      Continuous (fun x : FormalFlag σ → unitInterval ↦ (x p : ℝ)) :=
    fun p ↦ continuous_subtype_val.comp (continuous_apply p)
  have hcont_lc : ∀ v : FormalFlagVec σ,
      Continuous (fun x : FormalFlag σ → unitInterval ↦
        Finsupp.linearCombination ℝ (fun p : FormalFlag σ ↦ (x p : ℝ)) v) := fun v ↦ by
    have heq : (fun x : FormalFlag σ → unitInterval ↦
        Finsupp.linearCombination ℝ (fun p : FormalFlag σ ↦ (x p : ℝ)) v) =
        fun x ↦ ∑ p ∈ v.support, v p * (x p : ℝ) := by
      ext x
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [heq]
    exact continuous_sum_finset _ _ fun p _ ↦ continuous_const.mul (hcont_eval p)
  have hclosed_lin : IsClosed S_lin :=
    isClosed_iInter fun n₁ ↦ isClosed_iInter fun n₂ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun F ↦ isClosed_eq (hcont_lc (flagKernelGen F n₂)) continuous_const
  have hclosed_one : IsClosed S_one :=
    isClosed_eq (hcont_eval ⟨0, typeFlagClass σ⟩) continuous_const
  have hclosed_mul : IsClosed S_mul :=
    isClosed_iInter fun n₁ ↦ isClosed_iInter fun n₂ ↦ isClosed_iInter fun F₁ ↦
      isClosed_iInter fun F₂ ↦ isClosed_eq
        ((hcont_eval ⟨n₁, F₁⟩).mul (hcont_eval ⟨n₂, F₂⟩))
        (continuous_sum_finset _ _ fun G _ ↦ continuous_const.mul (hcont_eval ⟨n₁ + n₂, G⟩))
  have hrange : Set.range (PositiveHom.toProfile (σ := σ)) = S_lin ∩ S_one ∩ S_mul := by
    ext x
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [S_lin, Set.mem_iInter, Set.mem_ofPred_eq]
        intro n₁ n₂ hn F
        simp only [flagKernelGen_def, map_sub, map_sum, map_smul, ofFormal_def,
          Finsupp.linearCombination_single, PositiveHom.coe_toProfile_apply, smul_eq_mul, one_mul]
        rw [sub_eq_zero, ofFlag_eq_sum_density F hn, map_sum]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      · simp only [S_one, Set.mem_ofPred_eq, PositiveHom.coe_toProfile_apply, ← one_def, map_one]
      · simp only [S_mul, Set.mem_iInter, Set.mem_ofPred_eq, PositiveHom.coe_toProfile_apply]
        intro n₁ n₂ F₁ F₂
        rw [← map_mul, ofFlag_mul_ofFlag, map_sum]
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        rw [map_smul, smul_eq_mul]
    · rintro ⟨⟨hlin, hone⟩, hmul⟩
      simp only [S_lin, Set.mem_iInter, Set.mem_ofPred_eq] at hlin
      simp only [S_one, Set.mem_ofPred_eq] at hone
      simp only [S_mul, Set.mem_iInter, Set.mem_ofPred_eq] at hmul
      have hchain : ∀ {n : ℕ} (F : FlagClass σ n),
          (x ⟨n, F⟩ : ℝ) = ∑ H : FlagClass σ (n + 1), F.density H * (x ⟨n + 1, H⟩ : ℝ) := by
        intro n F
        have hgen := hlin n (n + 1) (Nat.le_succ n) F
        simp only [flagKernelGen_def, map_sub, map_sum, map_smul, ofFormal_def,
          Finsupp.linearCombination_single, smul_eq_mul, one_mul] at hgen
        exact sub_eq_zero.mp hgen
      have hmul' : ∀ {n₁ n₂ : ℕ} (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂),
          (x ⟨n₁, F₁⟩ : ℝ) * (x ⟨n₂, F₂⟩ : ℝ) =
            ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * (x ⟨n₁ + n₂, G⟩ : ℝ) :=
        fun {n₁ n₂} F₁ F₂ ↦ hmul n₁ n₂ F₁ F₂
      let φ := mkPositiveHomOfEval (fun p ↦ (x p : ℝ)) (fun p ↦ (x p).2.1) hchain hone hmul'
      refine ⟨φ, funext fun ⟨n, F⟩ ↦ Subtype.ext ?_⟩
      exact mkPositiveHomOfEval_ofFlag (fun p ↦ (x p : ℝ)) (fun p ↦ (x p).2.1) hchain hone hmul' F
  rw [hrange]
  exact (hclosed_lin.inter hclosed_one).inter hclosed_mul

/-- The topology on `PositiveHom σ` induced by `PositiveHom.toProfile` from the product topology on
`FormalFlag σ → unitInterval`. -/
instance instTopologicalSpacePositiveHom : TopologicalSpace (PositiveHom σ) :=
  TopologicalSpace.induced PositiveHom.toProfile inferInstance

/-- `PositiveHom.toProfile` is a closed topological embedding into `FormalFlag σ → unitInterval`. -/
theorem PositiveHom.isClosedEmbedding_toProfile :
    IsClosedEmbedding (PositiveHom.toProfile (σ := σ)) :=
  { toIsInducing := IsInducing.induced PositiveHom.toProfile
    injective := PositiveHom.toProfile_injective
    isClosed_range := isClosed_range_toProfile }

/-- `PositiveHom σ` is a Hausdorff (`T2`) topological space. -/
instance instT2SpacePositiveHom : T2Space (PositiveHom σ) :=
  PositiveHom.isClosedEmbedding_toProfile.toIsEmbedding.t2Space

/-- `PositiveHom σ` is a compact topological space. -/
instance instCompactSpacePositiveHom : CompactSpace (PositiveHom σ) where
  isCompact_univ := by
    rw [PositiveHom.isClosedEmbedding_toProfile.toIsInducing.isCompact_iff, Set.image_univ]
    exact isClosed_range_toProfile.isCompact

/-- `PositiveHom σ` has a second-countable topology (since `FormalFlag σ` is countable). -/
instance instSecondCountableTopologyPositiveHom : SecondCountableTopology (PositiveHom σ) :=
  PositiveHom.isClosedEmbedding_toProfile.toIsInducing.secondCountableTopology

/-- Evaluation at any fixed algebra element `f : FlagAlg σ` is continuous on `PositiveHom σ`. -/
theorem PositiveHom.continuous_eval (f : FlagAlg σ) :
    Continuous (fun φ : PositiveHom σ ↦ φ f) := by
  rcases FlagAlg.exists_rep_level f with ⟨n, c, rfl⟩
  have heq : (fun φ : PositiveHom σ ↦ φ (∑ F : FlagClass σ n, c F • ofFlag F)) =
      fun φ ↦ ∑ F : FlagClass σ n, c F * (φ.toProfile ⟨n, F⟩ : ℝ) := by
    ext φ
    rw [map_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [map_smul, smul_eq_mul, PositiveHom.coe_toProfile_apply]
  rw [heq]
  exact continuous_sum_finset _ _ fun F _ ↦ continuous_const.mul
    (continuous_subtype_val.comp
      ((continuous_apply (⟨n, F⟩ : FormalFlag σ)).comp
        PositiveHom.isClosedEmbedding_toProfile.continuous))

/-- Gelfand-style evaluation `ℝ`-algebra homomorphism `FlagAlg σ →ₐ[ℝ] C(PositiveHom σ, ℝ)`. -/
def PositiveHom.evalAlgHom (σ : SimpleGraph (Fin k)) :
    FlagAlg σ →ₐ[ℝ] C(PositiveHom σ, ℝ) where
  toFun f := ⟨fun φ ↦ φ f, PositiveHom.continuous_eval f⟩
  map_one' := by ext φ; exact map_one φ
  map_mul' f g := by ext φ; exact map_mul φ f g
  map_zero' := by ext φ; exact map_zero φ
  map_add' f g := by ext φ; exact map_add φ f g
  commutes' r := by ext φ; exact AlgHomClass.commutes φ r

@[simp] lemma PositiveHom.evalAlgHom_apply (f : FlagAlg σ) (φ : PositiveHom σ) :
    PositiveHom.evalAlgHom σ f φ = φ f := by
  rfl

/-- The image of `FlagAlg σ` in `C(PositiveHom σ, ℝ)` separates points of `PositiveHom σ`. -/
theorem evalAlgHom_range_separatesPoints :
    (PositiveHom.evalAlgHom σ).range.SeparatesPoints := by
  intro φ₁ φ₂ hne
  have hex : ∃ f : FlagAlg σ, φ₁ f ≠ φ₂ f := by
    by_contra! hall
    exact hne (PositiveHom.ext hall)
  rcases hex with ⟨f, hf⟩
  exact ⟨⇑(PositiveHom.evalAlgHom σ f),
    ⟨PositiveHom.evalAlgHom σ f, AlgHom.mem_range_self _ f, rfl⟩, hf⟩

end ProfileTopology

/-! ### 3. Convergent flag sequences and Razborov's characterization -/

/-- A sequence of `σ`-flag isomorphism classes indexed by `ℕ`. -/
abbrev FlagSeq {k : ℕ} (σ : SimpleGraph (Fin k)) : Type := ℕ → FormalFlag σ

namespace FlagSeq

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- A flag sequence `s` increases if its unlabeled vertex counts `(s i).1` are strictly monotone. -/
def Increases (s : FlagSeq σ) : Prop :=
  StrictMono (fun i ↦ (s i).1)

lemma increases_def (s : FlagSeq σ) : s.Increases ↔ StrictMono (fun i ↦ (s i).1) := by
  rfl

/-- The flag-density profile of the `i`-th element of `s`, sending `p` to `p.2.density (s i).2`. -/
def flagDensitySeq (s : FlagSeq σ) (i : ℕ) (p : FormalFlag σ) : ℝ :=
  p.2.density (s i).2

lemma flagDensitySeq_def (s : FlagSeq σ) :
    s.flagDensitySeq = fun i p ↦ p.2.density (s i).2 := by
  rfl

@[simp] lemma flagDensitySeq_apply (s : FlagSeq σ) (i : ℕ) (p : FormalFlag σ) :
    s.flagDensitySeq i p = p.2.density (s i).2 := by
  rfl

/-- A flag sequence `s` converges to `a : FormalFlag σ → ℝ` if `s` has strictly increasing orders
and `s.flagDensitySeq` converges pointwise to `a`. -/
def ConvergesTo (s : FlagSeq σ) (a : FormalFlag σ → ℝ) : Prop :=
  s.Increases ∧ Tendsto s.flagDensitySeq atTop (𝓝 a)

lemma convergesTo_def (s : FlagSeq σ) (a : FormalFlag σ → ℝ) :
    s.ConvergesTo a ↔ s.Increases ∧ Tendsto s.flagDensitySeq atTop (𝓝 a) := by
  rfl

end FlagSeq

section LimitCharacterization

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- Quantitative upper bound on the binomial overlap discrepancy: for `n₁ + n₂ ≤ m`,
`1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ) ≤ (n₁ * n₂ : ℝ) / ((m - n₂ + 1 : ℕ) : ℝ)`. -/
private lemma one_sub_choose_div_choose_le {n₁ n₂ m : ℕ} (h : n₁ + n₂ ≤ m) :
    1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ) ≤
      (n₁ * n₂ : ℝ) / ((m - n₂ + 1 : ℕ) : ℝ) := by
  induction n₂ with
  | zero => simp
  | succ r ih =>
    have hr : n₁ + r ≤ m := by omega
    have hm_sub : 0 < m - r := by omega
    have hpos_mr : (0 : ℝ) < ((m - r : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub
    have hpos_cr : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_cr1 : (0 : ℝ) < (m.choose (r + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_r1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    have hstep_m : (m.choose (r + 1) : ℝ) * (r + 1 : ℝ) =
        (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m r
    have hstep_mn : ((m - n₁).choose (r + 1) : ℝ) * (r + 1 : ℝ) =
        ((m - n₁).choose r : ℝ) * ((m - n₁ - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m - n₁) r
    set a : ℝ := ((m - n₁).choose r : ℝ) / (m.choose r : ℝ)
    set b : ℝ := ((m - n₁ - r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ)
    have hratio : ((m - n₁).choose (r + 1) : ℝ) / (m.choose (r + 1) : ℝ) = a * b := by
      dsimp only [a, b]
      rw [div_mul_div_comm, div_eq_div_iff hpos_cr1.ne' (mul_pos hpos_cr hpos_mr).ne']
      calc
        ((m - n₁).choose (r + 1) : ℝ) * ((m.choose r : ℝ) * ((m - r : ℕ) : ℝ))
            = (((m - n₁).choose (r + 1) : ℝ) * (r + 1 : ℝ)) *
                ((m.choose r : ℝ) * ((m - r : ℕ) : ℝ)) / (r + 1 : ℝ) := by
              field_simp [hpos_r1.ne']
        _ = (((m - n₁).choose r : ℝ) * ((m - n₁ - r : ℕ) : ℝ)) *
              ((m.choose (r + 1) : ℝ) * (r + 1 : ℝ)) / (r + 1 : ℝ) := by
              rw [hstep_mn, hstep_m]
        _ = ((m - n₁).choose r : ℝ) * ((m - n₁ - r : ℕ) : ℝ) * (m.choose (r + 1) : ℝ) := by
              field_simp [hpos_r1.ne']
    have ha_le : a ≤ 1 := by
      dsimp only [a]
      rw [div_le_one hpos_cr]
      exact Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.sub_le m n₁))
    have hb_le : b ≤ 1 := by
      dsimp only [b]
      rw [div_le_one hpos_mr]
      exact Nat.cast_le.mpr (by omega)
    have hab : 1 - a * b ≤ (1 - a) + (1 - b) := by nlinarith
    have h1b : 1 - b = (n₁ : ℝ) / ((m - r : ℕ) : ℝ) := by
      dsimp only [b]
      have hsub_cast : ((m - n₁ - r : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - (n₁ : ℝ) := by
        have hle_n : n₁ ≤ m - r := by omega
        have heq_n : m - n₁ - r = (m - r) - n₁ := by omega
        rw [heq_n, Nat.cast_sub hle_n]
      rw [hsub_cast]
      field_simp [hpos_mr.ne']
      ring
    have hih' : 1 - a ≤ (n₁ * r : ℝ) / ((m - r : ℕ) : ℝ) := by
      refine (ih hr).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hpos_mr (Nat.cast_le.mpr (by omega))
    have hden_eq : m - (r + 1) + 1 = m - r := by omega
    rw [hratio, hden_eq]
    calc
      1 - a * b ≤ (1 - a) + (1 - b) := hab
      _ ≤ (n₁ * r : ℝ) / ((m - r : ℕ) : ℝ) + (n₁ : ℝ) / ((m - r : ℕ) : ℝ) :=
          add_le_add hih' (le_of_eq h1b)
      _ = (n₁ * (r + 1 : ℕ) : ℝ) / ((m - r : ℕ) : ℝ) := by
          push_cast; field_simp [hpos_mr.ne']

private lemma tendsto_one_sub_choose_div_choose (n₁ n₂ : ℕ) :
    Tendsto (fun m : ℕ ↦ 1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (n₁ * n₂ : ℝ) / ((m - n₂ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m - n₂ + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ?_)
      rw [Filter.tendsto_atTop]
      intro b
      exact eventually_atTop.mpr ⟨b + n₂, fun m hm ↦ by omega⟩
    simpa [div_eq_mul_inv] using h1.const_mul (n₁ * n₂ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · refine eventually_atTop.mpr ⟨n₁ + n₂, fun m hm ↦ ?_⟩
    have hpos : (0 : ℝ) < (m.choose n₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hle : ((m - n₁).choose n₂ : ℝ) ≤ (m.choose n₂ : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose n₂ (Nat.sub_le m n₁))
    exact sub_nonneg.mpr ((div_le_one hpos).mpr hle)
  · exact eventually_atTop.mpr ⟨n₁ + n₂, fun m hm ↦ one_sub_choose_div_choose_le hm⟩

/-- **Forward Razborov limit theorem**: the limiting density profile of any convergent `σ`-flag
sequence `s` is realized by a positive algebra homomorphism `φ : PositiveHom σ`. -/
theorem flagSeq_limit_mem_positiveHom (s : FlagSeq σ) {a : FormalFlag σ → ℝ}
    (hs : s.ConvergesTo a) :
    ∃ φ : PositiveHom σ, ∀ p : FormalFlag σ, φ (ofFlag p.2) = a p := by
  rw [FlagSeq.convergesTo_def, FlagSeq.increases_def] at hs
  rcases hs with ⟨hinc, htend⟩
  have hp_tend : ∀ p : FormalFlag σ,
      Tendsto (fun i ↦ p.2.density (s i).2) atTop (𝓝 (a p)) := fun p ↦ by
    simpa [FlagSeq.flagDensitySeq_apply] using (tendsto_pi_nhds.mp htend) p
  have ha_nonneg : ∀ p : FormalFlag σ, 0 ≤ a p := fun p ↦
    ge_of_tendsto (hp_tend p) (Filter.Eventually.of_forall fun _ ↦ FlagClass.density_nonneg _ _)
  have ha_chain : ∀ {n : ℕ} (F : FlagClass σ n),
      a ⟨n, F⟩ = ∑ H : FlagClass σ (n + 1), F.density H * a ⟨n + 1, H⟩ := fun {n} F ↦ by
    have h_ev : (fun i ↦ F.density (s i).2) =ᶠ[atTop]
        fun i ↦ ∑ H : FlagClass σ (n + 1), F.density H * H.density (s i).2 := by
      refine eventually_atTop.mpr ⟨n + 1, fun i hi ↦ ?_⟩
      exact FlagClass.density_eq_sum_mul F (s i).2 (Nat.le_succ n) (hi.trans (hinc.id_le i))
    have h_rhs : Tendsto (fun i ↦ ∑ H : FlagClass σ (n + 1), F.density H * H.density (s i).2)
        atTop (𝓝 (∑ H : FlagClass σ (n + 1), F.density H * a ⟨n + 1, H⟩)) :=
      tendsto_sum_finset _ _ _ fun H _ ↦ (hp_tend ⟨n + 1, H⟩).const_mul _
    exact tendsto_nhds_unique ((hp_tend ⟨n, F⟩).congr' h_ev) h_rhs
  have ha_one : a ⟨0, typeFlagClass σ⟩ = 1 := by
    have hconst : (fun i ↦ (typeFlagClass σ).density (s i).2) = fun _ ↦ (1 : ℝ) := by
      ext i; exact FlagAlg.density_typeFlagClass (s i).2
    have ht1 := hp_tend ⟨0, typeFlagClass σ⟩
    rw [hconst] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have ha_mul : ∀ {n₁ n₂ : ℕ} (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂),
      a ⟨n₁, F₁⟩ * a ⟨n₂, F₂⟩ =
        ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * a ⟨n₁ + n₂, G⟩ := by
    intro n₁ n₂ F₁ F₂
    have hpair_ev : (fun i ↦ F₁.pairDensity F₂ (s i).2) =ᶠ[atTop]
        fun i ↦ ∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * G.density (s i).2 := by
      refine eventually_atTop.mpr ⟨n₁ + n₂, fun i hi ↦ ?_⟩
      exact FlagClass.pairDensity_eq_sum_mul F₁ F₂ (s i).2 le_rfl (hi.trans (hinc.id_le i))
    have hpair_tend : Tendsto (fun i ↦ F₁.pairDensity F₂ (s i).2) atTop
        (𝓝 (∑ G : FlagClass σ (n₁ + n₂), F₁.pairDensity F₂ G * a ⟨n₁ + n₂, G⟩)) :=
      (tendsto_sum_finset _ _ _ fun G _ ↦
        (hp_tend ⟨n₁ + n₂, G⟩).const_mul _).congr' hpair_ev.symm
    have hprod_tend : Tendsto (fun i ↦ F₁.density (s i).2 * F₂.density (s i).2) atTop
        (𝓝 (a ⟨n₁, F₁⟩ * a ⟨n₂, F₂⟩)) :=
      (hp_tend ⟨n₁, F₁⟩).mul (hp_tend ⟨n₂, F₂⟩)
    have hdiff_tend := hprod_tend.sub hpair_tend
    have hB_tend : Tendsto
        (fun i ↦ 1 - (((s i).1 - n₁).choose n₂ : ℝ) / ((s i).1.choose n₂ : ℝ))
        atTop (𝓝 0) :=
      (tendsto_one_sub_choose_div_choose n₁ n₂).comp hinc.tendsto_atTop
    have hnegB_tend : Tendsto
        (fun i ↦ -(1 - (((s i).1 - n₁).choose n₂ : ℝ) / ((s i).1.choose n₂ : ℝ)))
        atTop (𝓝 0) := by
      simpa using hB_tend.neg
    have hdiff_zero : Tendsto
        (fun i ↦ F₁.density (s i).2 * F₂.density (s i).2 - F₁.pairDensity F₂ (s i).2)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnegB_tend hB_tend ?_ ?_
      · refine eventually_atTop.mpr ⟨n₁ + n₂, fun i hi ↦ ?_⟩
        exact (abs_le.mp (FlagClass.abs_density_mul_sub_pairDensity_le F₁ F₂ (s i).2
          (hi.trans (hinc.id_le i)))).1
      · refine eventually_atTop.mpr ⟨n₁ + n₂, fun i hi ↦ ?_⟩
        exact (abs_le.mp (FlagClass.abs_density_mul_sub_pairDensity_le F₁ F₂ (s i).2
          (hi.trans (hinc.id_le i)))).2
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_tend hdiff_zero)
  refine ⟨mkPositiveHomOfEval a ha_nonneg ha_chain ha_one ha_mul, fun ⟨n, F⟩ ↦ ?_⟩
  exact mkPositiveHomOfEval_ofFlag a ha_nonneg ha_chain ha_one ha_mul F

/-- Finite-level variance bound under a positive homomorphism `φ`: for `n + n ≤ m`, the weighted
second moment of `F.density G - φ (ofFlag F)` over `G : FlagClass σ m` with weights `φ (ofFlag G)`
is at most `(n * n : ℝ) / ((m - n + 1 : ℕ) : ℝ)`. -/
private lemma sum_map_ofFlag_mul_sq_density_sub_le (φ : PositiveHom σ) {n m : ℕ}
    (F : FlagClass σ n) (hnm : n + n ≤ m) :
    ∑ G : FlagClass σ m, φ (ofFlag G) * (F.density G - φ (ofFlag F)) ^ 2 ≤
      (n * n : ℝ) / ((m - n + 1 : ℕ) : ℝ) := by
  have hmean : ∑ G : FlagClass σ m, φ (ofFlag G) * F.density G = φ (ofFlag F) := by
    conv_rhs => rw [ofFlag_eq_sum_density F (by omega : n ≤ m)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hsq_φ : φ (ofFlag F) ^ 2 = ∑ G : FlagClass σ m, φ (ofFlag G) * F.pairDensity F G := by
    have h1 : φ (ofFlag F) ^ 2 = φ (ofFlag F * ofFlag F) := by rw [sq, map_mul]
    rw [h1, ofFlag_mul_ofFlag, map_sum]
    have hexp : ∑ H : FlagClass σ (n + n), φ (F.pairDensity F H • ofFlag H) =
        ∑ H : FlagClass σ (n + n),
          ∑ G : FlagClass σ m, F.pairDensity F H * H.density G * φ (ofFlag G) := by
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [map_smul, smul_eq_mul, ofFlag_eq_sum_density H hnm, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_assoc]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [← Finset.sum_mul, ← FlagClass.pairDensity_eq_sum_mul F F G le_rfl hnm, mul_comm]
  have hvar : ∑ G : FlagClass σ m, φ (ofFlag G) * (F.density G - φ (ofFlag F)) ^ 2 =
      ∑ G : FlagClass σ m, φ (ofFlag G) * (F.density G * F.density G - F.pairDensity F G) := by
    have hexp : ∀ G : FlagClass σ m,
        φ (ofFlag G) * (F.density G - φ (ofFlag F)) ^ 2 =
          φ (ofFlag G) * (F.density G * F.density G) -
            2 * φ (ofFlag F) * (φ (ofFlag G) * F.density G) +
            φ (ofFlag G) * φ (ofFlag F) ^ 2 := fun G ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hmean, φ.sum_map_ofFlag_eq_one m, one_mul]
    have hrhs : ∑ G : FlagClass σ m,
          φ (ofFlag G) * (F.density G * F.density G - F.pairDensity F G) =
        (∑ G : FlagClass σ m, φ (ofFlag G) * (F.density G * F.density G)) -
          ∑ G : FlagClass σ m, φ (ofFlag G) * F.pairDensity F G := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hrhs, ← hsq_φ]
    ring
  rw [hvar]
  set B : ℝ := 1 - ((m - n).choose n : ℝ) / (m.choose n : ℝ)
  have hle_B : ∑ G : FlagClass σ m,
      φ (ofFlag G) * (F.density G * F.density G - F.pairDensity F G) ≤ B := by
    calc
      ∑ G : FlagClass σ m, φ (ofFlag G) * (F.density G * F.density G - F.pairDensity F G)
          ≤ ∑ G : FlagClass σ m, φ (ofFlag G) * B := by
        refine Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left ?_ (φ.map_ofFlag_nonneg G)
        exact (le_abs_self _).trans (FlagClass.abs_density_mul_sub_pairDensity_le F F G hnm)
      _ = (∑ G : FlagClass σ m, φ (ofFlag G)) * B := by rw [← Finset.sum_mul]
      _ = B := by rw [φ.sum_map_ofFlag_eq_one m, one_mul]
  exact hle_B.trans (one_sub_choose_div_choose_le hnm)

/-- **Reverse Razborov realization theorem**: every positive algebra homomorphism
`φ : PositiveHom σ` is the limit of a convergent sequence of finite `σ`-flags. -/
theorem positiveHom_as_flagSeq_limit (φ : PositiveHom σ) :
    ∃ s : FlagSeq σ, s.ConvergesTo (fun p ↦ φ (ofFlag p.2)) := by
  let Idx (i : ℕ) : Type := Σ n : Fin (i + 1), FlagClass σ n.1
  let C (i : ℕ) : ℕ := Fintype.card (Idx i)
  have hC_pos : ∀ i : ℕ, 0 < C i := fun i ↦
    Fintype.card_pos_iff.mpr ⟨⟨⟨0, Nat.zero_lt_succ i⟩, typeFlagClass σ⟩⟩
  let L (i : ℕ) : ℕ := 2 * i + (i + 1) * C i * i ^ 2 + 1
  let m : ℕ → ℕ := Nat.rec (L 0) (fun i prev ↦ max (prev + 1) (L (i + 1)))
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (m i)) (le_max_left _ _)
  have hL_le : ∀ i : ℕ, L i ≤ m i := fun i ↦ by
    cases i with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  let err (i : ℕ) (G : FlagClass σ (m i)) : ℝ :=
    ∑ q : Idx i, (q.2.density G - φ (ofFlag q.2)) ^ 2
  have hex_G : ∀ i : ℕ, ∃ G : FlagClass σ (m i), err i G ≤ 1 / (i + 1 : ℝ) := fun i ↦ by
    have hCi_pos : (0 : ℝ) < (C i : ℝ) := Nat.cast_pos.mpr (hC_pos i)
    have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    have hexp_le : ∑ G : FlagClass σ (m i), φ (ofFlag G) * err i G ≤ 1 / (i + 1 : ℝ) := by
      dsimp only [err]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ q : Idx i, ∑ G : FlagClass σ (m i),
            φ (ofFlag G) * (q.2.density G - φ (ofFlag q.2)) ^ 2
            ≤ ∑ _q : Idx i, (1 : ℝ) / ((i + 1 : ℝ) * (C i : ℝ)) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have hq_le : q.1.1 ≤ i := Nat.lt_succ_iff.mp q.1.2
          have hLi := hL_le i
          have hnm : q.1.1 + q.1.1 ≤ m i := by dsimp only [L] at hLi; omega
          refine (sum_map_ofFlag_mul_sq_density_sub_le φ q.2 hnm).trans ?_
          have hden_pos : (0 : ℝ) < ((m i - q.1.1 + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hden_pos (mul_pos hi1_pos hCi_pos), one_mul]
          have hnat : (q.1.1 * q.1.1) * ((i + 1) * C i) ≤ m i - q.1.1 + 1 := by
            have h1 : q.1.1 * q.1.1 ≤ i ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul hq_le hq_le
            have h2 : (q.1.1 * q.1.1) * ((i + 1) * C i) ≤ (i + 1) * C i * i ^ 2 := by
              calc
                (q.1.1 * q.1.1) * ((i + 1) * C i) ≤ i ^ 2 * ((i + 1) * C i) :=
                  Nat.mul_le_mul_right _ h1
                _ = (i + 1) * C i * i ^ 2 := by ring
            dsimp only [L] at hLi
            omega
          exact_mod_cast hnat
        _ = (C i : ℝ) * ((1 : ℝ) / ((i + 1 : ℝ) * (C i : ℝ))) := by
          simp [C]
        _ = 1 / (i + 1 : ℝ) := by field_simp [hCi_pos.ne', hi1_pos.ne']
    by_contra! hgt
    have hsum_gt : 1 / (i + 1 : ℝ) < ∑ G : FlagClass σ (m i), φ (ofFlag G) * err i G := by
      have hex_pos : ∃ G₀ : FlagClass σ (m i), 0 < φ (ofFlag G₀) := by
        by_contra! hall0
        have hzero : ∀ G : FlagClass σ (m i), φ (ofFlag G) = 0 := fun G ↦
          le_antisymm (hall0 G) (φ.map_ofFlag_nonneg G)
        have h1 := φ.sum_map_ofFlag_eq_one (m i)
        simp [hzero] at h1
      rcases hex_pos with ⟨G₀, hG₀⟩
      calc
        1 / (i + 1 : ℝ) = ∑ G : FlagClass σ (m i), φ (ofFlag G) * (1 / (i + 1 : ℝ)) := by
          rw [← Finset.sum_mul, φ.sum_map_ofFlag_eq_one (m i), one_mul]
        _ < ∑ G : FlagClass σ (m i), φ (ofFlag G) * err i G := by
          refine Finset.sum_lt_sum (fun G _ ↦ mul_le_mul_of_nonneg_left (hgt G).le
            (φ.map_ofFlag_nonneg G)) ⟨G₀, Finset.mem_univ G₀, mul_lt_mul_of_pos_left (hgt G₀) hG₀⟩
    linarith
  let s : FlagSeq σ := fun i ↦ ⟨m i, Classical.choose (hex_G i)⟩
  refine ⟨s, ?_⟩
  rw [FlagSeq.convergesTo_def, FlagSeq.increases_def]
  refine ⟨hm_strict, tendsto_pi_nhds.mpr fun ⟨n, F⟩ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨max n N, fun i hi ↦ ?_⟩
  have hn_le : n ≤ i := (le_max_left n N).trans hi
  have hN_le : N ≤ i := (le_max_right n N).trans hi
  let q₀ : Idx i := ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, F⟩
  have hsq_le : (F.density (s i).2 - φ (ofFlag F)) ^ 2 ≤ 1 / (i + 1 : ℝ) := by
    refine (Finset.single_le_sum (f := fun q : Idx i ↦ (q.2.density (s i).2 - φ (ofFlag q.2)) ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ q₀)).trans ?_
    exact Classical.choose_spec (hex_G i)
  have hi1_gt : 1 / (i + 1 : ℝ) < ε ^ 2 := by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    rw [div_lt_iff₀ hi1_pos]
    have hN_lt : (1 : ℝ) < ε ^ 2 * (N : ℝ) := (div_lt_iff₀' hε2_pos).mp hN
    have hN_i : (N : ℝ) < (i + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hN_le
    nlinarith
  have habs_lt : |F.density (s i).2 - φ (ofFlag F)| < |ε| :=
    sq_lt_sq.mp (lt_of_le_of_lt hsq_le hi1_gt)
  simpa [FlagSeq.flagDensitySeq_apply, Real.dist_eq, abs_of_pos hε] using habs_lt

/-- **Compactness extraction for flag sequences**: every increasing sequence of `σ`-flags admits a
subsequence converging to a positive algebra homomorphism `φ : PositiveHom σ`. -/
theorem exists_convergent_subseq (s : FlagSeq σ) (hs : s.Increases) :
    ∃ (u : ℕ → ℕ) (φ : PositiveHom σ),
      StrictMono u ∧ FlagSeq.ConvergesTo (s ∘ u) (fun p ↦ φ (ofFlag p.2)) := by
  rw [FlagSeq.increases_def] at hs
  let x : ℕ → (FormalFlag σ → unitInterval) := fun i p ↦
    ⟨p.2.density (s i).2, FlagClass.density_nonneg _ _, FlagClass.density_le_one _ _⟩
  rcases CompactSpace.tendsto_subseq x with ⟨a₀, u, hu, htend⟩
  let a : FormalFlag σ → ℝ := fun p ↦ (a₀ p : ℝ)
  have hconv : FlagSeq.ConvergesTo (s ∘ u) a := by
    rw [FlagSeq.convergesTo_def, FlagSeq.increases_def]
    refine ⟨hs.comp hu, tendsto_pi_nhds.mpr fun p ↦ ?_⟩
    have heq : (fun i ↦ FlagSeq.flagDensitySeq (s ∘ u) i p) =
        (Subtype.val ∘ fun i ↦ x (u i) p) := by
      ext i; simp [FlagSeq.flagDensitySeq_apply, x]
    rw [heq]
    exact continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp htend) p)
  rcases flagSeq_limit_mem_positiveHom (s ∘ u) hconv with ⟨φ, hφ⟩
  refine ⟨u, φ, hu, ?_⟩
  have ha_eq : (fun p : FormalFlag σ ↦ φ (ofFlag p.2)) = a := funext hφ
  rwa [ha_eq]

end LimitCharacterization

/-! ### 4. Semantic non-negativity cone and semantic preorder -/

section SemanticCone

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- The semantic non-negativity cone in `FlagAlg σ`: elements `f` satisfying `0 ≤ φ f` for all
`φ : PositiveHom σ`. -/
def semanticCone (σ : SimpleGraph (Fin k)) : Set (FlagAlg σ) :=
  { f : FlagAlg σ | ∀ φ : PositiveHom σ, 0 ≤ φ f }

lemma semanticCone_def (σ : SimpleGraph (Fin k)) :
    semanticCone σ = { f : FlagAlg σ | ∀ φ : PositiveHom σ, 0 ≤ φ f } := by
  rfl

@[simp] theorem mem_semanticCone_iff {f : FlagAlg σ} :
    f ∈ semanticCone σ ↔ ∀ φ : PositiveHom σ, 0 ≤ φ f := by
  rfl

/-- The semantic order `f ≤ g` on `FlagAlg σ`, defined by `g - f ∈ semanticCone σ`. -/
instance instLEFlagAlg : LE (FlagAlg σ) where
  le f g := g - f ∈ semanticCone σ

lemma le_def {f g : FlagAlg σ} : f ≤ g ↔ g - f ∈ semanticCone σ := by
  rfl

lemma le_iff_forall_positiveHom {f g : FlagAlg σ} :
    f ≤ g ↔ ∀ φ : PositiveHom σ, φ f ≤ φ g := by
  simp [le_def, sub_nonneg]

/-- The semantic preorder on `FlagAlg σ` induced by `semanticCone σ`. -/
instance instPreorderFlagAlg : Preorder (FlagAlg σ) where
  __ := instLEFlagAlg
  le_refl f := by simp [le_def]
  le_trans f g h hfg hgh := by
    rw [le_def, mem_semanticCone_iff] at hfg hgh ⊢
    intro φ
    have heq : h - f = (h - g) + (g - f) := by abel
    rw [heq, map_add]
    exact add_nonneg (hgh φ) (hfg φ)

/-- Every flag basis element `ofFlag F` lies in the semantic non-negativity cone. -/
theorem ofFlag_mem_semanticCone {n : ℕ} (F : FlagClass σ n) :
    ofFlag F ∈ semanticCone σ := by
  rw [mem_semanticCone_iff]
  exact fun φ ↦ φ.map_ofFlag_nonneg F

/-- Every square `f ^ 2` in `FlagAlg σ` lies in the semantic non-negativity cone. -/
theorem sq_mem_semanticCone (f : FlagAlg σ) :
    f ^ 2 ∈ semanticCone σ := by
  rw [mem_semanticCone_iff]
  intro φ
  rw [map_pow]
  exact sq_nonneg (φ f)

/-- The semantic cone is closed under addition. -/
theorem add_mem_semanticCone {f g : FlagAlg σ}
    (hf : f ∈ semanticCone σ) (hg : g ∈ semanticCone σ) :
    f + g ∈ semanticCone σ := by
  rw [mem_semanticCone_iff] at hf hg ⊢
  intro φ
  rw [map_add]
  exact add_nonneg (hf φ) (hg φ)

/-- The semantic cone is closed under non-negative real scalar multiplication. -/
theorem smul_mem_semanticCone {c : ℝ} {f : FlagAlg σ}
    (hc : 0 ≤ c) (hf : f ∈ semanticCone σ) :
    c • f ∈ semanticCone σ := by
  rw [mem_semanticCone_iff] at hf ⊢
  intro φ
  rw [Algebra.smul_def, map_mul, AlgHomClass.commutes]
  exact mul_nonneg hc (hf φ)

/-- The semantic cone is closed under multiplication. -/
theorem mul_mem_semanticCone {f g : FlagAlg σ}
    (hf : f ∈ semanticCone σ) (hg : g ∈ semanticCone σ) :
    f * g ∈ semanticCone σ := by
  rw [mem_semanticCone_iff] at hf hg ⊢
  intro φ
  rw [map_mul]
  exact mul_nonneg (hf φ) (hg φ)

/-- **Semidefinite method positivity**: for any positive semidefinite real matrix `M` and vector
`v : Fin n → FlagAlg σ`, the quadratic form `∑ i, ∑ j, M i j • (v i * v j)` lies in
`semanticCone σ`. -/
theorem quadraticForm_mem_semanticCone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → FlagAlg σ) :
    (∑ i : Fin n, ∑ j : Fin n, M i j • (v i * v j)) ∈ semanticCone σ := by
  rw [mem_semanticCone_iff]
  intro φ
  let x : Fin n → ℝ := fun i ↦ φ (v i)
  have hpsd : 0 ≤ star x ⬝ᵥ M.mulVec x := hM.dotProduct_mulVec_nonneg x
  have heq : φ (∑ i : Fin n, ∑ j : Fin n, M i j • (v i * v j)) = star x ⬝ᵥ M.mulVec x := by
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHomClass.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [x]
    ring
  rwa [heq]

end SemanticCone

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- Canonical `σ`-flag on `Fin (k + n)` extending `σ` by `n` isolated unlabeled vertices. -/
private def isolatedExtensionFlag (σ : SimpleGraph (Fin k)) (n : ℕ) : Flag σ (Fin (k + n)) where
  graph :=
    { Adj := fun x y ↦ if hx : x.1 < k then if hy : y.1 < k then
        σ.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ else False else False
      symm := ⟨fun x y hxy ↦ by split_ifs at hxy ⊢; exact hxy.symm⟩
      loopless := ⟨fun x hx ↦ by split_ifs at hx; exact σ.loopless.irrefl _ hx⟩ }
  embed := Fin.castLEEmb (Nat.le_add_right k n)
  map_adj_iff i j := by
    simp only [Fin.coe_castLEEmb]
    change (if hx : i.1 < k then if hy : j.1 < k then
      σ.Adj ⟨i.1, hx⟩ ⟨j.1, hy⟩ else False else False) ↔ σ.Adj i j
    simp [i.isLt, j.isLt]

/-- For every finite simple graph type `σ`, the space `PositiveHom σ` is nonempty. -/
instance instNonemptyPositiveHom : Nonempty (PositiveHom σ) := by
  let s : FlagSeq σ := fun n ↦ ⟨n, FlagClass.mk (isolatedExtensionFlag σ n)⟩
  have hs : s.Increases := by rw [FlagSeq.increases_def]; exact strictMono_id
  rcases exists_convergent_subseq s hs with ⟨_, φ, _, _⟩
  exact ⟨φ⟩

/-- `-1` never belongs to `semanticCone σ`, witnessing that `semanticCone σ` is a proper cone. -/
theorem neg_one_notMem_semanticCone : (-1 : FlagAlg σ) ∉ semanticCone σ := by
  rcases (inferInstance : Nonempty (PositiveHom σ)) with ⟨φ⟩
  rw [mem_semanticCone_iff]
  intro h
  have hφ := h φ
  rw [map_neg, map_one] at hφ
  linarith

/-- On the unlabeled flag algebra `FlagAlg emptyType`, edgeless and complete graph sequences induce
distinct positive homomorphisms taking edge densities `0` and `1` respectively. -/
theorem exists_ne_positiveHom_emptyType :
    ∃ φ₀ φ₁ : PositiveHom emptyType,
      φ₀ (ofFlag (FlagClass.mk (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + 2)))))) = 0 ∧
        φ₁ (ofFlag (FlagClass.mk (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + 2)))))) = 1 ∧
        φ₀ ≠ φ₁ := by
  let edge₂ : Flag emptyType (Fin (0 + 2)) := Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + 2)))
  let sBot : FlagSeq emptyType :=
    fun n ↦ ⟨n, FlagClass.mk (Flag.ofGraph (⊥ : SimpleGraph (Fin (0 + n))))⟩
  let sTop : FlagSeq emptyType :=
    fun n ↦ ⟨n, FlagClass.mk (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + n))))⟩
  have hsBot : sBot.Increases := by rw [FlagSeq.increases_def]; exact strictMono_id
  have hsTop : sTop.Increases := by rw [FlagSeq.increases_def]; exact strictMono_id
  rcases exists_convergent_subseq sBot hsBot with ⟨u₀, φ₀, hu₀, hconv₀⟩
  rcases exists_convergent_subseq sTop hsTop with ⟨u₁, φ₁, hu₁, hconv₁⟩
  rw [FlagSeq.convergesTo_def] at hconv₀ hconv₁
  have h0_ev : (fun i ↦ (FlagClass.mk edge₂).density (sBot (u₀ i)).2) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    refine eventually_atTop.mpr ⟨2, fun i _ ↦ ?_⟩
    classical
    simp only [sBot, FlagClass.density_mk, subflagDensity_def, Fintype.card_fin,
      Nat.zero_add, Nat.sub_zero]
    have hempty : ((Flag.ofGraph (⊥ : SimpleGraph (Fin (0 + u₀ i)))).unlabeled.powersetCard 2
        |>.filter (fun W ↦ ∃ hW, edge₂.IsIso
          ((Flag.ofGraph (⊥ : SimpleGraph (Fin (0 + u₀ i)))).induce W hW))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro W _ ⟨hW, ⟨iso⟩⟩
      have hadj : edge₂.graph.Adj 0 1 := by simp [edge₂]
      have hbot := iso.toIso.map_adj_iff.mpr hadj
      simp [Flag.induce_adj_iff] at hbot
    rw [hempty, Nat.cast_zero, zero_div]
  have h1_ev : (fun i ↦ (FlagClass.mk edge₂).density (sTop (u₁ i)).2) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine eventually_atTop.mpr ⟨2, fun i hi ↦ ?_⟩
    have hm : 2 ≤ u₁ i := hi.trans (hu₁.id_le i)
    classical
    simp only [sTop, FlagClass.density_mk, subflagDensity_def, Fintype.card_fin,
      Nat.zero_add, Nat.sub_zero]
    have hmatch : ∀ W ∈ (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + u₁ i)))).unlabeled.powersetCard 2,
        ∃ hW, edge₂.IsIso
          ((Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + u₁ i)))).induce W hW) := by
      intro W hW
      rcases Finset.mem_powersetCard.mp hW with ⟨hsub, hcard⟩
      let hWd := (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + u₁ i)))).subset_unlabeled_iff.mp hsub
      have hcard_sum : Fintype.card (Fin 0 ⊕ ↥W) = Fintype.card (Fin (0 + 2)) := by
        simp [hcard]
      let e : Fin (0 + 2) ≃ (Fin 0 ⊕ ↥W) := (Fintype.equivOfCardEq hcard_sum).symm
      have hinj_elim : Function.Injective
          (Sum.elim (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + u₁ i)))).embed
            (Subtype.val : ↥W → Fin (0 + u₁ i))) := by
        rintro (x | ⟨w₁, _⟩) (y | ⟨w₂, _⟩) hab
        · exact Fin.elim0 x
        · exact Fin.elim0 x
        · exact Fin.elim0 y
        · exact congrArg Sum.inr (Subtype.ext hab)
      refine ⟨hWd, ⟨{
        toIso :=
          { toEquiv := e
            map_rel_iff' := fun {a b} ↦ by
              simp only [edge₂, Flag.induce_adj_iff, Flag.ofGraph_graph, top_adj, ne_eq]
              exact ⟨fun hne hab ↦ hne (congrArg _ (congrArg e hab)),
                fun hne hab ↦ hne (e.injective (hinj_elim hab))⟩ }
        map_embed := fun x ↦ Fin.elim0 x }⟩⟩
    rw [Finset.filter_true_of_mem hmatch, Finset.card_powersetCard,
      (Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + u₁ i)))).card_unlabeled_fin]
    have hpos : (0 : ℝ) < ((u₁ i).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    exact div_self hpos.ne'
  have ht0 : Tendsto (fun i ↦ (FlagClass.mk edge₂).density (sBot (u₀ i)).2)
      atTop (𝓝 (φ₀ (ofFlag (FlagClass.mk edge₂)))) := by
    simpa [FlagSeq.flagDensitySeq_apply] using
      (tendsto_pi_nhds.mp hconv₀.2) ⟨2, FlagClass.mk edge₂⟩
  have ht1 : Tendsto (fun i ↦ (FlagClass.mk edge₂).density (sTop (u₁ i)).2)
      atTop (𝓝 (φ₁ (ofFlag (FlagClass.mk edge₂)))) := by
    simpa [FlagSeq.flagDensitySeq_apply] using
      (tendsto_pi_nhds.mp hconv₁.2) ⟨2, FlagClass.mk edge₂⟩
  have hφ₀ : φ₀ (ofFlag (FlagClass.mk edge₂)) = 0 :=
    tendsto_nhds_unique (ht0.congr' h0_ev) tendsto_const_nhds
  have hφ₁ : φ₁ (ofFlag (FlagClass.mk edge₂)) = 1 :=
    tendsto_nhds_unique (ht1.congr' h1_ev) tendsto_const_nhds
  refine ⟨φ₀, φ₁, hφ₀, hφ₁, fun heq ↦ ?_⟩
  rw [heq, hφ₁] at hφ₀
  norm_num at hφ₀

end Witnesses

end FlagAlgebra
