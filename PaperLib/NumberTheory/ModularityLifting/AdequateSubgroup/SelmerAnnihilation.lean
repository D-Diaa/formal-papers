module

public import PaperLib.NumberTheory.Selmer.Duality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.PrimesCongruentOne

import PaperLib.NumberTheory.Selmer.GreenbergComparison
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greenberg–Wiles Dual Selmer Annihilation via Taylor–Wiles Auxiliary Places

Under standard Lean axioms, this module formalizes the Selmer-annihilation and tangent-balance
calculus of the Taylor–Wiles method (A. Wiles, Ann. of Math. (2) 141 (1995), 443–551, Prop. 1.2,
R. Taylor and A. Wiles, Ann. of Math. (2) 141 (1995), 553–572, F. Diamond, Invent. Math. 128
(1997), 379–391, §2, and J. Thorne, J. Inst. Math. Jussieu 11 (2012), 855–920, Prop. 4.4) on top of
`PaperLib.NumberTheory.Selmer`:

1. **Taylor–Wiles Augmentation & Dual Hyperplane Cutting**: `twAugmentedSelmer F twLine Q`,
   pointwise orthogonal complement `orthogonalBilin_twAugmentedSelmer_of_mem`, exact global dual
   Selmer intersections `dual_selmerModule_twAugmented_insert` and
   `dual_selmerModule_twAugmented_eq_inf`, full-relaxation specialization `twAugmentedSelmer_top`,
   and Poitou–Tate reciprocity obstructions.
2. **Single-Prime Dimension Drop & Sharpness Lower Bound**: `twDualEvalMap`, strict drop
   `finrank_dual_twAugmented_insert_lt`, exact codimension-`1` drop
   `finrank_dual_twAugmented_insert_add_one` / `finrank_dual_twAugmented_insert_eq_sub_one`, and
   sharpness lower bound `dual_selmer_ne_bot_of_card_lt_finrank`.
3. **Inductive Level-`N` Annihilation & Greenberg–Wiles Balance**: `IsLevelTaylorWilesPlace`,
   `AdmitsLevelAuxiliaryPlace`, `exists_taylorWiles_prime_set_annihilating_dualSelmer`, exactness
   and stepwise Greenberg–Wiles formulas, `finrank_selmer_twAugmented_of_dual_eq_bot`, and
   level-independent tangent rank `finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank`.
4. **Unconditional Rank-2 Arithmetic Witnesses (`ℚ` and `ZMod 5`)**: Vandermonde (`ℚ`) and
   dihedral Frobenius-split (`ZMod 5`) prime families at `p = 5`, `r = 2`, proving
   `AdmitsLevelAuxiliaryPlace`, singleton non-vanishing, and explicit 2-prime annihilation.

## Main declarations

* `twAugmentedSelmer`, `orthogonalBilin_twAugmentedSelmer_of_mem`,
  `dual_selmerModule_twAugmented_insert`, `dual_selmerModule_twAugmented_eq_inf`,
  `dualSelmerStructure_twAugmented_top`, `primal_obstruction_of_dual_nonorthogonal`
* `twDualEvalMap`, `finrank_dual_twAugmented_insert_lt`, `finrank_dual_twAugmented_insert_add_one`,
  `finrank_dual_twAugmented_insert_eq_sub_one`, `dual_selmer_ne_bot_of_card_lt_finrank`
* `IsLevelTaylorWilesPlace`, `AdmitsLevelAuxiliaryPlace`,
  `exists_taylorWiles_prime_set_annihilating_dualSelmer`,
  `greenbergWiles_balance_of_exact_poitouTate`, `finrank_selmer_twAugmented_of_dual_eq_bot`,
  `finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank`,
  `exists_taylorWiles_prime_set_balanced_tangent`
* `admitsLevelAuxiliaryPlace_ratVandermonde`, `ratVandermonde_dual_eq_bot_eleven_thirtyOne`,
  `admitsLevelAuxiliaryPlace_zmodFiveSplit`, `zmodFiveSplit_dual_eq_bot_eleven_fortyOne`,
  `zmodFiveSplit_dual_eq_bot_level_two`
-/

@[expose] public section

namespace NumberTheory.ModularityLifting.SelmerAnnihilation

open NumberTheory Module

/-! ### 1. Taylor–Wiles Auxiliary-Place Augmentation & Lattice Calculus -/

section Augmentation
variable {R V : Type*} {Hloc : V → Type*} [Semiring R]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- The **Taylor–Wiles augmented Selmer structure** imposing `F.localCond v ⊔ twLine v` at `v ∈ Q`
and retaining `F.localCond v` outside `Q`. -/
noncomputable def twAugmentedSelmer (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) (Q : Finset V) : LinearSelmerStructure R Hloc :=
  F.replace (Q : Set V) ⟨fun v ↦ F.localCond v ⊔ twLine v⟩

/-- Definitional equation expressing `twAugmentedSelmer` via `LinearSelmerStructure.replace`. -/
theorem twAugmentedSelmer_def (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) (Q : Finset V) :
    twAugmentedSelmer F twLine Q = F.replace (Q : Set V) ⟨fun v ↦ F.localCond v ⊔ twLine v⟩ :=
  rfl

/-- At `v ∈ Q`, `(twAugmentedSelmer F twLine Q).localCond v` equals `F.localCond v ⊔ twLine v`. -/
@[simp]
theorem twAugmentedSelmer_localCond_of_mem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∈ Q) :
    (twAugmentedSelmer F twLine Q).localCond v = F.localCond v ⊔ twLine v :=
  F.replace_localCond_of_mem (Finset.mem_coe.mpr hv)

/-- Outside `Q`, `twAugmentedSelmer F twLine Q` retains `F.localCond v`. -/
@[simp]
theorem twAugmentedSelmer_localCond_of_notMem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∉ Q) :
    (twAugmentedSelmer F twLine Q).localCond v = F.localCond v :=
  F.replace_localCond_of_notMem fun h ↦ hv (Finset.mem_coe.mp h)

/-- Augmenting by zero local lines `fun _ ↦ ⊥` leaves `F` unchanged. -/
@[simp]
theorem twAugmentedSelmer_bot (F : LinearSelmerStructure R Hloc) (Q : Finset V) :
    twAugmentedSelmer F (fun _ ↦ ⊥) Q = F := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hv : v ∈ Q
  · simp [hv]
  · simp [hv]

/-- Full-relaxation specialization: augmenting by `fun _ ↦ ⊤` along `Q` recovers `F.relax ↑Q`. -/
@[simp]
theorem twAugmentedSelmer_top (F : LinearSelmerStructure R Hloc) (Q : Finset V) :
    twAugmentedSelmer F (fun _ ↦ ⊤) Q = F.relax (Q : Set V) := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hv : v ∈ Q
  · rw [twAugmentedSelmer_localCond_of_mem hv, sup_top_eq,
      F.relax_localCond_of_mem (Finset.mem_coe.mpr hv)]
  · rw [twAugmentedSelmer_localCond_of_notMem hv,
      F.relax_localCond_of_notMem (fun h ↦ hv (Finset.mem_coe.mp h))]

section FixedLines
variable (F : LinearSelmerStructure R Hloc) (twLine : ∀ v : V, Submodule R (Hloc v))

/-- Augmenting along the empty finite set of auxiliary places recovers `F`. -/
@[simp]
theorem twAugmentedSelmer_empty : twAugmentedSelmer F twLine ∅ = F := by
  rw [twAugmentedSelmer_def, Finset.coe_empty, F.replace_empty]

/-- Pointwise membership criterion for `(twAugmentedSelmer F twLine Q).localCond v`. -/
@[simp]
theorem mem_twAugmentedSelmer_localCond_iff {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} {x : Hloc v} :
    x ∈ (twAugmentedSelmer F twLine Q).localCond v ↔
      (v ∈ Q → x ∈ F.localCond v ⊔ twLine v) ∧ (v ∉ Q → x ∈ F.localCond v) := by
  by_cases hv : v ∈ Q
  · simp [hv]
  · simp [hv]

/-- At `q`, `(twAugmentedSelmer F twLine (insert q Q)).localCond q` is `F.localCond q ⊔ twLine q`.
-/
theorem twAugmentedSelmer_insert_localCond_self [DecidableEq V] (q : V) (Q : Finset V) :
    (twAugmentedSelmer F twLine (insert q Q)).localCond q = F.localCond q ⊔ twLine q :=
  twAugmentedSelmer_localCond_of_mem (Finset.mem_insert_self q Q)

/-- At `v ≠ q`, inserting `q` leaves `(twAugmentedSelmer F twLine Q).localCond v` unchanged. -/
theorem twAugmentedSelmer_insert_localCond_of_ne [DecidableEq V] {q v : V} (Q : Finset V)
    (hne : v ≠ q) : (twAugmentedSelmer F twLine (insert q Q)).localCond v =
      (twAugmentedSelmer F twLine Q).localCond v := by
  by_cases hv : v ∈ Q
  · rw [twAugmentedSelmer_localCond_of_mem (Finset.mem_insert_of_mem hv),
      twAugmentedSelmer_localCond_of_mem hv]
  · have hnot : v ∉ insert q Q := by simp [Finset.mem_insert, hne, hv]
    rw [twAugmentedSelmer_localCond_of_notMem hnot, twAugmentedSelmer_localCond_of_notMem hv]

/-- Taylor–Wiles augmentation enlarges `F`: `F ≤ twAugmentedSelmer F twLine Q`. -/
theorem le_twAugmentedSelmer (Q : Finset V) : F ≤ twAugmentedSelmer F twLine Q := by
  rw [LinearSelmerStructure.le_iff]
  intro v
  by_cases hv : v ∈ Q
  · rw [twAugmentedSelmer_localCond_of_mem hv]
    exact le_sup_left
  · rw [twAugmentedSelmer_localCond_of_notMem hv]

/-- Every Taylor–Wiles augmentation along `Q` is bounded above by `F.relax ↑Q`. -/
theorem twAugmentedSelmer_le_relax (Q : Finset V) :
    twAugmentedSelmer F twLine Q ≤ F.relax (Q : Set V) := by
  rw [LinearSelmerStructure.le_iff]
  intro v
  by_cases hv : v ∈ Q
  · rw [twAugmentedSelmer_localCond_of_mem hv, F.relax_localCond_of_mem (Finset.mem_coe.mpr hv)]
    exact le_top
  · rw [twAugmentedSelmer_localCond_of_notMem hv,
      F.relax_localCond_of_notMem (fun h ↦ hv (Finset.mem_coe.mp h))]

/-- Taylor–Wiles augmentation is monotone in the finite set `Q` of auxiliary places. -/
theorem twAugmentedSelmer_mono {Q₁ Q₂ : Finset V} (hQ : Q₁ ⊆ Q₂) :
    twAugmentedSelmer F twLine Q₁ ≤ twAugmentedSelmer F twLine Q₂ := by
  rw [LinearSelmerStructure.le_iff]
  intro v
  by_cases hv₁ : v ∈ Q₁
  · rw [twAugmentedSelmer_localCond_of_mem hv₁, twAugmentedSelmer_localCond_of_mem (hQ hv₁)]
  · rw [twAugmentedSelmer_localCond_of_notMem hv₁]
    by_cases hv₂ : v ∈ Q₂
    · rw [twAugmentedSelmer_localCond_of_mem hv₂]
      exact le_sup_left
    · rw [twAugmentedSelmer_localCond_of_notMem hv₂]

/-- Augmentation along a union `Q₁ ∪ Q₂` is the lattice join of the individual augmentations. -/
theorem twAugmentedSelmer_union [DecidableEq V] (Q₁ Q₂ : Finset V) :
    twAugmentedSelmer F twLine (Q₁ ∪ Q₂) =
      twAugmentedSelmer F twLine Q₁ ⊔ twAugmentedSelmer F twLine Q₂ := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  rw [LinearSelmerStructure.sup_localCond]
  by_cases hv₁ : v ∈ Q₁
  · rw [twAugmentedSelmer_localCond_of_mem (Finset.mem_union_left Q₂ hv₁),
      twAugmentedSelmer_localCond_of_mem hv₁]
    by_cases hv₂ : v ∈ Q₂
    · rw [twAugmentedSelmer_localCond_of_mem hv₂, sup_idem]
    · rw [twAugmentedSelmer_localCond_of_notMem hv₂, sup_right_comm, sup_idem]
  · by_cases hv₂ : v ∈ Q₂
    · rw [twAugmentedSelmer_localCond_of_mem (Finset.mem_union_right Q₁ hv₂),
        twAugmentedSelmer_localCond_of_notMem hv₁, twAugmentedSelmer_localCond_of_mem hv₂,
        ← sup_assoc, sup_idem]
    · have hvU : v ∉ Q₁ ∪ Q₂ := by simp [Finset.mem_union, hv₁, hv₂]
      rw [twAugmentedSelmer_localCond_of_notMem hvU, twAugmentedSelmer_localCond_of_notMem hv₁,
        twAugmentedSelmer_localCond_of_notMem hv₂, sup_idem]

/-- Augmentation along `insert q Q` equals the join of the augmentations along `Q` and `{q}`. -/
theorem twAugmentedSelmer_insert_eq_sup [DecidableEq V] (q : V) (Q : Finset V) :
    twAugmentedSelmer F twLine (insert q Q) =
      twAugmentedSelmer F twLine Q ⊔ twAugmentedSelmer F twLine {q} := by
  rw [← Finset.union_singleton, twAugmentedSelmer_union]

/-- Iterated single-place augmentation agrees with augmenting along `insert q Q`. -/
theorem twAugmentedSelmer_insert [DecidableEq V] (q : V) (Q : Finset V) :
    twAugmentedSelmer F twLine (insert q Q) =
      twAugmentedSelmer (twAugmentedSelmer F twLine Q) twLine {q} := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hvq : v = q
  · subst hvq
    rw [twAugmentedSelmer_insert_localCond_self,
      twAugmentedSelmer_localCond_of_mem (Finset.mem_singleton_self v)]
    by_cases hvQ : v ∈ Q
    · rw [twAugmentedSelmer_localCond_of_mem hvQ, sup_assoc, sup_idem]
    · rw [twAugmentedSelmer_localCond_of_notMem hvQ]
  · have hnotSing : v ∉ ({q} : Finset V) := by simpa [Finset.mem_singleton] using hvq
    rw [twAugmentedSelmer_insert_localCond_of_ne F twLine Q hvq,
      twAugmentedSelmer_localCond_of_notMem hnotSing]

end FixedLines

section PrimalGlobal
variable {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob] (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
  (F : LinearSelmerStructure R Hloc) (twLine : ∀ v : V, Submodule R (Hloc v))

/-- Primal global Selmer inclusion `selmerModule loc F ≤ selmerModule loc (twAugmentedSelmer ...)`.
-/
theorem selmerModule_le_twAugmented (Q : Finset V) :
    selmerModule loc F ≤ selmerModule loc (twAugmentedSelmer F twLine Q) :=
  monotone_selmerModule loc (le_twAugmentedSelmer F twLine Q)

/-- Primal global Selmer inclusion into the `Q`-relaxed Selmer module. -/
theorem selmerModule_twAugmented_le_relax (Q : Finset V) :
    selmerModule loc (twAugmentedSelmer F twLine Q) ≤ selmerModule loc (F.relax (Q : Set V)) :=
  monotone_selmerModule loc (twAugmentedSelmer_le_relax F twLine Q)

/-- Monotonicity of the global primal augmented Selmer module in `Q`. -/
theorem selmerModule_twAugmented_mono {Q₁ Q₂ : Finset V} (hQ : Q₁ ⊆ Q₂) :
    selmerModule loc (twAugmentedSelmer F twLine Q₁) ≤
      selmerModule loc (twAugmentedSelmer F twLine Q₂) :=
  monotone_selmerModule loc (twAugmentedSelmer_mono F twLine hQ)

/-- Global membership characterization for `selmerModule loc (twAugmentedSelmer F twLine Q)`. -/
theorem mem_selmerModule_twAugmented_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F : LinearSelmerStructure R Hloc} {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V}
    {x : Hglob} : x ∈ selmerModule loc (twAugmentedSelmer F twLine Q) ↔
      (∀ v ∈ Q, loc v x ∈ F.localCond v ⊔ twLine v) ∧ ∀ v ∉ Q, loc v x ∈ F.localCond v := by
  rw [mem_selmerModule_iff]
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hIn, hOut⟩ v ↦ ?_⟩
  · simpa [twAugmentedSelmer_localCond_of_mem hv] using h v
  · simpa [twAugmentedSelmer_localCond_of_notMem hv] using h v
  · by_cases hv : v ∈ Q
    · simpa [twAugmentedSelmer_localCond_of_mem hv] using hIn v hv
    · simpa [twAugmentedSelmer_localCond_of_notMem hv] using hOut v hv
end PrimalGlobal
end Augmentation

/-! ### 2. Dual Hyperplane Cutting, Orthogonal Complements & Poitou–Tate Reciprocity -/

section DualHyperplaneCutting
variable {R V D : Type*} {Hloc HlocDual : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]
  (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)

/-- Exact local orthogonal-complement intersection at `v ∈ Q`. -/
theorem orthogonalBilin_twAugmentedSelmer_of_mem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∈ Q) :
    ((twAugmentedSelmer F twLine Q).localCond v).orthogonalBilin (B v) =
      (F.localCond v).orthogonalBilin (B v) ⊓ (twLine v).orthogonalBilin (B v) := by
  rw [twAugmentedSelmer_localCond_of_mem hv, Submodule.orthogonalBilin_sup]

/-- Outside `Q`, the right orthogonal complement agrees with `(F.localCond v).orthogonalBilin`. -/
theorem orthogonalBilin_twAugmentedSelmer_of_notMem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∉ Q) :
    ((twAugmentedSelmer F twLine Q).localCond v).orthogonalBilin (B v) =
      (F.localCond v).orthogonalBilin (B v) := by
  rw [twAugmentedSelmer_localCond_of_notMem hv]

/-- At `v ∈ Q`, the dual Selmer local condition cuts `(dualSelmerStructure B F).localCond v` by
`(twLine v).orthogonalBilin (B v)`. -/
@[simp]
theorem dualSelmerStructure_twAugmented_localCond_of_mem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∈ Q) :
    (dualSelmerStructure B (twAugmentedSelmer F twLine Q)).localCond v =
      (dualSelmerStructure B F).localCond v ⊓ (twLine v).orthogonalBilin (B v) := by
  rw [dualSelmerStructure_localCond, orthogonalBilin_twAugmentedSelmer_of_mem B hv,
    dualSelmerStructure_localCond]

/-- Outside `Q`, the dual Selmer local condition of `twAugmentedSelmer` agrees with that of `F`. -/
@[simp]
theorem dualSelmerStructure_twAugmented_localCond_of_notMem {F : LinearSelmerStructure R Hloc}
    {twLine : ∀ v : V, Submodule R (Hloc v)} {Q : Finset V} {v : V} (hv : v ∉ Q) :
    (dualSelmerStructure B (twAugmentedSelmer F twLine Q)).localCond v =
      (dualSelmerStructure B F).localCond v := by
  rw [dualSelmerStructure_localCond, orthogonalBilin_twAugmentedSelmer_of_notMem B hv,
    dualSelmerStructure_localCond]

/-- Antitone refinement: augmenting `F` refines `dualSelmerStructure B F`. -/
theorem dualSelmerStructure_twAugmented_le (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) (Q : Finset V) :
    dualSelmerStructure B (twAugmentedSelmer F twLine Q) ≤ dualSelmerStructure B F :=
  dualSelmerStructure_anti B (le_twAugmentedSelmer F twLine Q)

/-- Antitonicity of the dual of `twAugmentedSelmer` with respect to `Q`. -/
theorem dualSelmerStructure_twAugmented_anti (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) {Q₁ Q₂ : Finset V} (hQ : Q₁ ⊆ Q₂) :
    dualSelmerStructure B (twAugmentedSelmer F twLine Q₂) ≤
      dualSelmerStructure B (twAugmentedSelmer F twLine Q₁) :=
  dualSelmerStructure_anti B (twAugmentedSelmer_mono F twLine hQ)

/-- Dualizing `twAugmentedSelmer` over `Q₁ ∪ Q₂` sends the union to the lattice meet of duals. -/
theorem dualSelmerStructure_twAugmented_union [DecidableEq V] (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) (Q₁ Q₂ : Finset V) :
    dualSelmerStructure B (twAugmentedSelmer F twLine (Q₁ ∪ Q₂)) =
      dualSelmerStructure B (twAugmentedSelmer F twLine Q₁) ⊓
        dualSelmerStructure B (twAugmentedSelmer F twLine Q₂) := by
  rw [twAugmentedSelmer_union, dualSelmerStructure_sup]

/-- Dualizing `twAugmentedSelmer` on `insert q Q` meets the `Q`-dual with the `{q}`-dual. -/
theorem dualSelmerStructure_twAugmented_insert [DecidableEq V] (F : LinearSelmerStructure R Hloc)
    (twLine : ∀ v : V, Submodule R (Hloc v)) (q : V) (Q : Finset V) :
    dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)) =
      dualSelmerStructure B (twAugmentedSelmer F twLine Q) ⊓
        dualSelmerStructure B (twAugmentedSelmer F twLine {q}) := by
  rw [twAugmentedSelmer_insert_eq_sup, dualSelmerStructure_sup]

/-- Full-relaxation duality specialization recovering `dualSelmerStructure_relax_of_separatingRight`
when `B v` is right-separating at all `v ∈ Q`. -/
theorem dualSelmerStructure_twAugmented_top (F : LinearSelmerStructure R Hloc) {Q : Finset V}
    (hsep : ∀ v ∈ Q, (B v).SeparatingRight) :
    dualSelmerStructure B (twAugmentedSelmer F (fun _ ↦ ⊤) Q) =
      (dualSelmerStructure B F).strictify (Q : Set V) := by
  rw [twAugmentedSelmer_top]
  exact dualSelmerStructure_relax_of_separatingRight B F fun v hv ↦ hsep v (Finset.mem_coe.mp hv)

section DualGlobal
variable {HglobDual : Type*} [AddCommMonoid HglobDual] [Module R HglobDual]
  (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
  (F : LinearSelmerStructure R Hloc) (twLine : ∀ v : V, Submodule R (Hloc v))

/-- **Single-Step Dual Selmer Intersection Formula**: inserting `q` into `Q` intersects the global
dual Selmer module with `((twLine q).orthogonalBilin (B q)).comap (locDual q)`. -/
theorem dual_selmerModule_twAugmented_insert [DecidableEq V] (q : V) (Q : Finset V) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q))) =
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) ⊓
        ((twLine q).orthogonalBilin (B q)).comap (locDual q) := by
  rw [dualSelmerStructure_twAugmented_insert, selmerModule_inf]
  ext ψ
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_selmerModule_iff]
  refine ⟨fun ⟨hQ, hSing⟩ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, hq⟩ ↦ ⟨hQ, fun v ↦ ?_⟩⟩
  · have hq := hSing q
    rw [dualSelmerStructure_twAugmented_localCond_of_mem B (Finset.mem_singleton_self q)] at hq
    exact hq.2
  · by_cases hvq : v = q
    · subst hvq
      rw [dualSelmerStructure_twAugmented_localCond_of_mem B (Finset.mem_singleton_self v)]
      have hv := hQ v
      by_cases hvQ : v ∈ Q
      · rw [dualSelmerStructure_twAugmented_localCond_of_mem B hvQ] at hv
        exact ⟨hv.1, hq⟩
      · rw [dualSelmerStructure_twAugmented_localCond_of_notMem B hvQ] at hv
        exact ⟨hv, hq⟩
    · have hnotSing : v ∉ ({q} : Finset V) := by simpa [Finset.mem_singleton] using hvq
      rw [dualSelmerStructure_twAugmented_localCond_of_notMem B hnotSing]
      have hv := hQ v
      by_cases hvQ : v ∈ Q
      · rw [dualSelmerStructure_twAugmented_localCond_of_mem B hvQ] at hv
        exact hv.1
      · rwa [dualSelmerStructure_twAugmented_localCond_of_notMem B hvQ] at hv

/-- **Exact Multi-Prime Dual Selmer Intersection Formula**: augmenting `F` along `Q` cuts the base
global dual Selmer module by `⨅ q ∈ Q, ((twLine q).orthogonalBilin (B q)).comap (locDual q)`. -/
theorem dual_selmerModule_twAugmented_eq_inf (Q : Finset V) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) =
      selmerModule locDual (dualSelmerStructure B F) ⊓
        ⨅ q ∈ Q, ((twLine q).orthogonalBilin (B q)).comap (locDual q) := by
  classical
  induction Q using Finset.induction with
  | empty => simp
  | @insert q Q _hqNot ih =>
    rw [dual_selmerModule_twAugmented_insert, ih, Finset.iInf_insert]
    ac_rfl

/-- Every `Q`-augmented global dual Selmer module is contained in the base dual Selmer module. -/
theorem dual_selmerModule_twAugmented_le (Q : Finset V) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) ≤
      selmerModule locDual (dualSelmerStructure B F) :=
  monotone_selmerModule locDual (dualSelmerStructure_twAugmented_le B F twLine Q)

/-- Antitonicity of the global dual Selmer module in the auxiliary set `Q`. -/
theorem dual_selmerModule_twAugmented_anti {Q₁ Q₂ : Finset V} (hQ : Q₁ ⊆ Q₂) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₂)) ≤
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₁)) :=
  monotone_selmerModule locDual (dualSelmerStructure_twAugmented_anti B F twLine hQ)

/-- Full-relaxation global dual Selmer formula under right-separable local pairings at `Q`. -/
theorem dual_selmerModule_twAugmented_top {Q : Finset V} (hsep : ∀ v ∈ Q, (B v).SeparatingRight) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F (fun _ ↦ ⊤) Q)) =
      selmerModule locDual (dualSelmerStructure B F) ⊓ ⨅ q ∈ Q, LinearMap.ker (locDual q) := by
  rw [dual_selmerModule_twAugmented_eq_inf]
  refine congrArg (fun M ↦ selmerModule locDual (dualSelmerStructure B F) ⊓ M) ?_
  refine iInf_congr fun q ↦ iInf_congr fun hq ↦ ?_
  rw [Submodule.orthogonalBilin_top_eq_ker,
    LinearMap.separatingRight_iff_flip_ker_eq_bot.mp (hsep q hq), Submodule.comap_bot]
end DualGlobal

section GlobalReciprocity
variable {R' V' D' : Type*} {Hloc' HlocDual' : V' → Type*} {Hglob HglobDual : Type*}
  [CommSemiring R'] [AddCommGroup D'] [Module R' D']
  [∀ v, AddCommMonoid (Hloc' v)] [∀ v, Module R' (Hloc' v)]
  [∀ v, AddCommMonoid (HlocDual' v)] [∀ v, Module R' (HlocDual' v)]
  [AddCommMonoid Hglob] [Module R' Hglob] [AddCommMonoid HglobDual] [Module R' HglobDual]
  {B' : ∀ v : V', Hloc' v →ₗ[R'] HlocDual' v →ₗ[R'] D'}
  {loc : ∀ v : V', Hglob →ₗ[R'] Hloc' v} {locDual : ∀ v : V', HglobDual →ₗ[R'] HlocDual' v}

/-- Poitou–Tate reciprocity over `Q` for Taylor–Wiles augmented classes. -/
theorem finsum_twAugmented_pairing_eq_zero (hrec : SatisfiesGlobalReciprocity B' loc locDual)
    {F : LinearSelmerStructure R' Hloc'} {twLine : ∀ v : V', Submodule R' (Hloc' v)}
    {Q : Finset V'} {x : Hglob} (hx : x ∈ selmerModule loc (twAugmentedSelmer F twLine Q))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B' F)) :
    ∑ q ∈ Q, B' q (loc q x) (locDual q ψ) = 0 :=
  finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec Q
    (selmerModule_twAugmented_le_relax loc F twLine Q hx) hψ

/-- Single-place Poitou–Tate orthogonality on `{q}`-augmented primal classes. -/
theorem localPairing_eq_zero_of_mem_twAugmented_singleton
    (hrec : SatisfiesGlobalReciprocity B' loc locDual) {F : LinearSelmerStructure R' Hloc'}
    {twLine : ∀ v : V', Submodule R' (Hloc' v)} {q : V'} {x : Hglob}
    (hx : x ∈ selmerModule loc (twAugmentedSelmer F twLine {q}))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B' F)) :
    B' q (loc q x) (locDual q ψ) = 0 := by
  simpa using finsum_twAugmented_pairing_eq_zero hrec hx hψ

/-- Cohomological obstruction to lifting a dual-annihilating Taylor–Wiles generator `x_tw`. -/
theorem primal_obstruction_of_dual_nonorthogonal
    (hrec : SatisfiesGlobalReciprocity B' loc locDual) {F : LinearSelmerStructure R' Hloc'}
    {twLine : ∀ v : V', Submodule R' (Hloc' v)} {q : V'}
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B' F))
    {x_tw : Hloc' q} (hpair : B' q x_tw (locDual q ψ) ≠ 0)
    {z : Hglob} (hz : z ∈ selmerModule loc (twAugmentedSelmer F twLine {q})) :
    loc q z ≠ x_tw := by
  intro heq
  apply hpair
  rw [← heq]
  exact localPairing_eq_zero_of_mem_twAugmented_singleton hrec hz hψ
end GlobalReciprocity
end DualHyperplaneCutting

/-! ### 3. Single-Prime Dimension Drop & Multi-Prime Sharpness Lower Bound -/

section DimensionDropAndSharpness
variable {k V : Type*} {Hloc HlocDual : V → Type*} {HglobDual : Type*} [Field k]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  [AddCommGroup HglobDual] [Module k HglobDual]
  (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
  (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (twLine : ∀ v : V, Submodule k (Hloc v))

/-- Canonical `k`-linear evaluation map `W →ₗ[k] Dual k (twLine q)` induced by `B q`. -/
def twDualEvalMap (W : Submodule k HglobDual) (q : V) : W →ₗ[k] Dual k (twLine q) where
  toFun w := ((B q).flip (locDual q w.1)).comp (twLine q).subtype
  map_add' _ _ := by
    ext x
    simp
  map_smul' _ _ := by
    ext x
    simp

/-- Definitional equation for `twDualEvalMap`. -/
theorem twDualEvalMap_def (W : Submodule k HglobDual) (q : V) :
    (twDualEvalMap B locDual twLine W q : W → Dual k (twLine q)) =
      fun w ↦ ((B q).flip (locDual q w.1)).comp (twLine q).subtype :=
  rfl

/-- Pointwise evaluation of `twDualEvalMap` on `w : W` and `x : twLine q`. -/
@[simp]
theorem twDualEvalMap_apply (W : Submodule k HglobDual) (q : V) (w : W) (x : twLine q) :
    twDualEvalMap B locDual twLine W q w x = B q x.1 (locDual q w.1) :=
  rfl

/-- Kernel characterization: `w ∈ ker (twDualEvalMap ...)` iff `locDual q w.1 ∈ (twLine q)^⊥`. -/
theorem mem_ker_twDualEvalMap_iff {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k}
    {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v} {twLine : ∀ v : V, Submodule k (Hloc v)}
    {W : Submodule k HglobDual} {q : V} {w : W} :
    w ∈ LinearMap.ker (twDualEvalMap B locDual twLine W q) ↔
      locDual q w.1 ∈ (twLine q).orthogonalBilin (B q) := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_orthogonalBilin]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ h x.1 x.2⟩
  simpa using h ⟨x, hx⟩

/-- Pushing `ker (twDualEvalMap ...)` along `W.subtype` yields
`W ⊓ ((twLine q).orthogonalBilin (B q)).comap (locDual q)`. -/
theorem map_subtype_ker_twDualEvalMap (W : Submodule k HglobDual) (q : V) :
    (LinearMap.ker (twDualEvalMap B locDual twLine W q)).map W.subtype =
      W ⊓ ((twLine q).orthogonalBilin (B q)).comap (locDual q) := by
  ext ψ
  simp only [Submodule.mem_map, mem_ker_twDualEvalMap_iff, Submodule.coe_subtype,
    Submodule.mem_inf, Submodule.mem_comap]
  refine ⟨?_, fun ⟨hW, hOrth⟩ ↦ ⟨⟨ψ, hW⟩, hOrth, rfl⟩⟩
  rintro ⟨⟨_, hw⟩, hOrth, rfl⟩
  exact ⟨hw, hOrth⟩

/-- Codimension bound for cutting a finite-dimensional subspace `W` by `(twLine q)^⊥`. -/
theorem finrank_le_finrank_inf_orthogonal_add_finrank (W : Submodule k HglobDual) (q : V)
    [FiniteDimensional k W] [FiniteDimensional k (twLine q)] :
    finrank k W ≤
      finrank k ↥(W ⊓ ((twLine q).orthogonalBilin (B q)).comap (locDual q)) +
        finrank k (twLine q) := by
  let f := twDualEvalMap B locDual twLine W q
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : finrank k (LinearMap.range f) ≤ finrank k (twLine q) :=
    (Submodule.finrank_le (LinearMap.range f)).trans_eq Subspace.dual_finrank_eq
  have hker : finrank k (LinearMap.ker f) =
      finrank k ↥(W ⊓ ((twLine q).orthogonalBilin (B q)).comap (locDual q)) := by
    rw [← map_subtype_ker_twDualEvalMap B locDual twLine W q, Submodule.finrank_map_subtype_eq]
  omega

/-- Strict submodule refinement when `ψ ∈ S_Q` is not orthogonal to `twLine q` at `q`. -/
theorem dual_selmerModule_twAugmented_insert_lt [DecidableEq V] (F : LinearSelmerStructure k Hloc)
    {Q : Finset V} {q : V} {ψ : HglobDual}
    (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)))
    (hnot : locDual q ψ ∉ (twLine q).orthogonalBilin (B q)) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q))) <
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) := by
  rw [dual_selmerModule_twAugmented_insert]
  exact lt_of_le_not_ge inf_le_left fun hle ↦ hnot (hle hψ).2

section FiniteDimDual
variable (F : LinearSelmerStructure k Hloc)
  [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B F))]

/-- Finite-dimensionality of `S_∅` propagates to every `Q`-augmented dual Selmer module `S_Q`. -/
theorem finiteDimensional_dual_twAugmented (Q : Finset V) :
    FiniteDimensional k
      (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) :=
  Submodule.finiteDimensional_of_le (dual_selmerModule_twAugmented_le B locDual F twLine Q)

/-- **Single-Prime Dimension Drop Lemma**: if `ψ ∈ S_Q` satisfies
`locDual q ψ ∉ (twLine q).orthogonalBilin (B q)`, inserting `q` strictly decreases `finrank`. -/
theorem finrank_dual_twAugmented_insert_lt [DecidableEq V] {Q : Finset V} {q : V} {ψ : HglobDual}
    (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)))
    (hnot : locDual q ψ ∉ (twLine q).orthogonalBilin (B q)) :
    finrank k
        (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) <
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) := by
  have hfdQ := finiteDimensional_dual_twAugmented B locDual twLine F Q
  exact @Submodule.finrank_lt_finrank_of_lt _ _ _ _ _ _ _ hfdQ
    (dual_selmerModule_twAugmented_insert_lt B locDual twLine F hψ hnot)

/-- Bilinear-pairing form of `finrank_dual_twAugmented_insert_lt`. -/
theorem finrank_dual_twAugmented_insert_lt_of_pairing_ne_zero [DecidableEq V] {Q : Finset V}
    {q : V} {ψ : HglobDual}
    (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)))
    {x : Hloc q} (hx : x ∈ twLine q) (hpair : B q x (locDual q ψ) ≠ 0) :
    finrank k
        (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) <
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) :=
  finrank_dual_twAugmented_insert_lt B locDual twLine F hψ fun horth ↦
    hpair (Submodule.mem_orthogonalBilin.mp horth x hx)

/-- Single-step dimension drop upper bound by `finrank k (twLine q)`. -/
theorem finrank_dual_twAugmented_le_add_finrank_twLine [DecidableEq V] (Q : Finset V) (q : V)
    [FiniteDimensional k (twLine q)] :
    finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) ≤
      finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) +
        finrank k (twLine q) := by
  have hfdQ := finiteDimensional_dual_twAugmented B locDual twLine F Q
  rw [dual_selmerModule_twAugmented_insert]
  exact @finrank_le_finrank_inf_orthogonal_add_finrank k V Hloc HlocDual HglobDual _ _ _ _ _ _ _
    B locDual twLine _ q hfdQ _

/-- When `finrank k (twLine q) ≤ 1`, inserting `q` drops `finrank` by at most `1`. -/
theorem finrank_dual_twAugmented_le_succ_of_finrank_le_one [DecidableEq V] (Q : Finset V) (q : V)
    [FiniteDimensional k (twLine q)] (hLine : finrank k (twLine q) ≤ 1) :
    finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) ≤
      finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) +
        1 := by
  have hstep := finrank_dual_twAugmented_le_add_finrank_twLine B locDual twLine F Q q
  omega

/-- **Exact Codimension-1 Drop Formula** (additive form). -/
theorem finrank_dual_twAugmented_insert_add_one [DecidableEq V] {Q : Finset V} {q : V}
    {ψ : HglobDual} [FiniteDimensional k (twLine q)] (hLine : finrank k (twLine q) ≤ 1)
    (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)))
    (hnot : locDual q ψ ∉ (twLine q).orthogonalBilin (B q)) :
    finrank k
        (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) +
      1 =
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) := by
  have hlt := finrank_dual_twAugmented_insert_lt B locDual twLine F hψ hnot
  have hle := finrank_dual_twAugmented_le_succ_of_finrank_le_one B locDual twLine F Q q hLine
  omega

/-- **Exact Codimension-1 Drop Formula** (subtractive form). -/
theorem finrank_dual_twAugmented_insert_eq_sub_one [DecidableEq V] {Q : Finset V} {q : V}
    {ψ : HglobDual} [FiniteDimensional k (twLine q)] (hLine : finrank k (twLine q) ≤ 1)
    (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)))
    (hnot : locDual q ψ ∉ (twLine q).orthogonalBilin (B q)) :
    finrank k
        (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q)))) =
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) -
        1 := by
  have hadd := finrank_dual_twAugmented_insert_add_one B locDual twLine F hLine hψ hnot
  omega

/-- Multi-prime dimension subadditivity over `Q`. -/
theorem finrank_dual_le_finrank_twAugmented_add_sum (Q : Finset V)
    (hfdLine : ∀ q ∈ Q, FiniteDimensional k (twLine q)) :
    finrank k (selmerModule locDual (dualSelmerStructure B F)) ≤
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        ∑ q ∈ Q, finrank k (twLine q) := by
  classical
  induction Q using Finset.induction with
  | empty =>
    rw [twAugmentedSelmer_empty]
    simp
  | @insert q Q hqNot ih =>
    have hprev := ih fun v hv ↦ hfdLine v (Finset.mem_insert_of_mem hv)
    have hfdq : FiniteDimensional k (twLine q) := hfdLine q (Finset.mem_insert_self q Q)
    have hstep := @finrank_dual_twAugmented_le_add_finrank_twLine k V Hloc HlocDual HglobDual
      _ _ _ _ _ _ _ B locDual twLine F _ _ Q q hfdq
    rw [Finset.sum_insert hqNot]
    omega

/-- Multi-prime rank-1 dimension bound: `finrank S_∅ ≤ finrank S_Q + Q.card`. -/
theorem finrank_dual_le_finrank_twAugmented_add_card (Q : Finset V)
    (hfdLine : ∀ q ∈ Q, FiniteDimensional k (twLine q))
    (hLine : ∀ q ∈ Q, finrank k (twLine q) ≤ 1) :
    finrank k (selmerModule locDual (dualSelmerStructure B F)) ≤
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card := by
  have hsum := finrank_dual_le_finrank_twAugmented_add_sum B locDual twLine F Q hfdLine
  have hleCard : ∑ q ∈ Q, finrank k (twLine q) ≤ Q.card :=
    (Finset.sum_le_sum hLine).trans_eq (by simp)
  omega

/-- Positive dual Selmer rank whenever `Q.card < finrank S_∅` and each `twLine q` has `finrank ≤ 1`.
-/
theorem one_le_finrank_dual_twAugmented_of_card_lt {Q : Finset V}
    (hfdLine : ∀ q ∈ Q, FiniteDimensional k (twLine q))
    (hLine : ∀ q ∈ Q, finrank k (twLine q) ≤ 1)
    (hcard : Q.card < finrank k (selmerModule locDual (dualSelmerStructure B F))) :
    1 ≤
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) := by
  have h := finrank_dual_le_finrank_twAugmented_add_card B locDual twLine F Q hfdLine hLine
  omega

/-- **Sharpness Lower-Bound Theorem**: fewer than `r = finrank k S_∅` auxiliary places with
`finrank k (twLine q) ≤ 1` can **never** annihilate an `r`-dimensional dual Selmer module. -/
theorem dual_selmer_ne_bot_of_card_lt_finrank {Q : Finset V}
    (hfdLine : ∀ q ∈ Q, FiniteDimensional k (twLine q))
    (hLine : ∀ q ∈ Q, finrank k (twLine q) ≤ 1)
    (hcard : Q.card < finrank k (selmerModule locDual (dualSelmerStructure B F))) :
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) ≠ ⊥ := by
  have hpos := one_le_finrank_dual_twAugmented_of_card_lt B locDual twLine F hfdLine hLine hcard
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega
end FiniteDimDual
end DimensionDropAndSharpness

/-! ### 4. Level-`N` Taylor–Wiles Prime Selection & Greenberg–Wiles Tangent Balance -/

section LevelAnnihilationAndBalance

/-- Level-`N` Taylor–Wiles arithmetic congruence condition `normAt q ≡ 1 [MOD p ^ N]`. -/
def IsLevelTaylorWilesPlace {V : Type*} (normAt : V → ℕ) (p N : ℕ) (q : V) : Prop :=
  normAt q ≡ 1 [MOD p ^ N]

instance instDecidableIsLevelTaylorWilesPlace {V : Type*} (normAt : V → ℕ) (p N : ℕ) (q : V) :
    Decidable (IsLevelTaylorWilesPlace normAt p N q) :=
  inferInstanceAs (Decidable (normAt q ≡ 1 [MOD p ^ N]))

/-- Definitional unfolding of `IsLevelTaylorWilesPlace`. -/
theorem isLevelTaylorWilesPlace_def {V : Type*} (normAt : V → ℕ) (p N : ℕ) (q : V) :
    IsLevelTaylorWilesPlace normAt p N q ↔ normAt q ≡ 1 [MOD p ^ N] :=
  Iff.rfl

/-- At level `N = 0` (`p ^ 0 = 1`), every place satisfies `IsLevelTaylorWilesPlace`. -/
@[simp]
theorem isLevelTaylorWilesPlace_zero {V : Type*} (normAt : V → ℕ) (p : ℕ) (q : V) :
    IsLevelTaylorWilesPlace normAt p 0 q := by
  simpa [IsLevelTaylorWilesPlace] using Nat.modEq_one

/-- Downward level monotonicity: `M ≤ N` transfers `IsLevelTaylorWilesPlace` from `N` to `M`. -/
theorem IsLevelTaylorWilesPlace.mono_level {V : Type*} {normAt : V → ℕ} {p M N : ℕ} {q : V}
    (hMN : M ≤ N) (hq : IsLevelTaylorWilesPlace normAt p N q) :
    IsLevelTaylorWilesPlace normAt p M q :=
  hq.of_dvd (pow_dvd_pow p hMN)

/-- Divisibility form: when `1 ≤ normAt q`, `IsLevelTaylorWilesPlace` gives `p ^ N ∣ normAt q - 1`.
-/
theorem IsLevelTaylorWilesPlace.dvd_sub_one {V : Type*} {normAt : V → ℕ} {p N : ℕ} {q : V}
    (hq1 : 1 ≤ normAt q) (hq : IsLevelTaylorWilesPlace normAt p N q) :
    p ^ N ∣ normAt q - 1 :=
  (Nat.modEq_iff_dvd' hq1).mp hq.symm

section FieldSupply
variable {k V : Type*} {Hloc HlocDual : V → Type*} {Hglob HglobDual : Type*} [Field k]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  [AddCommGroup Hglob] [Module k Hglob] [AddCommGroup HglobDual] [Module k HglobDual]

private lemma submodule_eq_bot_of_finrank_zero {S : Submodule k HglobDual}
    [FiniteDimensional k S] (h : finrank k S = 0) : S = ⊥ :=
  Submodule.finrank_eq_zero.mp h

/-- Cohomological/Chebotarev auxiliary-place supply predicate: for every level `N : ℕ`, finite
avoidance set `S_avoid : Finset V`, and nonzero `ψ ∈ S^⊥(F)`, there exists `q ∉ S_avoid` with
`normAt q ≡ 1 [MOD p ^ N]` and `x ∈ twLine q` such that `B q x (locDual q ψ) ≠ 0`. -/
def AdmitsLevelAuxiliaryPlace (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : LinearSelmerStructure k Hloc)
    (twLine : ∀ v : V, Submodule k (Hloc v)) (normAt : V → ℕ) (p : ℕ) : Prop :=
  ∀ (N : ℕ) (S_avoid : Finset V) (ψ : HglobDual),
    ψ ∈ selmerModule locDual (dualSelmerStructure B F) → ψ ≠ 0 →
      ∃ q ∉ S_avoid, IsLevelTaylorWilesPlace normAt p N q ∧ ∃ x ∈ twLine q, B q x (locDual q ψ) ≠ 0

/-- Definitional characterization of `AdmitsLevelAuxiliaryPlace`. -/
theorem admitsLevelAuxiliaryPlace_def (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : LinearSelmerStructure k Hloc)
    (twLine : ∀ v : V, Submodule k (Hloc v)) (normAt : V → ℕ) (p : ℕ) :
    AdmitsLevelAuxiliaryPlace B locDual F twLine normAt p ↔
      ∀ (N : ℕ) (S_avoid : Finset V) (ψ : HglobDual),
        ψ ∈ selmerModule locDual (dualSelmerStructure B F) → ψ ≠ 0 →
          ∃ q ∉ S_avoid,
            IsLevelTaylorWilesPlace normAt p N q ∧ ∃ x ∈ twLine q, B q x (locDual q ψ) ≠ 0 :=
  Iff.rfl

section InductiveSelection
variable (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
  (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : LinearSelmerStructure k Hloc)
  (twLine : ∀ v : V, Submodule k (Hloc v))
  [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B F))]

private lemma exists_extension_annihilating_dual_of_bound [DecidableEq V] {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual F twLine normAt p) (N : ℕ) (S_bad : Finset V) :
    ∀ (m : ℕ) (Q₀ : Finset V),
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₀))) ≤ m →
      ∃ Q_ext : Finset V, Disjoint Q_ext (S_bad ∪ Q₀) ∧
        Q_ext.card ≤
          finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₀))) ∧
        (∀ q ∈ Q_ext, IsLevelTaylorWilesPlace normAt p N q) ∧
        selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine (Q_ext ∪ Q₀))) =
          ⊥ := by
  intro m
  induction m with
  | zero =>
    intro Q₀ hm
    have hfd₀ := finiteDimensional_dual_twAugmented B locDual twLine F Q₀
    have hbot := @submodule_eq_bot_of_finrank_zero k HglobDual _ _ _ _ hfd₀
      (Nat.eq_zero_of_le_zero hm)
    refine ⟨∅, Finset.disjoint_empty_left _, Nat.zero_le _, ?_, by simpa using hbot⟩
    intro q hq
    exact False.elim (Finset.notMem_empty q hq)
  | succ m ih =>
    intro Q₀ hm
    by_cases hbot :
        selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₀)) = ⊥
    · refine ⟨∅, Finset.disjoint_empty_left _, Nat.zero_le _, ?_, by simpa using hbot⟩
      intro q hq
      exact False.elim (Finset.notMem_empty q hq)
    · obtain ⟨ψ, hψS₀, hψNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hψBase := dual_selmerModule_twAugmented_le B locDual F twLine Q₀ hψS₀
      obtain ⟨q, hqAvoid, hqLevel, x, hxLine, hpair⟩ := hSupply N (S_bad ∪ Q₀) ψ hψBase hψNe
      have hlt :=
        finrank_dual_twAugmented_insert_lt_of_pairing_ne_zero B locDual twLine F hψS₀ hxLine hpair
      obtain ⟨Q', hDisj', hCard', hLev', hBot'⟩ := ih (insert q Q₀) (by omega)
      have hqIn : q ∈ S_bad ∪ insert q Q₀ :=
        Finset.mem_union_right S_bad (Finset.mem_insert_self q Q₀)
      have hqNotQ' : q ∉ Q' := fun hq' ↦ Finset.disjoint_left.mp hDisj' hq' hqIn
      refine ⟨insert q Q', ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_insert_left]
        refine ⟨hqAvoid, hDisj'.mono_right fun v hv ↦ ?_⟩
        rcases Finset.mem_union.mp hv with hvB | hvQ₀
        · exact Finset.mem_union_left _ hvB
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hvQ₀)
      · rw [Finset.card_insert_of_notMem hqNotQ']
        omega
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hqLevel
        · exact hLev' v hv'
      · have hunion : insert q Q' ∪ Q₀ = Q' ∪ insert q Q₀ := by
          ext v
          simp
        rwa [hunion]

/-- General level-`N` Taylor–Wiles prime selection (without rank-1 local bound). -/
theorem exists_taylorWiles_prime_set_le_finrank {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual F twLine normAt p) (N : ℕ) (S_bad : Finset V) :
    ∃ Q_N : Finset V, Disjoint Q_N S_bad ∧
      Q_N.card ≤ finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ := by
  classical
  have h0 :
      finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine ∅))) ≤
        finrank k (selmerModule locDual (dualSelmerStructure B F)) := by
    rw [twAugmentedSelmer_empty]
  obtain ⟨Q_N, hDisj, hCard, hLev, hBot⟩ :=
    exists_extension_annihilating_dual_of_bound B locDual F twLine hSupply N S_bad _ ∅ h0
  rw [Finset.union_empty] at hDisj hBot
  rw [twAugmentedSelmer_empty] at hCard
  exact ⟨Q_N, hDisj, hCard, hLev, hBot⟩

/-- **Inductive Taylor–Wiles Dual Selmer Annihilation Theorem**: under `AdmitsLevelAuxiliaryPlace`
and `finrank k (twLine q) ≤ 1`, for every `N : ℕ` and `S_bad : Finset V` there exists `Q_N` disjoint
from `S_bad` of **exact** cardinality `r = finrank S_∅` whose places all satisfy
`normAt q ≡ 1 [MOD p ^ N]` and completely annihilate the dual Selmer module. -/
theorem exists_taylorWiles_prime_set_annihilating_dualSelmer {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual F twLine normAt p)
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, finrank k (twLine q) ≤ 1) (N : ℕ) (S_bad : Finset V) :
    ∃ Q_N : Finset V, Disjoint Q_N S_bad ∧
      Q_N.card = finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ := by
  obtain ⟨Q_N, hDisj, hCardLe, hLev, hBot⟩ :=
    exists_taylorWiles_prime_set_le_finrank B locDual F twLine hSupply N S_bad
  have hCardGe : finrank k (selmerModule locDual (dualSelmerStructure B F)) ≤ Q_N.card := by
    by_contra hlt
    exact dual_selmer_ne_bot_of_card_lt_finrank B locDual twLine F
      (fun q _ ↦ hfdLine q) (fun q _ ↦ hLine q) (not_le.mp hlt) hBot
  exact ⟨Q_N, hDisj, le_antisymm hCardLe hCardGe, hLev, hBot⟩

/-- Direct hypothesis-unfolded form of `exists_taylorWiles_prime_set_annihilating_dualSelmer`. -/
theorem exists_taylorWiles_prime_set_of_forall_exists {normAt : V → ℕ} {p : ℕ}
    (hSupply : ∀ (N : ℕ) (S_avoid : Finset V) (ψ : HglobDual),
      ψ ∈ selmerModule locDual (dualSelmerStructure B F) → ψ ≠ 0 →
        ∃ q ∉ S_avoid, normAt q ≡ 1 [MOD p ^ N] ∧ ∃ x ∈ twLine q, B q x (locDual q ψ) ≠ 0)
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, finrank k (twLine q) ≤ 1) (N : ℕ) (S_bad : Finset V) :
    ∃ Q_N : Finset V, Disjoint Q_N S_bad ∧
      Q_N.card = finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ q ∈ Q_N, normAt q ≡ 1 [MOD p ^ N]) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ :=
  exists_taylorWiles_prime_set_annihilating_dualSelmer B locDual F twLine hSupply hfdLine hLine
    N S_bad
end InductiveSelection

/-! #### Greenberg–Wiles Euler-Characteristic Rank Balance -/

/-- Derivation of Greenberg–Wiles Euler-characteristic rank balance from a four-term Poitou–Tate
exact sequence `0 → S(F) → S(F^Q) → LocSurplus → DualObs → 0`. -/
theorem greenbergWiles_balance_of_exact_poitouTate
    {SPrimalBase SPrimalAug LocSurplus DualObs SDualBase SDualAug : Type*}
    [AddCommGroup SPrimalBase] [Module k SPrimalBase]
    [AddCommGroup SPrimalAug] [Module k SPrimalAug] [FiniteDimensional k SPrimalAug]
    [AddCommGroup LocSurplus] [Module k LocSurplus] [FiniteDimensional k LocSurplus]
    [AddCommGroup DualObs] [Module k DualObs]
    [AddCommGroup SDualBase] [Module k SDualBase]
    [AddCommGroup SDualAug] [Module k SDualAug]
    (α : SPrimalBase →ₗ[k] SPrimalAug) (β : SPrimalAug →ₗ[k] LocSurplus)
    (γ : LocSurplus →ₗ[k] DualObs) (hα : Function.Injective α) (hαβ : Function.Exact α β)
    (hβγ : Function.Exact β γ) (hγ : Function.Surjective γ)
    (hDual : finrank k DualObs + finrank k SDualAug = finrank k SDualBase) :
    finrank k SPrimalAug + finrank k SDualBase =
      finrank k SPrimalBase + finrank k SDualAug + finrank k LocSurplus := by
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  have h2 := LinearMap.finrank_range_add_finrank_ker γ
  have hkerβ : finrank k (LinearMap.ker β) = finrank k SPrimalBase := by
    rw [hαβ.linearMap_ker_eq, LinearMap.finrank_range_of_inj hα]
  have hrangeγ : finrank k (LinearMap.range γ) = finrank k DualObs := by
    rw [LinearMap.range_eq_top.mpr hγ, finrank_top]
  rw [hβγ.linearMap_ker_eq, hrangeγ] at h2
  rw [hkerβ] at h1
  omega

section BalanceConsequences
variable (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
  (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : LinearSelmerStructure k Hloc)
  (twLine : ∀ v : V, Submodule k (Hloc v))

/-- Inductive multi-prime Greenberg–Wiles formula from single-place insertions. -/
theorem greenbergWiles_balance_of_insert_step [DecidableEq V] (δ : V → ℕ) {Q : Finset V}
    (hStep : ∀ (Q' : Finset V) (q : V), Q' ⊆ Q → q ∈ Q → q ∉ Q' →
      finrank k (selmerModule loc (twAugmentedSelmer F twLine (insert q Q'))) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q'))) =
      finrank k (selmerModule loc (twAugmentedSelmer F twLine Q')) +
        finrank k (selmerModule locDual
          (dualSelmerStructure B (twAugmentedSelmer F twLine (insert q Q')))) +
        δ q) :
    finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        ∑ q ∈ Q, δ q := by
  induction Q using Finset.induction with
  | empty =>
    rw [twAugmentedSelmer_empty]
    simp
  | @insert q Q' hqNot ih =>
    have hSub : Q' ⊆ insert q Q' := Finset.subset_insert q Q'
    have hIH := ih fun Q'' v hQ'' hv hnot ↦
      hStep Q'' v (hQ''.trans hSub) (Finset.mem_insert_of_mem hv) hnot
    have hIns := hStep Q' q hSub (Finset.mem_insert_self q Q') hqNot
    rw [Finset.sum_insert hqNot]
    omega

/-- **Exact Augmented Tangent Rank Formula under Dual Vanishing**:
`finrank S(F^Q) + finrank S^⊥(F) = finrank S(F) + Q.card` for every annihilating `Q` (`|Q| ≥ r`). -/
theorem finrank_selmer_twAugmented_of_dual_eq_bot {Q : Finset V}
    (hGW : finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card)
    (hDualBot : selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) = ⊥) :
    finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) + Q.card := by
  rwa [hDualBot, finrank_bot, add_zero] at hGW

/-- **Level-Independent Balanced Tangent Rank**: when `Q.card = finrank S^⊥(F)` and `S^⊥(F^Q) = ⊥`,
Greenberg–Wiles balance forces `finrank S(F^Q) = finrank S(F)`, strictly independent of `N`. -/
theorem finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank {Q : Finset V}
    (hGW : finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card)
    (hCard : Q.card = finrank k (selmerModule locDual (dualSelmerStructure B F)))
    (hDualBot : selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) = ⊥) :
    finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) =
      finrank k (selmerModule loc F) := by
  have h := finrank_selmer_twAugmented_of_dual_eq_bot B loc locDual F twLine hGW hDualBot
  omega

/-- Minimal-base specialization (`selmerModule loc F = ⊥`) for arbitrary annihilating `Q`. -/
theorem finrank_selmer_twAugmented_of_primal_eq_bot_of_dual_eq_bot {Q : Finset V}
    (hGW : finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card)
    (hPrimalBot : selmerModule loc F = ⊥)
    (hDualBot : selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) = ⊥) :
    finrank k (selmerModule locDual (dualSelmerStructure B F)) ≤ Q.card ∧
      finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) =
        Q.card - finrank k (selmerModule locDual (dualSelmerStructure B F)) := by
  have h := finrank_selmer_twAugmented_of_dual_eq_bot B loc locDual F twLine hGW hDualBot
  rw [hPrimalBot, finrank_bot, zero_add] at h
  exact ⟨by omega, by omega⟩

/-- Minimal unobstructed base case with `Q.card = finrank S^⊥(F)`: forces `S(F^Q) = ⊥`. -/
theorem selmer_twAugmented_eq_bot_of_primal_eq_bot_of_card_eq_dual_finrank {Q : Finset V}
    [FiniteDimensional k (selmerModule loc (twAugmentedSelmer F twLine Q))]
    (hGW : finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card)
    (hPrimalBot : selmerModule loc F = ⊥)
    (hCard : Q.card = finrank k (selmerModule locDual (dualSelmerStructure B F)))
    (hDualBot : selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) = ⊥) :
    selmerModule loc (twAugmentedSelmer F twLine Q) = ⊥ := by
  have heq := finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank B loc locDual F twLine
    hGW hCard hDualBot
  rw [hPrimalBot, finrank_bot] at heq
  exact Submodule.finrank_eq_zero.mp heq

/-- **Master Level-`N` Taylor–Wiles Prime Selection with Level-Independent Tangent Rank**. -/
theorem exists_taylorWiles_prime_set_balanced_tangent {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual F twLine normAt p)
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B F))]
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, finrank k (twLine q) ≤ 1) (N : ℕ) (S_bad : Finset V)
    (hGW : ∀ Q : Finset V, Disjoint Q S_bad → (∀ q ∈ Q, IsLevelTaylorWilesPlace normAt p N q) →
      finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      finrank k (selmerModule loc F) +
        finrank k (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card) :
    ∃ Q_N : Finset V, Disjoint Q_N S_bad ∧
      Q_N.card = finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ ∧
      finrank k (selmerModule loc (twAugmentedSelmer F twLine Q_N)) =
        finrank k (selmerModule loc F) := by
  obtain ⟨Q_N, hDisj, hCard, hLev, hBot⟩ :=
    exists_taylorWiles_prime_set_annihilating_dualSelmer B locDual F twLine hSupply hfdLine hLine
      N S_bad
  exact ⟨Q_N, hDisj, hCard, hLev, hBot,
    finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank B loc locDual F twLine
      (hGW Q_N hDisj hLev) hCard hBot⟩
end BalanceConsequences
end FieldSupply
end LevelAnnihilationAndBalance

/-! ### 5. Unconditional Rank-2 Arithmetic Witnesses over `ℚ` and `ZMod 5` -/

section ConcreteWitnesses

/-- Unconditional cyclotomic prime producer for `IsLevelTaylorWilesPlace`. -/
theorem exists_prime_gt_isLevelTaylorWilesPlace {p : ℕ} (hp : p ≠ 0) (N m : ℕ) :
    ∃ q : ℕ, Nat.Prime q ∧ m < q ∧ IsLevelTaylorWilesPlace id p N q :=
  Nat.exists_prime_gt_modEq_one m (pow_ne_zero N hp)

/-- Finite-avoidance prime producer for `IsLevelTaylorWilesPlace`. -/
theorem exists_prime_notMem_isLevelTaylorWilesPlace {p : ℕ} (hp : p ≠ 0) (N : ℕ)
    (S_avoid : Finset ℕ) : ∃ q ∉ S_avoid, Nat.Prime q ∧ IsLevelTaylorWilesPlace id p N q := by
  obtain ⟨q, hprime, hgt, hmod⟩ := exists_prime_gt_isLevelTaylorWilesPlace hp N (S_avoid.sup id)
  exact ⟨q, fun hmem ↦ (Finset.le_sup (f := id) hmem).not_gt hgt, hprime, hmod⟩

/-! #### 5A. Rank-2 Vandermonde Prime-Pool Witness over `ℚ` (`p = 5`) -/

section RatVandermondeWitness

/-- Candidate 1-dimensional Taylor–Wiles line over `ℚ` supported strictly at primes `q : ℕ`. -/
noncomputable def ratPrimeLine (q : ℕ) : Submodule ℚ ℚ :=
  by
    classical
    exact if Nat.Prime q then ⊤ else ⊥

/-- Standard multiplication local pairing `x, y ↦ x * y` on `ℚ` at each place `q : ℕ`. -/
def ratPrimePairing (q : ℕ) : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  let _ := q
  LinearMap.mul ℚ ℚ

/-- Vandermonde family of localizations `(a, b) ↦ a + q * b` from `ℚ × ℚ` to `ℚ`. -/
def ratVandermondeLocDual (q : ℕ) : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.fst ℚ ℚ ℚ + (q : ℚ) • LinearMap.snd ℚ ℚ ℚ

@[simp]
theorem ratVandermondeLocDual_apply (q : ℕ) (ψ : ℚ × ℚ) :
    ratVandermondeLocDual q ψ = ψ.1 + (q : ℚ) * ψ.2 := by
  simp [ratVandermondeLocDual]

/-- At every `q : ℕ`, `ratPrimeLine q` has `ℚ`-dimension at most `1`. -/
theorem finrank_ratPrimeLine_le_one (q : ℕ) : finrank ℚ (ratPrimeLine q) ≤ 1 :=
  (Submodule.finrank_le (ratPrimeLine q)).trans_eq (CommSemiring.finrank_self ℚ)

/-- The unaugmented dual Selmer module under `ratVandermondeLocDual` has `ℚ`-dimension `r = 2`. -/
theorem finrank_dual_ratVandermonde_base :
    finrank ℚ
      (selmerModule ratVandermondeLocDual
        (dualSelmerStructure ratPrimePairing (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ)))) =
      2 := by
  rw [dualSelmerStructure_strictSelmerStructure, selmerModule_canonicalSelmerStructure,
    finrank_top, finrank_prod, CommSemiring.finrank_self]

/-- **Unconditional Producer 1 for `AdmitsLevelAuxiliaryPlace`** (over `ℚ` with `p = 5`, `r = 2`).
-/
theorem admitsLevelAuxiliaryPlace_ratVandermonde :
    AdmitsLevelAuxiliaryPlace (k := ℚ) (Hloc := fun _ : ℕ ↦ ℚ) (HlocDual := fun _ : ℕ ↦ ℚ)
      ratPrimePairing ratVandermondeLocDual strictSelmerStructure ratPrimeLine id 5 := by
  intro N S_avoid ψ _hψ hψNe
  obtain ⟨q₁, hq₁Prime, hq₁Gt, hq₁Mod⟩ :=
    exists_prime_gt_isLevelTaylorWilesPlace (by decide : (5 : ℕ) ≠ 0) N (S_avoid.sup id)
  obtain ⟨q₂, hq₂Prime, hq₂Gt, hq₂Mod⟩ :=
    exists_prime_gt_isLevelTaylorWilesPlace (by decide : (5 : ℕ) ≠ 0) N q₁
  have hq₁Not : q₁ ∉ S_avoid := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hq₁Gt
  have hq₂Not : q₂ ∉ S_avoid := fun hm ↦
    (Finset.le_sup (f := id) hm).not_gt (hq₁Gt.trans hq₂Gt)
  rcases eq_or_ne (ratVandermondeLocDual q₁ ψ) 0 with hloc₁ | hloc₁
  · have hloc₂ : ratVandermondeLocDual q₂ ψ ≠ 0 := by
      intro hloc₂
      rw [ratVandermondeLocDual_apply] at hloc₁ hloc₂
      have hdiff : ((q₂ : ℚ) - (q₁ : ℚ)) * ψ.2 = 0 := by linarith
      have hqNe : (q₂ : ℚ) - (q₁ : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne hq₂Gt.ne')
      have hψ₂ : ψ.2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hqNe
      rw [hψ₂, mul_zero, add_zero] at hloc₁
      exact hψNe (Prod.ext hloc₁ hψ₂)
    refine ⟨q₂, hq₂Not, hq₂Mod, 1, ?_, by simpa [ratPrimePairing] using hloc₂⟩
    classical
    simp [ratPrimeLine, hq₂Prime]
  · refine ⟨q₁, hq₁Not, hq₁Mod, 1, ?_, by simpa [ratPrimePairing] using hloc₁⟩
    classical
    simp [ratPrimeLine, hq₁Prime]

/-- Unconditional level-`N` prime-set annihilation over `ℚ`. -/
theorem exists_ratVandermonde_level_prime_set (N : ℕ) (S_bad : Finset ℕ) :
    ∃ Q_N : Finset ℕ,
      Disjoint Q_N S_bad ∧ Q_N.card = 2 ∧ (∀ q ∈ Q_N, IsLevelTaylorWilesPlace id 5 N q) ∧
      selmerModule ratVandermondeLocDual
        (dualSelmerStructure ratPrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ)) ratPrimeLine Q_N)) =
        ⊥ := by
  obtain ⟨Q_N, hDisj, hCard, hLev, hBot⟩ :=
    exists_taylorWiles_prime_set_annihilating_dualSelmer
      (k := ℚ) (Hloc := fun _ : ℕ ↦ ℚ) (HlocDual := fun _ : ℕ ↦ ℚ)
      ratPrimePairing ratVandermondeLocDual strictSelmerStructure ratPrimeLine
      admitsLevelAuxiliaryPlace_ratVandermonde (fun _ ↦ inferInstance) finrank_ratPrimeLine_le_one
      N S_bad
  rw [finrank_dual_ratVandermonde_base] at hCard
  exact ⟨Q_N, hDisj, hCard, hLev, hBot⟩

/-- Sharpness witness over `ℚ`: no singleton `{q}` can annihilate the rank-2 dual Selmer module. -/
theorem ratVandermonde_dual_ne_bot_singleton (q : ℕ) :
    selmerModule ratVandermondeLocDual
      (dualSelmerStructure ratPrimePairing
        (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ)) ratPrimeLine {q})) ≠
      ⊥ := by
  refine dual_selmer_ne_bot_of_card_lt_finrank (k := ℚ) (Hloc := fun _ : ℕ ↦ ℚ)
    (HlocDual := fun _ : ℕ ↦ ℚ) ratPrimePairing ratVandermondeLocDual ratPrimeLine
    strictSelmerStructure (fun _ _ ↦ inferInstance) (fun v _ ↦ finrank_ratPrimeLine_le_one v) ?_
  rw [Finset.card_singleton, finrank_dual_ratVandermonde_base]
  decide

/-- Explicit level-`1` (`5 ^ 1 = 5`) 2-prime annihilation `Q₁ = {11, 31}` over `ℚ`. -/
theorem ratVandermonde_dual_eq_bot_eleven_thirtyOne :
    IsLevelTaylorWilesPlace id 5 1 11 ∧ IsLevelTaylorWilesPlace id 5 1 31 ∧
      ({11, 31} : Finset ℕ).card = 2 ∧
      selmerModule ratVandermondeLocDual
        (dualSelmerStructure ratPrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ)) ratPrimeLine
            {11, 31})) = ⊥ ∧
      twDualEvalMap (k := ℚ) (Hloc := fun _ : ℕ ↦ ℚ) (HlocDual := fun _ : ℕ ↦ ℚ)
        ratPrimePairing ratVandermondeLocDual ratPrimeLine ⊤ 11 ⟨(1, 0), Submodule.mem_top⟩
        ⟨1, by
          classical
          have hp11 : Nat.Prime 11 := by decide
          simp [ratPrimeLine, hp11]⟩ = 1 := by
  refine ⟨by decide, by decide, by decide, ?_, by simp [ratPrimePairing]⟩
  rw [eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_bot]
  have hmem := mem_selmerModule_iff.mp hψ
  have h11 := hmem 11
  have h31 := hmem 31
  have hp11 : Nat.Prime 11 := by decide
  have hp31 : Nat.Prime 31 := by decide
  rw [dualSelmerStructure_twAugmented_localCond_of_mem ratPrimePairing (by decide : 11 ∈ _)] at h11
  rw [dualSelmerStructure_twAugmented_localCond_of_mem ratPrimePairing (by decide : 31 ∈ _)] at h31
  have horth11 : (1 : ℚ) * ratVandermondeLocDual 11 ψ = 0 := by
    refine Submodule.mem_orthogonalBilin.mp h11.2 1 ?_
    classical
    simp [ratPrimeLine, hp11]
  have horth31 : (1 : ℚ) * ratVandermondeLocDual 31 ψ = 0 := by
    refine Submodule.mem_orthogonalBilin.mp h31.2 1 ?_
    classical
    simp [ratPrimeLine, hp31]
  rw [one_mul, ratVandermondeLocDual_apply] at horth11 horth31
  norm_num at horth11 horth31
  have hψ2 : ψ.2 = 0 := by linarith
  have hψ1 : ψ.1 = 0 := by linarith
  exact Prod.ext hψ1 hψ2
end RatVandermondeWitness

/-! #### 5B. Rank-2 Dihedral Frobenius-Split Witness over `ZMod 5` (`p = 5`) -/

section ZModFiveWitness

/-- Primality witness for `5`, registered locally so `ZMod 5` carries its `Field` structure. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

attribute [local instance] fact_prime_five

/-- Candidate 1-dimensional Taylor–Wiles line over `ZMod 5` supported strictly at primes `q : ℕ`. -/
noncomputable def zmodFivePrimeLine (q : ℕ) : Submodule (ZMod 5) (ZMod 5) :=
  by
    classical
    exact if Nat.Prime q then ⊤ else ⊥

/-- Standard multiplication local pairing on `ZMod 5` at each place `q : ℕ`. -/
def zmodFivePrimePairing (q : ℕ) : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 :=
  let _ := q
  LinearMap.mul (ZMod 5) (ZMod 5)

/-- Dihedral `χ_{-4}`-split localization family on `(ZMod 5) × (ZMod 5)`. -/
def zmodFiveSplitLocDual (q : ℕ) : (ZMod 5 × ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
  if q % 4 = 1 then LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)
  else LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5)

/-- At every `q : ℕ`, `zmodFivePrimeLine q` has `(ZMod 5)`-dimension at most `1`. -/
theorem finrank_zmodFivePrimeLine_le_one (q : ℕ) : finrank (ZMod 5) (zmodFivePrimeLine q) ≤ 1 :=
  (Submodule.finrank_le (zmodFivePrimeLine q)).trans_eq (CommSemiring.finrank_self (ZMod 5))

/-- The unaugmented dual Selmer module over `ZMod 5` has exact dimension `r = 2`. -/
theorem finrank_dual_zmodFiveSplit_base :
    finrank (ZMod 5)
      (selmerModule zmodFiveSplitLocDual
        (dualSelmerStructure zmodFivePrimePairing
          (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5)))) = 2 := by
  rw [dualSelmerStructure_strictSelmerStructure, selmerModule_canonicalSelmerStructure,
    finrank_top, finrank_prod, CommSemiring.finrank_self]

private lemma two_mul_five_pow_add_one_modEq_four (N : ℕ) : 2 * 5 ^ N + 1 ≡ 3 [MOD 4] := by
  have h5 : 5 ≡ 1 [MOD 4] := by decide
  have hpow : 5 ^ N ≡ 1 ^ N [MOD 4] := h5.pow N
  rw [one_pow] at hpow
  exact (hpow.mul_left 2).add_right 1

private lemma two_mul_five_pow_add_one_modEq_five_pow (N : ℕ) :
    2 * 5 ^ N + 1 ≡ 1 [MOD 5 ^ N] := by
  have h0 : 2 * 5 ^ N ≡ 0 [MOD 5 ^ N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (5 ^ N) 2)
  have h1 := h0.add_right 1
  rwa [zero_add] at h1

private lemma coprime_two_mul_five_pow_add_one (N : ℕ) :
    Nat.Coprime (2 * 5 ^ N + 1) (4 * 5 ^ N) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · have hmod := two_mul_five_pow_add_one_modEq_four N
    rw [Nat.Coprime, hmod.gcd_eq]
    decide
  · have hdvd := two_mul_five_pow_add_one_modEq_five_pow N
    rw [Nat.Coprime, hdvd.gcd_eq, Nat.gcd_one_left]

/-- **Unconditional Producer 2 for `AdmitsLevelAuxiliaryPlace`** (over `ZMod 5` with `p = 5`,
`r = 2`) via Dirichlet's theorem modulo `4 * 5 ^ N`. -/
theorem admitsLevelAuxiliaryPlace_zmodFiveSplit :
    AdmitsLevelAuxiliaryPlace (k := ZMod 5) (Hloc := fun _ : ℕ ↦ ZMod 5)
      (HlocDual := fun _ : ℕ ↦ ZMod 5) zmodFivePrimePairing zmodFiveSplitLocDual
      strictSelmerStructure zmodFivePrimeLine id 5 := by
  intro N S_avoid ψ _hψ hψNe
  have hModNe : 4 * 5 ^ N ≠ 0 := by positivity
  rcases eq_or_ne ψ.1 0 with hψ1 | hψ1
  · have hψ2 : ψ.2 ≠ 0 := fun h2 ↦ hψNe (Prod.ext hψ1 h2)
    obtain ⟨q, hqGt, hqPrime, hqMod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (S_avoid.sup id) hModNe
        (coprime_two_mul_five_pow_add_one N)
    have hqNot : q ∉ S_avoid := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hqGt
    have hqMod5 : IsLevelTaylorWilesPlace id 5 N q :=
      (hqMod.of_dvd (dvd_mul_left (5 ^ N) 4)).trans (two_mul_five_pow_add_one_modEq_five_pow N)
    have hqMod4 : q % 4 ≠ 1 := by
      have h4 : q ≡ 3 [MOD 4] :=
        (hqMod.of_dvd (dvd_mul_right 4 (5 ^ N))).trans (two_mul_five_pow_add_one_modEq_four N)
      have hrem : q % 4 = 3 := by simpa [Nat.ModEq] using h4
      omega
    refine ⟨q, hqNot, hqMod5, 1, ?_, by simpa [zmodFivePrimePairing, zmodFiveSplitLocDual, hqMod4]
      using hψ2⟩
    classical
    simp [zmodFivePrimeLine, hqPrime]
  · obtain ⟨q, hqGt, hqPrime, hqMod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (S_avoid.sup id) hModNe (Nat.coprime_one_left _)
    have hqNot : q ∉ S_avoid := fun hm ↦ (Finset.le_sup (f := id) hm).not_gt hqGt
    have hqMod5 : IsLevelTaylorWilesPlace id 5 N q := hqMod.of_dvd (dvd_mul_left (5 ^ N) 4)
    have hqMod4 : q % 4 = 1 := by
      have h4 : q ≡ 1 [MOD 4] := hqMod.of_dvd (dvd_mul_right 4 (5 ^ N))
      simpa [Nat.ModEq] using h4
    refine ⟨q, hqNot, hqMod5, 1, ?_, by simpa [zmodFivePrimePairing, zmodFiveSplitLocDual, hqMod4]
      using hψ1⟩
    classical
    simp [zmodFivePrimeLine, hqPrime]

/-- Unconditional level-`N` prime-set annihilation over `ZMod 5`. -/
theorem exists_zmodFiveSplit_level_prime_set (N : ℕ) (S_bad : Finset ℕ) :
    ∃ Q_N : Finset ℕ,
      Disjoint Q_N S_bad ∧ Q_N.card = 2 ∧ (∀ q ∈ Q_N, IsLevelTaylorWilesPlace id 5 N q) ∧
      selmerModule zmodFiveSplitLocDual
        (dualSelmerStructure zmodFivePrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
            zmodFivePrimeLine Q_N)) = ⊥ := by
  obtain ⟨Q_N, hDisj, hCard, hLev, hBot⟩ :=
    exists_taylorWiles_prime_set_annihilating_dualSelmer
      (k := ZMod 5) (Hloc := fun _ : ℕ ↦ ZMod 5) (HlocDual := fun _ : ℕ ↦ ZMod 5)
      zmodFivePrimePairing zmodFiveSplitLocDual strictSelmerStructure zmodFivePrimeLine
      admitsLevelAuxiliaryPlace_zmodFiveSplit (fun _ ↦ inferInstance)
      finrank_zmodFivePrimeLine_le_one N S_bad
  rw [finrank_dual_zmodFiveSplit_base] at hCard
  exact ⟨Q_N, hDisj, hCard, hLev, hBot⟩

/-- Sharpness witness over `ZMod 5`: no singleton `{q}` can annihilate the rank-2 dual Selmer
module. -/
theorem zmodFiveSplit_dual_ne_bot_singleton (q : ℕ) :
    selmerModule zmodFiveSplitLocDual
      (dualSelmerStructure zmodFivePrimePairing
        (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
          zmodFivePrimeLine {q})) ≠ ⊥ := by
  refine dual_selmer_ne_bot_of_card_lt_finrank (k := ZMod 5) (Hloc := fun _ : ℕ ↦ ZMod 5)
    (HlocDual := fun _ : ℕ ↦ ZMod 5) zmodFivePrimePairing zmodFiveSplitLocDual zmodFivePrimeLine
    strictSelmerStructure (fun _ _ ↦ inferInstance) (fun v _ ↦ finrank_zmodFivePrimeLine_le_one v)
    ?_
  rw [Finset.card_singleton, finrank_dual_zmodFiveSplit_base]
  decide

private lemma zmodFiveSplit_dual_eq_bot_of_opposite_mod_four {Q : Finset ℕ} {q₁ q₂ : ℕ}
    (hq₁Mem : q₁ ∈ Q) (hq₂Mem : q₂ ∈ Q) (hp₁ : Nat.Prime q₁) (hp₂ : Nat.Prime q₂)
    (hmod₁ : q₁ % 4 = 1) (hmod₂ : q₂ % 4 ≠ 1) :
    selmerModule zmodFiveSplitLocDual
      (dualSelmerStructure zmodFivePrimePairing
        (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
          zmodFivePrimeLine Q)) = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_bot]
  have hmem := mem_selmerModule_iff.mp hψ
  have h₁ := hmem q₁
  have h₂ := hmem q₂
  rw [dualSelmerStructure_twAugmented_localCond_of_mem zmodFivePrimePairing hq₁Mem] at h₁
  rw [dualSelmerStructure_twAugmented_localCond_of_mem zmodFivePrimePairing hq₂Mem] at h₂
  have horth₁ : (1 : ZMod 5) * zmodFiveSplitLocDual q₁ ψ = 0 := by
    refine Submodule.mem_orthogonalBilin.mp h₁.2 1 ?_
    classical
    simp [zmodFivePrimeLine, hp₁]
  have horth₂ : (1 : ZMod 5) * zmodFiveSplitLocDual q₂ ψ = 0 := by
    refine Submodule.mem_orthogonalBilin.mp h₂.2 1 ?_
    classical
    simp [zmodFivePrimeLine, hp₂]
  have hψ1 : ψ.1 = 0 := by simpa [zmodFiveSplitLocDual, hmod₁] using horth₁
  have hψ2 : ψ.2 = 0 := by simpa [zmodFiveSplitLocDual, hmod₂] using horth₂
  exact Prod.ext hψ1 hψ2

/-- Explicit level-`1` (`5 ^ 1 = 5`) 2-prime annihilation `Q₁ = {11, 41}` over `ZMod 5`. -/
theorem zmodFiveSplit_dual_eq_bot_eleven_fortyOne :
    IsLevelTaylorWilesPlace id 5 1 11 ∧ IsLevelTaylorWilesPlace id 5 1 41 ∧
      ({11, 41} : Finset ℕ).card = 2 ∧
      selmerModule zmodFiveSplitLocDual
        (dualSelmerStructure zmodFivePrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
            zmodFivePrimeLine {11, 41})) = ⊥ :=
  ⟨by decide, by decide, by decide,
    zmodFiveSplit_dual_eq_bot_of_opposite_mod_four (q₁ := 41) (q₂ := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit level-`2` (`5 ^ 2 = 25`) 2-prime annihilation `Q₂ = {101, 151}` over `ZMod 5`. -/
theorem zmodFiveSplit_dual_eq_bot_level_two :
    IsLevelTaylorWilesPlace id 5 2 101 ∧ IsLevelTaylorWilesPlace id 5 2 151 ∧
      ({101, 151} : Finset ℕ).card = 2 ∧
      selmerModule zmodFiveSplitLocDual
        (dualSelmerStructure zmodFivePrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
            zmodFivePrimeLine {101, 151})) = ⊥ :=
  ⟨by decide, by decide, by decide,
    zmodFiveSplit_dual_eq_bot_of_opposite_mod_four (q₁ := 101) (q₂ := 151)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
end ZModFiveWitness
end ConcreteWitnesses
end NumberTheory.ModularityLifting.SelmerAnnihilation
