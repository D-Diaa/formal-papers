module

public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Multiplicity

/-!
# Row-Wise Partition Addition, Diagram Union, and Monotonicity of Kronecker Coefficients

This module develops row-wise addition and multiset-union operations on Young diagrams and integer
partitions, together with **Manivel's (2015) / Christandl--Harrow--Mitchison (2007) monotonicity
theorem for Kronecker coefficients**: if $g_{\alpha, \beta, \gamma} > 0$, then for every triple of
partitions $(\lambda, \mu, \nu)$ of $n$,
$$
  g_{\lambda, \mu, \nu} \le g_{\lambda + \alpha,\, \mu + \beta,\, \nu + \gamma},
$$
where $+$ denotes row-wise addition of partitions.

The proof works over $\mathbb{C}$ via Schur--Weyl duality on
$(\mathbb{C}^p)^{\otimes d} \otimes (\mathbb{C}^q)^{\otimes d} \otimes (\mathbb{C}^r)^{\otimes d}$
and the integral domain $S(\mathbb{C}^p \otimes \mathbb{C}^q \otimes \mathbb{C}^r)$:
the joint highest-weight subspace of $S^d(\mathbb{C}^p \otimes \mathbb{C}^q \otimes \mathbb{C}^r)$
at weight $(\lambda, \mu, \nu)$ has complex dimension $g_{\lambda, \mu, \nu}$ (for
$p \ge \ell(\lambda)$, $q \ge \ell(\mu)$, $r \ge \ell(\nu)$), and multiplication by a nonzero
highest-weight polynomial of weight $(\alpha, \beta, \gamma)$ embeds it injectively into the
$(\lambda + \alpha, \mu + \beta, \nu + \gamma)$ highest-weight subspace.

## Main declarations

* `YoungDiagram.rowAdd`, `YoungDiagram.unionDiag`: row-wise addition and row-multiset union of
  Young diagrams, with `@[simp]`/`_def` APIs, commutativity, associativity, cardinality additivity,
  and transpose duality `(α.rowAdd β).transpose = α.transpose.unionDiag β.transpose`.
* `Nat.Partition.rowAdd`, `Nat.Partition.unionPart`: row-wise addition and multiset union of
  partitions, compatibility with `YoungDiagram.ofPartition`, and conjugate duality
  `(lam.rowAdd μ).conjugate = lam.conjugate.unionPart μ.conjugate`.
* `SymmetricGroup.spechtKroneckerCoeff_le_rowAdd`,
  `SymmetricGroup.diagramKroneckerCoeff_le_rowAdd`:
  Manivel / Christandl--Harrow--Mitchison monotonicity under row-wise addition.
* `SymmetricGroup.spechtKroneckerCoeff_le_unionPart_left_mid`,
  `SymmetricGroup.diagramKroneckerCoeff_le_unionDiag_left_mid`: dual monotonicity under union.
* `SymmetricGroup.one_le_spechtKroneckerCoeff_rowAdd_singletonSecondRow_one`,
  `SymmetricGroup.one_le_spechtKroneckerCoeff_rowAdd_indiscrete`: concrete non-vacuity witnesses.
-/

public section

open scoped BigOperators DirectSum TensorProduct

/-! ### Part 1: Row-wise addition and union of Young diagrams and partitions -/

namespace YoungDiagram

/-- **Row-wise addition** of two Young diagrams: row `i` has length `α.rowLen i + β.rowLen i`. -/
def rowAdd (α β : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (max (α.colLen 0) (β.colLen 0)) ↦ α.rowLen i + β.rowLen i)
    (fun _ _ hij ↦ Nat.add_le_add (α.rowLen_anti _ _ hij) (β.rowLen_anti _ _ hij))

/-- Unfolding identity for `YoungDiagram.rowAdd`. -/
theorem rowAdd_def (α β : YoungDiagram) :
    α.rowAdd β =
      ofRowLensFin (fun i : Fin (max (α.colLen 0) (β.colLen 0)) ↦ α.rowLen i + β.rowLen i)
        (fun _ _ hij ↦ Nat.add_le_add (α.rowLen_anti _ _ hij) (β.rowLen_anti _ _ hij)) := (rfl)

/-- The `i`-th row length of `α.rowAdd β` is `α.rowLen i + β.rowLen i`. -/
@[simp, grind =]
theorem rowLen_rowAdd (α β : YoungDiagram) (i : ℕ) :
    (α.rowAdd β).rowLen i = α.rowLen i + β.rowLen i := by
  let f : Fin (max (α.colLen 0) (β.colLen 0)) → ℕ := fun k ↦ α.rowLen k + β.rowLen k
  have hf : Antitone f := fun _ _ hij ↦
    Nat.add_le_add (α.rowLen_anti _ _ hij) (β.rowLen_anti _ _ hij)
  change (ofRowLensFin f hf).rowLen i = α.rowLen i + β.rowLen i
  by_cases hi : i < max (α.colLen 0) (β.colLen 0)
  · exact rowLen_ofRowLensFin f hf ⟨i, hi⟩
  · have hle : max (α.colLen 0) (β.colLen 0) ≤ i := Nat.not_lt.mp hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le f hf hle,
      rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hle),
      rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans hle)]

/-- The number of rows of `α.rowAdd β` is `max (α.colLen 0) (β.colLen 0)`. -/
@[simp, grind =]
theorem colLen_zero_rowAdd (α β : YoungDiagram) :
    (α.rowAdd β).colLen 0 = max (α.colLen 0) (β.colLen 0) := by
  apply le_antisymm
  · rw [rowAdd_def]; exact colLen_zero_ofRowLensFin_le _ _
  · refine max_le ?_ ?_
    · by_cases h : α.colLen 0 = 0
      · simp [h]
      · have hmem : (α.colLen 0 - 1, 0) ∈ α.rowAdd β := by
          rw [mem_iff_lt_rowLen, rowLen_rowAdd]
          have hα : 0 < α.rowLen (α.colLen 0 - 1) := by
            rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; omega
          omega
        rw [mem_iff_lt_colLen] at hmem; omega
    · by_cases h : β.colLen 0 = 0
      · simp [h]
      · have hmem : (β.colLen 0 - 1, 0) ∈ α.rowAdd β := by
          rw [mem_iff_lt_rowLen, rowLen_rowAdd]
          have hβ : 0 < β.rowLen (β.colLen 0 - 1) := by
            rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; omega
          omega
        rw [mem_iff_lt_colLen] at hmem; omega

/-- Row-wise addition adds cardinalities: `(α.rowAdd β).card = α.card + β.card`. -/
@[simp, grind =]
theorem card_rowAdd (α β : YoungDiagram) : (α.rowAdd β).card = α.card + β.card := by
  rw [card_eq_sum_range_rowLen (α.rowAdd β) (by rw [colLen_zero_rowAdd]),
    card_eq_sum_range_rowLen α (le_max_left _ _),
    card_eq_sum_range_rowLen β (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_rowAdd α β i

/-- Row-wise addition of Young diagrams is commutative. -/
theorem rowAdd_comm (α β : YoungDiagram) : α.rowAdd β = β.rowAdd α :=
  rowLen_injective <| funext fun i ↦ by rw [rowLen_rowAdd, rowLen_rowAdd, add_comm]

/-- Row-wise addition of Young diagrams is associative. -/
theorem rowAdd_assoc (α β γ : YoungDiagram) : (α.rowAdd β).rowAdd γ = α.rowAdd (β.rowAdd γ) :=
  rowLen_injective <| funext fun i ↦ by simp only [rowLen_rowAdd, add_assoc]

/-- The empty diagram is a left identity for `rowAdd`. -/
@[simp, grind =] theorem bot_rowAdd (α : YoungDiagram) : (⊥ : YoungDiagram).rowAdd α = α :=
  rowLen_injective <| funext fun i ↦ by simp

/-- The empty diagram is a right identity for `rowAdd`. -/
@[simp, grind =] theorem rowAdd_bot (α : YoungDiagram) : α.rowAdd ⊥ = α :=
  rowLen_injective <| funext fun i ↦ by simp

/-- **Row-multiset union** of two Young diagrams: transpose of the row-wise sum of transposes. -/
def unionDiag (α β : YoungDiagram) : YoungDiagram :=
  (α.transpose.rowAdd β.transpose).transpose

/-- Unfolding identity for `YoungDiagram.unionDiag`. -/
theorem unionDiag_def (α β : YoungDiagram) :
    α.unionDiag β = (α.transpose.rowAdd β.transpose).transpose := (rfl)

/-- The `j`-th column length of `α.unionDiag β` is `α.colLen j + β.colLen j`. -/
@[simp, grind =] theorem colLen_unionDiag (α β : YoungDiagram) (j : ℕ) :
    (α.unionDiag β).colLen j = α.colLen j + β.colLen j := by
  rw [unionDiag_def, colLen_transpose, rowLen_rowAdd, rowLen_transpose, rowLen_transpose]

/-- Transpose duality: `(α.rowAdd β).transpose = α.transpose.unionDiag β.transpose`. -/
@[simp, grind =] theorem transpose_rowAdd (α β : YoungDiagram) :
    (α.rowAdd β).transpose = α.transpose.unionDiag β.transpose := by
  rw [unionDiag_def, transpose_transpose, transpose_transpose]

/-- Transpose duality: `(α.unionDiag β).transpose = α.transpose.rowAdd β.transpose`. -/
@[simp, grind =] theorem transpose_unionDiag (α β : YoungDiagram) :
    (α.unionDiag β).transpose = α.transpose.rowAdd β.transpose := by
  rw [unionDiag_def, transpose_transpose]

/-- Multiset union adds cardinalities: `(α.unionDiag β).card = α.card + β.card`. -/
@[simp, grind =] theorem card_unionDiag (α β : YoungDiagram) :
    (α.unionDiag β).card = α.card + β.card := by
  rw [unionDiag_def, card_transpose, card_rowAdd, card_transpose, card_transpose]

/-- Multiset union of Young diagrams is commutative. -/
theorem unionDiag_comm (α β : YoungDiagram) : α.unionDiag β = β.unionDiag α := by
  rw [unionDiag_def, unionDiag_def, rowAdd_comm]

/-- Multiset union of Young diagrams is associative. -/
theorem unionDiag_assoc (α β γ : YoungDiagram) :
    (α.unionDiag β).unionDiag γ = α.unionDiag (β.unionDiag γ) := by
  rw [unionDiag_def, unionDiag_def, unionDiag_def, unionDiag_def, transpose_transpose,
    transpose_transpose, rowAdd_assoc]

private theorem transpose_bot_eq_bot : (⊥ : YoungDiagram).transpose = ⊥ :=
  rowLen_injective <| funext fun i ↦ by rw [rowLen_transpose, colLen_bot, rowLen_bot]

/-- The empty diagram is a left identity for `unionDiag`. -/
@[simp, grind =] theorem bot_unionDiag (α : YoungDiagram) : (⊥ : YoungDiagram).unionDiag α = α := by
  rw [unionDiag_def, transpose_bot_eq_bot, bot_rowAdd, transpose_transpose]

/-- The empty diagram is a right identity for `unionDiag`. -/
@[simp, grind =] theorem unionDiag_bot (α : YoungDiagram) : α.unionDiag ⊥ = α := by
  rw [unionDiag_def, transpose_bot_eq_bot, rowAdd_bot, transpose_transpose]

/-- The multiset of row lengths of `α.unionDiag β` is the sum of the multisets of row lengths of
`α` and `β`. -/
@[simp, grind =] theorem coe_rowLens_unionDiag (α β : YoungDiagram) :
    ((α.unionDiag β).rowLens : Multiset ℕ) =
      (α.rowLens : Multiset ℕ) + (β.rowLens : Multiset ℕ) := by
  refine Multiset.ext.mpr fun k ↦ ?_; rw [Multiset.count_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz (D : YoungDiagram) : Multiset.count 0 (D.rowLens : Multiset ℕ) = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ (D.pos_of_mem_rowLens 0 (Multiset.mem_coe.mp h)).ne' rfl
    rw [hz, hz, hz]
  · have hcnt (D : YoungDiagram) :
        Multiset.count k (D.rowLens : Multiset ℕ) = D.colLen (k - 1) - D.colLen k := by
      have hge (j : ℕ) : ((D.rowLens : Multiset ℕ).filter (j < ·)).card = D.colLen j := by
        rw [← toPartition_parts D rfl, ← colLen_ofPartition, ofPartition_toPartition]
      have hsub : (D.rowLens : Multiset ℕ).filter (k - 1 < ·) =
          (D.rowLens : Multiset ℕ).filter (k < ·) + (D.rowLens : Multiset ℕ).filter (· = k) := by
        refine Multiset.ext.mpr fun x ↦ ?_
        rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
        by_cases h1 : k < x
        · simp [h1, show k - 1 < x by omega, show x ≠ k by omega]
        · by_cases h3 : x = k
          · subst h3; simp [show x - 1 < x by omega]
          · simp [h1, h3, show ¬ k - 1 < x by omega]
      have hcard := congrArg Multiset.card hsub
      rw [Multiset.card_add, hge (k - 1), hge k, Multiset.filter_eq',
        Multiset.card_replicate] at hcard; omega
    rw [hcnt, hcnt, hcnt, colLen_unionDiag, colLen_unionDiag]
    have hα := α.colLen_anti (k - 1) k (Nat.sub_le k 1)
    have hβ := β.colLen_anti (k - 1) k (Nat.sub_le k 1); omega
end YoungDiagram

namespace Nat.Partition
/-- **Row-wise addition** of partitions `lam : n.Partition` and `α : m.Partition`: the partition
of `n + m` whose `i`-th largest part is `lam_i + α_i`. -/
def rowAdd {n m : ℕ} (lam : n.Partition) (α : m.Partition) : (n + m).Partition :=
  ((YoungDiagram.ofPartition lam).rowAdd (YoungDiagram.ofPartition α)).toPartition <| by
    rw [YoungDiagram.card_rowAdd, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]

/-- Unfolding identity for `Nat.Partition.rowAdd`. -/
theorem rowAdd_def {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    lam.rowAdd α =
      ((YoungDiagram.ofPartition lam).rowAdd (YoungDiagram.ofPartition α)).toPartition
        (by rw [YoungDiagram.card_rowAdd, YoungDiagram.card_ofPartition,
          YoungDiagram.card_ofPartition]) := (rfl)

/-- `YoungDiagram.ofPartition` carries `Nat.Partition.rowAdd` to `YoungDiagram.rowAdd`. -/
@[simp, grind =] theorem ofPartition_rowAdd {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    YoungDiagram.ofPartition (lam.rowAdd α) =
      (YoungDiagram.ofPartition lam).rowAdd (YoungDiagram.ofPartition α) :=
  YoungDiagram.ofPartition_toPartition _

/-- The number of parts of `lam.rowAdd α` is `max lam.parts.card α.parts.card`. -/
@[simp, grind =] theorem card_parts_rowAdd {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    (lam.rowAdd α).parts.card = max lam.parts.card α.parts.card := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_rowAdd,
    YoungDiagram.colLen_zero_rowAdd, YoungDiagram.colLen_zero_ofPartition,
    YoungDiagram.colLen_zero_ofPartition]

/-- **Multiset union** of partitions `lam : n.Partition` and `α : m.Partition`: the partition of
`n + m` whose multiset of parts is `lam.parts + α.parts`. -/
def unionPart {n m : ℕ} (lam : n.Partition) (α : m.Partition) : (n + m).Partition where
  parts := lam.parts + α.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim (fun h ↦ lam.parts_pos h) (fun h ↦ α.parts_pos h)
  parts_sum := by rw [Multiset.sum_add, lam.parts_sum, α.parts_sum]

/-- Unfolding identity for `Nat.Partition.unionPart`. -/
theorem unionPart_def {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    lam.unionPart α =
      ⟨lam.parts + α.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim (fun h ↦ lam.parts_pos h) (fun h ↦ α.parts_pos h),
        by rw [Multiset.sum_add, lam.parts_sum, α.parts_sum]⟩ := (rfl)

/-- Parts of `lam.unionPart α`: `(lam.unionPart α).parts = lam.parts + α.parts`. -/
@[simp, grind =] theorem unionPart_parts {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    (lam.unionPart α).parts = lam.parts + α.parts := (rfl)

/-- `YoungDiagram.ofPartition` carries `Nat.Partition.unionPart` to `YoungDiagram.unionDiag`. -/
@[simp, grind =] theorem ofPartition_unionPart {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    YoungDiagram.ofPartition (lam.unionPart α) =
      (YoungDiagram.ofPartition lam).unionDiag (YoungDiagram.ofPartition α) := by
  have hcard : ((YoungDiagram.ofPartition lam).unionDiag (YoungDiagram.ofPartition α)).card =
      n + m := by
    rw [YoungDiagram.card_unionDiag, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  rw [← YoungDiagram.ofPartition_toPartition hcard]
  congr 1; apply Nat.Partition.ext
  rw [unionPart_parts, YoungDiagram.toPartition_parts, YoungDiagram.coe_rowLens_unionDiag,
    ← YoungDiagram.toPartition_parts (YoungDiagram.ofPartition lam)
      (YoungDiagram.card_ofPartition _),
    ← YoungDiagram.toPartition_parts (YoungDiagram.ofPartition α)
      (YoungDiagram.card_ofPartition _),
    YoungDiagram.toPartition_ofPartition, YoungDiagram.toPartition_ofPartition]

/-- Conjugate duality: `(lam.rowAdd α).conjugate = lam.conjugate.unionPart α.conjugate`. -/
@[simp, grind =] theorem conjugate_rowAdd {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    (lam.rowAdd α).conjugate = lam.conjugate.unionPart α.conjugate := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, ofPartition_rowAdd, ofPartition_unionPart,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.transpose_rowAdd]

/-- Conjugate duality: `(lam.unionPart α).conjugate = lam.conjugate.rowAdd α.conjugate`. -/
@[simp, grind =] theorem conjugate_unionPart {n m : ℕ} (lam : n.Partition) (α : m.Partition) :
    (lam.unionPart α).conjugate = lam.conjugate.rowAdd α.conjugate := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, ofPartition_unionPart, ofPartition_rowAdd,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.transpose_unionDiag]
end Nat.Partition

/-! ### Part 2: Highest-weight subspaces of Weyl modules and triple GL-representations -/

namespace SymmetricGroup
open TauCeti

section HighestWeightSubspace

open _root_.Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private def hwSpace {p : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin p) ℂ) V) (w : Fin p → ℤ) : Submodule ℂ V where
  carrier := {v : V | v ∈ weightSpace ρ w ∧
    ∀ (i j : Fin p) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c) v = v}
  add_mem' {x y} hx hy :=
    ⟨add_mem hx.1 hy.1, fun i j hij c ↦ by rw [map_add, hx.2 i j hij c, hy.2 i j hij c]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ ↦ map_zero _⟩
  smul_mem' c {x} hx :=
    ⟨Submodule.smul_mem _ c hx.1, fun i j hij d ↦ by rw [map_smul, hx.2 i j hij d]⟩

private theorem finrank_hwSpace_weylRepOfShape {p : ℕ} {D : YoungDiagram}
    (hD : D.colLen 0 ≤ p) (w : Fin p → ℤ) :
    Module.finrank ℂ
        (hwSpace (V := (weylModuleOfShape ℂ p D).toSubmodule) (weylRepOfShape ℂ p D) w) =
      if w = (weightOfShape p D).1 then 1 else 0 := by
  by_cases h : w = (weightOfShape p D).1
  · subst h
    have hself : hwSpace (V := (weylModuleOfShape ℂ p D).toSubmodule)
        (weylRepOfShape ℂ p D) (weightOfShape p D).1 =
        weightSpace (W := (weylModuleOfShape ℂ p D).toSubmodule)
          (weylRepOfShape ℂ p D) (weightOfShape p D).1 :=
      le_antisymm (fun _ hv ↦ hv.1)
        (fun v hv ↦ ⟨hv, fun _ _ hij c ↦ weylRepOfShape_apply_transvectionUnit_eq_self D hij hv c⟩)
    rw [ite_eq_left rfl, hself, finrank_weightSpace_weylRepOfShape_weightOfShape ℂ p D hD]
  · rw [ite_eq_right h]
    have hbot : hwSpace (V := (weylModuleOfShape ℂ p D).toSubmodule)
        (weylRepOfShape ℂ p D) w = ⊥ := by
      let _ : AddCommGroup (weylModuleOfShape ℂ p D).toSubmodule := inferInstance
      have hrat := (isPolynomialRep_weylRepOfShape p D).isRationalRep
      have _ : (weylRepOfShape ℂ p D).IsIrreducible :=
        (isIrreducible_weylRepOfShape_iff (k := ℂ) D).mpr hD
      let _ := LieRingModule.compLieHom (weylModuleOfShape ℂ p D).toSubmodule hrat.differential
      let _ := LieModule.compLieHom (weylModuleOfShape ℂ p D).toSubmodule hrat.differential
      have _ := hrat.isIrreducible_differential
      obtain ⟨v₀, hv₀w, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) hD)
      have hgv₀ := hrat.isGlHighestWeightVector_differential hv₀ne hv₀w
        (fun _ _ hij c ↦ weylRepOfShape_apply_transvectionUnit_eq_self D hij hv₀w c)
      rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv0
      have hgv := hrat.isGlHighestWeightVector_differential hv0 hv.1 hv.2
      have heq : (fun k : Fin p ↦ (w k : ℂ)) = fun k : Fin p ↦ ((weightOfShape p D).1 k : ℂ) :=
        hgv₀.weight_eq_of_isIrreducible hgv
      exact h (funext fun k ↦ Int.cast_injective (congrFun heq k))
    rw [hbot, finrank_bot]

private def hw3Space {p q r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) V)
    (w₁ : Fin p → ℤ) (w₂ : Fin q → ℤ) (w₃ : Fin r → ℤ) : Submodule ℂ V where
  carrier := {v : V |
    (∀ (t₁ : Fin p → ℂˣ) (t₂ : Fin q → ℂˣ) (t₃ : Fin r → ℂˣ),
      ρ (diagGL t₁, diagGL t₂, diagGL t₃) v =
        (((weightChar ℂ w₁ t₁ : ℂˣ) : ℂ) * ((weightChar ℂ w₂ t₂ : ℂˣ) : ℂ) *
          ((weightChar ℂ w₃ t₃ : ℂˣ) : ℂ)) • v) ∧
    (∀ (i j : Fin p) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c, 1, 1) v = v) ∧
    (∀ (i j : Fin q) (hij : i < j) (c : ℂ), ρ (1, transvectionUnit hij.ne c, 1) v = v) ∧
    (∀ (i j : Fin r) (hij : i < j) (c : ℂ), ρ (1, 1, transvectionUnit hij.ne c) v = v)}
  add_mem' {x y} hx hy :=
    ⟨fun t₁ t₂ t₃ ↦ by rw [map_add, hx.1 t₁ t₂ t₃, hy.1 t₁ t₂ t₃, smul_add],
     fun i j hij c ↦ by rw [map_add, hx.2.1 i j hij c, hy.2.1 i j hij c],
     fun i j hij c ↦ by rw [map_add, hx.2.2.1 i j hij c, hy.2.2.1 i j hij c],
     fun i j hij c ↦ by rw [map_add, hx.2.2.2 i j hij c, hy.2.2.2 i j hij c]⟩
  zero_mem' :=
    ⟨fun _ _ _ ↦ by rw [map_zero, smul_zero],
     fun _ _ _ _ ↦ map_zero _, fun _ _ _ _ ↦ map_zero _, fun _ _ _ _ ↦ map_zero _⟩
  smul_mem' a {x} hx :=
    ⟨fun t₁ t₂ t₃ ↦ by rw [map_smul, hx.1 t₁ t₂ t₃, smul_comm],
     fun i j hij c ↦ by rw [map_smul, hx.2.1 i j hij c],
     fun i j hij c ↦ by rw [map_smul, hx.2.2.1 i j hij c],
     fun i j hij c ↦ by rw [map_smul, hx.2.2.2 i j hij c]⟩

private theorem finrank_hw3Space_equiv {p q r : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) V}
    {σ : Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) W}
    (e : ρ.Equiv σ) (w₁ : Fin p → ℤ) (w₂ : Fin q → ℤ) (w₃ : Fin r → ℤ) :
    Module.finrank ℂ (hw3Space ρ w₁ w₂ w₃) = Module.finrank ℂ (hw3Space σ w₁ w₂ w₃) := by
  have hmap (v : V) : v ∈ hw3Space ρ w₁ w₂ w₃ ↔ e v ∈ hw3Space σ w₁ w₂ w₃ := by
    have he (g) (x : V) : σ g (e x) = e (ρ g x) :=
      (LinearMap.congr_fun (e.isIntertwining' g) x).symm
    have hinj : Function.Injective e := e.toLinearEquiv.injective
    simp only [hw3Space, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, he, ← map_smul, hinj.eq_iff]
  exact (LinearEquiv.ofBijective
    ((e.toLinearEquiv.toLinearMap.domRestrict (hw3Space ρ w₁ w₂ w₃)).codRestrict
      (hw3Space σ w₁ w₂ w₃) fun ⟨v, hv⟩ ↦ (hmap v).mp hv)
    ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (e.toLinearEquiv.injective (congrArg Subtype.val hxy)),
     fun ⟨y, hy⟩ ↦ ⟨⟨e.symm y, (hmap (e.symm y)).mpr (by simpa using hy)⟩,
       Subtype.ext (e.toLinearEquiv.apply_symm_apply y)⟩⟩).finrank_eq

private theorem finrank_hw3Space_directSum {p q r : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (ρ : ∀ i, Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) (M i))
    [∀ i, Module.Finite ℂ (M i)]
    (w₁ : Fin p → ℤ) (w₂ : Fin q → ℤ) (w₃ : Fin r → ℤ) :
    Module.finrank ℂ (hw3Space (Representation.directSum ρ) w₁ w₂ w₃) =
      ∑ i : ι, Module.finrank ℂ (hw3Space (ρ i) w₁ w₂ w₃) := by
  classical
  have hmem (x : ⨁ i, M i) :
      x ∈ hw3Space (Representation.directSum ρ) w₁ w₂ w₃ ↔
        ∀ i, x i ∈ hw3Space (ρ i) w₁ w₂ w₃ := by
    simp only [hw3Space, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, DirectSum.ext_iff, Representation.directSum_apply,
      DirectSum.lmap_apply, DirectSum.smul_apply]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ i ↦ ⟨fun a b c ↦ h1 a b c i, fun a b h c ↦ h2 a b h c i,
        fun a b h c ↦ h3 a b h c i, fun a b h c ↦ h4 a b h c i⟩,
      fun h ↦ ⟨fun a b c i ↦ (h i).1 a b c, fun a b hab c i ↦ (h i).2.1 a b hab c,
        fun a b hab c i ↦ (h i).2.2.1 a b hab c, fun a b hab c i ↦ (h i).2.2.2 a b hab c⟩⟩
  let e : hw3Space (Representation.directSum ρ) w₁ w₂ w₃ ≃ₗ[ℂ]
      (∀ i : ι, hw3Space (ρ i) w₁ w₂ w₃) :=
    { toFun := fun x i ↦ ⟨x.1 i, (hmem x.1).mp x.2 i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨(DirectSum.linearEquivFunOnFintype ℂ ι M).symm (fun i ↦ (f i).1),
        (hmem _).mpr fun i ↦ by
          change (DirectSum.linearEquivFunOnFintype ℂ ι M
            ((DirectSum.linearEquivFunOnFintype ℂ ι M).symm (fun i ↦ (f i).1))) i ∈ _
          rw [LinearEquiv.apply_symm_apply]; exact (f i).2⟩
      left_inv := fun x ↦ Subtype.ext <| DirectSum.ext fun i ↦ by
        change (DirectSum.linearEquivFunOnFintype ℂ ι M
          ((DirectSum.linearEquivFunOnFintype ℂ ι M).symm (fun i ↦ x.1 i))) i = x.1 i
        rw [LinearEquiv.apply_symm_apply]
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext <| by
        change (DirectSum.linearEquivFunOnFintype ℂ ι M
          ((DirectSum.linearEquivFunOnFintype ℂ ι M).symm (fun i ↦ (f i).1))) i = (f i).1
        rw [LinearEquiv.apply_symm_apply] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private noncomputable def extTripleRep {p q r : ℕ} {M W₁ W₂ W₃ : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃]
    (ρ₁ : Representation ℂ (GL (Fin p) ℂ) W₁) (ρ₂ : Representation ℂ (GL (Fin q) ℂ) W₂)
    (ρ₃ : Representation ℂ (GL (Fin r) ℂ) W₃) :
    Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ)
      (M ⊗[ℂ] (W₁ ⊗[ℂ] (W₂ ⊗[ℂ] W₃))) :=
  Representation.tprod (Representation.trivial ℂ _ M)
    (Representation.tprod (ρ₁.comp (MonoidHom.fst _ _))
      (Representation.tprod (ρ₂.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)))
        (ρ₃.comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))))

private theorem diagGL_one_eq_one {n : ℕ} : diagGL (1 : Fin n → ℂˣ) = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by simp [Matrix.one_apply]

private theorem tensorMap_injective {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    {f : A →ₗ[ℂ] B} {g : C →ₗ[ℂ] D} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  refine Function.LeftInverse.injective (g := TensorProduct.map f' g') fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf', hg', TensorProduct.map_id,
    LinearMap.id_apply]

private theorem mem_range_map_subtype_id_of_forall {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (S : Submodule ℂ U) {z : U ⊗[ℂ] V}
    (hz : ∀ f : V →ₗ[ℂ] ℂ,
      (TensorProduct.rid ℂ U) (TensorProduct.map LinearMap.id f z) ∈ S) :
    z ∈ LinearMap.range (TensorProduct.map S.subtype (LinearMap.id (R := ℂ) (M := V))) := by
  classical
  let bV := Module.Basis.ofVectorSpace ℂ V
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ V) := Fintype.ofFinite _
  refine ⟨∑ k, (⟨TensorProduct.rid ℂ U (TensorProduct.map LinearMap.id (bV.coord k) z),
    hz (bV.coord k)⟩ : S) ⊗ₜ[ℂ] bV k, ?_⟩
  rw [map_sum]
  have hrec : ∀ w : U ⊗[ℂ] V,
      ∑ k, (TensorProduct.rid ℂ U (TensorProduct.map LinearMap.id (bV.coord k) w)) ⊗ₜ[ℂ] bV k = w :=
    fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ha, hb]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
          TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
        rw [show ∑ k, bV.coord k v • bV k = v from bV.sum_repr v]
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype] using hrec z

private theorem rid_map_id_left_comm {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (g : A →ₗ[ℂ] A) (f : B →ₗ[ℂ] ℂ) (z : A ⊗[ℂ] B) :
    TensorProduct.rid ℂ A
        (TensorProduct.map LinearMap.id f (TensorProduct.map g LinearMap.id z)) =
      g (TensorProduct.rid ℂ A (TensorProduct.map LinearMap.id f z)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul a b => simp [map_smul]

private theorem fix_hwProj_of_conj {p : ℕ} {X U V : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (GL (Fin p) ℂ) U) (w : Fin p → ℤ)
    (P : Submodule ℂ U) (hP : IsCompl (hwSpace ρ w) P)
    (eSw : X ≃ₗ[ℂ] U ⊗[ℂ] V) (liftOp : Module.End ℂ U → Module.End ℂ X)
    (heSw : ∀ (A : Module.End ℂ U) (z : X),
      eSw (liftOp A z) = TensorProduct.map A LinearMap.id (eSw z))
    {x : X}
    (ht : ∀ t : Fin p → ℂˣ, liftOp (ρ (diagGL t)) x = ((weightChar ℂ w t : ℂˣ) : ℂ) • x)
    (hu : ∀ (i j : Fin p) (hij : i < j) (c : ℂ), liftOp (ρ (transvectionUnit hij.ne c)) x = x) :
    liftOp ((hwSpace ρ w).subtype.comp ((hwSpace ρ w).projectionOnto P hP)) x = x := by
  have hmem : eSw x ∈ LinearMap.range
      (TensorProduct.map (hwSpace ρ w).subtype (LinearMap.id (R := ℂ) (M := V))) := by
    refine mem_range_map_subtype_id_of_forall (hwSpace ρ w) fun φ ↦ ?_
    refine ⟨(mem_weightSpace_iff ρ w _).mpr fun t ↦ ?_, fun i j hij c ↦ ?_⟩
    · rw [← rid_map_id_left_comm (ρ (diagGL t)) φ (eSw x), ← heSw, ht t, map_smul, map_smul,
        map_smul]
    · rw [← rid_map_id_left_comm (ρ (transvectionUnit hij.ne c)) φ (eSw x), ← heSw, hu i j hij c]
  obtain ⟨u, hu⟩ := hmem
  apply eSw.injective
  rw [heSw, ← hu, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
  have hcomp : ((hwSpace ρ w).subtype.comp
      ((hwSpace ρ w).projectionOnto P hP)).comp (hwSpace ρ w).subtype = (hwSpace ρ w).subtype :=
    LinearMap.ext fun v ↦ by
      simp [Submodule.projectionOnto_apply_left (p := hwSpace ρ w) (q := P) hP v]
  rw [hcomp]

private theorem finrank_hw3Space_extTripleRep {p q r : ℕ} {M W₁ W₂ W₃ : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃]
    [Module.Finite ℂ M] [Module.Finite ℂ W₁] [Module.Finite ℂ W₂] [Module.Finite ℂ W₃]
    (ρ₁ : Representation ℂ (GL (Fin p) ℂ) W₁)
    (ρ₂ : Representation ℂ (GL (Fin q) ℂ) W₂)
    (ρ₃ : Representation ℂ (GL (Fin r) ℂ) W₃)
    (w₁ : Fin p → ℤ) (w₂ : Fin q → ℤ) (w₃ : Fin r → ℤ) :
    Module.finrank ℂ (hw3Space (extTripleRep (M := M) ρ₁ ρ₂ ρ₃) w₁ w₂ w₃) =
      Module.finrank ℂ M *
        (Module.finrank ℂ (hwSpace ρ₁ w₁) *
          (Module.finrank ℂ (hwSpace ρ₂ w₂) * Module.finrank ℂ (hwSpace ρ₃ w₃))) := by
  let ι₁ := (hwSpace ρ₁ w₁).subtype
  let ι₂ := (hwSpace ρ₂ w₂).subtype
  let ι₃ := (hwSpace ρ₃ w₃).subtype
  let Φ : M ⊗[ℂ] (hwSpace ρ₁ w₁ ⊗[ℂ] (hwSpace ρ₂ w₂ ⊗[ℂ] hwSpace ρ₃ w₃)) →ₗ[ℂ]
      M ⊗[ℂ] (W₁ ⊗[ℂ] (W₂ ⊗[ℂ] W₃)) :=
    TensorProduct.map LinearMap.id (TensorProduct.map ι₁ (TensorProduct.map ι₂ ι₃))
  have hΦ_inj : Function.Injective Φ :=
    tensorMap_injective Function.injective_id
      (tensorMap_injective (Submodule.injective_subtype _)
        (tensorMap_injective (Submodule.injective_subtype _) (Submodule.injective_subtype _)))
  have hΦ_range : LinearMap.range Φ = hw3Space (extTripleRep (M := M) ρ₁ ρ₂ ρ₃) w₁ w₂ w₃ := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul m z =>
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
        | tmul v₁ z' =>
          induction z' using TensorProduct.inductionOn with
          | add a b ha hb =>
            rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]; exact add_mem ha hb
          | tmul v₂ v₃ =>
            have hact (g₁ : GL (Fin p) ℂ) (g₂ : GL (Fin q) ℂ) (g₃ : GL (Fin r) ℂ) :
                extTripleRep (M := M) ρ₁ ρ₂ ρ₃ (g₁, g₂, g₃) (Φ (m ⊗ₜ (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)))) =
                  m ⊗ₜ (ρ₁ g₁ v₁.1 ⊗ₜ (ρ₂ g₂ v₂.1 ⊗ₜ ρ₃ g₃ v₃.1)) := by
              simp [Φ, extTripleRep, ι₁, ι₂, ι₃]
            have hΦval : Φ (m ⊗ₜ (v₁ ⊗ₜ (v₂ ⊗ₜ v₃))) = m ⊗ₜ (v₁.1 ⊗ₜ (v₂.1 ⊗ₜ v₃.1)) := by
              simp [Φ, ι₁, ι₂, ι₃]
            refine ⟨fun t₁ t₂ t₃ ↦ ?_, fun i j hij c ↦ ?_, fun i j hij c ↦ ?_,
              fun i j hij c ↦ ?_⟩
            · rw [hact, hΦval, apply_of_mem_weightSpace v₁.2.1 t₁,
                apply_of_mem_weightSpace v₂.2.1 t₂, apply_of_mem_weightSpace v₃.2.1 t₃]
              simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
              congr 1; ring
            · rw [hact, hΦval, map_one, map_one, one_apply_eq_self, one_apply_eq_self,
                v₁.2.2 i j hij c]
            · rw [hact, hΦval, map_one, map_one, one_apply_eq_self, one_apply_eq_self,
                v₂.2.2 i j hij c]
            · rw [hact, hΦval, map_one, map_one, one_apply_eq_self, one_apply_eq_self,
                v₃.2.2 i j hij c]
    · intro x hx
      obtain ⟨P₁, hP₁⟩ := Submodule.exists_isCompl (hwSpace ρ₁ w₁)
      obtain ⟨P₂, hP₂⟩ := Submodule.exists_isCompl (hwSpace ρ₂ w₂)
      obtain ⟨P₃, hP₃⟩ := Submodule.exists_isCompl (hwSpace ρ₃ w₃)
      let π₁ := (hwSpace ρ₁ w₁).projectionOnto P₁ hP₁
      let π₂ := (hwSpace ρ₂ w₂).projectionOnto P₂ hP₂
      let π₃ := (hwSpace ρ₃ w₃).projectionOnto P₃ hP₃
      have htriv (g : GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) :
          Representation.trivial ℂ _ M g = LinearMap.id := rfl
      refine ⟨TensorProduct.map LinearMap.id (TensorProduct.map π₁ (TensorProduct.map π₂ π₃)) x, ?_⟩
      have hfix1 : TensorProduct.map LinearMap.id
          (TensorProduct.map (ι₁.comp π₁) (LinearMap.id (R := ℂ) (M := W₂ ⊗[ℂ] W₃))) x = x := by
        let eSw : (M ⊗[ℂ] (W₁ ⊗[ℂ] (W₂ ⊗[ℂ] W₃))) ≃ₗ[ℂ] (W₁ ⊗[ℂ] (M ⊗[ℂ] (W₂ ⊗[ℂ] W₃))) :=
          (TensorProduct.assoc ℂ M W₁ (W₂ ⊗[ℂ] W₃)).symm ≪≫ₗ
            (TensorProduct.congr (TensorProduct.comm ℂ M W₁) (LinearEquiv.refl ℂ _)) ≪≫ₗ
            (TensorProduct.assoc ℂ W₁ M (W₂ ⊗[ℂ] W₃))
        refine fix_hwProj_of_conj ρ₁ w₁ P₁ hP₁ eSw
          (fun A ↦ TensorProduct.map LinearMap.id (TensorProduct.map A LinearMap.id))
          (fun A z ↦ ?_) (fun t₁ ↦ ?_) (fun i j hij c ↦ ?_)
        · have hlin : eSw.toLinearMap.comp
              (TensorProduct.map LinearMap.id (TensorProduct.map A LinearMap.id)) =
              (TensorProduct.map A LinearMap.id).comp eSw.toLinearMap :=
            TensorProduct.ext' fun m w ↦ by
              induction w using TensorProduct.inductionOn with
              | add a b ha hb =>
                simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
                rw [ha, hb]
              | tmul v₁ v₂₃ => simp [eSw]
          exact LinearMap.congr_fun hlin z
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            diagGL_one_eq_one, map_one, Units.val_one, mul_one,
            show (1 : Module.End ℂ W₂) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₃) = LinearMap.id from rfl, TensorProduct.map_id] using
            hx.1 t₁ 1 1
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            map_one, show (1 : Module.End ℂ W₂) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₃) = LinearMap.id from rfl, TensorProduct.map_id] using
            hx.2.1 i j hij c
      have hfix2 : TensorProduct.map LinearMap.id
          (TensorProduct.map LinearMap.id (TensorProduct.map (ι₂.comp π₂) LinearMap.id)) x = x := by
        let eSw : (M ⊗[ℂ] (W₁ ⊗[ℂ] (W₂ ⊗[ℂ] W₃))) ≃ₗ[ℂ] (W₂ ⊗[ℂ] ((M ⊗[ℂ] W₁) ⊗[ℂ] W₃)) :=
          (TensorProduct.assoc ℂ M W₁ (W₂ ⊗[ℂ] W₃)).symm ≪≫ₗ
            (TensorProduct.assoc ℂ (M ⊗[ℂ] W₁) W₂ W₃).symm ≪≫ₗ
            (TensorProduct.congr (TensorProduct.comm ℂ (M ⊗[ℂ] W₁) W₂) (LinearEquiv.refl ℂ _)) ≪≫ₗ
            (TensorProduct.assoc ℂ W₂ (M ⊗[ℂ] W₁) W₃)
        refine fix_hwProj_of_conj ρ₂ w₂ P₂ hP₂ eSw
          (fun A ↦ TensorProduct.map LinearMap.id
            (TensorProduct.map LinearMap.id (TensorProduct.map A LinearMap.id)))
          (fun A z ↦ ?_) (fun t₂ ↦ ?_) (fun i j hij c ↦ ?_)
        · have hlin : eSw.toLinearMap.comp (TensorProduct.map LinearMap.id
              (TensorProduct.map LinearMap.id (TensorProduct.map A LinearMap.id))) =
              (TensorProduct.map A LinearMap.id).comp eSw.toLinearMap :=
            TensorProduct.ext' fun m w ↦ by
              induction w using TensorProduct.inductionOn with
              | add a b ha hb =>
                simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
                rw [ha, hb]
              | tmul v₁ v₂₃ =>
                induction v₂₃ using TensorProduct.inductionOn with
                | add a b ha hb =>
                  simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
                  rw [ha, hb]
                | tmul v₂ v₃ => simp [eSw]
          exact LinearMap.congr_fun hlin z
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            diagGL_one_eq_one, map_one, Units.val_one, one_mul, mul_one,
            show (1 : Module.End ℂ W₁) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₃) = LinearMap.id from rfl] using hx.1 1 t₂ 1
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            map_one, show (1 : Module.End ℂ W₁) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₃) = LinearMap.id from rfl] using hx.2.2.1 i j hij c
      have hfix3 : TensorProduct.map LinearMap.id
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (ι₃.comp π₃))) x = x := by
        let eSw : (M ⊗[ℂ] (W₁ ⊗[ℂ] (W₂ ⊗[ℂ] W₃))) ≃ₗ[ℂ] (W₃ ⊗[ℂ] (M ⊗[ℂ] (W₁ ⊗[ℂ] W₂))) :=
          (TensorProduct.assoc ℂ M W₁ (W₂ ⊗[ℂ] W₃)).symm ≪≫ₗ
            (TensorProduct.assoc ℂ (M ⊗[ℂ] W₁) W₂ W₃).symm ≪≫ₗ
            (TensorProduct.comm ℂ ((M ⊗[ℂ] W₁) ⊗[ℂ] W₂) W₃) ≪≫ₗ
            (TensorProduct.congr (LinearEquiv.refl ℂ W₃) (TensorProduct.assoc ℂ M W₁ W₂))
        refine fix_hwProj_of_conj ρ₃ w₃ P₃ hP₃ eSw
          (fun A ↦ TensorProduct.map LinearMap.id
            (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id A)))
          (fun A z ↦ ?_) (fun t₃ ↦ ?_) (fun i j hij c ↦ ?_)
        · have hlin : eSw.toLinearMap.comp (TensorProduct.map LinearMap.id
              (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id A))) =
              (TensorProduct.map A LinearMap.id).comp eSw.toLinearMap :=
            TensorProduct.ext' fun m w ↦ by
              induction w using TensorProduct.inductionOn with
              | add a b ha hb =>
                simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
                rw [ha, hb]
              | tmul v₁ v₂₃ =>
                induction v₂₃ using TensorProduct.inductionOn with
                | add a b ha hb =>
                  simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
                  rw [ha, hb]
                | tmul v₂ v₃ => simp [eSw]
          exact LinearMap.congr_fun hlin z
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            diagGL_one_eq_one, map_one, Units.val_one, one_mul,
            show (1 : Module.End ℂ W₁) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₂) = LinearMap.id from rfl] using hx.1 1 1 t₃
        · simpa only [extTripleRep, Representation.tprod_apply, htriv,
            MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
            map_one, show (1 : Module.End ℂ W₁) = LinearMap.id from rfl,
            show (1 : Module.End ℂ W₂) = LinearMap.id from rfl] using hx.2.2.2 i j hij c
      have hfactor : Φ.comp (TensorProduct.map LinearMap.id
            (TensorProduct.map π₁ (TensorProduct.map π₂ π₃))) =
          (TensorProduct.map LinearMap.id
            (TensorProduct.map (ι₁.comp π₁) (LinearMap.id (R := ℂ) (M := W₂ ⊗[ℂ] W₃)))).comp
          ((TensorProduct.map LinearMap.id
            (TensorProduct.map LinearMap.id (TensorProduct.map (ι₂.comp π₂) LinearMap.id))).comp
            (TensorProduct.map LinearMap.id
              (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (ι₃.comp π₃))))) := by
        simp only [Φ, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
      rw [← LinearMap.comp_apply, hfactor, LinearMap.comp_apply, LinearMap.comp_apply,
        hfix3, hfix2, hfix1]
  have ehw : (M ⊗[ℂ] (hwSpace ρ₁ w₁ ⊗[ℂ] (hwSpace ρ₂ w₂ ⊗[ℂ] hwSpace ρ₃ w₃))) ≃ₗ[ℂ]
      hw3Space (extTripleRep (M := M) ρ₁ ρ₂ ρ₃) w₁ w₂ w₃ :=
    (LinearEquiv.ofInjective Φ hΦ_inj).trans (LinearEquiv.ofEq _ _ hΦ_range)
  rw [← ehw.finrank_eq, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct]

end HighestWeightSubspace

/-! ### Part 3: Triple Schur--Weyl decomposition, SymmetricAlgebra action, and monotonicity -/

section MonotonicityProof

open _root_.Matrix

private abbrev TripleVec (p q r : ℕ) := (Fin p → ℂ) ⊗[ℂ] ((Fin q → ℂ) ⊗[ℂ] (Fin r → ℂ))

private noncomputable def tripleStdRep (p q r : ℕ) :
    Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) (TripleVec p q r) :=
  Representation.tprod ((stdRep ℂ p).comp (MonoidHom.fst _ _))
    (Representation.tprod
      ((stdRep ℂ q).comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)))
      ((stdRep ℂ r).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))

private noncomputable def symAlgTripleAction (p q r : ℕ)
    (g : GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) :
    SymmetricAlgebra ℂ (TripleVec p q r) →ₐ[ℂ] SymmetricAlgebra ℂ (TripleVec p q r) :=
  SymmetricAlgebra.map ℂ (tripleStdRep p q r g)

private noncomputable def symAlgTripleRep (p q r : ℕ) :
    Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ)
      (SymmetricAlgebra ℂ (TripleVec p q r)) where
  toFun g := (symAlgTripleAction p q r g).toLinearMap
  map_one' := by
    ext x; change SymmetricAlgebra.map ℂ (tripleStdRep p q r 1) x = x
    rw [map_one, show (1 : Module.End ℂ (TripleVec p q r)) = LinearMap.id from rfl,
      SymmetricAlgebra.map_id, AlgHom.id_apply]
  map_mul' g h := by
    ext x
    change SymmetricAlgebra.map ℂ (tripleStdRep p q r (g * h)) x =
      SymmetricAlgebra.map ℂ (tripleStdRep p q r g)
        (SymmetricAlgebra.map ℂ (tripleStdRep p q r h) x)
    rw [map_mul, Module.End.mul_eq_comp, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply]

private noncomputable def symPowerTripleRep (p q r d : ℕ) :
    Representation ℂ (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ)
      (Sym[ℂ]^d(TripleVec p q r)) :=
  (tripleStdRep p q r).symmetricPower d

private theorem toSymmetricAlgebra_intertwining (p q r d : ℕ)
    (g : GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) (x : Sym[ℂ]^d(TripleVec p q r)) :
    symAlgTripleRep p q r g (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (TripleVec p q r) d x) =
      TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (TripleVec p q r) d
        (symPowerTripleRep p q r d g x) := by
  have hcomp : (symAlgTripleRep p q r g).comp
      (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (TripleVec p q r) d) =
      (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (TripleVec p q r) d).comp
        (symPowerTripleRep p q r d g) :=
    SymmetricPower.ext fun m ↦ by
      simp only [LinearMap.comp_apply, symAlgTripleRep, MonoidHom.coe_mk, OneHom.coe_mk,
        AlgHom.toLinearMap_apply, symAlgTripleAction, symPowerTripleRep,
        Representation.symmetricPower_apply, SymmetricPower.map_tprod,
        TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod, SymmetricAlgebra.map_apply_ι]
  exact LinearMap.congr_fun hcomp x

private noncomputable def tripleBasis (p q r : ℕ) :
    Module.Basis (Fin p × (Fin q × Fin r)) ℂ (TripleVec p q r) :=
  (Pi.basisFun ℂ (Fin p)).tensorProduct
    ((Pi.basisFun ℂ (Fin q)).tensorProduct (Pi.basisFun ℂ (Fin r)))

private theorem tripleBasis_apply (p q r : ℕ) (t : Fin p × (Fin q × Fin r)) :
    tripleBasis p q r t = Pi.basisFun ℂ (Fin p) t.1 ⊗ₜ[ℂ]
      (Pi.basisFun ℂ (Fin q) t.2.1 ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) t.2.2) := by
  rcases t with ⟨a, b, c⟩
  simp only [tripleBasis, Module.Basis.tensorProduct_apply]

private noncomputable def tensorPowerTripleEquiv (p q r d : ℕ) :
    (⨂[ℂ]^d (TripleVec p q r)) ≃ₗ[ℂ]
      ((⨂[ℂ]^d (Fin p → ℂ)) ⊗[ℂ] ((⨂[ℂ]^d (Fin q → ℂ)) ⊗[ℂ] (⨂[ℂ]^d (Fin r → ℂ)))) :=
  let bL := Basis.piTensorProduct (fun _ : Fin d ↦ tripleBasis p q r)
  let bR := (Basis.piTensorProduct (fun _ : Fin d ↦ Pi.basisFun ℂ (Fin p))).tensorProduct
    ((Basis.piTensorProduct (fun _ : Fin d ↦ Pi.basisFun ℂ (Fin q))).tensorProduct
      (Basis.piTensorProduct (fun _ : Fin d ↦ Pi.basisFun ℂ (Fin r))))
  let eIdx : (Fin d → Fin p × (Fin q × Fin r)) ≃
      (Fin d → Fin p) × ((Fin d → Fin q) × (Fin d → Fin r)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, (fun i ↦ (f i).2.1, fun i ↦ (f i).2.2))
      invFun := fun ⟨f1, f2, f3⟩ i ↦ (f1 i, f2 i, f3 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  bL.equiv bR eIdx

private theorem tensorPowerTripleEquiv_tprod (p q r d : ℕ)
    (u : Fin d → Fin p → ℂ) (v : Fin d → Fin q → ℂ) (w : Fin d → Fin r → ℂ) :
    tensorPowerTripleEquiv p q r d (⨂ₜ[ℂ] i, (u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i))) =
      (⨂ₜ[ℂ] i, u i) ⊗ₜ[ℂ] ((⨂ₜ[ℂ] i, v i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, w i)) := by
  let b1 := Pi.basisFun ℂ (Fin p)
  let b2 := Pi.basisFun ℂ (Fin q)
  let b3 := Pi.basisFun ℂ (Fin r)
  let bL := Basis.piTensorProduct (fun _ : Fin d ↦ tripleBasis p q r)
  let bR := (Basis.piTensorProduct (fun _ : Fin d ↦ b1)).tensorProduct
    ((Basis.piTensorProduct (fun _ : Fin d ↦ b2)).tensorProduct
      (Basis.piTensorProduct (fun _ : Fin d ↦ b3)))
  let eIdx : (Fin d → Fin p × (Fin q × Fin r)) ≃
      (Fin d → Fin p) × ((Fin d → Fin q) × (Fin d → Fin r)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, (fun i ↦ (f i).2.1, fun i ↦ (f i).2.2))
      invFun := fun ⟨f1, f2, f3⟩ i ↦ (f1 i, f2 i, f3 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply bR.repr.injective
  ext ⟨f1, f2, f3⟩
  have hL : bR.repr (tensorPowerTripleEquiv p q r d (⨂ₜ[ℂ] i, (u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i))))
        (f1, f2, f3) =
      bL.repr (⨂ₜ[ℂ] i, (u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i))) (fun i ↦ (f1 i, f2 i, f3 i)) := by
    have hcomp : bR.repr.toLinearMap.comp (bL.equiv bR eIdx).toLinearMap =
        (Finsupp.domLCongr eIdx).toLinearMap.comp bL.repr.toLinearMap :=
      bL.ext fun f ↦ by simp [Module.Basis.equiv_apply]
    have h := congrFun (congrArg DFunLike.coe (LinearMap.congr_fun hcomp
      (⨂ₜ[ℂ] i, (u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i))))) (f1, f2, f3)
    simpa [tensorPowerTripleEquiv, eIdx] using h
  rw [hL]
  simp only [bL, bR, Basis.piTensorProduct_repr_tprod_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, tripleBasis, b1, b2, b3, smul_eq_mul,
    Finset.prod_mul_distrib]

private noncomputable def tripleTensorPowerRep (p q r d : ℕ) :
    Representation ℂ (Equiv.Perm (Fin d) × (GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ))
      ((⨂[ℂ]^d (Fin p → ℂ)) ⊗[ℂ] ((⨂[ℂ]^d (Fin q → ℂ)) ⊗[ℂ] (⨂[ℂ]^d (Fin r → ℂ)))) :=
  Representation.tprod
    ((permTensorPowerRep ℂ p d).comp
      (MonoidHom.prodMap (MonoidHom.id _) (MonoidHom.fst _ _)))
    (Representation.tprod
      ((permTensorPowerRep ℂ q d).comp
        (MonoidHom.prodMap (MonoidHom.id _) ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))))
      ((permTensorPowerRep ℂ r d).comp
        (MonoidHom.prodMap (MonoidHom.id _) ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))))

private theorem tensorPowerTripleEquiv_reindex (p q r d : ℕ) (σ : Equiv.Perm (Fin d))
    (x : ⨂[ℂ]^d (TripleVec p q r)) :
    tensorPowerTripleEquiv p q r d (PiTensorProduct.reindex ℂ (fun _ ↦ TripleVec p q r) σ x) =
      tripleTensorPowerRep p q r d (σ, 1, 1, 1) (tensorPowerTripleEquiv p q r d x) := by
  let bL := Basis.piTensorProduct (fun _ : Fin d ↦ tripleBasis p q r)
  have hfun : (tensorPowerTripleEquiv p q r d).toLinearMap.comp
      (PiTensorProduct.reindex ℂ (fun _ ↦ TripleVec p q r) σ).toLinearMap =
      (tripleTensorPowerRep p q r d (σ, 1, 1, 1)).comp
        (tensorPowerTripleEquiv p q r d).toLinearMap := bL.ext fun f ↦ by
    have hbf : bL f = ⨂ₜ[ℂ] i, (Pi.basisFun ℂ (Fin p) (f i).1 ⊗ₜ[ℂ]
        (Pi.basisFun ℂ (Fin q) (f i).2.1 ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) (f i).2.2)) := by
      simp only [bL, Basis.piTensorProduct_apply, tripleBasis_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbf,
      PiTensorProduct.reindex_tprod, tensorPowerTripleEquiv_tprod]
    simp [tripleTensorPowerRep, permTensorPowerRep_apply, permTensorAction_def,
      PiTensorProduct.reindexRepresentation_apply, PiTensorProduct.reindex_tprod]
  exact LinearMap.congr_fun hfun x

private theorem tensorPowerTripleEquiv_map (p q r d : ℕ)
    (g₁ : GL (Fin p) ℂ) (g₂ : GL (Fin q) ℂ) (g₃ : GL (Fin r) ℂ)
    (x : ⨂[ℂ]^d (TripleVec p q r)) :
    tensorPowerTripleEquiv p q r d
        (PiTensorProduct.map (fun _ : Fin d ↦ tripleStdRep p q r (g₁, g₂, g₃)) x) =
      tripleTensorPowerRep p q r d (1, g₁, g₂, g₃) (tensorPowerTripleEquiv p q r d x) := by
  let bL := Basis.piTensorProduct (fun _ : Fin d ↦ tripleBasis p q r)
  have hfun : (tensorPowerTripleEquiv p q r d).toLinearMap.comp
      (PiTensorProduct.map fun _ : Fin d ↦ tripleStdRep p q r (g₁, g₂, g₃)) =
      (tripleTensorPowerRep p q r d (1, g₁, g₂, g₃)).comp
        (tensorPowerTripleEquiv p q r d).toLinearMap := bL.ext fun f ↦ by
    have hbf : bL f = ⨂ₜ[ℂ] i, (Pi.basisFun ℂ (Fin p) (f i).1 ⊗ₜ[ℂ]
        (Pi.basisFun ℂ (Fin q) (f i).2.1 ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) (f i).2.2)) := by
      simp only [bL, Basis.piTensorProduct_apply, tripleBasis_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbf, PiTensorProduct.map_tprod]
    have hstd (i : Fin d) :
        tripleStdRep p q r (g₁, g₂, g₃)
            (Pi.basisFun ℂ (Fin p) (f i).1 ⊗ₜ[ℂ]
              (Pi.basisFun ℂ (Fin q) (f i).2.1 ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) (f i).2.2)) =
          stdRep ℂ p g₁ (Pi.basisFun ℂ (Fin p) (f i).1) ⊗ₜ[ℂ]
            (stdRep ℂ q g₂ (Pi.basisFun ℂ (Fin q) (f i).2.1) ⊗ₜ[ℂ]
              stdRep ℂ r g₃ (Pi.basisFun ℂ (Fin r) (f i).2.2)) := by
      simp [tripleStdRep]
    simp_rw [hstd, tensorPowerTripleEquiv_tprod]
    simp [tripleTensorPowerRep, permTensorPowerRep_apply, tensorPowerRep,
      Representation.tensorPower_apply, PiTensorProduct.map_tprod, Equiv.Perm.one_def]
  exact LinearMap.congr_fun hfun x

private noncomputable def prodInvariantsRep {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (G × H) V) :
    Representation ℂ H (Representation.invariants (ρ.comp (MonoidHom.inl G H))) :=
  Representation.subrepresentation (ρ.comp (MonoidHom.inr G H))
    (Representation.invariants (ρ.comp (MonoidHom.inl G H)))
    fun h x hx g ↦ by
      have hc : ((g, (1 : H)) : G × H) * (1, h) = (1, h) * (g, 1) := by ext <;> simp
      change ρ (g, 1) (ρ (1, h) x) = ρ (1, h) x
      rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp]
      exact congrArg (ρ (1, h)) (hx g)

private noncomputable def symPowerTripleEquivInvariants (p q r d : ℕ) :
    (symPowerTripleRep p q r d).Equiv (prodInvariantsRep (tripleTensorPowerRep p q r d)) := by
  let V := TripleVec p q r
  let f : Sym[ℂ]^d V →ₗ[ℂ]
      ((⨂[ℂ]^d (Fin p → ℂ)) ⊗[ℂ] ((⨂[ℂ]^d (Fin q → ℂ)) ⊗[ℂ] (⨂[ℂ]^d (Fin r → ℂ)))) :=
    (tensorPowerTripleEquiv p q r d).toLinearMap.comp (SymmetricPower.toTensorPower ℂ (Fin d) V)
  have hf_inv (x : Sym[ℂ]^d V) :
      f x ∈ Representation.invariants ((tripleTensorPowerRep p q r d).comp (MonoidHom.inl _ _)) :=
    fun σ ↦ by
      change tripleTensorPowerRep p q r d (σ, 1, 1, 1) (f x) = f x
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← tensorPowerTripleEquiv_reindex]
      congr 1
      obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin d) V) x
      rw [SymmetricPower.toTensorPower_mk]
      change (PiTensorProduct.reindex ℂ (fun _ ↦ V) σ).toLinearMap
          (∑ τ : Equiv.Perm (Fin d), PiTensorProduct.reindex ℂ (fun _ ↦ V) τ y) = _
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
      change (PiTensorProduct.reindex ℂ (fun _ ↦ V) τ ≪≫ₗ
          PiTensorProduct.reindex ℂ (fun _ ↦ V) σ) y =
        PiTensorProduct.reindex ℂ (fun _ ↦ V) (τ.trans σ) y
      exact LinearEquiv.congr_fun
        (PiTensorProduct.reindex_trans (R := ℂ) (s := fun _ : Fin d ↦ V) τ σ) y
  have hf_inj : Function.Injective f :=
    (tensorPowerTripleEquiv p q r d).injective.comp
      (SymmetricPower.toTensorPower_injective (R := ℂ) (ι := Fin d) (M := V)
        (isUnit_iff_ne_zero.mpr (by
          rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr d.factorial_ne_zero)))
  have hf_surj : Function.Surjective (f.codRestrict _ hf_inv) := by
    rintro ⟨y, hy⟩
    let z : ⨂[ℂ]^d V := (tensorPowerTripleEquiv p q r d).symm y
    have hz_inv (σ : Equiv.Perm (Fin d)) : PiTensorProduct.reindex ℂ (fun _ ↦ V) σ z = z := by
      apply (tensorPowerTripleEquiv p q r d).injective
      rw [tensorPowerTripleEquiv_reindex, LinearEquiv.apply_symm_apply]
      exact hy σ
    refine ⟨(d.factorial : ℂ)⁻¹ • SymmetricPower.mk ℂ (Fin d) V z, Subtype.ext ?_⟩
    rw [LinearMap.codRestrict_apply, map_smul]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, SymmetricPower.toTensorPower_mk,
      hz_inv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, (tensorPowerTripleEquiv p q r d).map_smul, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero), one_smul,
      LinearEquiv.apply_symm_apply]
  refine Representation.Equiv.mk
    (LinearEquiv.ofBijective (f.codRestrict _ hf_inv)
      ⟨fun a b hab ↦ hf_inj (congrArg Subtype.val hab), hf_surj⟩)
    fun ⟨g₁, g₂, g₃⟩ ↦ LinearMap.ext fun x ↦ Subtype.ext ?_
  change f (symPowerTripleRep p q r d (g₁, g₂, g₃) x) =
    tripleTensorPowerRep p q r d (1, g₁, g₂, g₃) (f x)
  rw [symPowerTripleRep, Representation.symmetricPower_apply]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← tensorPowerTripleEquiv_map]
  exact congrArg (tensorPowerTripleEquiv p q r d)
    (LinearMap.congr_fun (SymmetricPower.toTensorPower_comp_map (R := ℂ) (ι := Fin d)
      (tripleStdRep p q r (g₁, g₂, g₃))) x)

private noncomputable abbrev spechtIdealℂRep {d : ℕ} (μ : d.Partition) :
    Representation ℂ (Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) :=
  Representation.ofModule' (k := ℂ) (G := Equiv.Perm (Fin d))
    (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d))))

private theorem char_spechtIdealℂRep {d : ℕ} (μ : d.Partition) (g : Equiv.Perm (Fin d)) :
    (spechtIdealℂRep μ).character g = (spechtChar μ g : ℂ) := by
  let t := (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
  have hmc := Representation.mul_char_ofModule'_span_singleton (μ.youngSymmetrizer_mul_self ℂ) g
  have hf_ne : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hd_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  let e : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card) ≃* Equiv.Perm (Fin d) :=
    (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
  have hfact := congrArg (algebraMap ℚ ℂ)
    (YoungTableau.factorial_mul_char_spechtSubrepresentation t (e.symm g))
  have hchar_eq : (spechtSubrepresentation (R := ℚ)
        (YoungDiagram.ofPartition μ)).toRepresentation.character (e.symm g) =
      (spechtChar μ g : ℚ) := by
    rw [spechtChar_cast, character_spechtModule_apply]; rfl
  have hcard : (YoungDiagram.ofPartition μ).card = d := YoungDiagram.card_ofPartition μ
  have hfin : Module.finrank ℚ
      (spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition μ)).toSubmodule =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := rfl
  rw [hchar_eq, hfin] at hfact
  simp only [map_mul, map_natCast, map_intCast, map_sum, hcard] at hfact
  obtain ⟨τ, hτ⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm)
  have hsum : ∑ σ : Equiv.Perm (Fin d), (μ.youngSymmetrizer ℂ).coeff (σ⁻¹ * g⁻¹ * σ) =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card),
        algebraMap ℚ ℂ ((YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (σ * e.symm g * σ⁻¹)) := by
    have h1 : ∑ σ : Equiv.Perm (Fin d), (μ.youngSymmetrizer ℂ).coeff (σ⁻¹ * g⁻¹ * σ) =
        ∑ σ : Equiv.Perm (Fin d), (μ.youngSymmetrizer ℂ).coeff (σ * g * σ⁻¹) :=
      Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight τ)) _ _ fun σ ↦ by
        simp [← hτ, mul_assoc]
    rw [h1]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun σ ↦ ?_).symm
    rw [Nat.Partition.youngSymmetrizer_def]
    change algebraMap ℚ ℂ ((YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (σ * e.symm g * σ⁻¹)) =
      (MonoidAlgebra.domCongr ℂ ℂ e (YoungTableau.youngSymmetrizerOver ℂ t)).coeff
        (e σ * g * (e σ)⁻¹)
    rw [MonoidAlgebra.coeff_domCongr, YoungTableau.youngSymmetrizerOver_coeff]
    simp
  rw [hsum] at hmc
  have hmc' : ((d.factorial : ℂ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) *
        (spechtIdealℂRep μ).character g =
      ((d.factorial : ℂ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) * (spechtChar μ g : ℂ) := by
    rw [map_div₀, map_natCast, map_natCast] at hmc
    have hmul : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        (((d.factorial : ℂ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) *
          (spechtIdealℂRep μ).character g) =
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        (((d.factorial : ℂ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) *
          (spechtChar μ g : ℂ)) := by
      rw [hmc, ← hfact]; field_simp [hf_ne]
    exact mul_left_cancel₀ hf_ne hmul
  exact mul_left_cancel₀ (div_ne_zero hd_ne hf_ne) hmc'

private theorem finrank_invariants_triple_spechtIdealℂRep {d : ℕ} (lam μ ν : d.Partition) :
    Module.finrank ℂ
        ((Representation.tprod (spechtIdealℂRep lam)
          (Representation.tprod (spechtIdealℂRep μ) (spechtIdealℂRep ν))).invariants) =
      spechtKroneckerCoeff lam μ ν := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin d)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have havg := Representation.card_inv_mul_sum_char_eq_finrank
    (Representation.tprod (spechtIdealℂRep lam)
      (Representation.tprod (spechtIdealℂRep μ) (spechtIdealℂRep ν)))
  rw [Nat.card_perm, Nat.card_fin] at havg
  have hfact := congrArg (Int.cast : ℤ → ℂ)
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar lam μ ν)
  push_cast at hfact
  have hsum : ∑ σ : Equiv.Perm (Fin d),
      (Representation.tprod (spechtIdealℂRep lam)
        (Representation.tprod (spechtIdealℂRep μ) (spechtIdealℂRep ν))).character σ =
      ∑ σ : Equiv.Perm (Fin d),
        (spechtChar lam σ : ℂ) * (spechtChar μ σ : ℂ) * (spechtChar ν σ : ℂ) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [Representation.char_tensor, Pi.mul_apply, Representation.char_tensor, Pi.mul_apply,
        char_spechtIdealℂRep, char_spechtIdealℂRep, char_spechtIdealℂRep, mul_assoc]
  rw [hsum, ← hfact] at havg
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero), one_mul] at havg
  exact Nat.cast_injective havg.symm

private noncomputable def prodDirectSumEquiv {G H₁ H₂ ι₁ ι₂ : Type*}
    [Group G] [Group H₁] [Group H₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {S₁ W₁ : ι₁ → Type*} {S₂ W₂ : ι₂ → Type*}
    [∀ i, AddCommGroup (S₁ i)] [∀ i, Module ℂ (S₁ i)]
    [∀ i, AddCommGroup (W₁ i)] [∀ i, Module ℂ (W₁ i)]
    [∀ j, AddCommGroup (S₂ j)] [∀ j, Module ℂ (S₂ j)]
    [∀ j, AddCommGroup (W₂ j)] [∀ j, Module ℂ (W₂ j)]
    (ρS₁ : ∀ i, Representation ℂ G (S₁ i)) (ρW₁ : ∀ i, Representation ℂ H₁ (W₁ i))
    (ρS₂ : ∀ j, Representation ℂ G (S₂ j)) (ρW₂ : ∀ j, Representation ℂ H₂ (W₂ j)) :
    (Representation.directSum fun t : ι₁ × ι₂ ↦
      Representation.tprod
        ((Representation.tprod (ρS₁ t.1) (ρS₂ t.2)).comp (MonoidHom.fst G (H₁ × H₂)))
        ((Representation.tprod
          ((ρW₁ t.1).comp (MonoidHom.fst H₁ H₂))
          ((ρW₂ t.2).comp (MonoidHom.snd H₁ H₂))).comp (MonoidHom.snd G (H₁ × H₂)))).Equiv
      (Representation.tprod
        ((Representation.directSum fun i ↦
          Representation.tprod ((ρS₁ i).comp (MonoidHom.fst G H₁))
            ((ρW₁ i).comp (MonoidHom.snd G H₁))).comp
          (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.fst H₁ H₂)))
        ((Representation.directSum fun j ↦
          Representation.tprod ((ρS₂ j).comp (MonoidHom.fst G H₂))
            ((ρW₂ j).comp (MonoidHom.snd G H₂))).comp
          (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.snd H₁ H₂)))) := by
  let eRearr (t : ι₁ × ι₂) :=
    TensorProduct.tensorTensorTensorComm ℂ (S₁ t.1) (W₁ t.1) (S₂ t.2) (W₂ t.2)
  let e : (⨁ t : ι₁ × ι₂, (S₁ t.1 ⊗[ℂ] S₂ t.2) ⊗[ℂ] (W₁ t.1 ⊗[ℂ] W₂ t.2)) ≃ₗ[ℂ]
      ((⨁ i, S₁ i ⊗[ℂ] W₁ i) ⊗[ℂ] (⨁ j, S₂ j ⊗[ℂ] W₂ j)) :=
    (DirectSum.congrLinearEquiv fun t ↦ (eRearr t).symm) ≪≫ₗ
      (TensorProduct.directSum ℂ ℂ (fun i ↦ S₁ i ⊗[ℂ] W₁ i) (fun j ↦ S₂ j ⊗[ℂ] W₂ j)).symm
  refine Representation.Equiv.mk e fun ⟨g, h₁, h₂⟩ ↦
    DirectSum.linearMap_ext ℂ fun ⟨i, j⟩ ↦ ?_
  have he (s₁ : S₁ i) (s₂ : S₂ j) (w₁ : W₁ i) (w₂ : W₂ j) :
      e (DirectSum.lof ℂ (ι₁ × ι₂) _ (i, j) ((s₁ ⊗ₜ s₂) ⊗ₜ (w₁ ⊗ₜ w₂))) =
        DirectSum.lof ℂ ι₁ _ i (s₁ ⊗ₜ w₁) ⊗ₜ DirectSum.lof ℂ ι₂ _ j (s₂ ⊗ₜ w₂) := by
    simp only [e, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
      eRearr, LinearEquiv.symm_apply_eq, TensorProduct.directSum_lof_tmul_lof]
    exact congrArg (DirectSum.lof ℂ (ι₁ × ι₂) _ (i, j))
      (by rw [TensorProduct.tensorTensorTensorComm_symm]; exact
        TensorProduct.tensorTensorTensorComm_tmul ℂ _ _ _ _)
  refine TensorProduct.ext' fun a b ↦ ?_
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul s₁ s₂ =>
    induction b using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul w₁ w₂ =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply,
        DirectSum.lmap_lof, Representation.tprod_apply, TensorProduct.map_tmul,
        MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
      change e (DirectSum.lof ℂ (ι₁ × ι₂) _ (i, j)
          ((ρS₁ i g s₁ ⊗ₜ ρS₂ j g s₂) ⊗ₜ (ρW₁ i h₁ w₁ ⊗ₜ ρW₂ j h₂ w₂))) =
        TensorProduct.map
          (DirectSum.lmap fun x ↦ TensorProduct.map (ρS₁ x g) (ρW₁ x h₁))
          (DirectSum.lmap fun x ↦ TensorProduct.map (ρS₂ x g) (ρW₂ x h₂))
          (e (DirectSum.lof ℂ (ι₁ × ι₂) _ (i, j) ((s₁ ⊗ₜ s₂) ⊗ₜ (w₁ ⊗ₜ w₂))))
      rw [he, he, TensorProduct.map_tmul, DirectSum.lmap_lof, DirectSum.lmap_lof,
        TensorProduct.map_tmul, TensorProduct.map_tmul]

private noncomputable def directSumInvariantsEquiv {G H ι : Type*} [Group G] [Group H] [Fintype ι]
    {S W : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
    (ρS : ∀ i, Representation ℂ G (S i)) (ρW : ∀ i, Representation ℂ H (W i)) :
    let bigRep : Representation ℂ (G × H) (⨁ i, S i ⊗[ℂ] W i) :=
      Representation.directSum fun i ↦
        Representation.tprod ((ρS i).comp (MonoidHom.fst G H)) ((ρW i).comp (MonoidHom.snd G H))
    (Representation.directSum fun i ↦
        Representation.tprod (Representation.trivial ℂ H (ρS i).invariants) (ρW i)).Equiv
      (prodInvariantsRep bigRep) := by
  classical
  intro bigRep
  let ι_inv (i : ι) : (ρS i).invariants ⊗[ℂ] W i →ₗ[ℂ] S i ⊗[ℂ] W i :=
    TensorProduct.map (ρS i).invariants.subtype LinearMap.id
  have hι_inj (i) : Function.Injective (ι_inv i) :=
    tensorMap_injective (Submodule.injective_subtype _) Function.injective_id
  have hι_mem (i) (z) (g : G) :
      TensorProduct.map (ρS i g) LinearMap.id (ι_inv i z) = ι_inv i z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul m w =>
      simp only [ι_inv, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
      rw [m.2 g]
  have hι_surj (i) {u : S i ⊗[ℂ] W i}
      (hu : ∀ g : G, TensorProduct.map (ρS i g) LinearMap.id u = u) :
      u ∈ LinearMap.range (ι_inv i) :=
    mem_range_map_subtype_id_of_forall (ρS i).invariants fun f g ↦ by
      rw [← rid_map_id_left_comm (ρS i g) f u, hu g]
  let Ψ : (⨁ i, (ρS i).invariants ⊗[ℂ] W i) →ₗ[ℂ]
      Representation.invariants (bigRep.comp (MonoidHom.inl G H)) :=
    (DirectSum.lmap ι_inv).codRestrict _ fun x g ↦ DirectSum.ext fun i ↦ by
      change TensorProduct.map (ρS i g) (ρW i 1) (ι_inv i (x i)) = ι_inv i (x i)
      rw [map_one]; exact hι_mem i (x i) g
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨fun x y hxy ↦ DirectSum.ext fun i ↦ hι_inj i ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · exact (DirectSum.ext_iff.mp (congrArg Subtype.val hxy)) i
    · have hinv (i) (g : G) : TensorProduct.map (ρS i g) LinearMap.id (y i) = y i := by
        have h := (DirectSum.ext_iff.mp (hy g)) i
        simp only [bigRep, Representation.directSum_apply, DirectSum.lmap_apply,
          Representation.tprod_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inl_apply,
          MonoidHom.coe_fst, MonoidHom.coe_snd, map_one] at h
        exact h
      choose z hz using fun i ↦ hι_surj i (hinv i)
      refine ⟨(DirectSum.linearEquivFunOnFintype ℂ ι _).symm z,
        Subtype.ext (DirectSum.ext fun i ↦ ?_)⟩
      change ι_inv i (((DirectSum.linearEquivFunOnFintype ℂ ι _)
        ((DirectSum.linearEquivFunOnFintype ℂ ι _).symm z)) i) = y i
      rw [LinearEquiv.apply_symm_apply, hz i]
  refine Representation.Equiv.mk (LinearEquiv.ofBijective Ψ hΨ_bij) fun h ↦
    DirectSum.linearMap_ext ℂ fun i ↦ TensorProduct.ext' fun m w ↦
      Subtype.ext (DirectSum.ext fun j ↦ ?_)
  change (DirectSum.lmap ι_inv
        ((Representation.directSum fun i ↦
          Representation.tprod (Representation.trivial ℂ H (ρS i).invariants) (ρW i)) h
            (DirectSum.lof ℂ ι _ i (m ⊗ₜ w)))) j =
      (bigRep (1, h) (DirectSum.lmap ι_inv (DirectSum.lof ℂ ι _ i (m ⊗ₜ w)))) j
  simp only [bigRep, Representation.directSum_apply, DirectSum.lmap_lof, Representation.tprod_apply,
    Representation.trivial_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, map_one, ι_inv, TensorProduct.map_tmul, LinearMap.id_apply,
    one_apply_eq_self]

private noncomputable def equivInvariantsOfProdEquiv {G H V₁ V₂ : Type*} [Group G] [Group H]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (G × H) V₁} {ρ₂ : Representation ℂ (G × H) V₂}
    (e : ρ₁.Equiv ρ₂) : (prodInvariantsRep ρ₁).Equiv (prodInvariantsRep ρ₂) := by
  have he (g : G) (h : H) (x : V₁) : ρ₂ (g, h) (e x) = e (ρ₁ (g, h) x) :=
    (LinearMap.congr_fun (e.isIntertwining' (g, h)) x).symm
  have hmap (x : V₁) :
      x ∈ Representation.invariants (ρ₁.comp (MonoidHom.inl G H)) ↔
        e x ∈ Representation.invariants (ρ₂.comp (MonoidHom.inl G H)) := by
    refine ⟨fun hx g ↦ ?_, fun hx g ↦ ?_⟩
    · change ρ₂ (g, 1) (e x) = e x; rw [he g 1 x]; exact congrArg e (hx g)
    · apply e.toLinearEquiv.injective
      change e (ρ₁ (g, 1) x) = e x; rw [← he g 1 x]; exact hx g
  refine Representation.Equiv.mk
    (LinearEquiv.ofBijective
      ((e.toLinearEquiv.toLinearMap.domRestrict _).codRestrict _ fun ⟨x, hx⟩ ↦ (hmap x).mp hx)
      ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (e.toLinearEquiv.injective (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ ⟨⟨e.symm y, (hmap (e.symm y)).mpr (by simpa using hy)⟩,
         Subtype.ext (e.toLinearEquiv.apply_symm_apply y)⟩⟩)
    fun h ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (he 1 h x).symm

private noncomputable def tprodProdEquiv {G H₁ H₂ U₁ V₁ U₂ V₂ : Type*}
    [Group G] [Group H₁] [Group H₂]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup U₂] [Module ℂ U₂] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (G × H₁) U₁} {σ₁ : Representation ℂ (G × H₁) V₁}
    {ρ₂ : Representation ℂ (G × H₂) U₂} {σ₂ : Representation ℂ (G × H₂) V₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (Representation.tprod
      (ρ₁.comp (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.fst H₁ H₂)))
      (ρ₂.comp (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.snd H₁ H₂)))).Equiv
    (Representation.tprod
      (σ₁.comp (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.fst H₁ H₂)))
      (σ₂.comp (MonoidHom.prodMap (MonoidHom.id G) (MonoidHom.snd H₁ H₂)))) :=
  Representation.Equiv.mk (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv)
    fun ⟨g, h₁, h₂⟩ ↦ TensorProduct.ext' fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
        Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp, Function.comp_apply]
      exact congrArg₂ (· ⊗ₜ ·)
        (LinearMap.congr_fun (e₁.isIntertwining' (g, h₁)) x)
        (LinearMap.congr_fun (e₂.isIntertwining' (g, h₂)) y)

private theorem finrank_hwSpace_weylRepOfShape_partition {p d : ℕ}
    {lam κ : d.Partition} (hlam : lam.parts.card ≤ p) :
    Module.finrank ℂ
        (hwSpace (V := (weylModuleOfShape ℂ p (YoungDiagram.ofPartition κ)).toSubmodule)
          (weylRepOfShape ℂ p (YoungDiagram.ofPartition κ))
          (weightOfShape p (YoungDiagram.ofPartition lam)).1) =
      if κ = lam then 1 else 0 := by
  by_cases hκ : κ.parts.card ≤ p
  · rw [finrank_hwSpace_weylRepOfShape (by rwa [YoungDiagram.colLen_zero_ofPartition])]
    have hiff : (weightOfShape p (YoungDiagram.ofPartition lam)).1 =
        (weightOfShape p (YoungDiagram.ofPartition κ)).1 ↔ κ = lam := by
      refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
      have h1 : (weightOfShape p (YoungDiagram.ofPartition lam)).shape =
          YoungDiagram.ofPartition lam :=
        shape_weightOfShape (by rwa [YoungDiagram.colLen_zero_ofPartition])
      have h2 : (weightOfShape p (YoungDiagram.ofPartition κ)).shape =
          YoungDiagram.ofPartition κ :=
        shape_weightOfShape (by rwa [YoungDiagram.colLen_zero_ofPartition])
      exact (YoungDiagram.ofPartition_injective (by rw [← h1, ← h2, Subtype.ext heq])).symm
    simp [hiff]
  · rw [ite_eq_right (fun (h : κ = lam) ↦ hκ (h ▸ hlam))]
    have hbot : (weylModuleOfShape ℂ p (YoungDiagram.ofPartition κ)).toSubmodule = ⊥ := by
      rw [(weylModuleOfShape_eq_bot_iff ℂ p _).mpr
        (by rw [YoungDiagram.colLen_zero_ofPartition]; omega), Subrepresentation.toSubmodule_bot]
    have : Subsingleton (weylModuleOfShape ℂ p (YoungDiagram.ofPartition κ)).toSubmodule := by
      rw [hbot]; infer_instance
    exact Module.finrank_zero_of_subsingleton

private theorem finrank_hw3Space_symPowerTripleRep {p q r d : ℕ}
    (lam μ ν : d.Partition)
    (hp : lam.parts.card ≤ p) (hq : μ.parts.card ≤ q) (hr : ν.parts.card ≤ r) :
    Module.finrank ℂ
        (hw3Space (symPowerTripleRep p q r d)
          (weightOfShape p (YoungDiagram.ofPartition lam)).1
          (weightOfShape q (YoungDiagram.ofPartition μ)).1
          (weightOfShape r (YoungDiagram.ofPartition ν)).1) =
      spechtKroneckerCoeff lam μ ν := by
  classical
  let W₁ (κ : d.Partition) := (weylModuleOfShape ℂ p (YoungDiagram.ofPartition κ)).toSubmodule
  let W₂ (κ : d.Partition) := (weylModuleOfShape ℂ q (YoungDiagram.ofPartition κ)).toSubmodule
  let W₃ (κ : d.Partition) := (weylModuleOfShape ℂ r (YoungDiagram.ofPartition κ)).toSubmodule
  let _ (κ : d.Partition) : AddCommGroup (W₁ κ) := inferInstance
  let _ (κ : d.Partition) : AddCommGroup (W₂ κ) := inferInstance
  let _ (κ : d.Partition) : AddCommGroup (W₃ κ) := inferInstance
  let w₁ := (weightOfShape p (YoungDiagram.ofPartition lam)).1
  let w₂ := (weightOfShape q (YoungDiagram.ofPartition μ)).1
  let w₃ := (weightOfShape r (YoungDiagram.ofPartition ν)).1
  let e23 := (prodDirectSumEquiv (G := Equiv.Perm (Fin d)) (H₁ := GL (Fin q) ℂ) (H₂ := GL (Fin r) ℂ)
    (fun κ : d.Partition ↦ spechtIdealℂRep κ)
    (fun κ : d.Partition ↦ weylRepOfShape ℂ q (YoungDiagram.ofPartition κ))
    (fun κ : d.Partition ↦ spechtIdealℂRep κ)
    (fun κ : d.Partition ↦ weylRepOfShape ℂ r (YoungDiagram.ofPartition κ))).trans
    (tprodProdEquiv (schurWeylEquiv ℂ q d) (schurWeylEquiv ℂ r d))
  let Srep23 (t : d.Partition × d.Partition) :=
    Representation.tprod (spechtIdealℂRep t.1) (spechtIdealℂRep t.2)
  let Wrep23 (t : d.Partition × d.Partition) :=
    Representation.tprod
      ((weylRepOfShape ℂ q (YoungDiagram.ofPartition t.1)).comp
        (MonoidHom.fst (GL (Fin q) ℂ) (GL (Fin r) ℂ)))
      ((weylRepOfShape ℂ r (YoungDiagram.ofPartition t.2)).comp
        (MonoidHom.snd (GL (Fin q) ℂ) (GL (Fin r) ℂ)))
  let e123a := prodDirectSumEquiv (G := Equiv.Perm (Fin d))
    (H₁ := GL (Fin p) ℂ) (H₂ := GL (Fin q) ℂ × GL (Fin r) ℂ)
    (fun κ : d.Partition ↦ spechtIdealℂRep κ)
    (fun κ : d.Partition ↦ weylRepOfShape ℂ p (YoungDiagram.ofPartition κ))
    Srep23 Wrep23
  let e123b := tprodProdEquiv (schurWeylEquiv ℂ p d) e23
  let e123 := e123a.trans e123b
  let Srep (t : d.Partition × (d.Partition × d.Partition)) :=
    Representation.tprod (spechtIdealℂRep t.1) (Srep23 t.2)
  let Wrep (t : d.Partition × (d.Partition × d.Partition)) :=
    Representation.tprod
      ((weylRepOfShape ℂ p (YoungDiagram.ofPartition t.1)).comp
        (MonoidHom.fst (GL (Fin p) ℂ) (GL (Fin q) ℂ × GL (Fin r) ℂ)))
      ((Wrep23 t.2).comp (MonoidHom.snd (GL (Fin p) ℂ) (GL (Fin q) ℂ × GL (Fin r) ℂ)))
  let e123c :
      (Representation.tprod
        ((permTensorPowerRep ℂ p d).comp
          (MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin d)))
            (MonoidHom.fst (GL (Fin p) ℂ) (GL (Fin q) ℂ × GL (Fin r) ℂ))))
        ((Representation.tprod
          ((permTensorPowerRep ℂ q d).comp
            (MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin d)))
              (MonoidHom.fst (GL (Fin q) ℂ) (GL (Fin r) ℂ))))
          ((permTensorPowerRep ℂ r d).comp
            (MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin d)))
              (MonoidHom.snd (GL (Fin q) ℂ) (GL (Fin r) ℂ))))).comp
          (MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin d)))
            (MonoidHom.snd (GL (Fin p) ℂ) (GL (Fin q) ℂ × GL (Fin r) ℂ))))).Equiv
      (tripleTensorPowerRep p q r d) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun ⟨σ, g₁, g₂, g₃⟩ ↦
      TensorProduct.ext' fun x y ↦ rfl
  let e1 := symPowerTripleEquivInvariants p q r d
  let e2 := (equivInvariantsOfProdEquiv (e123.trans e123c)).symm
  let e3 := (directSumInvariantsEquiv Srep Wrep).symm
  rw [finrank_hw3Space_equiv (e1.trans (e2.trans e3)) w₁ w₂ w₃, finrank_hw3Space_directSum]
  have haux : ∀ (t : d.Partition × (d.Partition × d.Partition)) {M : Type}
      [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
      (_ : Module.finrank ℂ M = spechtKroneckerCoeff t.1 t.2.1 t.2.2),
      Module.finrank ℂ (hw3Space (Representation.tprod
        (Representation.trivial ℂ _ M) (Wrep t)) w₁ w₂ w₃) =
        if t = (lam, μ, ν) then spechtKroneckerCoeff lam μ ν else 0 := by
    intro t M _ _ _ hM
    let eW : (Representation.tprod (Representation.trivial ℂ _ M) (Wrep t)).Equiv
        (extTripleRep (M := M)
          (weylRepOfShape ℂ p (YoungDiagram.ofPartition t.1))
          (weylRepOfShape ℂ q (YoungDiagram.ofPartition t.2.1))
          (weylRepOfShape ℂ r (YoungDiagram.ofPartition t.2.2))) :=
      Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun ⟨g₁, g₂, g₃⟩ ↦
        TensorProduct.ext' fun _ _ ↦ rfl
    rw [finrank_hw3Space_equiv eW w₁ w₂ w₃, finrank_hw3Space_extTripleRep, hM,
      finrank_hwSpace_weylRepOfShape_partition hp,
      finrank_hwSpace_weylRepOfShape_partition hq,
      finrank_hwSpace_weylRepOfShape_partition hr]
    rcases t with ⟨t1, t2, t3⟩
    by_cases e1 : t1 = lam <;> by_cases e2 : t2 = μ <;> by_cases e3 : t3 = ν <;> simp [e1, e2, e3]
  rw [Finset.sum_congr rfl fun t _ ↦
    haux t (finrank_invariants_triple_spechtIdealℂRep t.1 t.2.1 t.2.2),
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private theorem weightOfShape_rowAdd (p : ℕ) (D₁ D₂ : YoungDiagram) :
    (weightOfShape p (D₁.rowAdd D₂)).1 = (weightOfShape p D₁).1 + (weightOfShape p D₂).1 :=
  funext fun i ↦ by simp [weightOfShape_apply, YoungDiagram.rowLen_rowAdd]

/-- **Manivel's (2015) / Christandl--Harrow--Mitchison (2007) monotonicity of Kronecker
coefficients**: if $g_{\alpha, \beta, \gamma} > 0$, then for every triple of partitions
$\lambda, \mu, \nu \vdash n$,
$$
  g_{\lambda, \mu, \nu} \le g_{\lambda + \alpha,\, \mu + \beta,\, \nu + \gamma},
$$
where $+$ denotes row-wise addition `Nat.Partition.rowAdd`. -/
theorem spechtKroneckerCoeff_le_rowAdd {n m : ℕ}
    {lam μ ν : n.Partition} {α β γ : m.Partition}
    (hpos : 0 < spechtKroneckerCoeff α β γ) :
    spechtKroneckerCoeff lam μ ν ≤
      spechtKroneckerCoeff (lam.rowAdd α) (μ.rowAdd β) (ν.rowAdd γ) := by
  let p := max lam.parts.card α.parts.card
  let q := max μ.parts.card β.parts.card
  let r := max ν.parts.card γ.parts.card
  have hp_lam : lam.parts.card ≤ p := le_max_left _ _
  have hp_α : α.parts.card ≤ p := le_max_right _ _
  have hq_μ : μ.parts.card ≤ q := le_max_left _ _
  have hq_β : β.parts.card ≤ q := le_max_right _ _
  have hr_ν : ν.parts.card ≤ r := le_max_left _ _
  have hr_γ : γ.parts.card ≤ r := le_max_right _ _
  have hp_add : (lam.rowAdd α).parts.card ≤ p := by rw [Nat.Partition.card_parts_rowAdd]
  have hq_add : (μ.rowAdd β).parts.card ≤ q := by rw [Nat.Partition.card_parts_rowAdd]
  have hr_add : (ν.rowAdd γ).parts.card ≤ r := by rw [Nat.Partition.card_parts_rowAdd]
  rw [← finrank_hw3Space_symPowerTripleRep α β γ hp_α hq_β hr_γ] at hpos
  obtain ⟨h, hh0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let toSym (d : ℕ) := TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (TripleVec p q r) d
  let eqHom (d : ℕ) := TauCeti.SymmetricPower.equivHomogeneous (R := ℂ) (M := TripleVec p q r) d
  let H : SymmetricAlgebra ℂ (TripleVec p q r) := toSym m h.1
  have hH_ne : H ≠ 0 := fun h0 ↦ hh0 <| Subtype.ext <|
    TauCeti.SymmetricPower.toSymmetricAlgebra_injective m <| by simpa [H, toSym] using h0
  have hH_mem : H ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (TripleVec p q r) m :=
    TauCeti.SymmetricPower.toSymmetricAlgebra_mem_homogeneousSubmodule ℂ (TripleVec p q r) m h.1
  have hH_hw : H ∈ hw3Space (symAlgTripleRep p q r)
      (weightOfShape p (YoungDiagram.ofPartition α)).1
      (weightOfShape q (YoungDiagram.ofPartition β)).1
      (weightOfShape r (YoungDiagram.ofPartition γ)).1 := by
    obtain ⟨ht, hu₁, hu₂, hu₃⟩ := h.2
    exact ⟨fun t₁ t₂ t₃ ↦ by rw [toSymmetricAlgebra_intertwining, ht t₁ t₂ t₃, map_smul],
      fun i j hij c ↦ by rw [toSymmetricAlgebra_intertwining, hu₁ i j hij c],
      fun i j hij c ↦ by rw [toSymmetricAlgebra_intertwining, hu₂ i j hij c],
      fun i j hij c ↦ by rw [toSymmetricAlgebra_intertwining, hu₃ i j hij c]⟩
  let mulH : Sym[ℂ]^n(TripleVec p q r) →ₗ[ℂ] Sym[ℂ]^(n + m)(TripleVec p q r) :=
    { toFun := fun x ↦ (eqHom (n + m)).symm
        ⟨toSym n x * H, SetLike.mul_mem_graded
          (TauCeti.SymmetricPower.toSymmetricAlgebra_mem_homogeneousSubmodule ℂ _ n x) hH_mem⟩
      map_add' := fun x y ↦ by
        apply (eqHom (n + m)).injective; apply Subtype.ext; simp [eqHom, toSym, add_mul]
      map_smul' := fun c x ↦ by
        apply (eqHom (n + m)).injective; apply Subtype.ext; simp [eqHom, toSym] }
  have hmulH_val (x : Sym[ℂ]^n(TripleVec p q r)) : toSym (n + m) (mulH x) = toSym n x * H := by
    rw [← TauCeti.SymmetricPower.coe_equivHomogeneous_apply (n + m) (mulH x)]
    exact congrArg Subtype.val ((eqHom (n + m)).apply_symm_apply
      ⟨toSym n x * H, SetLike.mul_mem_graded
        (TauCeti.SymmetricPower.toSymmetricAlgebra_mem_homogeneousSubmodule ℂ _ n x) hH_mem⟩)
  have hmulH_inj : Function.Injective mulH := fun x y hxy ↦ by
    have hval := congrArg (toSym (n + m)) hxy; rw [hmulH_val, hmulH_val] at hval
    exact TauCeti.SymmetricPower.toSymmetricAlgebra_injective n (mul_right_cancel₀ hH_ne hval)
  have hmulH_maps : ∀ x ∈ hw3Space (symPowerTripleRep p q r n)
        (weightOfShape p (YoungDiagram.ofPartition lam)).1
        (weightOfShape q (YoungDiagram.ofPartition μ)).1
        (weightOfShape r (YoungDiagram.ofPartition ν)).1,
      mulH x ∈ hw3Space (symPowerTripleRep p q r (n + m))
        (weightOfShape p (YoungDiagram.ofPartition (lam.rowAdd α))).1
        (weightOfShape q (YoungDiagram.ofPartition (μ.rowAdd β))).1
        (weightOfShape r (YoungDiagram.ofPartition (ν.rowAdd γ))).1 := by
    intro x hx
    have hAct (g : GL (Fin p) ℂ × GL (Fin q) ℂ × GL (Fin r) ℂ) :
        toSym (n + m) (symPowerTripleRep p q r (n + m) g (mulH x)) =
          symAlgTripleRep p q r g (toSym n x) * symAlgTripleRep p q r g H := by
      rw [← toSymmetricAlgebra_intertwining, hmulH_val]
      exact map_mul (symAlgTripleAction p q r g) (toSym n x) H
    obtain ⟨hxt, hxu₁, hxu₂, hxu₃⟩ := hx; obtain ⟨hHt, hHu₁, hHu₂, hHu₃⟩ := hH_hw
    refine ⟨fun t₁ t₂ t₃ ↦ ?_, fun i j hij c ↦ ?_, fun i j hij c ↦ ?_, fun i j hij c ↦ ?_⟩
    · apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective (n + m)
      rw [hAct, toSymmetricAlgebra_intertwining, hxt t₁ t₂ t₃, map_smul, hHt t₁ t₂ t₃,
        smul_mul_smul_comm, map_smul, hmulH_val]
      congr 1
      simp only [Nat.Partition.ofPartition_rowAdd, weightOfShape_rowAdd, weightChar_add,
        MonoidHom.mul_apply, Units.val_mul]; ring
    · apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective (n + m)
      rw [hAct, toSymmetricAlgebra_intertwining, hxu₁ i j hij c, hHu₁ i j hij c, hmulH_val]
    · apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective (n + m)
      rw [hAct, toSymmetricAlgebra_intertwining, hxu₂ i j hij c, hHu₂ i j hij c, hmulH_val]
    · apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective (n + m)
      rw [hAct, toSymmetricAlgebra_intertwining, hxu₃ i j hij c, hHu₃ i j hij c, hmulH_val]
  let Φ : hw3Space (symPowerTripleRep p q r n)
        (weightOfShape p (YoungDiagram.ofPartition lam)).1
        (weightOfShape q (YoungDiagram.ofPartition μ)).1
        (weightOfShape r (YoungDiagram.ofPartition ν)).1 →ₗ[ℂ]
      hw3Space (symPowerTripleRep p q r (n + m))
        (weightOfShape p (YoungDiagram.ofPartition (lam.rowAdd α))).1
        (weightOfShape q (YoungDiagram.ofPartition (μ.rowAdd β))).1
        (weightOfShape r (YoungDiagram.ofPartition (ν.rowAdd γ))).1 :=
    (mulH.domRestrict _).codRestrict _ fun ⟨x, hx⟩ ↦ hmulH_maps x hx
  rw [← finrank_hw3Space_symPowerTripleRep lam μ ν hp_lam hq_μ hr_ν,
    ← finrank_hw3Space_symPowerTripleRep (lam.rowAdd α) (μ.rowAdd β) (ν.rowAdd γ)
      hp_add hq_add hr_add]
  exact LinearMap.finrank_le_finrank_of_injective (f := Φ)
    fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (hmulH_inj (congrArg Subtype.val hxy))

/-- **Monotonicity of `diagramKroneckerCoeff` under row-wise addition**: if
`0 < diagramKroneckerCoeff α β γ`, then for any Young diagrams `lam, μ, ν`,
`diagramKroneckerCoeff lam μ ν ≤ diagramKroneckerCoeff (lam.rowAdd α) (μ.rowAdd β) (ν.rowAdd γ)`. -/
theorem diagramKroneckerCoeff_le_rowAdd {lam μ ν α β γ : YoungDiagram}
    (hpos : 0 < diagramKroneckerCoeff α β γ) :
    diagramKroneckerCoeff lam μ ν ≤
      diagramKroneckerCoeff (lam.rowAdd α) (μ.rowAdd β) (ν.rowAdd γ) := by
  by_cases hcard : lam.card = μ.card ∧ μ.card = ν.card
  · have hαβ : α.card = β.card := by
      by_contra hne
      rw [diagramKroneckerCoeff_eq_zero_of_card_ne_left hne] at hpos; exact lt_irrefl 0 hpos
    have hβγ : β.card = γ.card := by
      by_contra hne
      rw [diagramKroneckerCoeff_eq_zero_of_card_ne_right hne] at hpos; exact lt_irrefl 0 hpos
    rw [diagramKroneckerCoeff_of_card_eq rfl hαβ.symm (hαβ.trans hβγ).symm] at hpos
    rw [diagramKroneckerCoeff_of_card_eq rfl hcard.1.symm (hcard.1.trans hcard.2).symm,
      diagramKroneckerCoeff_of_card_eq (by rw [YoungDiagram.card_rowAdd])
        (by rw [YoungDiagram.card_rowAdd, hcard.1, hαβ])
        (by rw [YoungDiagram.card_rowAdd, hcard.1, hcard.2, hαβ, hβγ])]
    have hadd (D₁ D₂ : YoungDiagram) {a b : ℕ} (h1 : D₁.card = a) (h2 : D₂.card = b) :
        (D₁.rowAdd D₂).toPartition (by rw [YoungDiagram.card_rowAdd, h1, h2]) =
          (D₁.toPartition h1).rowAdd (D₂.toPartition h2) := by
      apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition, Nat.Partition.ofPartition_rowAdd,
        YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    rw [hadd lam α rfl rfl, hadd μ β hcard.1.symm hαβ.symm,
      hadd ν γ (hcard.1.trans hcard.2).symm (hαβ.trans hβγ).symm]
    exact spechtKroneckerCoeff_le_rowAdd hpos
  · rw [diagramKroneckerCoeff_def, dite_eq_right hcard]; exact Nat.zero_le _

/-- **Dual monotonicity under multiset union** (for partitions): if
`0 < spechtKroneckerCoeff α β γ`, then
$g_{\lambda,\mu,\nu} \le g_{\lambda \cup \alpha,\, \mu \cup \beta,\, \nu + \gamma}$. -/
theorem spechtKroneckerCoeff_le_unionPart_left_mid {n m : ℕ}
    {lam μ ν : n.Partition} {α β γ : m.Partition}
    (hpos : 0 < spechtKroneckerCoeff α β γ) :
    spechtKroneckerCoeff lam μ ν ≤
      spechtKroneckerCoeff (lam.unionPart α) (μ.unionPart β) (ν.rowAdd γ) := by
  have hpos' : 0 < spechtKroneckerCoeff α.conjugate β.conjugate γ := by
    rwa [spechtKroneckerCoeff_conjugate_left_mid]
  have hle :=
    spechtKroneckerCoeff_le_rowAdd (lam := lam.conjugate) (μ := μ.conjugate) (ν := ν) hpos'
  rw [spechtKroneckerCoeff_conjugate_left_mid] at hle
  have h1 : (lam.conjugate.rowAdd α.conjugate).conjugate = lam.unionPart α := by
    rw [Nat.Partition.conjugate_rowAdd, Nat.Partition.conjugate_conjugate,
      Nat.Partition.conjugate_conjugate]
  have h2 : (μ.conjugate.rowAdd β.conjugate).conjugate = μ.unionPart β := by
    rw [Nat.Partition.conjugate_rowAdd, Nat.Partition.conjugate_conjugate,
      Nat.Partition.conjugate_conjugate]
  rw [← spechtKroneckerCoeff_conjugate_left_mid (lam.conjugate.rowAdd α.conjugate), h1, h2] at hle
  exact hle

/-- **Dual monotonicity under multiset union** (for Young diagrams): if
`0 < diagramKroneckerCoeff α β γ`, then
$g_{\lambda,\mu,\nu} \le g_{\lambda \cup \alpha,\, \mu \cup \beta,\, \nu + \gamma}$. -/
theorem diagramKroneckerCoeff_le_unionDiag_left_mid {lam μ ν α β γ : YoungDiagram}
    (hpos : 0 < diagramKroneckerCoeff α β γ) :
    diagramKroneckerCoeff lam μ ν ≤
      diagramKroneckerCoeff (lam.unionDiag α) (μ.unionDiag β) (ν.rowAdd γ) := by
  have hpos' : 0 < diagramKroneckerCoeff α.transpose β.transpose γ := by
    rwa [diagramKroneckerCoeff_transpose_left_mid]
  have hle :=
    diagramKroneckerCoeff_le_rowAdd (lam := lam.transpose) (μ := μ.transpose) (ν := ν) hpos'
  rw [diagramKroneckerCoeff_transpose_left_mid,
    ← diagramKroneckerCoeff_transpose_left_mid (lam.transpose.rowAdd α.transpose),
    ← YoungDiagram.unionDiag_def, ← YoungDiagram.unionDiag_def] at hle
  exact hle

/-! ### Part 4: Concrete non-vacuity witnesses -/

/-- Concrete witness ($n = m = 3$): for $\lambda = \mu = \nu = (2, 1)$, adding $(2, 1)$ row-wise
yields $1 \le g_{(4,2),(4,2),(4,2)}$. -/
theorem one_le_spechtKroneckerCoeff_rowAdd_singletonSecondRow_one :
    1 ≤ spechtKroneckerCoeff
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.singletonSecondRow 1))
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.singletonSecondRow 1))
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.singletonSecondRow 1)) := by
  have h1 := spechtKroneckerCoeff_singletonSecondRow_one_self
  exact h1.symm.le.trans (spechtKroneckerCoeff_le_rowAdd (by rw [h1]; exact zero_lt_one))

/-- Concrete witness ($n = m = 3$): adding $(3)$ row-wise to $((2,1), (2,1), (2,1))$ yields
$1 \le g_{(5,1),(5,1),(5,1)}$. -/
theorem one_le_spechtKroneckerCoeff_rowAdd_indiscrete :
    1 ≤ spechtKroneckerCoeff
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.indiscrete 3))
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.indiscrete 3))
      ((Nat.Partition.singletonSecondRow 1).rowAdd (Nat.Partition.indiscrete 3)) :=
  spechtKroneckerCoeff_singletonSecondRow_one_self.symm.le.trans
    (spechtKroneckerCoeff_le_rowAdd (by rw [spechtKroneckerCoeff_indiscrete_left]; simp))

end MonotonicityProof
end SymmetricGroup
end
