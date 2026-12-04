/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FinCases

/-!
# Ternary-Closed Binary Sets, Dot-Product Orthogonality, and Separating Functionals

This module develops affine recovery over binary coordinate spaces `X → ZMod 2` under standard
Lean axioms:

1. **Ternary closure and affine span**: a set `S : Set (X → ZMod 2)` is ternary-closed
   (`PaperLib.ZMod.TernaryClosed S`) if `a + b + c ∈ S` whenever `a, b, c ∈ S`. The least
   ternary-closed superset `PaperLib.ZMod.ternaryClosure Q` coincides unconditionally with
   `(affineSpan (ZMod 2) Q : Set _)`.
2. **Dot-product orthogonal complement and double-perp**: for any submodule
   `L : Submodule (ZMod 2) (X → ZMod 2)` over a finite index type `X`, `PaperLib.ZMod.dotPerp L`
   is the orthogonal complement with respect to `dotProduct`, satisfying
   `dotPerp (dotPerp L) = L`.
3. **Fiber recovery and separating linear functionals**: an affine translate
   `q₀ +ᵥ L.toAffineSubspace` is uniquely recovered as the dot-product fiber
   `{q | ∀ r ∈ dotPerp L, dotProduct q r = dotProduct q₀ r}`, and `0` lies outside the translate
   if and only if there exists a separating linear functional
   `f : Module.Dual (ZMod 2) (X → ZMod 2)` (for arbitrary `X`) — or a dot-product vector `r`
   (when `X` is finite) — taking value `1` on the subspace.

## Main definitions

* `PaperLib.ZMod.TernaryClosed`: predicate that a subset `S ⊆ X → ZMod 2` is closed under
  ternary sums `a + b + c`.
* `PaperLib.ZMod.ternaryClosure`: the least ternary-closed superset of `Q : Set (X → ZMod 2)`.
* `PaperLib.ZMod.dotPerp`: dot-product orthogonal complement of a `ZMod 2`-submodule of
  `X → ZMod 2`.

## Main results

* `PaperLib.ZMod.ternaryClosure_eq_affineSpan`: unconditional identity
  `ternaryClosure Q = (affineSpan (ZMod 2) Q : Set (X → ZMod 2))`.
* `PaperLib.ZMod.dotPerp_dotPerp`: double orthogonal complement involution
  `dotPerp (dotPerp L) = L` for finite `X`.
* `PaperLib.ZMod.dotProduct_constOn_affineSubspace_iff`,
  `PaperLib.ZMod.affineSubspace_eq_dotProduct_fiber`: constant dot-product characterization and
  dot-product fiber recovery of affine subspaces over `ZMod 2`.
* `PaperLib.ZMod.exists_dotProduct_eq_one_on_affineSubspace`,
  `PaperLib.ZMod.exists_linearFunctional_eq_one_on_affineSubspace`,
  `PaperLib.ZMod.exists_linearFunctional_eq_one_iff_zero_notMem`,
  `PaperLib.ZMod.exists_linearFunctional_eq_one_of_zero_notMem`: separating dot-product vectors
  and linear functionals taking value `1` on affine subspaces avoiding `0`.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  ISBN 3-540-64243-9.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

affine subspace, binary vector space, ternary closure, dot product, orthogonal complement,
separating linear functional
-/

open scoped Pointwise

public section

namespace PaperLib.ZMod

section TernaryClosure

variable {X : Type*}

private theorem zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem zmod2_fun_neg_eq_self (v : X → ZMod 2) : -v = v :=
  funext fun i ↦ zmod2_neg_eq_self (v i)

private theorem zmod2_fun_add_self (v : X → ZMod 2) : v + v = 0 := by
  ext i
  exact (by decide : ∀ y : ZMod 2, y + y = 0) (v i)

private theorem zmod2_smul_vsub_vadd_cases (c : ZMod 2) (a b d : X → ZMod 2) :
    (c = 0 ∧ c • (a -ᵥ b) +ᵥ d = d) ∨ (c = 1 ∧ c • (a -ᵥ b) +ᵥ d = a + b + d) := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨rfl, ?_⟩
    simp only [one_smul, vsub_eq_sub, vadd_eq_add, sub_eq_add_neg, zmod2_fun_neg_eq_self]

/-- A subset `S : Set (X → ZMod 2)` is *ternary-closed* if `a + b + c ∈ S` for all
`a, b, c ∈ S`. -/
@[expose] def TernaryClosed (S : Set (X → ZMod 2)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ S

/-- Membership characterization for `PaperLib.ZMod.TernaryClosed`. -/
theorem ternaryClosed_iff {S : Set (X → ZMod 2)} :
    TernaryClosed S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ S := Iff.rfl

/-- Applying ternary closure to three elements of a ternary-closed set. -/
theorem TernaryClosed.add_add_mem {S : Set (X → ZMod 2)} (hS : TernaryClosed S)
    {a b c : X → ZMod 2} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    a + b + c ∈ S :=
  hS a ha b hb c hc

/-- The empty set is ternary-closed. -/
@[simp]
theorem ternaryClosed_empty : TernaryClosed (∅ : Set (X → ZMod 2)) :=
  fun _ ha ↦ False.elim ha

/-- The whole space `Set.univ` is ternary-closed. -/
@[simp]
theorem ternaryClosed_univ : TernaryClosed (Set.univ : Set (X → ZMod 2)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Every singleton in `X → ZMod 2` is ternary-closed. -/
@[simp]
theorem ternaryClosed_singleton (x : X → ZMod 2) :
    TernaryClosed ({x} : Set (X → ZMod 2)) := by
  rintro a rfl b rfl c rfl
  simp [zmod2_fun_add_self]

/-- Intersection of two ternary-closed sets is ternary-closed. -/
theorem ternaryClosed_inter {S T : Set (X → ZMod 2)}
    (hS : TernaryClosed S) (hT : TernaryClosed T) :
    TernaryClosed (S ∩ T) :=
  fun _ ha _ hb _ hc ↦ ⟨hS.add_add_mem ha.1 hb.1 hc.1, hT.add_add_mem ha.2 hb.2 hc.2⟩

private inductive TernaryClosureMem (Q : Set (X → ZMod 2)) : (X → ZMod 2) → Prop
  | base {x : X → ZMod 2} : x ∈ Q → TernaryClosureMem Q x
  | sum3 {a b c : X → ZMod 2} :
      TernaryClosureMem Q a → TernaryClosureMem Q b → TernaryClosureMem Q c →
        TernaryClosureMem Q (a + b + c)

/-- The least ternary-closed superset of `Q : Set (X → ZMod 2)`, generated inductively from `Q`
by taking ternary sums `a + b + c`. -/
def ternaryClosure (Q : Set (X → ZMod 2)) : Set (X → ZMod 2) :=
  {x | TernaryClosureMem Q x}

/-- Base inclusion into `PaperLib.ZMod.ternaryClosure`. -/
theorem ternaryClosure.base {Q : Set (X → ZMod 2)} {x : X → ZMod 2} (hx : x ∈ Q) :
    x ∈ ternaryClosure Q :=
  TernaryClosureMem.base hx

/-- Ternary closure step for `PaperLib.ZMod.ternaryClosure`. -/
theorem ternaryClosure.sum3 {Q : Set (X → ZMod 2)} {a b c : X → ZMod 2}
    (ha : a ∈ ternaryClosure Q) (hb : b ∈ ternaryClosure Q) (hc : c ∈ ternaryClosure Q) :
    a + b + c ∈ ternaryClosure Q :=
  TernaryClosureMem.sum3 ha hb hc

/-- Every element of `Q` belongs to `PaperLib.ZMod.ternaryClosure Q`. -/
theorem subset_ternaryClosure (Q : Set (X → ZMod 2)) : Q ⊆ ternaryClosure Q :=
  fun _ hx ↦ ternaryClosure.base hx

/-- `PaperLib.ZMod.ternaryClosure Q` is ternary-closed. -/
theorem ternaryClosed_ternaryClosure (Q : Set (X → ZMod 2)) :
    TernaryClosed (ternaryClosure Q) :=
  fun _ ha _ hb _ hc ↦ ternaryClosure.sum3 ha hb hc

/-- `PaperLib.ZMod.ternaryClosure Q` is contained in every ternary-closed superset `S` of `Q`. -/
theorem ternaryClosure_minimal {Q S : Set (X → ZMod 2)} (hQS : Q ⊆ S) (hS : TernaryClosed S) :
    ternaryClosure Q ⊆ S := by
  intro x hx
  change TernaryClosureMem Q x at hx
  induction hx with
  | base hxQ => exact hQS hxQ
  | sum3 _ _ _ iha ihb ihc => exact hS _ iha _ ihb _ ihc

/-- Monotonicity of `PaperLib.ZMod.ternaryClosure`. -/
@[gcongr]
theorem ternaryClosure_mono {Q₁ Q₂ : Set (X → ZMod 2)} (h : Q₁ ⊆ Q₂) :
    ternaryClosure Q₁ ⊆ ternaryClosure Q₂ :=
  ternaryClosure_minimal (h.trans (subset_ternaryClosure Q₂)) (ternaryClosed_ternaryClosure Q₂)

/-- A ternary-closed set equals its own ternary closure. -/
theorem ternaryClosure_eq_self {S : Set (X → ZMod 2)} (hS : TernaryClosed S) :
    ternaryClosure S = S :=
  Set.Subset.antisymm (ternaryClosure_minimal Set.Subset.rfl hS) (subset_ternaryClosure S)

/-- `PaperLib.ZMod.ternaryClosure` is idempotent. -/
@[simp]
theorem ternaryClosure_idem (Q : Set (X → ZMod 2)) :
    ternaryClosure (ternaryClosure Q) = ternaryClosure Q :=
  ternaryClosure_eq_self (ternaryClosed_ternaryClosure Q)

/-- The ternary closure of the empty set is empty. -/
@[simp]
theorem ternaryClosure_empty :
    ternaryClosure (∅ : Set (X → ZMod 2)) = ∅ :=
  ternaryClosure_eq_self ternaryClosed_empty

/-- The ternary closure of a singleton is itself. -/
@[simp]
theorem ternaryClosure_singleton (x : X → ZMod 2) :
    ternaryClosure ({x} : Set (X → ZMod 2)) = {x} :=
  ternaryClosure_eq_self (ternaryClosed_singleton x)

/-- Every `ZMod 2`-affine subspace of `X → ZMod 2` is ternary-closed. -/
theorem affineSubspace_ternaryClosed (H : AffineSubspace (ZMod 2) (X → ZMod 2)) :
    TernaryClosed (H : Set (X → ZMod 2)) := by
  intro a ha b hb c hc
  have hmem := H.smul_vsub_vadd_mem (1 : ZMod 2) ha hb hc
  rcases zmod2_smul_vsub_vadd_cases (1 : ZMod 2) a b c with ⟨h0, _⟩ | ⟨_, heq⟩
  · exact absurd h0 one_ne_zero
  · rwa [heq] at hmem

private def affineSubspaceOfTernaryClosed (S : Set (X → ZMod 2)) (hS : TernaryClosed S) :
    AffineSubspace (ZMod 2) (X → ZMod 2) where
  carrier := S
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    rcases zmod2_smul_vsub_vadd_cases c p₁ p₂ p₃ with ⟨_, heq⟩ | ⟨_, heq⟩
    · rwa [heq]
    · rw [heq]
      exact hS p₁ hp₁ p₂ hp₂ p₃ hp₃

/-- Over `ZMod 2`, the ternary closure of any subset `Q ⊆ X → ZMod 2` equals its affine span. -/
theorem ternaryClosure_eq_affineSpan (Q : Set (X → ZMod 2)) :
    ternaryClosure Q = (affineSpan (ZMod 2) Q : Set (X → ZMod 2)) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact ternaryClosure_minimal (subset_affineSpan (ZMod 2) Q)
      (affineSubspace_ternaryClosed (affineSpan (ZMod 2) Q))
  · let H := affineSubspaceOfTernaryClosed (ternaryClosure Q) (ternaryClosed_ternaryClosure Q)
    have hle : affineSpan (ZMod 2) Q ≤ H := affineSpan_le.mpr (subset_ternaryClosure Q)
    exact hle

private theorem mem_vadd_toAffineSubspace_iff {q₀ q : X → ZMod 2}
    {L : Submodule (ZMod 2) (X → ZMod 2)} :
    q ∈ q₀ +ᵥ L.toAffineSubspace ↔ ∃ v ∈ L, q₀ + v = q := by
  rw [← SetLike.mem_coe, AffineSubspace.coe_pointwise_vadd, Set.mem_vadd_set]
  simp only [SetLike.mem_coe, Submodule.mem_toAffineSubspace, vadd_eq_add]

/-- If `0` does not lie in the affine subspace `q₀ +ᵥ L.toAffineSubspace`, then there exists a
linear functional `f : Module.Dual (ZMod 2) (X → ZMod 2)` evaluating to `1` on the entire affine
subspace. -/
theorem exists_linearFunctional_eq_one_on_affineSubspace (q₀ : X → ZMod 2)
    (L : Submodule (ZMod 2) (X → ZMod 2))
    (h0 : (0 : X → ZMod 2) ∉ q₀ +ᵥ L.toAffineSubspace) :
    ∃ f : Module.Dual (ZMod 2) (X → ZMod 2), ∀ q ∈ q₀ +ᵥ L.toAffineSubspace, f q = 1 := by
  have hq₀_notMem : q₀ ∉ L := by
    intro hmem
    apply h0
    refine mem_vadd_toAffineSubspace_iff.mpr ⟨-q₀, L.neg_mem hmem, add_neg_cancel q₀⟩
  have hnot := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L q₀).mp hq₀_notMem
  push Not at hnot
  obtain ⟨f, hfL, hfq₀⟩ := hnot
  have h1 : f q₀ = 1 := by
    have h01 : f q₀ = 0 ∨ f q₀ = 1 := by
      generalize f q₀ = x
      revert x
      decide
    exact h01.resolve_left hfq₀
  refine ⟨f, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_vadd_toAffineSubspace_iff.mp hq
  rw [map_add, h1, (Submodule.mem_dualAnnihilator f).mp hfL v hv, add_zero]

/-- An affine subspace `q₀ +ᵥ L.toAffineSubspace` admits a linear functional taking constant value
`1` on it if and only if `0` does not lie in the subspace. -/
theorem exists_linearFunctional_eq_one_iff_zero_notMem (q₀ : X → ZMod 2)
    (L : Submodule (ZMod 2) (X → ZMod 2)) :
    (∃ f : Module.Dual (ZMod 2) (X → ZMod 2), ∀ q ∈ q₀ +ᵥ L.toAffineSubspace, f q = 1) ↔
      (0 : X → ZMod 2) ∉ q₀ +ᵥ L.toAffineSubspace := by
  constructor
  · rintro ⟨f, hf⟩ h0
    have h1 := hf 0 h0
    rw [map_zero] at h1
    exact zero_ne_one h1
  · exact exists_linearFunctional_eq_one_on_affineSubspace q₀ L

/-- General form for any nonempty affine subspace `H : AffineSubspace (ZMod 2) (X → ZMod 2)` not
containing `0`: there exists a linear functional evaluating to `1` on `H`. -/
theorem exists_linearFunctional_eq_one_of_zero_notMem
    (H : AffineSubspace (ZMod 2) (X → ZMod 2)) (hne : (H : Set (X → ZMod 2)).Nonempty)
    (h0 : (0 : X → ZMod 2) ∉ H) :
    ∃ f : Module.Dual (ZMod 2) (X → ZMod 2), ∀ q ∈ H, f q = 1 := by
  obtain ⟨q₀, hq₀⟩ := hne
  have hEq : H = q₀ +ᵥ H.direction.toAffineSubspace := by
    ext q
    rw [mem_vadd_toAffineSubspace_iff]
    constructor
    · intro hq
      exact ⟨q - q₀, AffineSubspace.vsub_mem_direction hq hq₀, add_sub_cancel q₀ q⟩
    · rintro ⟨v, hv, rfl⟩
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction hv hq₀
  rw [hEq] at h0 ⊢
  exact exists_linearFunctional_eq_one_on_affineSubspace q₀ H.direction h0

end TernaryClosure

section DotPerpAndRecovery

variable {X : Type*} [Fintype X]

/-- The dot-product orthogonal complement of a `ZMod 2`-submodule `L` of `X → ZMod 2`. -/
def dotPerp (L : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (X → ZMod 2) where
  carrier := {r | ∀ v ∈ L, dotProduct v r = 0}
  add_mem' {a b} ha hb v hv := by simp [dotProduct_add, ha v hv, hb v hv]
  zero_mem' v _ := by simp
  smul_mem' c r hr v hv := by simp [dotProduct_smul, hr v hv]

/-- Membership characterization for `PaperLib.ZMod.dotPerp`. -/
theorem mem_dotPerp_iff {L : Submodule (ZMod 2) (X → ZMod 2)} {r : X → ZMod 2} :
    r ∈ dotPerp L ↔ ∀ v ∈ L, dotProduct v r = 0 := Iff.rfl

/-- Elements of `L` and `dotPerp L` have zero dot product. -/
theorem dotProduct_eq_zero_of_mem_dotPerp {L : Submodule (ZMod 2) (X → ZMod 2)}
    {v r : X → ZMod 2} (hv : v ∈ L) (hr : r ∈ dotPerp L) :
    dotProduct v r = 0 :=
  hr v hv

/-- `PaperLib.ZMod.dotPerp` reverses submodule inclusion. -/
theorem dotPerp_antitone {L₁ L₂ : Submodule (ZMod 2) (X → ZMod 2)} (h : L₁ ≤ L₂) :
    dotPerp L₂ ≤ dotPerp L₁ :=
  fun _ hr v hv ↦ hr v (h hv)

/-- Every submodule is contained in its double dot-product orthogonal complement. -/
theorem le_dotPerp_dotPerp (L : Submodule (ZMod 2) (X → ZMod 2)) :
    L ≤ dotPerp (dotPerp L) := by
  intro v hv r hr
  rw [dotProduct_comm]
  exact hr v hv

/-- Symmetry of the dot-product orthogonality relation on submodules. -/
theorem le_dotPerp_iff_le_dotPerp {L₁ L₂ : Submodule (ZMod 2) (X → ZMod 2)} :
    L₁ ≤ dotPerp L₂ ↔ L₂ ≤ dotPerp L₁ :=
  ⟨fun h v hv w hw ↦ (dotProduct_comm w v).trans (h hw v hv),
   fun h v hv w hw ↦ (dotProduct_comm w v).trans (h hw v hv)⟩

/-- Orthogonal complement of the zero submodule is the whole space. -/
@[simp]
theorem dotPerp_bot : dotPerp (⊥ : Submodule (ZMod 2) (X → ZMod 2)) = ⊤ :=
  eq_top_iff.mpr fun _ _ v hv ↦ by
    rw [Submodule.mem_bot] at hv
    rw [hv, zero_dotProduct]

/-- Orthogonal complement of the whole space is the zero submodule. -/
@[simp]
theorem dotPerp_top : dotPerp (⊤ : Submodule (ZMod 2) (X → ZMod 2)) = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun r hr ↦ ?_
  ext i
  have h := hr (Pi.single i (1 : ZMod 2)) trivial
  simpa using h

/-- `PaperLib.ZMod.dotPerp` sends joins to meets. -/
@[simp]
theorem dotPerp_sup (L₁ L₂ : Submodule (ZMod 2) (X → ZMod 2)) :
    dotPerp (L₁ ⊔ L₂) = dotPerp L₁ ⊓ dotPerp L₂ := by
  refine le_antisymm (le_inf (dotPerp_antitone le_sup_left) (dotPerp_antitone le_sup_right)) ?_
  intro r ⟨hr₁, hr₂⟩ v hv
  rw [Submodule.mem_sup] at hv
  rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [add_dotProduct, hr₁ v₁ hv₁, hr₂ v₂ hv₂, add_zero]

private noncomputable def dualAnnihilatorEquivDotPerp [DecidableEq X]
    (L : Submodule (ZMod 2) (X → ZMod 2)) :
    L.dualAnnihilator ≃ₗ[ZMod 2] dotPerp L := by
  let e : (X → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (X → ZMod 2) :=
    dotProductEquiv (ZMod 2) X
  refine (LinearEquiv.ofEq L.dualAnnihilator (Submodule.comap e.symm.toLinearMap (dotPerp L)) ?_)
    |>.trans (LinearEquiv.ofSubmodule' e.symm (dotPerp L))
  ext f
  simp only [Submodule.mem_dualAnnihilator, Submodule.mem_comap, mem_dotPerp_iff,
    LinearEquiv.coe_coe]
  constructor
  · intro hf v hv
    rw [dotProduct_comm]
    change (e (e.symm f)) v = 0
    rw [e.apply_symm_apply]
    exact hf v hv
  · intro hf v hv
    have h0 := hf v hv
    rw [dotProduct_comm] at h0
    rw [← e.apply_symm_apply f]
    exact h0

private theorem finrank_add_finrank_dotPerp (L : Submodule (ZMod 2) (X → ZMod 2)) :
    Module.finrank (ZMod 2) L + Module.finrank (ZMod 2) (dotPerp L) =
      Module.finrank (ZMod 2) (X → ZMod 2) := by
  classical
  rw [← (dualAnnihilatorEquivDotPerp L).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq L

/-- Double orthogonal complement involution for `ZMod 2`-submodules of `X → ZMod 2`:
`PaperLib.ZMod.dotPerp (PaperLib.ZMod.dotPerp L) = L`. -/
@[simp]
theorem dotPerp_dotPerp (L : Submodule (ZMod 2) (X → ZMod 2)) :
    dotPerp (dotPerp L) = L := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp L) ?_).symm
  have h1 := finrank_add_finrank_dotPerp L
  have h2 := finrank_add_finrank_dotPerp (dotPerp L)
  omega

/-- A vector `r` has constant dot product `c` on the affine subspace `q₀ +ᵥ L.toAffineSubspace`
if and only if `r ∈ dotPerp L` and `c = dotProduct q₀ r`. -/
theorem dotProduct_constOn_affineSubspace_iff (q₀ : X → ZMod 2)
    (L : Submodule (ZMod 2) (X → ZMod 2)) (r : X → ZMod 2) (c : ZMod 2) :
    (∀ q ∈ q₀ +ᵥ L.toAffineSubspace, dotProduct q r = c) ↔
      r ∈ dotPerp L ∧ c = dotProduct q₀ r := by
  constructor
  · intro h
    have hq₀ : q₀ ∈ q₀ +ᵥ L.toAffineSubspace :=
      mem_vadd_toAffineSubspace_iff.mpr ⟨0, L.zero_mem, add_zero q₀⟩
    have hc : c = dotProduct q₀ r := (h q₀ hq₀).symm
    refine ⟨mem_dotPerp_iff.mpr fun v hv ↦ ?_, hc⟩
    have hqv : q₀ + v ∈ q₀ +ᵥ L.toAffineSubspace :=
      mem_vadd_toAffineSubspace_iff.mpr ⟨v, hv, rfl⟩
    have heq := h (q₀ + v) hqv
    rw [add_dotProduct, ← hc] at heq
    exact add_left_cancel (heq.trans (add_zero c).symm)
  · rintro ⟨hr, hc⟩ q hq
    obtain ⟨v, hv, rfl⟩ := mem_vadd_toAffineSubspace_iff.mp hq
    rw [add_dotProduct, mem_dotPerp_iff.mp hr v hv, add_zero, hc]

/-- Recovery of an affine subspace `q₀ +ᵥ L.toAffineSubspace` over `ZMod 2` as the intersection of
dot-product level sets cut out by `PaperLib.ZMod.dotPerp L`. -/
theorem affineSubspace_eq_dotProduct_fiber (q₀ : X → ZMod 2)
    (L : Submodule (ZMod 2) (X → ZMod 2)) :
    ((q₀ +ᵥ L.toAffineSubspace : AffineSubspace (ZMod 2) (X → ZMod 2)) : Set (X → ZMod 2)) =
      {q | ∀ r ∈ dotPerp L, dotProduct q r = dotProduct q₀ r} := by
  ext q
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_vadd_toAffineSubspace_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ r hr
    rw [add_dotProduct, mem_dotPerp_iff.mp hr v hv, add_zero]
  · intro h
    refine ⟨q - q₀, ?_, add_sub_cancel q₀ q⟩
    rw [← dotPerp_dotPerp L, mem_dotPerp_iff]
    intro r hr
    rw [dotProduct_comm, sub_dotProduct, h r hr, sub_self]

/-- If `0` does not lie in the affine subspace `q₀ +ᵥ L.toAffineSubspace`, then there exists
`r : X → ZMod 2` whose dot product with every point of `q₀ +ᵥ L.toAffineSubspace` equals `1`. -/
theorem exists_dotProduct_eq_one_on_affineSubspace (q₀ : X → ZMod 2)
    (L : Submodule (ZMod 2) (X → ZMod 2))
    (h0 : (0 : X → ZMod 2) ∉ q₀ +ᵥ L.toAffineSubspace) :
    ∃ r : X → ZMod 2, ∀ q ∈ q₀ +ᵥ L.toAffineSubspace, dotProduct q r = 1 := by
  have hfiber := affineSubspace_eq_dotProduct_fiber q₀ L
  have hnot : (0 : X → ZMod 2) ∉ {q | ∀ r ∈ dotPerp L, dotProduct q r = dotProduct q₀ r} := by
    rwa [← hfiber]
  simp only [Set.mem_ofPred_eq, not_forall] at hnot
  obtain ⟨r, hr, hne⟩ := hnot
  rw [zero_dotProduct] at hne
  have hone : dotProduct q₀ r = 1 := by
    have h01 : dotProduct q₀ r = 0 ∨ dotProduct q₀ r = 1 := by
      generalize dotProduct q₀ r = x
      revert x
      decide
    exact h01.resolve_left (Ne.symm hne)
  exact ⟨r, (dotProduct_constOn_affineSubspace_iff q₀ L r 1).mpr ⟨hr, hone.symm⟩⟩

end DotPerpAndRecovery

section Examples

/- Positive non-vacuity example on `Fin 3 → ZMod 2`: the ternary closure of
`{![1, 0, 0], ![1, 1, 1]}` is the affine line `![1, 0, 0] +ᵥ span {![0, 1, 1]}`, misses `0`,
and admits the separating dot-product vector `![1, 0, 0]`. -/
example :
    let q₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
    let d : Fin 3 → ZMod 2 := ![0, 1, 1]
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {d}
    let Q : Set (Fin 3 → ZMod 2) := {q₀, q₀ + d}
    ternaryClosure Q =
        ((q₀ +ᵥ L.toAffineSubspace : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2)) :
          Set (Fin 3 → ZMod 2)) ∧
      (0 : Fin 3 → ZMod 2) ∉ q₀ +ᵥ L.toAffineSubspace ∧
      (∃ r : Fin 3 → ZMod 2, ∀ q ∈ q₀ +ᵥ L.toAffineSubspace, dotProduct q r = 1) := by
  intro q₀ d L Q
  have hspan : affineSpan (ZMod 2) Q = q₀ +ᵥ L.toAffineSubspace := by
    apply le_antisymm
    · rw [affineSpan_le]
      rintro x (rfl | rfl)
      · change q₀ ∈ q₀ +ᵥ L.toAffineSubspace
        rw [mem_vadd_toAffineSubspace_iff]
        exact ⟨0, L.zero_mem, add_zero q₀⟩
      · change q₀ + d ∈ q₀ +ᵥ L.toAffineSubspace
        rw [mem_vadd_toAffineSubspace_iff]
        exact ⟨d, Submodule.subset_span (Set.mem_singleton d), rfl⟩
    · intro x hx
      change x ∈ q₀ +ᵥ L.toAffineSubspace at hx
      rw [mem_vadd_toAffineSubspace_iff] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · simp only [zero_smul, add_zero]
        exact subset_affineSpan (ZMod 2) Q (Set.mem_insert q₀ _)
      · simp only [one_smul]
        exact subset_affineSpan (ZMod 2) Q (Set.mem_insert_of_mem q₀ (Set.mem_singleton _))
  have hnot0 : (0 : Fin 3 → ZMod 2) ∉ q₀ +ᵥ L.toAffineSubspace := by
    intro h0
    rw [mem_vadd_toAffineSubspace_iff] at h0
    obtain ⟨v, hv, heq⟩ := h0
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have h0' := congrFun heq 0
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> revert h0' <;> decide
  refine ⟨?_, hnot0, exists_dotProduct_eq_one_on_affineSubspace q₀ L hnot0⟩
  rw [ternaryClosure_eq_affineSpan, hspan]

/- Negative sharpness example on `Fin 3 → ZMod 2`: when `0` belongs to `q₀ +ᵥ L.toAffineSubspace`,
no linear functional can equal `1` everywhere on the subspace. -/
example :
    let q₀ : Fin 3 → ZMod 2 := ![1, 1, 0]
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {q₀}
    (0 : Fin 3 → ZMod 2) ∈ q₀ +ᵥ L.toAffineSubspace ∧
      ¬ ∃ f : Module.Dual (ZMod 2) (Fin 3 → ZMod 2), ∀ q ∈ q₀ +ᵥ L.toAffineSubspace, f q = 1 := by
  intro q₀ L
  have h0 : (0 : Fin 3 → ZMod 2) ∈ q₀ +ᵥ L.toAffineSubspace := by
    rw [mem_vadd_toAffineSubspace_iff]
    refine ⟨q₀, Submodule.subset_span (Set.mem_singleton q₀), ?_⟩
    ext i
    fin_cases i <;> decide
  refine ⟨h0, ?_⟩
  rintro ⟨f, hf⟩
  have h1 := hf 0 h0
  rw [map_zero] at h1
  exact zero_ne_one h1

/- Negative sharpness example on `Fin 3 → ZMod 2`: the ternary closure of the standard basis is
strictly smaller than its linear span (it contains only odd-weight vectors). -/
example :
    let Q : Set (Fin 3 → ZMod 2) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    (![1, 1, 1] : Fin 3 → ZMod 2) ∈ ternaryClosure Q ∧
      (![1, 1, 0] : Fin 3 → ZMod 2) ∉ ternaryClosure Q ∧
      (![1, 1, 0] : Fin 3 → ZMod 2) ∈ Submodule.span (ZMod 2) Q := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · have ha : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ ternaryClosure Q :=
      ternaryClosure.base (Set.mem_insert _ _)
    have hb : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ ternaryClosure Q :=
      ternaryClosure.base (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hc : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ ternaryClosure Q :=
      ternaryClosure.base (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hsum : (![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] : Fin 3 → ZMod 2) = ![1, 1, 1] := by
      ext i; fin_cases i <;> decide
    exact hsum ▸ ternaryClosure.sum3 ha hb hc
  · intro hmem
    have hsub : ternaryClosure Q ⊆ {v : Fin 3 → ZMod 2 | v 0 + v 1 + v 2 = 1} := by
      refine ternaryClosure_minimal ?_ ?_
      · rintro v (rfl | rfl | rfl) <;> decide
      · intro a ha b hb c hc
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb hc ⊢
        calc
          (a 0 + b 0 + c 0) + (a 1 + b 1 + c 1) + (a 2 + b 2 + c 2)
              = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) + (c 0 + c 1 + c 2) := by ring
          _ = 1 + 1 + 1 := by rw [ha, hb, hc]
          _ = 1 := by decide
    have hbad := hsub hmem
    revert hbad
    decide
  · have hsum : (![1, 0, 0] + ![0, 1, 0] : Fin 3 → ZMod 2) = ![1, 1, 0] := by
      ext i; fin_cases i <;> decide
    rw [← hsum]
    exact Submodule.add_mem _
      (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

end Examples

end PaperLib.ZMod
