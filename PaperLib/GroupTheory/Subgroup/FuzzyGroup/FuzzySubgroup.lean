module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Topology.UnitInterval

/-!
# Fuzzy Subgroups and Normal Fuzzy Subgroups

This module develops Rosenfeld's fuzzy subgroups and Bhattacharya–Mukherjee's normal fuzzy
subgroups over the unit interval $[0, 1]$ (`unitInterval`):

- **Fuzzy subgroups** (`PaperLib.IsFuzzySubgroup`, `PaperLib.FuzzySubgroup`): fuzzy subsets
  $\mu : G \to [0, 1]$ satisfying $\mu(xy) \ge \min(\mu(x), \mu(y))$ and $\mu(x^{-1}) \ge \mu(x)$,
  with inversion invariance $\mu(x^{-1}) = \mu(x)$, identity maximality $\mu(x) \le \mu(1)$,
  quotient inequality $\mu(xy^{-1}) \ge \min(\mu(x), \mu(y))$, level-cut subgroups
  `PaperLib.FuzzySubgroup.alphaCut`, and two-valued subgroup embeddings
  `PaperLib.FuzzySubgroup.ofSubgroup`.
- **Normal fuzzy subgroups** (`PaperLib.IsNormalFuzzySubgroup`, `PaperLib.NormalFuzzySubgroup`):
  fuzzy subgroups satisfying $\mu(xy) = \mu(yx)$, conjugation invariance
  $\mu(y^{-1} x y) = \mu(x)$, normal level-cut subgroups
  `PaperLib.NormalFuzzySubgroup.alphaCut_normal`, and three-valued normal fuzzy subgroups
  `PaperLib.NormalFuzzySubgroup.ofNormalWithMid` satisfying $\mu(x) = 1 \iff x = 1$.
- **Non-abelian witnesses**: a genuine three-valued normal fuzzy subgroup on $S_3$
  (`PaperLib.NormalFuzzySubgroup.permFinThreeAlt`) taking values `0`, `1/2`, and `1`, together with
  a non-normal fuzzy subgroup on $S_3$ (`PaperLib.FuzzySubgroup.permFinThreeSwap`) separating
  `PaperLib.IsFuzzySubgroup` from `PaperLib.IsNormalFuzzySubgroup`.

## Main declarations

- `PaperLib.IsFuzzySubgroup`, `PaperLib.FuzzySubgroup`, `PaperLib.FuzzySubgroup.alphaCut`,
  `PaperLib.FuzzySubgroup.ofSubgroup`.
- `PaperLib.IsNormalFuzzySubgroup`, `PaperLib.NormalFuzzySubgroup`,
  `PaperLib.NormalFuzzySubgroup.alphaCut_normal`, `PaperLib.NormalFuzzySubgroup.ofNormal`,
  `PaperLib.NormalFuzzySubgroup.ofNormalWithMid`.
- `PaperLib.NormalFuzzySubgroup.permFinThreeAlt`, `PaperLib.FuzzySubgroup.permFinThreeSwap`.
-/

public section

namespace PaperLib

open unitInterval

section FuzzySubgroups

variable {G : Type*} [Group G]

/-- A fuzzy subset `μ : G → unitInterval` is a fuzzy subgroup of `G` (Rosenfeld 1971) if
`min (μ x) (μ y) ≤ μ (x * y)` and `μ x ≤ μ x⁻¹` for all `x, y : G`. -/
@[expose] def IsFuzzySubgroup (μ : G → unitInterval) : Prop :=
  (∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)) ∧ ∀ x : G, μ x ≤ μ x⁻¹

/-- Definitional unfolding of `IsFuzzySubgroup`. -/
@[grind =] lemma isFuzzySubgroup_iff {μ : G → unitInterval} :
    IsFuzzySubgroup μ ↔ (∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)) ∧ ∀ x : G, μ x ≤ μ x⁻¹ :=
  Iff.rfl

/-- Every fuzzy subgroup satisfies `μ x⁻¹ = μ x` for all `x : G`. -/
theorem IsFuzzySubgroup.inv_eq {μ : G → unitInterval} (hμ : IsFuzzySubgroup μ) (x : G) :
    μ x⁻¹ = μ x :=
  le_antisymm (by simpa using hμ.2 x⁻¹) (hμ.2 x)

/-- Every fuzzy subgroup attains its global maximum on `G` at the identity: `μ x ≤ μ 1`. -/
theorem IsFuzzySubgroup.le_one {μ : G → unitInterval} (hμ : IsFuzzySubgroup μ) (x : G) :
    μ x ≤ μ 1 := by
  have h := hμ.1 x x⁻¹
  rw [mul_inv_cancel, hμ.inv_eq x, min_self] at h
  exact h

/-- Every fuzzy subgroup satisfies `min (μ x) (μ y) ≤ μ (x * y⁻¹)`. -/
theorem IsFuzzySubgroup.min_le_mul_inv {μ : G → unitInterval} (hμ : IsFuzzySubgroup μ)
    (x y : G) : min (μ x) (μ y) ≤ μ (x * y⁻¹) := by
  simpa [hμ.inv_eq y] using hμ.1 x y⁻¹

end FuzzySubgroups

/-- A bundled fuzzy subgroup of `G` with membership function `memGrade : G → unitInterval`. -/
@[ext]
structure FuzzySubgroup (G : Type*) [Group G] where
  /-- The underlying membership grade function `G → unitInterval`. -/
  memGrade : G → unitInterval
  /-- Superlevel closure under group multiplication: `min (memGrade x) (memGrade y) ≤
  memGrade (x * y)`. -/
  min_le_mul' : ∀ x y : G, min (memGrade x) (memGrade y) ≤ memGrade (x * y)
  /-- Closure under group inversion: `memGrade x ≤ memGrade x⁻¹`. -/
  le_inv' : ∀ x : G, memGrade x ≤ memGrade x⁻¹

namespace FuzzySubgroup

variable {G : Type*} [Group G]

/-- Coercion of a `FuzzySubgroup G` to its membership function `G → unitInterval`. -/
instance instCoeFun : CoeFun (FuzzySubgroup G) (fun _ ↦ G → unitInterval) where
  coe μ := μ.memGrade

/-- Pointwise evaluation of a constructed `FuzzySubgroup.mk`. -/
@[simp] lemma coe_mk (f : G → unitInterval) (hmul : ∀ x y, min (f x) (f y) ≤ f (x * y))
    (hinv : ∀ x, f x ≤ f x⁻¹) (x : G) :
    (FuzzySubgroup.mk f hmul hinv : FuzzySubgroup G) x = f x := rfl

/-- Pointwise partial order on `FuzzySubgroup G`. -/
instance instPartialOrder : PartialOrder (FuzzySubgroup G) where
  le μ ν := ∀ x : G, μ x ≤ ν x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := FuzzySubgroup.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))

/-- Pointwise order characterization on `FuzzySubgroup G`. -/
@[grind =] lemma le_iff {μ ν : FuzzySubgroup G} : μ ≤ ν ↔ ∀ x : G, μ x ≤ ν x := Iff.rfl

/-- Every bundled `FuzzySubgroup` satisfies `IsFuzzySubgroup`. -/
lemma isFuzzySubgroup (μ : FuzzySubgroup G) : IsFuzzySubgroup μ :=
  ⟨μ.min_le_mul', μ.le_inv'⟩

/-- Multiplication inequality for `FuzzySubgroup`. -/
lemma min_le_mul (μ : FuzzySubgroup G) (x y : G) : min (μ x) (μ y) ≤ μ (x * y) :=
  μ.min_le_mul' x y

/-- Inversion inequality for `FuzzySubgroup`. -/
lemma le_inv (μ : FuzzySubgroup G) (x : G) : μ x ≤ μ x⁻¹ :=
  μ.le_inv' x

/-- Inversion equality for `FuzzySubgroup`. -/
@[simp, grind =] lemma apply_inv (μ : FuzzySubgroup G) (x : G) : μ x⁻¹ = μ x :=
  μ.isFuzzySubgroup.inv_eq x

/-- Identity bound for `FuzzySubgroup`. -/
lemma apply_le_one (μ : FuzzySubgroup G) (x : G) : μ x ≤ μ 1 :=
  μ.isFuzzySubgroup.le_one x

/-- Quotient inequality for `FuzzySubgroup`. -/
lemma min_le_mul_inv (μ : FuzzySubgroup G) (x y : G) : min (μ x) (μ y) ≤ μ (x * y⁻¹) :=
  μ.isFuzzySubgroup.min_le_mul_inv x y

/-- Level-cut subgroup `{x : G | α ≤ μ x}` for any threshold `α ≤ μ 1`. -/
@[expose] def alphaCut (μ : FuzzySubgroup G) (α : unitInterval) (hα : α ≤ μ 1) : Subgroup G where
  carrier := {x : G | α ≤ μ x}
  one_mem' := hα
  mul_mem' hx hy := (le_min hx hy).trans (μ.min_le_mul _ _)
  inv_mem' hx := hx.trans (μ.le_inv _)

/-- Membership characterization for `FuzzySubgroup.alphaCut`. -/
@[simp, grind =] lemma mem_alphaCut {μ : FuzzySubgroup G} {α : unitInterval} {hα : α ≤ μ 1}
    {x : G} : x ∈ μ.alphaCut α hα ↔ α ≤ μ x := Iff.rfl

/-- Two-valued fuzzy subgroup attached to an ordinary subgroup `H ≤ G` and grades `b ≤ a`. -/
@[expose] noncomputable def ofSubgroup (H : Subgroup G) (a b : unitInterval) (hab : b ≤ a) :
    FuzzySubgroup G where
  memGrade x := by classical exact if x ∈ H then a else b
  min_le_mul' x y := by
    classical
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · simp [hx, hy, H.mul_mem hx hy]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : x * y ∈ H
      · simp [hxy, hab]
      · simp [hxy]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : x * y ∈ H
      · simp [hxy, hab]
      · simp [hxy]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : x * y ∈ H
      · simp [hxy, hab]
      · simp [hxy]
  le_inv' x := by
    classical
    by_cases hx : x ∈ H
    · simp [hx, H.inv_mem hx]
    · have hx' : x⁻¹ ∉ H := fun h ↦ hx (inv_inv x ▸ H.inv_mem h)
      simp [hx, hx']

/-- Evaluation of `FuzzySubgroup.ofSubgroup` at `x ∈ H`. -/
@[simp] lemma ofSubgroup_apply_of_mem {H : Subgroup G} {a b : unitInterval} (hab : b ≤ a)
    {x : G} (hx : x ∈ H) : ofSubgroup H a b hab x = a := by
  classical simp [ofSubgroup, hx]

/-- Evaluation of `FuzzySubgroup.ofSubgroup` at `x ∉ H`. -/
@[simp] lemma ofSubgroup_apply_of_notMem {H : Subgroup G} {a b : unitInterval} (hab : b ≤ a)
    {x : G} (hx : x ∉ H) : ofSubgroup H a b hab x = b := by
  classical simp [ofSubgroup, hx]

end FuzzySubgroup

section NormalFuzzySubgroupProp

variable {G : Type*} [Group G]

/-- A fuzzy subset `μ : G → unitInterval` is a normal fuzzy subgroup of `G` if it is a fuzzy
subgroup satisfying `μ (x * y) = μ (y * x)` for all `x, y : G`. -/
@[expose] def IsNormalFuzzySubgroup (μ : G → unitInterval) : Prop :=
  IsFuzzySubgroup μ ∧ ∀ x y : G, μ (x * y) = μ (y * x)

/-- Definitional unfolding of `IsNormalFuzzySubgroup`. -/
@[grind =] lemma isNormalFuzzySubgroup_iff {μ : G → unitInterval} :
    IsNormalFuzzySubgroup μ ↔ IsFuzzySubgroup μ ∧ ∀ x y : G, μ (x * y) = μ (y * x) :=
  Iff.rfl

/-- Every normal fuzzy subgroup is conjugation-invariant: `μ (y⁻¹ * x * y) = μ x`. -/
theorem IsNormalFuzzySubgroup.conj_eq {μ : G → unitInterval} (hμ : IsNormalFuzzySubgroup μ)
    (x y : G) : μ (y⁻¹ * x * y) = μ x := by
  rw [hμ.2 (y⁻¹ * x) y, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Right-conjugation invariance of a normal fuzzy subgroup: `μ (y * x * y⁻¹) = μ x`. -/
theorem IsNormalFuzzySubgroup.conj_eq' {μ : G → unitInterval} (hμ : IsNormalFuzzySubgroup μ)
    (x y : G) : μ (y * x * y⁻¹) = μ x := by
  simpa using hμ.conj_eq x y⁻¹

/-- A fuzzy subgroup `μ` is normal iff it is conjugation-invariant:
`∀ x y, μ (y⁻¹ * x * y) = μ x`. -/
theorem isNormalFuzzySubgroup_iff_conj {μ : G → unitInterval} :
    IsNormalFuzzySubgroup μ ↔ IsFuzzySubgroup μ ∧ ∀ x y : G, μ (y⁻¹ * x * y) = μ x := by
  refine ⟨fun h ↦ ⟨h.1, h.conj_eq⟩, fun ⟨h1, hconj⟩ ↦ ⟨h1, fun x y ↦ ?_⟩⟩
  simpa [mul_assoc] using (hconj (x * y) x).symm

end NormalFuzzySubgroupProp

/-- A bundled normal fuzzy subgroup of `G`. -/
@[ext]
structure NormalFuzzySubgroup (G : Type*) [Group G] extends FuzzySubgroup G where
  /-- Commutativity of membership degrees on products: `memGrade (x * y) = memGrade (y * x)`. -/
  mul_comm' : ∀ x y : G, memGrade (x * y) = memGrade (y * x)

namespace NormalFuzzySubgroup

variable {G : Type*} [Group G]

/-- Coercion of a `NormalFuzzySubgroup G` to its membership function `G → unitInterval`. -/
instance instCoeFun : CoeFun (NormalFuzzySubgroup G) (fun _ ↦ G → unitInterval) where
  coe μ := μ.memGrade

/-- Pointwise evaluation of a constructed `NormalFuzzySubgroup.mk`. -/
@[simp] lemma coe_mk (μ : FuzzySubgroup G) (hcomm : ∀ x y : G, μ (x * y) = μ (y * x)) (x : G) :
    (NormalFuzzySubgroup.mk μ hcomm : NormalFuzzySubgroup G) x = μ x := rfl

/-- Every bundled `NormalFuzzySubgroup` satisfies `IsNormalFuzzySubgroup`. -/
lemma isNormalFuzzySubgroup (μ : NormalFuzzySubgroup G) : IsNormalFuzzySubgroup μ :=
  ⟨μ.toFuzzySubgroup.isFuzzySubgroup, μ.mul_comm'⟩

/-- Product commutativity of membership grades for `NormalFuzzySubgroup`. -/
lemma mul_comm (μ : NormalFuzzySubgroup G) (x y : G) : μ (x * y) = μ (y * x) :=
  μ.mul_comm' x y

/-- Conjugation invariance `μ (y⁻¹ * x * y) = μ x`. -/
@[simp] lemma conj_eq (μ : NormalFuzzySubgroup G) (x y : G) : μ (y⁻¹ * x * y) = μ x :=
  μ.isNormalFuzzySubgroup.conj_eq x y

/-- Right conjugation invariance `μ (y * x * y⁻¹) = μ x`. -/
@[simp] lemma conj_eq' (μ : NormalFuzzySubgroup G) (x y : G) : μ (y * x * y⁻¹) = μ x :=
  μ.isNormalFuzzySubgroup.conj_eq' x y

/-- Inversion equality `μ x⁻¹ = μ x`. -/
lemma apply_inv (μ : NormalFuzzySubgroup G) (x : G) : μ x⁻¹ = μ x :=
  μ.toFuzzySubgroup.apply_inv x

/-- Multiplication inequality for `NormalFuzzySubgroup`. -/
lemma min_le_mul (μ : NormalFuzzySubgroup G) (x y : G) : min (μ x) (μ y) ≤ μ (x * y) :=
  μ.toFuzzySubgroup.min_le_mul x y

/-- Level-cut subgroup `μ.toFuzzySubgroup.alphaCut α hα` of a normal fuzzy subgroup is normal. -/
theorem alphaCut_normal (μ : NormalFuzzySubgroup G) (α : unitInterval)
    (hα : α ≤ μ.toFuzzySubgroup 1) : (μ.toFuzzySubgroup.alphaCut α hα).Normal where
  conj_mem x hx y := by
    rw [FuzzySubgroup.mem_alphaCut, conj_eq']
    exact hx

/-- Two-valued normal fuzzy subgroup induced by a normal subgroup `N ⊴ G` and grades `b ≤ a`. -/
@[expose] noncomputable def ofNormal (N : Subgroup G) [hN : N.Normal] (a b : unitInterval)
    (hab : b ≤ a) : NormalFuzzySubgroup G where
  toFuzzySubgroup := FuzzySubgroup.ofSubgroup N a b hab
  mul_comm' x y := by
    classical
    by_cases hxy : x * y ∈ N
    · have hyx : y * x ∈ N := by
        simpa [mul_assoc] using hN.conj_mem (x * y) hxy x⁻¹
      simp [FuzzySubgroup.ofSubgroup_apply_of_mem hab hxy,
        FuzzySubgroup.ofSubgroup_apply_of_mem hab hyx]
    · have hyx : y * x ∉ N := fun h ↦ hxy <| by
        simpa [mul_assoc] using hN.conj_mem (y * x) h y⁻¹
      simp [FuzzySubgroup.ofSubgroup_apply_of_notMem hab hxy,
        FuzzySubgroup.ofSubgroup_apply_of_notMem hab hyx]

/-- Evaluation of `NormalFuzzySubgroup.ofNormal` at `x ∈ N`. -/
@[simp] lemma ofNormal_apply_of_mem {N : Subgroup G} [N.Normal] {a b : unitInterval}
    (hab : b ≤ a) {x : G} (hx : x ∈ N) : ofNormal N a b hab x = a :=
  FuzzySubgroup.ofSubgroup_apply_of_mem hab hx

/-- Evaluation of `NormalFuzzySubgroup.ofNormal` at `x ∉ N`. -/
@[simp] lemma ofNormal_apply_of_notMem {N : Subgroup G} [N.Normal] {a b : unitInterval}
    (hab : b ≤ a) {x : G} (hx : x ∉ N) : ofNormal N a b hab x = b :=
  FuzzySubgroup.ofSubgroup_apply_of_notMem hab hx

/-- Three-valued normal fuzzy subgroup taking `1` at `1`, `m` on `N \ {1}`, and `0` off `N`,
giving a canonical non-crisp normal fuzzy subgroup satisfying `μ x = 1 ↔ x = 1` whenever `m < 1`. -/
@[expose] noncomputable def ofNormalWithMid (N : Subgroup G) [hN : N.Normal] (m : unitInterval) :
    NormalFuzzySubgroup G where
  memGrade x := by classical exact if x = 1 then 1 else if x ∈ N then m else 0
  min_le_mul' x y := by
    classical
    by_cases hx1 : x = 1
    · subst hx1; simp
    by_cases hy1 : y = 1
    · subst hy1; simp
    by_cases hxN : x ∈ N
    · by_cases hyN : y ∈ N
      · have hxyN : x * y ∈ N := N.mul_mem hxN hyN
        by_cases hxy1 : x * y = 1
        · simp only [hx1, hy1, hxy1, ↓reduceIte, hxN, hyN]
          exact min_le_left _ _ |>.trans unitInterval.le_one'
        · simp [hx1, hy1, hxN, hyN, hxy1, hxyN]
      · simp [hx1, hy1, hxN, hyN]
    · simp [hx1, hy1, hxN]
  le_inv' x := by
    classical
    by_cases hx1 : x = 1
    · subst hx1; simp
    · have hxi1 : x⁻¹ ≠ 1 := by simp [hx1]
      by_cases hxN : x ∈ N
      · simp [hx1, hxi1, hxN, N.inv_mem hxN]
      · have hxiN : x⁻¹ ∉ N := fun h ↦ hxN (inv_inv x ▸ N.inv_mem h)
        simp [hx1, hxi1, hxN, hxiN]
  mul_comm' x y := by
    classical
    have h1 : x * y = 1 ↔ y * x = 1 := by
      constructor <;> intro h
      · have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
        subst hy; simp
      · have hx : x = y⁻¹ := eq_inv_of_mul_eq_one_right h
        subst hx; simp
    have hmem : x * y ∈ N ↔ y * x ∈ N := by
      constructor <;> intro h
      · simpa [mul_assoc] using hN.conj_mem (x * y) h x⁻¹
      · simpa [mul_assoc] using hN.conj_mem (y * x) h y⁻¹
    by_cases hxy1 : x * y = 1
    · simp [hxy1, h1.mp hxy1]
    · have hyx1 : y * x ≠ 1 := fun h ↦ hxy1 (h1.mpr h)
      by_cases hxyN : x * y ∈ N
      · simp [hxy1, hyx1, hxyN, hmem.mp hxyN]
      · have hyxN : y * x ∉ N := fun h ↦ hxyN (hmem.mpr h)
        simp [hxy1, hyx1, hxyN, hyxN]

/-- Evaluation of `ofNormalWithMid` at `1`. -/
@[simp] lemma ofNormalWithMid_one (N : Subgroup G) [N.Normal] (m : unitInterval) :
    ofNormalWithMid N m 1 = 1 := by classical simp [ofNormalWithMid]

/-- Evaluation of `ofNormalWithMid` at `x ≠ 1` in `N`. -/
lemma ofNormalWithMid_apply_of_mem (N : Subgroup G) [N.Normal] (m : unitInterval) {x : G}
    (hx1 : x ≠ 1) (hxN : x ∈ N) : ofNormalWithMid N m x = m := by
  classical simp [ofNormalWithMid, hx1, hxN]

/-- Evaluation of `ofNormalWithMid` at `x ∉ N`. -/
lemma ofNormalWithMid_apply_of_notMem (N : Subgroup G) [N.Normal] (m : unitInterval) {x : G}
    (hxN : x ∉ N) : ofNormalWithMid N m x = 0 := by
  classical
  have hx1 : x ≠ 1 := fun h ↦ hxN (h ▸ N.one_mem)
  simp [ofNormalWithMid, hx1, hxN]

/-- Whenever `m < 1`, `ofNormalWithMid N m x = 1` holds if and only if `x = 1`. -/
theorem ofNormalWithMid_eq_one_iff (N : Subgroup G) [N.Normal] {m : unitInterval} (hm : m < 1)
    (x : G) : ofNormalWithMid N m x = 1 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ofNormalWithMid_one N m⟩
  by_contra hx1
  by_cases hxN : x ∈ N
  · rw [ofNormalWithMid_apply_of_mem N m hx1 hxN] at hx
    exact hm.ne hx
  · rw [ofNormalWithMid_apply_of_notMem N m hxN] at hx
    exact zero_ne_one hx

end NormalFuzzySubgroup

section Witnesses

/-- Concrete three-valued normal fuzzy subgroup on the non-abelian group `Equiv.Perm (Fin 3)`
(`S₃`), taking `1` at the identity, `1 / 2` on non-identity even permutations, and `0` on odd
permutations. -/
@[expose] noncomputable def NormalFuzzySubgroup.permFinThreeAlt :
    NormalFuzzySubgroup (Equiv.Perm (Fin 3)) :=
  NormalFuzzySubgroup.ofNormalWithMid (alternatingGroup (Fin 3))
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- On `NormalFuzzySubgroup.permFinThreeAlt`, membership degree `1` occurs uniquely at `1`. -/
theorem NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff (x : Equiv.Perm (Fin 3)) :
    NormalFuzzySubgroup.permFinThreeAlt x = 1 ↔ x = 1 :=
  NormalFuzzySubgroup.ofNormalWithMid_eq_one_iff (alternatingGroup (Fin 3))
    (by change (1 / 2 : ℝ) < 1; norm_num) x

/-- Concrete non-normal fuzzy subgroup on `Equiv.Perm (Fin 3)` induced by the cyclic subgroup
generated by the transposition `(0 1)`. -/
@[expose] noncomputable def FuzzySubgroup.permFinThreeSwap : FuzzySubgroup (Equiv.Perm (Fin 3)) :=
  FuzzySubgroup.ofSubgroup (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 1 0 zero_le_one

/-- Negative witness: `FuzzySubgroup.permFinThreeSwap` is a fuzzy subgroup of `S₃` that fails to
be a normal fuzzy subgroup. -/
theorem FuzzySubgroup.not_isNormalFuzzySubgroup_permFinThreeSwap :
    ¬ IsNormalFuzzySubgroup FuzzySubgroup.permFinThreeSwap := by
  intro ⟨_, hcomm⟩
  let x : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hxy : x * y ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, x, y]
    decide
  have hyx : y * x ∉ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
    intro hmem
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hpow : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    have hmod : Equiv.swap (0 : Fin 3) 1 ^ k = 1 ∨
        Equiv.swap (0 : Fin 3) 1 ^ k = Equiv.swap 0 1 := by
      have hk_eq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      rw [hk_eq, zpow_add, zpow_mul, hpow, one_zpow, one_mul]
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with hrem | hrem
      · left; simp [hrem]
      · right; simp [hrem]
    rcases hmod with h | h <;> rw [h] at hk
    · exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ y * x) hk
    · exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ y * x) hk
  have heq := hcomm x y
  simp only [FuzzySubgroup.permFinThreeSwap,
    FuzzySubgroup.ofSubgroup_apply_of_mem zero_le_one hxy,
    FuzzySubgroup.ofSubgroup_apply_of_notMem zero_le_one hyx] at heq
  exact one_ne_zero heq

end Witnesses

end PaperLib
