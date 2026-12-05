module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Semidiversities, Diversities, Induced Metrics, and Standard Families

Foundational theory of Bryant–Tupper mathematical diversities and semidiversities
(`Metric.Semidiversity`, `Metric.Diversity`), modeled as nonnegative functions `Set X → ℝ`
canonically extended by zero off `Set.Finite` that vanish on subsingletons and satisfy
`δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C)` for finite `A, B, C` with `B` nonempty.

## Main declarations

- `Metric.Semidiversity`, `Metric.Semidiversity.ext`, `Metric.Semidiversity.ofFiniteSetFun`,
  `Metric.Semidiversity.equivFiniteSetFun`, `Metric.Semidiversity.ofMonoInterSubadd`
- `Metric.Diversity`, `Metric.Diversity.ext`, `Metric.Diversity.ofFiniteSetFun`,
  `Metric.Diversity.equivFiniteSetFun`, `Metric.Diversity.ofMonoInterSubadd`
- `Metric.Semidiversity.mono`, `Metric.Diversity.mono`,
  `Metric.Semidiversity.union_le_add_of_inter_nonempty`,
  `Metric.Diversity.union_le_add_of_inter_nonempty`
- `Metric.Semidiversity.inducedDist`, `Metric.Semidiversity.toPseudoMetricSpace`,
  `Metric.Diversity.inducedDist`, `Metric.Diversity.toMetricSpace`
- `Metric.Semidiversity.supFin`, `Metric.Diversity.scalePos`, `Metric.Semidiversity.comap`,
  `Metric.Diversity.comapOfInjective`, `Metric.Semidiversity.IsIsometricEmbedding`,
  `Metric.Diversity.IsIsometricEmbedding`, `Metric.Diversity.HasDistortion`
- `Metric.Semidiversity.IsSymmetric`, `Metric.Diversity.IsSymmetric`,
  `Metric.Diversity.IsDiameterDiversity`, `Metric.diameterDiversity`, `Metric.discreteDiversity`,
  `Metric.cardSubOneDiversity`, `Metric.l1Diversity`, `Metric.l1Diversity_eq_sum_sSup_sub_sInf`,
  `Metric.isDiameterDiversity_diameterDiversity_real`,
  `Metric.not_isDiameterDiversity_cardSubOneDiversity_fin_three`
-/

@[expose] public section

open scoped NNReal

namespace Metric

/-! ### Semidiversities -/

/-- A *semidiversity* on `X` is a nonnegative real-valued function on `Set X`, canonically extended
by zero off `Set.Finite`, vanishing on subsingletons and satisfying
`δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C)` for finite `A, B, C` with `B` nonempty. -/
structure Semidiversity (X : Type*) where
  /-- Underlying subset functional, canonically zero on infinite sets. -/
  toFun : Set X → ℝ
  /-- Nonnegativity on all subsets. -/
  nonneg' : ∀ A : Set X, 0 ≤ toFun A
  /-- Canonical zero-extension off finite sets. -/
  eq_zero_of_infinite' : ∀ A : Set X, ¬ A.Finite → toFun A = 0
  /-- Vanishing on empty and singleton sets (`|A| ≤ 1`). -/
  eq_zero_of_subsingleton' : ∀ A : Set X, A.Subsingleton → toFun A = 0
  /-- Three-set diversity triangle inequality across a nonempty finite overlap set `B`. -/
  union_le_add' : ∀ A B C : Set X, A.Finite → B.Finite → C.Finite → B.Nonempty →
    toFun (A ∪ C) ≤ toFun (A ∪ B) + toFun (B ∪ C)

namespace Semidiversity

variable {X Y Z : Type*}

/-- Coercion of a `Semidiversity X` to `Set X → ℝ`. -/
instance instFunLike : FunLike (Semidiversity X) (Set X) ℝ where
  coe := toFun
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr

@[simp] theorem toFun_eq_coe (δ : Semidiversity X) : δ.toFun = δ := rfl

@[simp] theorem coe_mk (f : Set X → ℝ) (h₁ h₂ h₃ h₄) : (mk f h₁ h₂ h₃ h₄ : Set X → ℝ) = f := rfl

/-- Nonnegativity of `δ A`. -/
theorem apply_nonneg (δ : Semidiversity X) (A : Set X) : 0 ≤ δ A := δ.nonneg' A

/-- Canonical zero-extension on infinite subsets. -/
theorem apply_of_infinite (δ : Semidiversity X) {A : Set X} (hA : ¬ A.Finite) : δ A = 0 :=
  δ.eq_zero_of_infinite' A hA

/-- Subsingleton subsets have semidiversity zero. -/
theorem apply_of_subsingleton (δ : Semidiversity X) {A : Set X} (hA : A.Subsingleton) : δ A = 0 :=
  δ.eq_zero_of_subsingleton' A hA

@[simp, grind =] theorem apply_empty (δ : Semidiversity X) : δ ∅ = 0 :=
  δ.apply_of_subsingleton Set.subsingleton_empty

@[simp, grind =] theorem apply_singleton (δ : Semidiversity X) (x : X) : δ {x} = 0 :=
  δ.apply_of_subsingleton Set.subsingleton_singleton

/-- Two semidiversities are equal if and only if they agree on all finite subsets. -/
@[ext] theorem ext {δ₁ δ₂ : Semidiversity X} (h : ∀ A : Set X, A.Finite → δ₁ A = δ₂ A) : δ₁ = δ₂ :=
  DFunLike.coe_injective <| funext fun A ↦ by
    by_cases hA : A.Finite
    · exact h A hA
    · rw [δ₁.apply_of_infinite hA, δ₂.apply_of_infinite hA]

/-- Three-set diversity triangle inequality on finite sets. -/
theorem union_le_add (δ : Semidiversity X) {A B C : Set X}
    (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) (hBne : B.Nonempty) :
    δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C) := δ.union_le_add' A B C hA hB hC hBne

/-- Symmetry on unordered pairs. -/
theorem pair_comm (δ : Semidiversity X) (x y : X) : δ {x, y} = δ {y, x} := by rw [Set.pair_comm]

/-- Triangle inequality on pairs. -/
theorem pair_triangle (δ : Semidiversity X) (x y z : X) : δ {x, z} ≤ δ {x, y} + δ {y, z} := by
  simpa only [Set.singleton_union] using δ.union_le_add (Set.finite_singleton x)
    (Set.finite_singleton y) (Set.finite_singleton z) (Set.singleton_nonempty y)

/-- Adjoining a point to a finite set does not decrease semidiversity. -/
theorem le_insert (δ : Semidiversity X) {A : Set X} (hA : A.Finite) (x : X) :
    δ A ≤ δ (insert x A) := by
  simpa only [Set.empty_union, Set.singleton_union, apply_singleton, zero_add] using
    δ.union_le_add Set.finite_empty (Set.finite_singleton x) hA (Set.singleton_nonempty x)

private lemma le_union_of_finite (δ : Semidiversity X) {D : Set X} (hD : D.Finite) :
    ∀ {A : Set X}, A.Finite → δ A ≤ δ (A ∪ D) := by
  classical
  obtain ⟨F, rfl⟩ := hD.exists_finset_coe; clear hD
  induction F using Finset.induction_on with
  | empty => intro _ _; simp
  | insert x s _ ih =>
    intro A hA; rw [Finset.coe_insert, Set.union_insert]
    exact (ih hA).trans (δ.le_insert (hA.union s.finite_toSet) x)

/-- Monotonicity on finite subsets: `A ⊆ B` with `B` finite implies `δ A ≤ δ B`. -/
theorem mono (δ : Semidiversity X) {A B : Set X} (hAB : A ⊆ B) (hB : B.Finite) : δ A ≤ δ B := by
  have h := δ.le_union_of_finite (hB.sdiff (t := A)) (hB.subset hAB)
  rwa [Set.union_sdiff_cancel hAB] at h

/-- Intersecting-union subadditivity on finite subsets with nonempty intersection. -/
theorem union_le_add_of_inter_nonempty (δ : Semidiversity X) {A B : Set X}
    (hA : A.Finite) (hB : B.Finite) (hAB : (A ∩ B).Nonempty) : δ (A ∪ B) ≤ δ A + δ B := by
  rcases hAB with ⟨x, hxA, hxB⟩
  have h := δ.union_le_add hA (Set.finite_singleton x) hB (Set.singleton_nonempty x)
  rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hxA),
    Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hxB)] at h

/-- Construct a `Semidiversity X` from monotonicity on finite sets and subadditivity on
intersecting finite unions. -/
def ofMonoInterSubadd (f : Set X → ℝ)
    (h_nonneg : ∀ A : Set X, 0 ≤ f A) (h_inf : ∀ A : Set X, ¬ A.Finite → f A = 0)
    (h_sub : ∀ A : Set X, A.Subsingleton → f A = 0)
    (h_mono : ∀ A B : Set X, A ⊆ B → B.Finite → f A ≤ f B)
    (h_inter : ∀ A B : Set X, A.Finite → B.Finite → (A ∩ B).Nonempty → f (A ∪ B) ≤ f A + f B) :
    Semidiversity X where
  toFun := f
  nonneg' := h_nonneg
  eq_zero_of_infinite' := h_inf
  eq_zero_of_subsingleton' := h_sub
  union_le_add' _ _ _ hA hB hC hBne :=
    (h_mono _ _ (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
      (Set.subset_union_right.trans Set.subset_union_right))
      ((hA.union hB).union (hB.union hC))).trans
      (h_inter _ _ (hA.union hB) (hB.union hC)
        (hBne.mono (Set.subset_inter Set.subset_union_right Set.subset_union_left)))

@[simp, grind =] theorem ofMonoInterSubadd_apply {f : Set X → ℝ} {h₁ h₂ h₃ h₄ h₅} (A : Set X) :
    ofMonoInterSubadd f h₁ h₂ h₃ h₄ h₅ A = f A := rfl

/-- Construct a `Semidiversity X` from a function on `{A : Set X // A.Finite}`. -/
noncomputable def ofFiniteSetFun (f : {A : Set X // A.Finite} → ℝ)
    (h_nonneg : ∀ A : {A : Set X // A.Finite}, 0 ≤ f A)
    (h_subsingleton : ∀ A : {A : Set X // A.Finite}, A.1.Subsingleton → f A = 0)
    (h_union : ∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite),
      B.Nonempty → f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩) :
    Semidiversity X where
  toFun A := @dite _ A.Finite (Classical.propDecidable _) (fun hA ↦ f ⟨A, hA⟩) (fun _ ↦ 0)
  nonneg' A := by classical split_ifs with hA; exacts [h_nonneg ⟨A, hA⟩, le_rfl]
  eq_zero_of_infinite' _ hA := by classical exact dite_eq_right hA
  eq_zero_of_subsingleton' A hA := by
    classical rw [dite_eq_left hA.finite]; exact h_subsingleton ⟨A, hA.finite⟩ hA
  union_le_add' A B C hA hB hC hBne := by
    classical
    rw [dite_eq_left (hA.union hC), dite_eq_left (hA.union hB), dite_eq_left (hB.union hC)]
    exact h_union A B C hA hB hC hBne

@[simp, grind =] theorem ofFiniteSetFun_apply_of_finite (f : {A : Set X // A.Finite} → ℝ)
    (h₁ h₂ h₃) {A : Set X} (hA : A.Finite) : ofFiniteSetFun f h₁ h₂ h₃ A = f ⟨A, hA⟩ := by
  classical exact dite_eq_left hA

/-- Equivalence between `Semidiversity X` and finite-subset functions satisfying the axioms. -/
noncomputable def equivFiniteSetFun :
    Semidiversity X ≃ {f : {A : Set X // A.Finite} → ℝ //
      (∀ A, 0 ≤ f A) ∧ (∀ A, A.1.Subsingleton → f A = 0) ∧
      (∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite), B.Nonempty →
        f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩)} where
  toFun δ := ⟨fun A ↦ δ A.1, ⟨fun A ↦ δ.apply_nonneg A.1, fun _ hA ↦ δ.apply_of_subsingleton hA,
    fun _ _ _ hA hB hC hBne ↦ δ.union_le_add hA hB hC hBne⟩⟩
  invFun f := ofFiniteSetFun f.1 f.2.1 f.2.2.1 f.2.2.2
  left_inv _ := ext fun _ hA ↦ ofFiniteSetFun_apply_of_finite _ _ _ _ hA
  right_inv f := Subtype.ext <| funext fun ⟨_, hA⟩ ↦
    ofFiniteSetFun_apply_of_finite f.1 f.2.1 f.2.2.1 f.2.2.2 hA

@[simp, grind =] theorem equivFiniteSetFun_apply (δ : Semidiversity X)
    (A : {A : Set X // A.Finite}) : (equivFiniteSetFun δ).1 A = δ A.1 := rfl

@[simp, grind =] theorem equivFiniteSetFun_symm_apply_of_finite
    (f : {f : {A : Set X // A.Finite} → ℝ //
      (∀ A, 0 ≤ f A) ∧ (∀ A, A.1.Subsingleton → f A = 0) ∧
      (∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite), B.Nonempty →
        f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩)})
    {A : Set X} (hA : A.Finite) : equivFiniteSetFun.symm f A = f.1 ⟨A, hA⟩ :=
  ofFiniteSetFun_apply_of_finite f.1 f.2.1 f.2.2.1 f.2.2.2 hA

end Semidiversity

/-! ### Diversities -/

/-- A *diversity* on `X` (Bryant–Tupper) is a semidiversity on `X` for which a finite subset `A`
satisfies `δ A = 0 ↔ A.Subsingleton`. -/
structure Diversity (X : Type*) extends Semidiversity X where
  /-- A finite set has diversity zero if and only if its cardinality is at most `1`. -/
  eq_zero_iff_subsingleton' : ∀ A : Set X, A.Finite → (toFun A = 0 ↔ A.Subsingleton)

namespace Diversity

variable {X Y Z : Type*}

/-- Coercion of a `Diversity X` to `Set X → ℝ`, definitionally equal to `δ.toSemidiversity`. -/
instance instFunLike : FunLike (Diversity X) (Set X) ℝ where
  coe δ := δ.toSemidiversity
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toSemidiversity (δ : Diversity X) : (δ.toSemidiversity : Set X → ℝ) = δ := rfl

@[grind =] theorem toSemidiversity_apply (δ : Diversity X) (A : Set X) :
    δ.toSemidiversity A = δ A := rfl

@[simp] theorem coe_mk (s : Semidiversity X) (h) : (mk s h : Set X → ℝ) = s := rfl

/-- Two diversities are equal if and only if they agree on all finite subsets. -/
@[ext] theorem ext {δ₁ δ₂ : Diversity X} (h : ∀ A : Set X, A.Finite → δ₁ A = δ₂ A) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; congr; exact Semidiversity.ext h

/-- Every subset has nonnegative diversity. -/
theorem apply_nonneg (δ : Diversity X) (A : Set X) : 0 ≤ δ A := δ.toSemidiversity.apply_nonneg A

/-- Infinite subsets have diversity zero by canonical zero-extension. -/
theorem apply_of_infinite (δ : Diversity X) {A : Set X} (hA : ¬ A.Finite) : δ A = 0 :=
  δ.toSemidiversity.apply_of_infinite hA

/-- Subsingleton subsets have diversity zero. -/
theorem apply_of_subsingleton (δ : Diversity X) {A : Set X} (hA : A.Subsingleton) : δ A = 0 :=
  δ.toSemidiversity.apply_of_subsingleton hA

@[simp, grind =] theorem apply_empty (δ : Diversity X) : δ ∅ = 0 := δ.toSemidiversity.apply_empty

@[simp, grind =] theorem apply_singleton (δ : Diversity X) (x : X) : δ {x} = 0 :=
  δ.toSemidiversity.apply_singleton x

/-- Three-set diversity triangle inequality on finite sets with `B` nonempty. -/
theorem union_le_add (δ : Diversity X) {A B C : Set X}
    (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) (hBne : B.Nonempty) :
    δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C) := δ.toSemidiversity.union_le_add hA hB hC hBne

/-- A finite subset has diversity zero if and only if it is a subsingleton. -/
theorem apply_eq_zero_iff_subsingleton (δ : Diversity X) {A : Set X} (hA : A.Finite) :
    δ A = 0 ↔ A.Subsingleton := δ.eq_zero_iff_subsingleton' A hA

/-- A finite subset has diversity zero if and only if `A.ncard ≤ 1`. -/
theorem apply_eq_zero_iff_ncard_le_one (δ : Diversity X) {A : Set X} (hA : A.Finite) :
    δ A = 0 ↔ A.ncard ≤ 1 := (δ.apply_eq_zero_iff_subsingleton hA).trans (Set.ncard_le_one hA).symm

/-- A finite subset has strictly positive diversity if and only if `1 < A.ncard`. -/
theorem apply_pos_iff_one_lt_ncard (δ : Diversity X) {A : Set X} (hA : A.Finite) :
    0 < δ A ↔ 1 < A.ncard := by
  rw [lt_iff_le_and_ne, and_iff_right (δ.apply_nonneg A), ne_comm, ← not_iff_not, not_not, not_lt]
  exact δ.apply_eq_zero_iff_ncard_le_one hA

@[simp, grind =] theorem pair_eq_zero_iff (δ : Diversity X) {x y : X} : δ {x, y} = 0 ↔ x = y := by
  rw [δ.apply_eq_zero_iff_subsingleton ((Set.finite_singleton y).insert x)]
  refine ⟨fun h ↦ h (Set.mem_insert x _) (Set.mem_insert_of_mem x rfl), ?_⟩
  rintro rfl; rw [Set.pair_eq_singleton]; exact Set.subsingleton_singleton

/-- Distinct points have strictly positive pair diversity. -/
theorem pair_pos_of_ne (δ : Diversity X) {x y : X} (hxy : x ≠ y) : 0 < δ {x, y} :=
  lt_of_le_of_ne (δ.apply_nonneg _) (Ne.symm ((δ.pair_eq_zero_iff).not.mpr hxy))

/-- Symmetry on unordered pairs. -/
theorem pair_comm (δ : Diversity X) (x y : X) : δ {x, y} = δ {y, x} :=
  δ.toSemidiversity.pair_comm x y

/-- Triangle inequality on pairs. -/
theorem pair_triangle (δ : Diversity X) (x y z : X) : δ {x, z} ≤ δ {x, y} + δ {y, z} :=
  δ.toSemidiversity.pair_triangle x y z

/-- Adjoining a point to a finite set does not decrease diversity. -/
theorem le_insert (δ : Diversity X) {A : Set X} (hA : A.Finite) (x : X) : δ A ≤ δ (insert x A) :=
  δ.toSemidiversity.le_insert hA x

/-- Monotonicity on finite subsets: `A ⊆ B` with `B` finite implies `δ A ≤ δ B`. -/
theorem mono (δ : Diversity X) {A B : Set X} (hAB : A ⊆ B) (hB : B.Finite) : δ A ≤ δ B :=
  δ.toSemidiversity.mono hAB hB

/-- Intersecting-union subadditivity on finite subsets with nonempty intersection. -/
theorem union_le_add_of_inter_nonempty (δ : Diversity X) {A B : Set X}
    (hA : A.Finite) (hB : B.Finite) (hAB : (A ∩ B).Nonempty) : δ (A ∪ B) ≤ δ A + δ B :=
  δ.toSemidiversity.union_le_add_of_inter_nonempty hA hB hAB

/-- Construct a `Diversity X` from monotonicity on finite sets and subadditivity on intersecting
finite unions. -/
def ofMonoInterSubadd (f : Set X → ℝ)
    (h_nonneg : ∀ A : Set X, 0 ≤ f A) (h_inf : ∀ A : Set X, ¬ A.Finite → f A = 0)
    (h_zero : ∀ A : Set X, A.Finite → (f A = 0 ↔ A.Subsingleton))
    (h_mono : ∀ A B : Set X, A ⊆ B → B.Finite → f A ≤ f B)
    (h_inter : ∀ A B : Set X, A.Finite → B.Finite → (A ∩ B).Nonempty → f (A ∪ B) ≤ f A + f B) :
    Diversity X where
  toSemidiversity := Semidiversity.ofMonoInterSubadd f h_nonneg h_inf
    (fun A hA ↦ (h_zero A hA.finite).mpr hA) h_mono h_inter
  eq_zero_iff_subsingleton' := h_zero

@[simp, grind =] theorem ofMonoInterSubadd_apply {f : Set X → ℝ} {h₁ h₂ h₃ h₄ h₅} (A : Set X) :
    ofMonoInterSubadd f h₁ h₂ h₃ h₄ h₅ A = f A := rfl

/-- Construct a `Diversity X` from a function on `{A : Set X // A.Finite}`. -/
noncomputable def ofFiniteSetFun (f : {A : Set X // A.Finite} → ℝ)
    (h_nonneg : ∀ A : {A : Set X // A.Finite}, 0 ≤ f A)
    (h_zero : ∀ A : {A : Set X // A.Finite}, f A = 0 ↔ A.1.Subsingleton)
    (h_union : ∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite),
      B.Nonempty → f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩) :
    Diversity X where
  toSemidiversity := Semidiversity.ofFiniteSetFun f h_nonneg (fun A hA ↦ (h_zero A).mpr hA) h_union
  eq_zero_iff_subsingleton' A hA := by
    rw [Semidiversity.toFun_eq_coe, Semidiversity.ofFiniteSetFun_apply_of_finite _ _ _ _ hA]
    exact h_zero ⟨A, hA⟩

@[simp, grind =] theorem ofFiniteSetFun_apply_of_finite (f : {A : Set X // A.Finite} → ℝ)
    (h₁ h₂ h₃) {A : Set X} (hA : A.Finite) : ofFiniteSetFun f h₁ h₂ h₃ A = f ⟨A, hA⟩ :=
  Semidiversity.ofFiniteSetFun_apply_of_finite f h₁ (fun A h ↦ (h₂ A).mpr h) h₃ hA

/-- Equivalence between `Diversity X` and finite-subset functions satisfying the axioms. -/
noncomputable def equivFiniteSetFun :
    Diversity X ≃ {f : {A : Set X // A.Finite} → ℝ //
      (∀ A, 0 ≤ f A) ∧ (∀ A, f A = 0 ↔ A.1.Subsingleton) ∧
      (∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite), B.Nonempty →
        f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩)} where
  toFun δ := ⟨fun A ↦ δ A.1, ⟨fun A ↦ δ.apply_nonneg A.1,
    fun A ↦ δ.apply_eq_zero_iff_subsingleton A.2,
    fun _ _ _ hA hB hC hBne ↦ δ.union_le_add hA hB hC hBne⟩⟩
  invFun f := ofFiniteSetFun f.1 f.2.1 f.2.2.1 f.2.2.2
  left_inv _ := ext fun _ hA ↦ ofFiniteSetFun_apply_of_finite _ _ _ _ hA
  right_inv f := Subtype.ext <| funext fun ⟨_, hA⟩ ↦
    ofFiniteSetFun_apply_of_finite f.1 f.2.1 f.2.2.1 f.2.2.2 hA

@[simp, grind =] theorem equivFiniteSetFun_apply (δ : Diversity X)
    (A : {A : Set X // A.Finite}) : (equivFiniteSetFun δ).1 A = δ A.1 := rfl

@[simp, grind =] theorem equivFiniteSetFun_symm_apply_of_finite
    (f : {f : {A : Set X // A.Finite} → ℝ //
      (∀ A, 0 ≤ f A) ∧ (∀ A, f A = 0 ↔ A.1.Subsingleton) ∧
      (∀ (A B C : Set X) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite), B.Nonempty →
        f ⟨A ∪ C, hA.union hC⟩ ≤ f ⟨A ∪ B, hA.union hB⟩ + f ⟨B ∪ C, hB.union hC⟩)})
    {A : Set X} (hA : A.Finite) : equivFiniteSetFun.symm f A = f.1 ⟨A, hA⟩ :=
  ofFiniteSetFun_apply_of_finite f.1 f.2.1 f.2.2.1 f.2.2.2 hA

end Diversity

/-! ### Induced Pseudometrics and Induced Metrics -/

section InducedMetric

variable {X : Type*}

namespace Semidiversity

/-- The pseudometric distance `d_δ(x, y) = δ {x, y}` induced by a semidiversity `δ`. -/
def inducedDist (δ : Semidiversity X) (x y : X) : ℝ := δ {x, y}

theorem inducedDist_def (δ : Semidiversity X) (x y : X) : δ.inducedDist x y = δ {x, y} := rfl

@[grind =] theorem inducedDist_apply (δ : Semidiversity X) (x y : X) :
    δ.inducedDist x y = δ {x, y} := rfl

@[simp, grind =] theorem inducedDist_self (δ : Semidiversity X) (x : X) : δ.inducedDist x x = 0 :=
  by simp [inducedDist_def]

theorem inducedDist_comm (δ : Semidiversity X) (x y : X) :
    δ.inducedDist x y = δ.inducedDist y x := δ.pair_comm x y

theorem inducedDist_nonneg (δ : Semidiversity X) (x y : X) : 0 ≤ δ.inducedDist x y :=
  δ.apply_nonneg {x, y}

theorem inducedDist_triangle (δ : Semidiversity X) (x y z : X) :
    δ.inducedDist x z ≤ δ.inducedDist x y + δ.inducedDist y z := δ.pair_triangle x y z

/-- Any pair of points in a finite set `A` has induced distance bounded by `δ A`. -/
theorem inducedDist_le_of_mem (δ : Semidiversity X) {A : Set X} (hA : A.Finite)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : δ.inducedDist x y ≤ δ A :=
  δ.mono (Set.pair_subset hx hy) hA

/-- The `PseudoMetricSpace X` structure induced by `δ` (scoped `abbrev`, not a global instance). -/
noncomputable abbrev toPseudoMetricSpace (δ : Semidiversity X) : PseudoMetricSpace X where
  dist := δ.inducedDist
  dist_self := δ.inducedDist_self
  dist_comm := δ.inducedDist_comm
  dist_triangle := δ.inducedDist_triangle

end Semidiversity

namespace Diversity

/-- The metric distance `d_δ(x, y) = δ {x, y}` induced by a diversity `δ`. -/
def inducedDist (δ : Diversity X) (x y : X) : ℝ := δ {x, y}

theorem inducedDist_def (δ : Diversity X) (x y : X) : δ.inducedDist x y = δ {x, y} := rfl

@[grind =] theorem inducedDist_apply (δ : Diversity X) (x y : X) :
    δ.inducedDist x y = δ {x, y} := rfl

@[simp, grind =] theorem toSemidiversity_inducedDist (δ : Diversity X) (x y : X) :
    δ.toSemidiversity.inducedDist x y = δ.inducedDist x y := rfl

@[simp, grind =] theorem inducedDist_self (δ : Diversity X) (x : X) : δ.inducedDist x x = 0 := by
  simp [inducedDist_def]

theorem inducedDist_comm (δ : Diversity X) (x y : X) : δ.inducedDist x y = δ.inducedDist y x :=
  δ.pair_comm x y

theorem inducedDist_nonneg (δ : Diversity X) (x y : X) : 0 ≤ δ.inducedDist x y :=
  δ.apply_nonneg {x, y}

theorem inducedDist_triangle (δ : Diversity X) (x y z : X) :
    δ.inducedDist x z ≤ δ.inducedDist x y + δ.inducedDist y z := δ.pair_triangle x y z

@[simp, grind =] theorem inducedDist_eq_zero_iff (δ : Diversity X) {x y : X} :
    δ.inducedDist x y = 0 ↔ x = y := δ.pair_eq_zero_iff

theorem inducedDist_pos_of_ne (δ : Diversity X) {x y : X} (hxy : x ≠ y) : 0 < δ.inducedDist x y :=
  δ.pair_pos_of_ne hxy

/-- Any pair of points in a finite set `A` has induced distance bounded by `δ A`. -/
theorem inducedDist_le_of_mem (δ : Diversity X) {A : Set X} (hA : A.Finite)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : δ.inducedDist x y ≤ δ A :=
  δ.toSemidiversity.inducedDist_le_of_mem hA hx hy

/-- The `MetricSpace X` structure induced by `δ` (scoped `abbrev`, not a global instance). -/
noncomputable abbrev toMetricSpace (δ : Diversity X) : MetricSpace X where
  toPseudoMetricSpace := δ.toSemidiversity.toPseudoMetricSpace
  eq_of_dist_eq_zero h := (δ.inducedDist_eq_zero_iff).mp h

end Diversity

end InducedMetric

/-! ### Conic and Lattice Operations -/

section Operations

variable {X : Type*}

namespace Semidiversity

/-- The identically zero semidiversity on `X`. -/
instance instZero : Zero (Semidiversity X) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

@[simp, grind =] theorem zero_apply (A : Set X) : (0 : Semidiversity X) A = 0 := rfl

/-- Pointwise addition of semidiversities on `X`. -/
instance instAdd : Add (Semidiversity X) where
  add δ₁ δ₂ :=
    ⟨fun A ↦ δ₁ A + δ₂ A, fun A ↦ add_nonneg (δ₁.apply_nonneg A) (δ₂.apply_nonneg A),
      fun _ hA ↦ by rw [δ₁.apply_of_infinite hA, δ₂.apply_of_infinite hA, add_zero],
      fun _ hA ↦ by rw [δ₁.apply_of_subsingleton hA, δ₂.apply_of_subsingleton hA, add_zero],
      fun _ _ _ hA hB hC hBne ↦ by
        linarith [δ₁.union_le_add hA hB hC hBne, δ₂.union_le_add hA hB hC hBne]⟩

@[simp, grind =] theorem add_apply (δ₁ δ₂ : Semidiversity X) (A : Set X) :
    (δ₁ + δ₂) A = δ₁ A + δ₂ A := rfl

/-- Pointwise scaling of a semidiversity by `c : ℝ≥0`. -/
instance instSMulNNReal : SMul ℝ≥0 (Semidiversity X) where
  smul c δ :=
    ⟨fun A ↦ (c : ℝ) * δ A, fun A ↦ mul_nonneg c.coe_nonneg (δ.apply_nonneg A),
      fun _ hA ↦ by rw [δ.apply_of_infinite hA, mul_zero],
      fun _ hA ↦ by rw [δ.apply_of_subsingleton hA, mul_zero],
      fun _ _ _ hA hB hC hBne ↦
        (mul_le_mul_of_nonneg_left (δ.union_le_add hA hB hC hBne) c.coe_nonneg).trans_eq
          (mul_add _ _ _)⟩

@[simp, grind =] theorem smul_apply (c : ℝ≥0) (δ : Semidiversity X) (A : Set X) :
    (c • δ) A = (c : ℝ) * δ A := rfl

/-- Additive commutative monoid structure on `Semidiversity X`. -/
instance instAddCommMonoid : AddCommMonoid (Semidiversity X) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  nsmul n δ := (n : ℝ≥0) • δ
  nsmul_zero δ := ext fun A _ ↦ by change (((0 : ℕ) : ℝ≥0) : ℝ) * δ A = 0; simp
  nsmul_succ n δ := ext fun A _ ↦ by
    change (((n + 1 : ℕ) : ℝ≥0) : ℝ) * δ A = (((n : ℕ) : ℝ≥0) : ℝ) * δ A + δ A; push_cast; ring

@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Semidiversity X)
    (A : Set X) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A :=
  map_sum (AddMonoidHom.mk' (fun δ : Semidiversity X ↦ δ A) fun _ _ ↦ rfl) f s

/-- Pointwise binary supremum (`⊔`) of semidiversities on `X`. -/
instance instMax : Max (Semidiversity X) where
  max δ₁ δ₂ :=
    ⟨fun A ↦ max (δ₁ A) (δ₂ A), fun A ↦ le_max_of_le_left (δ₁.apply_nonneg A),
      fun _ hA ↦ by rw [δ₁.apply_of_infinite hA, δ₂.apply_of_infinite hA, max_self],
      fun _ hA ↦ by rw [δ₁.apply_of_subsingleton hA, δ₂.apply_of_subsingleton hA, max_self],
      fun _ _ _ hA hB hC hBne ↦ max_le
        ((δ₁.union_le_add hA hB hC hBne).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((δ₂.union_le_add hA hB hC hBne).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩

@[simp, grind =] theorem sup_apply (δ₁ δ₂ : Semidiversity X) (A : Set X) :
    (δ₁ ⊔ δ₂) A = max (δ₁ A) (δ₂ A) := rfl

/-- Pointwise supremum of a nonempty finite family `Fin m → Semidiversity X` (`0 < m`). -/
def supFin {m : ℕ} (hm : 0 < m) (f : Fin m → Semidiversity X) : Semidiversity X where
  toFun A := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ f i A
  nonneg' A := le_trans ((f ⟨0, hm⟩).apply_nonneg A)
    (Finset.le_sup' (fun i ↦ f i A) (Finset.mem_univ ⟨0, hm⟩))
  eq_zero_of_infinite' A hA := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by rw [(f i).apply_of_infinite hA])
    (le_trans ((f ⟨0, hm⟩).apply_nonneg A)
      (Finset.le_sup' (fun i ↦ f i A) (Finset.mem_univ ⟨0, hm⟩)))
  eq_zero_of_subsingleton' A hA := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by rw [(f i).apply_of_subsingleton hA])
    (le_trans ((f ⟨0, hm⟩).apply_nonneg A)
      (Finset.le_sup' (fun i ↦ f i A) (Finset.mem_univ ⟨0, hm⟩)))
  union_le_add' A B C hA hB hC hBne :=
    Finset.sup'_le _ _ fun i _ ↦ ((f i).union_le_add hA hB hC hBne).trans
      (add_le_add (Finset.le_sup' (fun j ↦ f j (A ∪ B)) (Finset.mem_univ i))
        (Finset.le_sup' (fun j ↦ f j (B ∪ C)) (Finset.mem_univ i)))

theorem supFin_def {m : ℕ} (hm : 0 < m) (f : Fin m → Semidiversity X) (A : Set X) :
    supFin hm f A = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ f i A) := rfl

@[simp, grind =] theorem supFin_apply {m : ℕ} (hm : 0 < m) (f : Fin m → Semidiversity X)
    (A : Set X) : supFin hm f A = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ f i A) :=
  rfl

theorem le_supFin_apply {m : ℕ} (hm : 0 < m) (f : Fin m → Semidiversity X) (i : Fin m) (A : Set X) :
    f i A ≤ supFin hm f A := Finset.le_sup' (fun j ↦ f j A) (Finset.mem_univ i)

theorem supFin_apply_le_iff {m : ℕ} (hm : 0 < m) (f : Fin m → Semidiversity X) (A : Set X)
    {c : ℝ} : supFin hm f A ≤ c ↔ ∀ i : Fin m, f i A ≤ c := by
  refine ⟨fun h i ↦ (le_supFin_apply hm f i A).trans h, fun h ↦ ?_⟩
  rw [supFin_def]; exact Finset.sup'_le ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ f i A) fun i _ ↦ h i

end Semidiversity

namespace Diversity

/-- Pointwise addition of diversities on `X`. -/
instance instAdd : Add (Diversity X) where
  add δ₁ δ₂ :=
    ⟨δ₁.toSemidiversity + δ₂.toSemidiversity, fun A hA ↦ by
      simp only [Semidiversity.toFun_eq_coe, Semidiversity.add_apply, coe_toSemidiversity]
      refine ⟨fun h ↦ (δ₁.apply_eq_zero_iff_subsingleton hA).mp
        (by linarith [δ₁.apply_nonneg A, δ₂.apply_nonneg A]), fun hsub ↦ ?_⟩
      rw [δ₁.apply_of_subsingleton hsub, δ₂.apply_of_subsingleton hsub, add_zero]⟩

@[simp, grind =] theorem add_apply (δ₁ δ₂ : Diversity X) (A : Set X) :
    (δ₁ + δ₂) A = δ₁ A + δ₂ A := rfl

@[simp] theorem toSemidiversity_add (δ₁ δ₂ : Diversity X) :
    (δ₁ + δ₂).toSemidiversity = δ₁.toSemidiversity + δ₂.toSemidiversity := rfl

/-- Pointwise binary supremum (`⊔`) of diversities on `X`. -/
instance instMax : Max (Diversity X) where
  max δ₁ δ₂ :=
    ⟨δ₁.toSemidiversity ⊔ δ₂.toSemidiversity, fun A hA ↦ by
      simp only [Semidiversity.toFun_eq_coe, Semidiversity.sup_apply, coe_toSemidiversity]
      refine ⟨fun h ↦ (δ₁.apply_eq_zero_iff_subsingleton hA).mp
        (le_antisymm ((le_max_left _ _).trans h.le) (δ₁.apply_nonneg A)), fun hsub ↦ ?_⟩
      rw [δ₁.apply_of_subsingleton hsub, δ₂.apply_of_subsingleton hsub, max_self]⟩

@[simp, grind =] theorem sup_apply (δ₁ δ₂ : Diversity X) (A : Set X) :
    (δ₁ ⊔ δ₂) A = max (δ₁ A) (δ₂ A) := rfl

@[simp] theorem toSemidiversity_sup (δ₁ δ₂ : Diversity X) :
    (δ₁ ⊔ δ₂).toSemidiversity = δ₁.toSemidiversity ⊔ δ₂.toSemidiversity := rfl

/-- Rescaling a diversity `δ` by a strictly positive scalar `c > 0`. -/
def scalePos (δ : Diversity X) (c : ℝ) (hc : 0 < c) : Diversity X where
  toSemidiversity := NNReal.mk c hc.le • δ.toSemidiversity
  eq_zero_iff_subsingleton' A hA := by
    change c * δ A = 0 ↔ A.Subsingleton
    rw [mul_eq_zero, or_iff_right hc.ne']; exact δ.apply_eq_zero_iff_subsingleton hA

theorem scalePos_def (δ : Diversity X) (c : ℝ) (hc : 0 < c) :
    (δ.scalePos c hc).toSemidiversity = NNReal.mk c hc.le • δ.toSemidiversity := rfl

@[simp, grind =] theorem scalePos_apply (δ : Diversity X) (c : ℝ) (hc : 0 < c) (A : Set X) :
    δ.scalePos c hc A = c * δ A := rfl

end Diversity

end Operations

/-! ### Pullbacks, Isometric Embeddings, and Distortion -/

section Embeddings

variable {X Y Z : Type*}

namespace Semidiversity

/-- Pullback of `δ` on `X` along `φ : Y → X`, guarded by `A.Finite`. -/
noncomputable def comap (φ : Y → X) (δ : Semidiversity X) : Semidiversity Y where
  toFun A := @ite _ A.Finite (Classical.propDecidable _) (δ (φ '' A)) 0
  nonneg' _ := by classical split_ifs; exacts [δ.apply_nonneg _, le_rfl]
  eq_zero_of_infinite' _ hA := by classical exact ite_eq_right hA
  eq_zero_of_subsingleton' _ hA := by
    classical rw [ite_eq_left hA.finite]; exact δ.apply_of_subsingleton (hA.image φ)
  union_le_add' _ _ _ hA hB hC hBne := by
    classical
    rw [ite_eq_left (hA.union hC), ite_eq_left (hA.union hB), ite_eq_left (hB.union hC),
      Set.image_union, Set.image_union, Set.image_union]
    exact δ.union_le_add (hA.image φ) (hB.image φ) (hC.image φ) (hBne.image φ)

theorem comap_def (φ : Y → X) (δ : Semidiversity X) (A : Set Y) :
    δ.comap φ A = @ite _ A.Finite (Classical.propDecidable _) (δ (φ '' A)) 0 := rfl

@[simp, grind =] theorem comap_apply_of_finite (φ : Y → X) (δ : Semidiversity X) {A : Set Y}
    (hA : A.Finite) : δ.comap φ A = δ (φ '' A) := by classical exact ite_eq_left hA

theorem comap_apply_of_infinite (φ : Y → X) (δ : Semidiversity X) {A : Set Y} (hA : ¬ A.Finite) :
    δ.comap φ A = 0 := (δ.comap φ).apply_of_infinite hA

@[simp] theorem comap_id (δ : Semidiversity X) : δ.comap id = δ := by ext A hA; simp [hA]

theorem comap_comp (ψ : Z → Y) (φ : Y → X) (δ : Semidiversity X) :
    δ.comap (φ ∘ ψ) = (δ.comap φ).comap ψ := by
  ext A hA; rw [comap_apply_of_finite _ _ hA, comap_apply_of_finite _ _ hA,
    comap_apply_of_finite _ _ (hA.image ψ), Set.image_comp]

/-- `φ : X → Y` is an *isometric embedding* of semidiversity `δ₁` into `δ₂` if
`δ₁ A = δ₂ (φ '' A)` for all finite `A ⊆ X`. -/
def IsIsometricEmbedding (φ : X → Y) (δ₁ : Semidiversity X) (δ₂ : Semidiversity Y) : Prop :=
  ∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A)

theorem isIsometricEmbedding_def (φ : X → Y) (δ₁ : Semidiversity X) (δ₂ : Semidiversity Y) :
    IsIsometricEmbedding φ δ₁ δ₂ = (∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A)) := rfl

@[simp, grind =] theorem isIsometricEmbedding_iff {φ : X → Y} {δ₁ : Semidiversity X}
    {δ₂ : Semidiversity Y} :
    IsIsometricEmbedding φ δ₁ δ₂ ↔ ∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A) := Iff.rfl

/-- `φ` isometrically embeds `δ₁` into `δ₂` if and only if `δ₁ = δ₂.comap φ`. -/
theorem isIsometricEmbedding_iff_eq_comap {φ : X → Y} {δ₁ : Semidiversity X}
    {δ₂ : Semidiversity Y} : IsIsometricEmbedding φ δ₁ δ₂ ↔ δ₁ = δ₂.comap φ := by
  rw [Semidiversity.ext_iff]
  exact forall_congr' fun A ↦ imp_congr_right fun hA ↦ by rw [comap_apply_of_finite _ _ hA]

theorem IsIsometricEmbedding.id (δ : Semidiversity X) : IsIsometricEmbedding id δ δ := by
  intro A _; simp

theorem IsIsometricEmbedding.comp {φ : X → Y} {ψ : Y → Z} {δ₁ : Semidiversity X}
    {δ₂ : Semidiversity Y} {δ₃ : Semidiversity Z} (hψ : IsIsometricEmbedding ψ δ₂ δ₃)
    (hφ : IsIsometricEmbedding φ δ₁ δ₂) : IsIsometricEmbedding (ψ ∘ φ) δ₁ δ₃ := by
  intro A hA; rw [hφ A hA, hψ (φ '' A) (hA.image φ), ← Set.image_comp]

end Semidiversity

namespace Diversity

/-- Pullback of a diversity `δ` on `X` along an injective map `φ : Y → X`. -/
noncomputable def comapOfInjective {φ : Y → X} (hφ : Function.Injective φ) (δ : Diversity X) :
    Diversity Y where
  toSemidiversity := δ.toSemidiversity.comap φ
  eq_zero_iff_subsingleton' A hA := by
    rw [Semidiversity.toFun_eq_coe, Semidiversity.comap_apply_of_finite _ _ hA,
      coe_toSemidiversity, δ.apply_eq_zero_iff_subsingleton (hA.image φ)]
    exact ⟨fun h x hx y hy ↦ hφ (h (Set.mem_image_of_mem φ hx) (Set.mem_image_of_mem φ hy)),
      fun h ↦ h.image φ⟩

@[simp] theorem toSemidiversity_comapOfInjective {φ : Y → X} (hφ : Function.Injective φ)
    (δ : Diversity X) : (δ.comapOfInjective hφ).toSemidiversity = δ.toSemidiversity.comap φ := rfl

@[simp, grind =] theorem comapOfInjective_apply_of_finite {φ : Y → X} (hφ : Function.Injective φ)
    (δ : Diversity X) {A : Set Y} (hA : A.Finite) : δ.comapOfInjective hφ A = δ (φ '' A) :=
  Semidiversity.comap_apply_of_finite φ δ.toSemidiversity hA

/-- `φ : X → Y` is an *isometric embedding* of diversity `δ₁` into `δ₂` if `δ₁ A = δ₂ (φ '' A)`
for all finite `A ⊆ X`. -/
def IsIsometricEmbedding (φ : X → Y) (δ₁ : Diversity X) (δ₂ : Diversity Y) : Prop :=
  ∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A)

theorem isIsometricEmbedding_def (φ : X → Y) (δ₁ : Diversity X) (δ₂ : Diversity Y) :
    IsIsometricEmbedding φ δ₁ δ₂ = (∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A)) := rfl

@[simp, grind =] theorem isIsometricEmbedding_iff {φ : X → Y} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} :
    IsIsometricEmbedding φ δ₁ δ₂ ↔ ∀ A : Set X, A.Finite → δ₁ A = δ₂ (φ '' A) := Iff.rfl

theorem isIsometricEmbedding_iff_toSemidiversity {φ : X → Y} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} : IsIsometricEmbedding φ δ₁ δ₂ ↔
      Semidiversity.IsIsometricEmbedding φ δ₁.toSemidiversity δ₂.toSemidiversity := Iff.rfl

/-- Every isometric embedding between diversities is injective. -/
theorem IsIsometricEmbedding.injective {φ : X → Y} {δ₁ : Diversity X} {δ₂ : Diversity Y}
    (h : IsIsometricEmbedding φ δ₁ δ₂) : Function.Injective φ := by
  intro x y hxy
  have hpair := h {x, y} ((Set.finite_singleton y).insert x)
  rw [Set.image_pair, hxy, Set.pair_eq_singleton, δ₂.apply_singleton] at hpair
  exact (δ₁.pair_eq_zero_iff).mp hpair

/-- Every isometric embedding between diversities preserves induced pairwise distances. -/
theorem IsIsometricEmbedding.inducedDist_eq {φ : X → Y} {δ₁ : Diversity X} {δ₂ : Diversity Y}
    (h : IsIsometricEmbedding φ δ₁ δ₂) (x y : X) :
    δ₂.inducedDist (φ x) (φ y) = δ₁.inducedDist x y := by
  rw [inducedDist_def, inducedDist_def, h {x, y} ((Set.finite_singleton y).insert x),
    Set.image_pair]

theorem IsIsometricEmbedding.id (δ : Diversity X) : IsIsometricEmbedding id δ δ := by
  intro A _; simp

theorem IsIsometricEmbedding.comp {φ : X → Y} {ψ : Y → Z} {δ₁ : Diversity X} {δ₂ : Diversity Y}
    {δ₃ : Diversity Z} (hψ : IsIsometricEmbedding ψ δ₂ δ₃) (hφ : IsIsometricEmbedding φ δ₁ δ₂) :
    IsIsometricEmbedding (ψ ∘ φ) δ₁ δ₃ := Semidiversity.IsIsometricEmbedding.comp hψ hφ

/-- `φ : X → Y` has *distortion* `c` from diversity `δ₁` to `δ₂` if `c = c₁ * c₂` for some
`c₁, c₂ > 0` with `c₁⁻¹ * δ₁ A ≤ δ₂ (φ '' A) ≤ c₂ * δ₁ A` on all finite `A ⊆ X`. -/
def HasDistortion (c : ℝ) (φ : X → Y) (δ₁ : Diversity X) (δ₂ : Diversity Y) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, c = c₁ * c₂ ∧
    ∀ A : Set X, A.Finite → c₁⁻¹ * δ₁ A ≤ δ₂ (φ '' A) ∧ δ₂ (φ '' A) ≤ c₂ * δ₁ A

theorem hasDistortion_def (c : ℝ) (φ : X → Y) (δ₁ : Diversity X) (δ₂ : Diversity Y) :
    HasDistortion c φ δ₁ δ₂ = (∃ c₁ > 0, ∃ c₂ > 0, c = c₁ * c₂ ∧
      ∀ A : Set X, A.Finite → c₁⁻¹ * δ₁ A ≤ δ₂ (φ '' A) ∧ δ₂ (φ '' A) ≤ c₂ * δ₁ A) := rfl

@[simp, grind =] theorem hasDistortion_iff {c : ℝ} {φ : X → Y} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} : HasDistortion c φ δ₁ δ₂ ↔ ∃ c₁ > 0, ∃ c₂ > 0, c = c₁ * c₂ ∧
      ∀ A : Set X, A.Finite → c₁⁻¹ * δ₁ A ≤ δ₂ (φ '' A) ∧ δ₂ (φ '' A) ≤ c₂ * δ₁ A := Iff.rfl

/-- Every isometric embedding of diversities has distortion `1`. -/
theorem IsIsometricEmbedding.hasDistortion_one {φ : X → Y} {δ₁ : Diversity X} {δ₂ : Diversity Y}
    (h : IsIsometricEmbedding φ δ₁ δ₂) : HasDistortion 1 φ δ₁ δ₂ :=
  ⟨1, zero_lt_one, 1, zero_lt_one, by norm_num, fun A hA ↦ by
    rw [h A hA, inv_one, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- On a nontrivial domain `X`, any distortion constant between diversities satisfies `1 ≤ c`. -/
theorem HasDistortion.one_le [Nontrivial X] {c : ℝ} {φ : X → Y} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} (h : HasDistortion c φ δ₁ δ₂) : 1 ≤ c := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨c₁, hc₁, c₂, _, rfl, hbd⟩ := h
  obtain ⟨hle₁, hle₂⟩ := hbd {x, y} ((Set.finite_singleton y).insert x)
  calc (1 : ℝ) = c₁ * c₁⁻¹ := (mul_inv_cancel₀ hc₁.ne').symm
    _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_left
        (le_of_mul_le_mul_right (hle₁.trans hle₂) (δ₁.pair_pos_of_ne hxy)) hc₁.le

/-- Multiplicativity of distortion under composition of maps between diversities. -/
theorem HasDistortion.comp {c c' : ℝ} {φ : X → Y} {ψ : Y → Z} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} {δ₃ : Diversity Z} (hψ : HasDistortion c' ψ δ₂ δ₃)
    (hφ : HasDistortion c φ δ₁ δ₂) : HasDistortion (c * c') (ψ ∘ φ) δ₁ δ₃ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl, hbd₁⟩ := hφ
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl, hbd₂⟩ := hψ
  refine ⟨c₁ * d₁, mul_pos hc₁ hd₁, c₂ * d₂, mul_pos hc₂ hd₂, by ring, fun A hA ↦ ?_⟩
  obtain ⟨hl₁, hu₁⟩ := hbd₁ A hA
  obtain ⟨hl₂, hu₂⟩ := hbd₂ (φ '' A) (hA.image φ)
  rw [Set.image_comp]
  exact ⟨calc (c₁ * d₁)⁻¹ * δ₁ A = d₁⁻¹ * (c₁⁻¹ * δ₁ A) := by rw [mul_inv_rev, mul_assoc]
    _ ≤ d₁⁻¹ * δ₂ (φ '' A) := mul_le_mul_of_nonneg_left hl₁ (inv_nonneg.mpr hd₁.le)
    _ ≤ δ₃ (ψ '' (φ '' A)) := hl₂,
    calc δ₃ (ψ '' (φ '' A)) ≤ d₂ * δ₂ (φ '' A) := hu₂
    _ ≤ d₂ * (c₂ * δ₁ A) := mul_le_mul_of_nonneg_left hu₁ hd₂.le
    _ = c₂ * d₂ * δ₁ A := by ring⟩

end Diversity

end Embeddings

/-! ### Symmetry, Diameter Diversities, and Standard Families -/

section StandardFamilies

namespace Semidiversity

variable {X : Type*}

/-- A semidiversity `δ` is *symmetric* if `δ A = δ B` for finite `A, B` with equal `ncard`. -/
def IsSymmetric (δ : Semidiversity X) : Prop :=
  ∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B

theorem isSymmetric_def (δ : Semidiversity X) :
    δ.IsSymmetric = (∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B) := rfl

@[simp, grind =] theorem isSymmetric_iff {δ : Semidiversity X} :
    δ.IsSymmetric ↔ ∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B := Iff.rfl

end Semidiversity

namespace Diversity

variable {X Y : Type*}

/-- A diversity `δ` is *symmetric* if `δ A = δ B` for finite `A, B` with equal `ncard`. -/
def IsSymmetric (δ : Diversity X) : Prop :=
  ∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B

theorem isSymmetric_def (δ : Diversity X) :
    δ.IsSymmetric = (∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B) := rfl

@[simp, grind =] theorem isSymmetric_iff {δ : Diversity X} :
    δ.IsSymmetric ↔ ∀ A B : Set X, A.Finite → B.Finite → A.ncard = B.ncard → δ A = δ B := Iff.rfl

theorem isSymmetric_iff_toSemidiversity {δ : Diversity X} :
    δ.IsSymmetric ↔ δ.toSemidiversity.IsSymmetric := Iff.rfl

/-- A diversity `δ` is a *diameter diversity* if `δ A = sSup {δ {a, b} | a, b ∈ A}` on nonempty
finite subsets `A ⊆ X`. -/
def IsDiameterDiversity (δ : Diversity X) : Prop :=
  ∀ A : Set X, A.Finite → A.Nonempty → δ A = sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}}

theorem isDiameterDiversity_def (δ : Diversity X) :
    δ.IsDiameterDiversity = (∀ A : Set X, A.Finite → A.Nonempty →
      δ A = sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}}) := rfl

@[simp, grind =] theorem isDiameterDiversity_iff {δ : Diversity X} :
    δ.IsDiameterDiversity ↔ ∀ A : Set X, A.Finite → A.Nonempty →
      δ A = sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}} := Iff.rfl

private lemma finite_pair_values (f : X → X → ℝ) {A : Set X} (hA : A.Finite) :
    {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = f a b}.Finite := by
  refine ((hA.prod hA).image fun p : X × X ↦ f p.1 p.2).subset ?_
  rintro r ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- For any diversity `δ` and nonempty finite `A`, `sSup {δ {a, b} | a, b ∈ A} ≤ δ A`. -/
theorem sSup_pair_le (δ : Diversity X) {A : Set X} (hA : A.Finite) (hAne : A.Nonempty) :
    sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}} ≤ δ A := by
  rcases hAne with ⟨a₀, ha₀⟩
  refine csSup_le ⟨δ {a₀, a₀}, a₀, ha₀, a₀, ha₀, rfl⟩ ?_
  rintro r ⟨a, ha, b, hb, rfl⟩; exact δ.mono (Set.pair_subset ha hb) hA

/-- In a diameter diversity, every nonempty finite set `A` contains `a, b ∈ A` achieving `δ A`. -/
theorem IsDiameterDiversity.exists_mem_pair_eq {δ : Diversity X} (hδ : δ.IsDiameterDiversity)
    {A : Set X} (hA : A.Finite) (hAne : A.Nonempty) : ∃ a ∈ A, ∃ b ∈ A, δ A = δ {a, b} := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}}
  have hSfin : S.Finite := finite_pair_values (fun a b ↦ δ {a, b}) hA
  rcases hAne with ⟨a₀, ha₀⟩
  have hSne : S.Nonempty := ⟨δ {a₀, a₀}, a₀, ha₀, a₀, ha₀, rfl⟩
  let F := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  have hmax : F.max' hFne ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem F hFne)
  have h_eq : sSup S = F.max' hFne := le_antisymm
    (csSup_le hSne fun r hr ↦ Finset.le_max' F r (hSfin.mem_toFinset.mpr hr))
    (le_csSup hSfin.bddAbove hmax)
  rcases h_eq ▸ hmax with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, (hδ A hA ⟨a₀, ha₀⟩).trans hab⟩

/-- Isometric embeddings pull diameter diversities back to diameter diversities. -/
theorem IsDiameterDiversity.of_isIsometricEmbedding {φ : X → Y} {δ₁ : Diversity X}
    {δ₂ : Diversity Y} (hφ : IsIsometricEmbedding φ δ₁ δ₂) (hδ₂ : δ₂.IsDiameterDiversity) :
    δ₁.IsDiameterDiversity := by
  intro A hA hAne
  rw [hφ A hA, hδ₂ (φ '' A) (hA.image φ) (hAne.image φ)]
  congr 1; ext r; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by rw [hφ {a, b} ((Set.finite_singleton b).insert a), Set.image_pair]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨φ a, Set.mem_image_of_mem φ ha, φ b, Set.mem_image_of_mem φ hb,
      by rw [hφ {a, b} ((Set.finite_singleton b).insert a), Set.image_pair]⟩

end Diversity

/-! #### Metric Diameter Diversity -/

/-- The *metric diameter diversity* on a metric space `X`, equal to `Metric.diam A` on finite
subsets `A ⊆ X` and `0` on infinite subsets. -/
noncomputable def diameterDiversity (X : Type*) [MetricSpace X] : Diversity X :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ @ite _ A.Finite (Classical.propDecidable _) (Metric.diam A) 0)
    (fun _ ↦ by classical split_ifs; exacts [Metric.diam_nonneg, le_rfl])
    (fun _ hA ↦ by classical exact ite_eq_right hA)
    (fun A hA ↦ by
      classical rw [ite_eq_left hA]
      exact ⟨fun h x hx y hy ↦ dist_le_zero.mp
        ((Metric.dist_le_diam_of_mem hA.isBounded hx hy).trans h.le), Metric.diam_subsingleton⟩)
    (fun _ _ hAB hB ↦ by
      classical rw [ite_eq_left (hB.subset hAB), ite_eq_left hB]
      exact Metric.diam_mono hAB hB.isBounded)
    (fun A B hA hB ⟨x₀, hx₀A, hx₀B⟩ ↦ by
      classical rw [ite_eq_left (hA.union hB), ite_eq_left hA, ite_eq_left hB]
      refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg Metric.diam_nonneg) ?_
      intro x hx y hy; rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
      · exact (Metric.dist_le_diam_of_mem hA.isBounded hxA hyA).trans
          (le_add_of_nonneg_right Metric.diam_nonneg)
      · exact (dist_triangle x x₀ y).trans (add_le_add
          (Metric.dist_le_diam_of_mem hA.isBounded hxA hx₀A)
          (Metric.dist_le_diam_of_mem hB.isBounded hx₀B hyB))
      · exact (dist_triangle x x₀ y).trans ((add_comm _ _).trans_le (add_le_add
          (Metric.dist_le_diam_of_mem hA.isBounded hx₀A hyA)
          (Metric.dist_le_diam_of_mem hB.isBounded hxB hx₀B)))
      · exact (Metric.dist_le_diam_of_mem hB.isBounded hxB hyB).trans
          (le_add_of_nonneg_left Metric.diam_nonneg))

section DiameterDiversity

variable {X : Type*} [MetricSpace X]

@[simp, grind =] theorem diameterDiversity_apply_of_finite {A : Set X} (hA : A.Finite) :
    diameterDiversity X A = Metric.diam A := by classical exact ite_eq_left hA

/-- Pair evaluation of `diameterDiversity`. -/
@[grind =] theorem diameterDiversity_pair (x y : X) :
    diameterDiversity X {x, y} = dist x y := by
  rw [diameterDiversity_apply_of_finite ((Set.finite_singleton y).insert x), Metric.diam_pair]

@[simp, grind =] theorem inducedDist_diameterDiversity (x y : X) :
    (diameterDiversity X).inducedDist x y = dist x y := diameterDiversity_pair x y

variable (X) in
/-- Every metric diameter diversity satisfies `Diversity.IsDiameterDiversity`. -/
theorem isDiameterDiversity_diameterDiversity : (diameterDiversity X).IsDiameterDiversity := by
  intro A hA ⟨a₀, ha₀⟩
  refine le_antisymm ?_ ((diameterDiversity X).sSup_pair_le hA ⟨a₀, ha₀⟩)
  rw [diameterDiversity_apply_of_finite hA]
  have hSfin := Diversity.finite_pair_values (fun a b ↦ diameterDiversity X {a, b}) hA
  refine Metric.diam_le_of_forall_dist_le
    (le_csSup hSfin.bddAbove ⟨a₀, ha₀, a₀, ha₀, by simp⟩) fun a ha b hb ↦
      le_csSup hSfin.bddAbove ⟨a, ha, b, hb, (diameterDiversity_pair a b).symm⟩

end DiameterDiversity

/-- Explicit witness that `diameterDiversity ℝ` is a diameter diversity. -/
theorem isDiameterDiversity_diameterDiversity_real :
    (diameterDiversity ℝ).IsDiameterDiversity :=
  isDiameterDiversity_diameterDiversity ℝ

/-! #### Discrete Diversity -/

/-- The *discrete diversity* on `X`, equal to `1` on finite subsets `A` with `1 < A.ncard` and `0`
otherwise. -/
noncomputable def discreteDiversity (X : Type*) : Diversity X :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ @ite _ (A.Finite ∧ 1 < A.ncard) (Classical.propDecidable _) 1 0)
    (fun _ ↦ by classical split_ifs <;> norm_num)
    (fun _ hA ↦ by classical exact ite_eq_right fun h ↦ hA h.1)
    (fun A hA ↦ by
      classical
      refine ⟨fun h ↦ ?_, fun hsub ↦
        ite_eq_right fun ⟨_, hgt⟩ ↦ not_le.mpr hgt ((Set.ncard_le_one hA).mpr hsub)⟩
      split_ifs at h with hgt
      · norm_num at h
      · exact (Set.ncard_le_one hA).mp (not_lt.mp fun hc ↦ hgt ⟨hA, hc⟩))
    (fun _ _ hAB hB ↦ by
      classical split_ifs with h₁ h₂
      · exact le_rfl
      · exact False.elim (h₂ ⟨hB, h₁.2.trans_le (Set.ncard_le_ncard hAB hB)⟩)
      · norm_num
      · exact le_rfl)
    (fun A B hA hB ⟨x₀, hx₀A, hx₀B⟩ ↦ by
      classical
      by_cases hu : (A ∪ B).Finite ∧ 1 < (A ∪ B).ncard
      · rw [ite_eq_left hu]
        obtain ⟨y, hyAB, hyne⟩ := Set.exists_ne_of_one_lt_ncard hu.2 x₀
        have hpair : ({y, x₀} : Set X).ncard = 2 := Set.ncard_pair hyne
        rcases hyAB with hyA | hyB
        · refine (le_add_of_nonneg_right (by split_ifs <;> norm_num)).trans' ?_
          rw [ite_eq_left ⟨hA, by linarith [Set.ncard_le_ncard (Set.pair_subset hyA hx₀A) hA]⟩]
        · refine (le_add_of_nonneg_left (by split_ifs <;> norm_num)).trans' ?_
          rw [ite_eq_left ⟨hB, by linarith [Set.ncard_le_ncard (Set.pair_subset hyB hx₀B) hB]⟩]
      · rw [ite_eq_right hu]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

section DiscreteDiversity

variable {X : Type*}

theorem discreteDiversity_apply_of_one_lt_ncard {A : Set X} (hA : A.Finite) (h : 1 < A.ncard) :
    discreteDiversity X A = 1 := by classical exact ite_eq_left ⟨hA, h⟩

theorem discreteDiversity_apply_of_ncard_le_one {A : Set X} (h : A.ncard ≤ 1) :
    discreteDiversity X A = 0 := by classical exact ite_eq_right fun hc ↦ by omega

@[simp, grind =] theorem discreteDiversity_pair_of_ne {x y : X} (hxy : x ≠ y) :
    discreteDiversity X {x, y} = 1 :=
  discreteDiversity_apply_of_one_lt_ncard ((Set.finite_singleton y).insert x)
    (by rw [Set.ncard_pair hxy]; omega)

/-- The discrete diversity on `X` is symmetric. -/
theorem isSymmetric_discreteDiversity (X : Type*) : (discreteDiversity X).IsSymmetric := by
  intro A B hA hB hcard; by_cases h : 1 < A.ncard
  · rw [discreteDiversity_apply_of_one_lt_ncard hA h,
      discreteDiversity_apply_of_one_lt_ncard hB (hcard ▸ h)]
  · rw [discreteDiversity_apply_of_ncard_le_one (not_lt.mp h),
      discreteDiversity_apply_of_ncard_le_one (hcard ▸ not_lt.mp h)]

/-- The discrete diversity on `X` is a diameter diversity. -/
theorem isDiameterDiversity_discreteDiversity (X : Type*) :
    (discreteDiversity X).IsDiameterDiversity := by
  intro A hA ⟨a₀, ha₀⟩
  refine le_antisymm ?_ ((discreteDiversity X).sSup_pair_le hA ⟨a₀, ha₀⟩)
  have hSfin := Diversity.finite_pair_values (fun x y ↦ discreteDiversity X {x, y}) hA
  by_cases h : 1 < A.ncard
  · rw [discreteDiversity_apply_of_one_lt_ncard hA h]
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hA).mp h
    exact le_csSup hSfin.bddAbove ⟨a, ha, b, hb, (discreteDiversity_pair_of_ne hab).symm⟩
  · rw [discreteDiversity_apply_of_ncard_le_one (not_lt.mp h)]
    exact le_csSup hSfin.bddAbove ⟨a₀, ha₀, a₀, ha₀, by simp⟩

end DiscreteDiversity

/-! #### Cardinality-Minus-One and `ℓ¹` Diversities -/

private lemma ite_finite_nonempty_nonneg {Y : Type*} {g : Set Y → ℝ}
    (hg : ∀ A : Set Y, A.Finite → A.Nonempty → 0 ≤ g A) (A : Set Y) :
    0 ≤ @ite _ (A.Finite ∧ A.Nonempty) (Classical.propDecidable _) (g A) 0 := by
  classical split_ifs with h; exacts [hg A h.1 h.2, le_rfl]

private lemma ite_finite_nonempty_mono {Y : Type*} {g : Set Y → ℝ}
    (hg_nn : ∀ A : Set Y, A.Finite → A.Nonempty → 0 ≤ g A)
    (hg_mono : ∀ A B : Set Y, A ⊆ B → B.Finite → A.Nonempty → g A ≤ g B)
    {A B : Set Y} (hAB : A ⊆ B) (hB : B.Finite) :
    @ite _ (A.Finite ∧ A.Nonempty) (Classical.propDecidable _) (g A) 0 ≤
      @ite _ (B.Finite ∧ B.Nonempty) (Classical.propDecidable _) (g B) 0 := by
  classical rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [ite_eq_right (by simp)]; exact ite_finite_nonempty_nonneg hg_nn B
  · rw [ite_eq_left ⟨hB.subset hAB, hAne⟩, ite_eq_left ⟨hB, hAne.mono hAB⟩]
    exact hg_mono A B hAB hB hAne

/-- The *cardinality-minus-one diversity* on `X`, equal to `(A.ncard : ℝ) - 1` on nonempty finite
subsets `A ⊆ X` and `0` otherwise. -/
noncomputable def cardSubOneDiversity (X : Type*) : Diversity X :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ @ite _ (A.Finite ∧ A.Nonempty) (Classical.propDecidable _) ((A.ncard : ℝ) - 1) 0)
    (fun A ↦ by
      refine ite_finite_nonempty_nonneg (g := fun S : Set X ↦ (S.ncard : ℝ) - 1)
        (fun S hS hSne ↦ ?_) A
      have : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hSne.ncard_pos hS
      linarith)
    (fun _ hA ↦ by classical exact ite_eq_right fun h ↦ hA h.1)
    (fun A hA ↦ by
      classical rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [Set.subsingleton_empty]
      · rw [ite_eq_left ⟨hA, hAne⟩]; refine Iff.trans ?_ (Set.ncard_le_one hA)
        have hpos : 1 ≤ A.ncard := hAne.ncard_pos hA
        exact ⟨fun h ↦ by have : A.ncard = 1 := by exact_mod_cast (by linarith : (A.ncard : ℝ) = 1)
                          omega,
          fun hle ↦ by rw [show A.ncard = 1 by omega]; norm_num⟩)
    (fun _ _ hAB hB ↦ by
      refine ite_finite_nonempty_mono (g := fun S : Set X ↦ (S.ncard : ℝ) - 1)
        (fun S hS hSne ↦ ?_) (fun A B hAB hB _ ↦ ?_) hAB hB
      · have : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hSne.ncard_pos hS
        linarith
      · have : (A.ncard : ℝ) ≤ (B.ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hAB hB
        linarith)
    (fun A B hA hB hAB ↦ by
      classical
      have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
      have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
      rw [ite_eq_left ⟨hA.union hB, hAne.mono Set.subset_union_left⟩, ite_eq_left ⟨hA, hAne⟩,
        ite_eq_left ⟨hB, hBne⟩]
      have hnat : (A ∪ B).ncard + 1 ≤ A.ncard + B.ncard := by
        have := hAB.ncard_pos (hA.inter_of_left B)
        have := Set.ncard_union_add_ncard_inter A B hA hB; omega
      have hreal : ((A ∪ B).ncard : ℝ) + 1 ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
        exact_mod_cast hnat
      linarith)

section CardSubOneDiversity

variable {X : Type*}

@[simp, grind =] theorem cardSubOneDiversity_apply_of_nonempty {A : Set X} (hA : A.Finite)
    (hAne : A.Nonempty) : cardSubOneDiversity X A = (A.ncard : ℝ) - 1 := by
  classical exact ite_eq_left ⟨hA, hAne⟩

/-- Pair evaluation of `cardSubOneDiversity` on distinct points. -/
@[grind =] theorem cardSubOneDiversity_pair_of_ne {x y : X} (hxy : x ≠ y) :
    cardSubOneDiversity X {x, y} = 1 := by
  rw [cardSubOneDiversity_apply_of_nonempty ((Set.finite_singleton y).insert x)
    ⟨x, Set.mem_insert x _⟩, Set.ncard_pair hxy]; norm_num

/-- The cardinality-minus-one diversity on `X` is symmetric. -/
theorem isSymmetric_cardSubOneDiversity (X : Type*) : (cardSubOneDiversity X).IsSymmetric := by
  intro A B hA hB hcard; rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [(Set.ncard_eq_zero hB).mp (by simpa using hcard.symm)]
  · have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (hcard ▸ (hAne.ncard_pos hA).ne')
    rw [cardSubOneDiversity_apply_of_nonempty hA hAne,
      cardSubOneDiversity_apply_of_nonempty hB hBne, hcard]

/-- Separation witness: `cardSubOneDiversity (Fin 3)` is a symmetric diversity that is *not* a
diameter diversity. -/
theorem not_isDiameterDiversity_cardSubOneDiversity_fin_three :
    ¬ (cardSubOneDiversity (Fin 3)).IsDiameterDiversity := by
  intro hdiam
  have huniv : cardSubOneDiversity (Fin 3) Set.univ = 2 := by
    rw [cardSubOneDiversity_apply_of_nonempty Set.finite_univ Set.univ_nonempty, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  obtain ⟨a, _, b, _, hab⟩ := hdiam.exists_mem_pair_eq Set.finite_univ Set.univ_nonempty
  rw [huniv] at hab
  by_cases heq : a = b
  · subst heq; simp at hab
  · rw [cardSubOneDiversity_pair_of_ne heq] at hab; norm_num at hab

end CardSubOneDiversity

section L1Diversity

private lemma sSup_abs_sub_nonneg {Y : Type*} (g : Y → ℝ) {A : Set Y}
    (hA : A.Finite) (hAne : A.Nonempty) :
    0 ≤ sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |g a - g b|} := by
  rcases hAne with ⟨a₀, ha₀⟩
  exact le_csSup (Diversity.finite_pair_values (fun a b ↦ |g a - g b|) hA).bddAbove
    ⟨a₀, ha₀, a₀, ha₀, by simp⟩

private lemma sSup_abs_sub_inter {Y : Type*} (g : Y → ℝ) {A B : Set Y}
    (hA : A.Finite) (hB : B.Finite) {x₀ : Y} (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B) :
    sSup {r : ℝ | ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, r = |g a - g b|} ≤
      sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |g a - g b|} +
        sSup {r : ℝ | ∃ a ∈ B, ∃ b ∈ B, r = |g a - g b|} := by
  have hDA := Diversity.finite_pair_values (fun a b ↦ |g a - g b|) hA
  have hDB := Diversity.finite_pair_values (fun a b ↦ |g a - g b|) hB
  refine csSup_le ⟨|g x₀ - g x₀|, x₀, Or.inl hx₀A, x₀, Or.inl hx₀A, rfl⟩ ?_
  rintro r ⟨a, haA | haB, b, hbA | hbB, rfl⟩
  · exact (le_csSup hDA.bddAbove ⟨a, haA, b, hbA, rfl⟩).trans
      (le_add_of_nonneg_right (sSup_abs_sub_nonneg g hB ⟨x₀, hx₀B⟩))
  · exact (abs_sub_le (g a) (g x₀) (g b)).trans (add_le_add
      (le_csSup hDA.bddAbove ⟨a, haA, x₀, hx₀A, rfl⟩)
      (le_csSup hDB.bddAbove ⟨x₀, hx₀B, b, hbB, rfl⟩))
  · exact (abs_sub_comm _ _).trans_le ((abs_sub_le (g b) (g x₀) (g a)).trans (add_le_add
      (le_csSup hDA.bddAbove ⟨b, hbA, x₀, hx₀A, rfl⟩)
      (le_csSup hDB.bddAbove ⟨x₀, hx₀B, a, haB, rfl⟩)))
  · exact (le_csSup hDB.bddAbove ⟨a, haB, b, hbB, rfl⟩).trans
      (le_add_of_nonneg_left (sSup_abs_sub_nonneg g hA ⟨x₀, hx₀A⟩))

private lemma sSup_abs_sub_eq_sSup_sub_sInf {Y : Type*} (g : Y → ℝ) {A : Set Y}
    (hA : A.Finite) (hAne : A.Nonempty) :
    sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |g a - g b|} = sSup (g '' A) - sInf (g '' A) := by
  classical
  have hSfin : (g '' A).Finite := hA.image g
  have hSne : (g '' A).Nonempty := hAne.image g
  let F := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  have hmax_mem : F.max' hFne ∈ g '' A := hSfin.mem_toFinset.mp (Finset.max'_mem F hFne)
  have hmin_mem : F.min' hFne ∈ g '' A := hSfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  rw [le_antisymm (csSup_le hSne fun x hx ↦ Finset.le_max' F x (hSfin.mem_toFinset.mpr hx))
      (le_csSup hSfin.bddAbove hmax_mem),
    le_antisymm (csInf_le hSfin.bddBelow hmin_mem)
      (le_csInf hSne fun x hx ↦ Finset.min'_le F x (hSfin.mem_toFinset.mpr hx))]
  have hDfin := Diversity.finite_pair_values (fun a b ↦ |g a - g b|) hA
  rcases hmax_mem with ⟨amax, hamax, hgmax⟩; rcases hmin_mem with ⟨amin, hamin, hgmin⟩
  rcases hAne with ⟨a₀, ha₀⟩
  refine le_antisymm (csSup_le ⟨|g a₀ - g a₀|, a₀, ha₀, a₀, ha₀, rfl⟩ ?_) ?_
  · rintro r ⟨a, ha, b, hb, rfl⟩
    exact abs_le.mpr
      ⟨by linarith [Finset.min'_le F (g a) (hSfin.mem_toFinset.mpr ⟨a, ha, rfl⟩),
                    Finset.le_max' F (g b) (hSfin.mem_toFinset.mpr ⟨b, hb, rfl⟩)],
       by linarith [Finset.le_max' F (g a) (hSfin.mem_toFinset.mpr ⟨a, ha, rfl⟩),
                    Finset.min'_le F (g b) (hSfin.mem_toFinset.mpr ⟨b, hb, rfl⟩)]⟩
  · have hle : F.min' hFne ≤ F.max' hFne := Finset.min'_le F _ (Finset.max'_mem F hFne)
    exact le_csSup hDfin.bddAbove
      ⟨amax, hamax, amin, hamin, by rw [hgmax, hgmin, abs_of_nonneg (sub_nonneg.mpr hle)]⟩

/-- The *`ℓ¹` diversity* on `EuclideanSpace ℝ (Fin d)`, equal on nonempty finite subsets `A` to
`∑ i : Fin d, sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |a i - b i|}` and `0` otherwise. -/
noncomputable def l1Diversity (d : ℕ) : Diversity (EuclideanSpace ℝ (Fin d)) :=
  Diversity.ofMonoInterSubadd
    (fun A ↦ @ite _ (A.Finite ∧ A.Nonempty) (Classical.propDecidable _)
      (∑ i : Fin d, sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |a i - b i|}) 0)
    (fun A ↦ by
      exact ite_finite_nonempty_nonneg (fun _ hA hAne ↦
        Finset.sum_nonneg fun i _ ↦ sSup_abs_sub_nonneg (fun a ↦ a i) hA hAne) A)
    (fun _ hA ↦ by classical exact ite_eq_right fun h ↦ hA h.1)
    (fun A hA ↦ by
      classical rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [Set.subsingleton_empty]
      · rw [ite_eq_left ⟨hA, hAne⟩]
        refine ⟨fun hsum x hx y hy ↦ ?_, fun hsub ↦ ?_⟩
        · have hall := (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ sSup_abs_sub_nonneg (fun a ↦ a j) hA hAne)).mp hsum
          ext i
          have hDfin := Diversity.finite_pair_values (fun a b : EuclideanSpace ℝ (Fin d) ↦
            |a i - b i|) hA
          exact sub_eq_zero.mp (abs_nonpos_iff.mp
            ((le_csSup hDfin.bddAbove ⟨x, hx, y, hy, rfl⟩).trans_eq (hall i (Finset.mem_univ i))))
        · rcases hAne with ⟨a₀, ha₀⟩
          refine Finset.sum_eq_zero fun i _ ↦ le_antisymm
            (csSup_le ⟨|a₀ i - a₀ i|, a₀, ha₀, a₀, ha₀, rfl⟩ ?_)
            (sSup_abs_sub_nonneg (fun a ↦ a i) hA ⟨a₀, ha₀⟩)
          rintro r ⟨a, ha, b, hb, rfl⟩; rw [hsub ha hb, sub_self, abs_zero])
    (fun _ _ hAB hB ↦ by
      exact ite_finite_nonempty_mono
        (fun _ hA hAne ↦ Finset.sum_nonneg fun i _ ↦ sSup_abs_sub_nonneg (fun a ↦ a i) hA hAne)
        (fun A B hAB hB ⟨a₀, ha₀⟩ ↦ Finset.sum_le_sum fun i _ ↦ by
          have hDB := Diversity.finite_pair_values (fun a b : EuclideanSpace ℝ (Fin d) ↦
            |a i - b i|) hB
          refine csSup_le ⟨|a₀ i - a₀ i|, a₀, ha₀, a₀, ha₀, rfl⟩ ?_
          rintro r ⟨a, ha, b, hb, rfl⟩; exact le_csSup hDB.bddAbove ⟨a, hAB ha, b, hAB hb, rfl⟩)
        hAB hB)
    (fun A B hA hB ⟨x₀, hx₀A, hx₀B⟩ ↦ by
      classical
      rw [ite_eq_left ⟨hA.union hB, ⟨x₀, Or.inl hx₀A⟩⟩, ite_eq_left ⟨hA, ⟨x₀, hx₀A⟩⟩,
        ite_eq_left ⟨hB, ⟨x₀, hx₀B⟩⟩, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ sSup_abs_sub_inter (fun a ↦ a i) hA hB hx₀A hx₀B)

@[simp, grind =] theorem l1Diversity_apply_of_nonempty {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) (hAne : A.Nonempty) :
    l1Diversity d A = ∑ i : Fin d, sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = |a i - b i|} := by
  classical exact ite_eq_left ⟨hA, hAne⟩

/-- Extreme-value coordinate representation of `l1Diversity` on nonempty finite sets. -/
theorem l1Diversity_eq_sum_sSup_sub_sInf {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Finite) (hAne : A.Nonempty) :
    l1Diversity d A = ∑ i : Fin d,
      (sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A) -
        sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦ a i) '' A)) := by
  rw [l1Diversity_apply_of_nonempty hA hAne]
  exact Finset.sum_congr rfl fun i _ ↦
    sSup_abs_sub_eq_sSup_sub_sInf (fun a : EuclideanSpace ℝ (Fin d) ↦ a i) hA hAne

/-- Pair evaluation of `l1Diversity`. -/
@[grind =] theorem l1Diversity_pair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l1Diversity d {x, y} = ∑ i : Fin d, |x i - y i| := by
  have hfin : ({x, y} : Set (EuclideanSpace ℝ (Fin d))).Finite :=
    (Set.finite_singleton y).insert x
  rw [l1Diversity_apply_of_nonempty hfin ⟨x, Set.mem_insert x _⟩]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hDfin := Diversity.finite_pair_values (fun a b : EuclideanSpace ℝ (Fin d) ↦ |a i - b i|) hfin
  refine le_antisymm
    (csSup_le ⟨|x i - x i|, x, Set.mem_insert x _, x, Set.mem_insert x _, rfl⟩ ?_)
    (le_csSup hDfin.bddAbove ⟨x, Set.mem_insert x _, y, Set.mem_insert_of_mem x rfl, rfl⟩)
  rintro r ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hb'
  · simp
  · rw [Set.mem_singleton_iff.mp hb']
  · rw [Set.mem_singleton_iff.mp ha', abs_sub_comm]
  · rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb']; simp

end L1Diversity

end StandardFamilies

end Metric
