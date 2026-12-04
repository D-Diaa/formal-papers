module

public import PaperLib.Optimization.Conic.VolumeCharacteristic

/-!
# Cone Orders, Kuroiwa Set Relations, and Scalar Extended-Real Characterizations

This module develops the order-theoretic and scalar extended-real foundations of set-valued
optimization:

1. **Cone-induced orders, pointed minimality, and the nonnegative real cone**: `coneLe`,
   `nonnegRealCone`, and `IsConeMinimal` over additive groups and `ℝ`, with reflexivity,
   transitivity, pointed antisymmetry, compatibility with `ProperCone.ConeLe`, and scalar
   characterizations on `[0, ∞)`.
2. **Kuroiwa lower and upper set-order relations**: `SetLeL`, `SetLeU`, `IsLMinimalElem`, and
   `IsUMinimalElem` via Minkowski algebraic sums `B ⊆ A + C` and `A ⊆ B - C`, together with
   quantifier characterizations, preorder laws, negation duality, singleton order embeddings, and
   explicit non-antisymmetry witnesses on `ℝ`.
3. **Global and local solution concepts**: `IsGlobalVectorSol`, `IsGlobalLMinimalSol`,
   `IsGlobalUMinimalSol`, `IsLocalVectorSol`, `IsLocalLMinimalSol`, and `IsLocalUMinimalSol`, with
   seminormed ball characterizations and global-to-local implications.
4. **Scalar extended-real (`EReal`) calculus**: universal infimum and supremum monotonicity across
   arbitrary (possibly empty or unbounded) subsets of `ℝ`, strict-inequality converses, attainment
   and non-attainment criteria, closed-set equivalences, non-closedness counterexamples, and scalar
   optimality bridges.

## Main declarations

- `PaperLib.Multiobjective.coneLe`, `PaperLib.Multiobjective.nonnegRealCone`,
  `PaperLib.Multiobjective.IsConeMinimal`.
- `PaperLib.Multiobjective.SetLeL`, `PaperLib.Multiobjective.SetLeU`,
  `PaperLib.Multiobjective.IsLMinimalElem`, `PaperLib.Multiobjective.IsUMinimalElem`.
- `PaperLib.Multiobjective.IsGlobalVectorSol`, `PaperLib.Multiobjective.IsGlobalLMinimalSol`,
  `PaperLib.Multiobjective.IsGlobalUMinimalSol`, `PaperLib.Multiobjective.IsLocalVectorSol`,
  `PaperLib.Multiobjective.IsLocalLMinimalSol`, `PaperLib.Multiobjective.IsLocalUMinimalSol`.
- `PaperLib.Multiobjective.sInf_coe_le_of_setLeL_Ici_zero`,
  `PaperLib.Multiobjective.sSup_coe_le_of_setLeU_Ici_zero`,
  `PaperLib.Multiobjective.setLeL_Ici_zero_of_sInf_coe_lt`,
  `PaperLib.Multiobjective.setLeU_Ici_zero_of_sSup_coe_lt`,
  `PaperLib.Multiobjective.setLeL_Ici_zero_of_sInf_coe_le_of_isClosed`,
  `PaperLib.Multiobjective.setLeU_Ici_zero_of_sSup_coe_le_of_isClosed`.

## References

- A. A. Khan, C. Tammer, and C. Zălinescu, *Set-Valued Optimization: An Introduction with
  Applications*, Springer, 2014 (doi:10.1007/978-3-642-54265-7).
- A. Göpfert, H. Riahi, C. Tammer, and C. Zălinescu, *Variational Methods in Partially Ordered
  Spaces*, Springer, 2003 (doi:10.1007/b97568).
- G. Y. Chen and J. Jahn, *Optimality conditions for set-valued optimization problems*, Math.
  Methods Oper. Res. 48 (1998), 187–200 (doi:10.1007/s001860050021).
- E. Hernández and L. Rodríguez-Marín, *Nonconvex scalarization in set optimization with
  set-valued maps*, J. Math. Anal. Appl. 325 (2007), 1–18 (doi:10.1016/j.jmaa.2006.01.033).
-/

public section

open scoped Pointwise

namespace PaperLib.Multiobjective

/-! ### Cone-induced order, nonnegative real cone, and cone-minimal elements -/

section ConeOrder

/-- The cone-induced binary relation `z₁ ≤_C z₂` defined by `z₂ - z₁ ∈ C`. -/
@[expose] def coneLe {Z : Type*} [Sub Z] (C : Set Z) (z₁ z₂ : Z) : Prop := z₂ - z₁ ∈ C

theorem coneLe_def {Z : Type*} [Sub Z] (C : Set Z) (z₁ z₂ : Z) :
    coneLe C z₁ z₂ = (z₂ - z₁ ∈ C) := rfl

@[simp, grind =]
theorem coneLe_iff {Z : Type*} [Sub Z] {C : Set Z} {z₁ z₂ : Z} :
    coneLe C z₁ z₂ ↔ z₂ - z₁ ∈ C := .rfl

/-- Reflexivity of `coneLe C` whenever `0 ∈ C`. -/
theorem coneLe_refl {Z : Type*} [AddGroup Z] {C : Set Z} (h0 : (0 : Z) ∈ C) (z : Z) :
    coneLe C z z := by
  rw [coneLe_iff, sub_self]
  exact h0

/-- Transitivity of `coneLe C` whenever `C` is closed under addition. -/
theorem coneLe_trans {Z : Type*} [AddCommGroup Z] {C : Set Z}
    (hadd : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) {z₁ z₂ z₃ : Z}
    (h₁₂ : coneLe C z₁ z₂) (h₂₃ : coneLe C z₂ z₃) : coneLe C z₁ z₃ := by
  rw [coneLe_iff, show z₃ - z₁ = (z₃ - z₂) + (z₂ - z₁) by abel]
  exact hadd (z₃ - z₂) h₂₃ (z₂ - z₁) h₁₂

/-- Antisymmetry of `coneLe C` whenever `C` is pointed (`z ∈ C` and `-z ∈ C` imply `z = 0`). -/
theorem coneLe_antisymm {Z : Type*} [AddCommGroup Z] {C : Set Z}
    (hsal : ∀ z ∈ C, -z ∈ C → z = 0) {z₁ z₂ : Z}
    (h₁₂ : coneLe C z₁ z₂) (h₂₁ : coneLe C z₂ z₁) : z₁ = z₂ :=
  (sub_eq_zero.mp (hsal (z₂ - z₁) h₁₂ (by rwa [coneLe_iff, ← neg_sub] at h₂₁))).symm

/-- Compatibility between `coneLe` on the underlying set of a `ProperCone` and
`ProperCone.ConeLe`. -/
theorem coneLe_coe_properCone_iff {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [Module ℝ Z]
    {K : ProperCone ℝ Z} {z₁ z₂ : Z} :
    coneLe (K : Set Z) z₁ z₂ ↔ PaperLib.ProperCone.ConeLe K z₁ z₂ := by
  rw [coneLe_iff, PaperLib.ProperCone.coneLe_iff, SetLike.mem_coe]

/-- On `ℝ`, the cone order induced by `[0, ∞)` coincides with the standard linear order `≤`. -/
theorem coneLe_Ici_zero_iff {z₁ z₂ : ℝ} :
    coneLe (Set.Ici (0 : ℝ)) z₁ z₂ ↔ z₁ ≤ z₂ := by
  rw [coneLe_iff, Set.mem_Ici, sub_nonneg]

/-- The nonnegative ray `[0, ∞)` in `ℝ` bundled as a `ProperCone ℝ ℝ`. -/
@[expose] def nonnegRealCone : ProperCone ℝ ℝ where
  carrier := Set.Ici (0 : ℝ)
  add_mem' ha hb := add_nonneg ha hb
  zero_mem' := le_rfl
  smul_mem' c _ ha := mul_nonneg c.2 ha
  isClosed' := isClosed_Ici

theorem nonnegRealCone_def : (nonnegRealCone : Set ℝ) = Set.Ici (0 : ℝ) := rfl

/-- The underlying set of `nonnegRealCone` is `[0, ∞)`. -/
@[simp]
theorem coe_nonnegRealCone : (nonnegRealCone : Set ℝ) = Set.Ici (0 : ℝ) := rfl

/-- Membership in `nonnegRealCone` holds if and only if `0 ≤ r`. -/
@[simp, grind =]
theorem mem_nonnegRealCone_iff {r : ℝ} : r ∈ nonnegRealCone ↔ 0 ≤ r := .rfl

/-- The nonnegative ray cone `[0, ∞)` in `ℝ` is salient (pointed). -/
theorem isSalient_nonnegRealCone : nonnegRealCone.IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro r hr hnr
  rw [mem_nonnegRealCone_iff] at hr hnr
  linarith

/-- `ProperCone.ConeLe` for `nonnegRealCone` coincides with the standard order on `ℝ`. -/
theorem coneLe_nonnegRealCone_iff {z₁ z₂ : ℝ} :
    PaperLib.ProperCone.ConeLe nonnegRealCone z₁ z₂ ↔ z₁ ≤ z₂ := by
  rw [← coneLe_coe_properCone_iff, coe_nonnegRealCone, coneLe_Ici_zero_iff]

/-- An element `y₀` is `C`-minimal in `A` if `y₀ ∈ A` and every `y ∈ A` satisfying `coneLe C y y₀`
also satisfies `coneLe C y₀ y`. -/
@[expose] def IsConeMinimal {Z : Type*} [Sub Z] (C : Set Z) (A : Set Z) (y₀ : Z) : Prop :=
  y₀ ∈ A ∧ ∀ y ∈ A, coneLe C y y₀ → coneLe C y₀ y

theorem isConeMinimal_def {Z : Type*} [Sub Z] (C : Set Z) (A : Set Z) (y₀ : Z) :
    IsConeMinimal C A y₀ = (y₀ ∈ A ∧ ∀ y ∈ A, coneLe C y y₀ → coneLe C y₀ y) := rfl

@[grind =]
theorem isConeMinimal_iff {Z : Type*} [Sub Z] {C A : Set Z} {y₀ : Z} :
    IsConeMinimal C A y₀ ↔ y₀ ∈ A ∧ ∀ y ∈ A, coneLe C y y₀ → coneLe C y₀ y := .rfl

/-- Subset restriction preserves `IsConeMinimal` whenever the minimal element remains in the
smaller subset. -/
theorem IsConeMinimal.mono_subset {Z : Type*} [Sub Z] {C A B : Set Z} {y₀ : Z}
    (hmin : IsConeMinimal C B y₀) (hAB : A ⊆ B) (hy₀ : y₀ ∈ A) :
    IsConeMinimal C A y₀ :=
  ⟨hy₀, fun y hy hle ↦ hmin.2 y (hAB hy) hle⟩

/-- When `0 ∈ C` and `C` is pointed, `y₀` is `C`-minimal in `A` if and only if `y₀ ∈ A` and no
distinct element `y ∈ A` satisfies `coneLe C y y₀`. -/
theorem isConeMinimal_iff_eq_of_salient {Z : Type*} [AddCommGroup Z] {C A : Set Z}
    (h0 : (0 : Z) ∈ C) (hsal : ∀ z ∈ C, -z ∈ C → z = 0) {y₀ : Z} :
    IsConeMinimal C A y₀ ↔ y₀ ∈ A ∧ ∀ y ∈ A, coneLe C y y₀ → y = y₀ := by
  refine ⟨fun ⟨hy₀, hmin⟩ ↦ ⟨hy₀, fun y hy hle ↦ coneLe_antisymm hsal hle (hmin y hy hle)⟩,
    fun ⟨hy₀, heq⟩ ↦ ⟨hy₀, fun y hy hle ↦ ?_⟩⟩
  rw [heq y hy hle]
  exact coneLe_refl h0 y₀

/-- On `ℝ` ordered by `[0, ∞)`, `IsConeMinimal` characterizes least elements of `A`. -/
theorem isConeMinimal_Ici_zero_iff {A : Set ℝ} {y₀ : ℝ} :
    IsConeMinimal (Set.Ici (0 : ℝ)) A y₀ ↔ y₀ ∈ A ∧ ∀ y ∈ A, y₀ ≤ y := by
  refine ⟨fun ⟨hy₀, hmin⟩ ↦ ⟨hy₀, fun y hy ↦ ?_⟩, fun ⟨hy₀, hle⟩ ↦ ⟨hy₀, fun y hy _ ↦ ?_⟩⟩
  · rcases le_or_gt y y₀ with hyy₀ | hy₀y
    · exact coneLe_Ici_zero_iff.mp (hmin y hy (coneLe_Ici_zero_iff.mpr hyy₀))
    · exact hy₀y.le
  · exact coneLe_Ici_zero_iff.mpr (hle y hy)

end ConeOrder

/-! ### Kuroiwa lower and upper set-order relations and minimal set elements -/

section KuroiwaSetOrder

/-- Kuroiwa's lower set-order relation `A ≤_C^l B`, defined by `B ⊆ A + C`. -/
@[expose] def SetLeL {Z : Type*} [Add Z] (C : Set Z) (A B : Set Z) : Prop := B ⊆ A + C

/-- Kuroiwa's upper set-order relation `A ≤_C^u B`, defined by `A ⊆ B - C`. -/
@[expose] def SetLeU {Z : Type*} [Sub Z] (C : Set Z) (A B : Set Z) : Prop := A ⊆ B - C

theorem setLeL_def {Z : Type*} [Add Z] (C A B : Set Z) : SetLeL C A B = (B ⊆ A + C) := rfl

theorem setLeU_def {Z : Type*} [Sub Z] (C A B : Set Z) : SetLeU C A B = (A ⊆ B - C) := rfl

@[simp, grind =]
theorem setLeL_iff_subset_add {Z : Type*} [Add Z] {C A B : Set Z} :
    SetLeL C A B ↔ B ⊆ A + C := .rfl

@[simp, grind =]
theorem setLeU_iff_subset_sub {Z : Type*} [Sub Z] {C A B : Set Z} :
    SetLeU C A B ↔ A ⊆ B - C := .rfl

/-- Elementwise quantifier characterization of `SetLeL`: `A ≤_C^l B` holds iff every `b ∈ B`
dominates some `a ∈ A` with respect to `coneLe C`. -/
theorem setLeL_iff_forall_exists_coneLe {Z : Type*} [AddCommGroup Z] {C A B : Set Z} :
    SetLeL C A B ↔ ∀ b ∈ B, ∃ a ∈ A, coneLe C a b := by
  rw [setLeL_iff_subset_add, Set.subset_def]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.mem_add]
  exact ⟨fun ⟨a, ha, c, hc, hab⟩ ↦
      ⟨a, ha, by rw [coneLe_iff, ← hab, add_sub_cancel_left]; exact hc⟩,
    fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, b - a, hab, add_sub_cancel a b⟩⟩

/-- Elementwise quantifier characterization of `SetLeU`: `A ≤_C^u B` holds iff every `a ∈ A` lies
below some `b ∈ B` with respect to `coneLe C`. -/
theorem setLeU_iff_forall_exists_coneLe {Z : Type*} [AddCommGroup Z] {C A B : Set Z} :
    SetLeU C A B ↔ ∀ a ∈ A, ∃ b ∈ B, coneLe C a b := by
  rw [setLeU_iff_subset_sub, Set.subset_def]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.mem_sub]
  exact ⟨fun ⟨b, hb, c, hc, hab⟩ ↦ ⟨b, hb, by rw [coneLe_iff, ← hab, sub_sub_cancel]; exact hc⟩,
    fun ⟨b, hb, hab⟩ ↦ ⟨b, hb, b - a, hab, sub_sub_cancel b a⟩⟩

/-- Scalar quantifier characterization of `SetLeL` on `ℝ` with `C = [0, ∞)`. -/
theorem setLeL_Ici_zero_iff {A B : Set ℝ} :
    SetLeL (Set.Ici (0 : ℝ)) A B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b := by
  simp_rw [setLeL_iff_forall_exists_coneLe, coneLe_Ici_zero_iff]

/-- Scalar quantifier characterization of `SetLeU` on `ℝ` with `C = [0, ∞)`. -/
theorem setLeU_Ici_zero_iff {A B : Set ℝ} :
    SetLeU (Set.Ici (0 : ℝ)) A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := by
  simp_rw [setLeU_iff_forall_exists_coneLe, coneLe_Ici_zero_iff]

/-- The empty set is a top element for `SetLeL C`. -/
theorem setLeL_empty_right {Z : Type*} [Add Z] (C A : Set Z) : SetLeL C A ∅ :=
  Set.empty_subset _

/-- The empty set is a bottom element for `SetLeU C`. -/
theorem setLeU_empty_left {Z : Type*} [Sub Z] (C B : Set Z) : SetLeU C ∅ B :=
  Set.empty_subset _

/-- Only the empty set lies above `∅` under `SetLeL C` in reverse (`∅ ≤_C^l B → B = ∅`). -/
theorem eq_empty_of_empty_setLeL {Z : Type*} [Add Z] {C B : Set Z} (h : SetLeL C ∅ B) :
    B = ∅ := by
  rw [setLeL_iff_subset_add, Set.empty_add] at h
  exact Set.eq_empty_of_subset h rfl

/-- Only the empty set lies below `∅` under `SetLeU C` (`A ≤_C^u ∅ → A = ∅`). -/
theorem eq_empty_of_setLeU_empty {Z : Type*} [Sub Z] {C A : Set Z} (h : SetLeU C A ∅) :
    A = ∅ := by
  rw [setLeU_iff_subset_sub, Set.empty_sub] at h
  exact Set.eq_empty_of_subset h rfl

/-- Reflexivity of `SetLeL C` whenever `0 ∈ C`. -/
theorem setLeL_refl {Z : Type*} [AddGroup Z] {C : Set Z} (h0 : (0 : Z) ∈ C) (A : Set Z) :
    SetLeL C A A := fun a ha ↦ ⟨a, ha, 0, h0, add_zero a⟩

/-- Transitivity of `SetLeL C` whenever `C` is closed under addition. -/
theorem setLeL_trans {Z : Type*} [AddCommGroup Z] {C : Set Z}
    (hadd : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) {A B D : Set Z}
    (hAB : SetLeL C A B) (hBD : SetLeL C B D) : SetLeL C A D := by
  rw [setLeL_iff_forall_exists_coneLe] at hAB hBD ⊢
  intro d hd
  obtain ⟨b, hb, hbd⟩ := hBD d hd
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, coneLe_trans hadd hab hbd⟩

/-- Reflexivity of `SetLeU C` whenever `0 ∈ C`. -/
theorem setLeU_refl {Z : Type*} [AddGroup Z] {C : Set Z} (h0 : (0 : Z) ∈ C) (A : Set Z) :
    SetLeU C A A := fun a ha ↦ ⟨a, ha, 0, h0, sub_zero a⟩

/-- Transitivity of `SetLeU C` whenever `C` is closed under addition. -/
theorem setLeU_trans {Z : Type*} [AddCommGroup Z] {C : Set Z}
    (hadd : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) {A B D : Set Z}
    (hAB : SetLeU C A B) (hBD : SetLeU C B D) : SetLeU C A D := by
  rw [setLeU_iff_forall_exists_coneLe] at hAB hBD ⊢
  intro a ha
  obtain ⟨b, hb, hab⟩ := hAB a ha
  obtain ⟨d, hd, hbd⟩ := hBD b hb
  exact ⟨d, hd, coneLe_trans hadd hab hbd⟩

/-- Negation duality between Kuroiwa's upper and lower set relations:
`A ≤_C^u B ↔ (-B) ≤_C^l (-A)`. -/
theorem setLeU_iff_setLeL_neg {Z : Type*} [AddCommGroup Z] {C A B : Set Z} :
    SetLeU C A B ↔ SetLeL C (-B) (-A) := by
  rw [setLeU_iff_forall_exists_coneLe, setLeL_iff_forall_exists_coneLe]
  constructor
  · intro h x hx
    obtain ⟨b, hb, hxb⟩ := h (-x) (Set.mem_neg.mp hx)
    refine ⟨-b, Set.neg_mem_neg.mpr hb, ?_⟩
    rw [coneLe_iff] at hxb ⊢
    rwa [show x - -b = b - -x by abel]
  · intro h a ha
    obtain ⟨y, hy, hay⟩ := h (-a) (Set.neg_mem_neg.mpr ha)
    refine ⟨-y, Set.mem_neg.mp hy, ?_⟩
    rw [coneLe_iff] at hay ⊢
    rwa [show -y - a = -a - y by abel]

/-- On singletons, `SetLeL C {a} {b}` reduces to `coneLe C a b`. -/
theorem setLeL_singleton_iff {Z : Type*} [AddCommGroup Z] {C : Set Z} {a b : Z} :
    SetLeL C {a} {b} ↔ coneLe C a b := by
  rw [setLeL_iff_forall_exists_coneLe]
  simp only [Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- On singletons, `SetLeU C {a} {b}` reduces to `coneLe C a b`. -/
theorem setLeU_singleton_iff {Z : Type*} [AddCommGroup Z] {C : Set Z} {a b : Z} :
    SetLeU C {a} {b} ↔ coneLe C a b := by
  rw [setLeU_iff_forall_exists_coneLe]
  simp only [Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- Explicit failure of antisymmetry for `SetLeL (Set.Ici 0)` on `ℝ`: `[0, 1]` and `[0, 2]` are
mutually related under `SetLeL (Set.Ici 0)` yet `[0, 1] ≠ [0, 2]`. -/
theorem setLeL_Icc_zero_one_zero_two :
    SetLeL (Set.Ici (0 : ℝ)) (Set.Icc 0 1) (Set.Icc 0 2) ∧
      SetLeL (Set.Ici (0 : ℝ)) (Set.Icc 0 2) (Set.Icc 0 1) ∧
      Set.Icc (0 : ℝ) 1 ≠ Set.Icc 0 2 := by
  refine ⟨setLeL_Ici_zero_iff.mpr fun b hb ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hb.1⟩,
    setLeL_Ici_zero_iff.mpr fun a ha ↦ ⟨0, ⟨le_rfl, by norm_num⟩, ha.1⟩, ?_⟩
  intro h
  have hmem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := h ▸ ⟨by norm_num, le_rfl⟩
  linarith [hmem.2]

/-- Explicit failure of antisymmetry for `SetLeU (Set.Ici 0)` on `ℝ`: `[0, 1]` and `[-1, 1]` are
mutually related under `SetLeU (Set.Ici 0)` yet `[0, 1] ≠ [-1, 1]`. -/
theorem setLeU_Icc_zero_one_neg_one_one :
    SetLeU (Set.Ici (0 : ℝ)) (Set.Icc 0 1) (Set.Icc (-1) 1) ∧
      SetLeU (Set.Ici (0 : ℝ)) (Set.Icc (-1) 1) (Set.Icc 0 1) ∧
      Set.Icc (0 : ℝ) 1 ≠ Set.Icc (-1) 1 := by
  refine ⟨setLeU_Ici_zero_iff.mpr fun a ha ↦ ⟨1, ⟨by norm_num, le_rfl⟩, ha.2⟩,
    setLeU_Ici_zero_iff.mpr fun b hb ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, hb.2⟩, ?_⟩
  intro h
  have hmem : (-1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := h.symm ▸ ⟨le_rfl, by norm_num⟩
  linarith [hmem.1]

/-- A set `A` is an `l`-minimal element of a family `𝒜 ⊆ 𝒫(Z)` if `A ∈ 𝒜` and every `B ∈ 𝒜`
satisfying `SetLeL C B A` also satisfies `SetLeL C A B`. -/
@[expose] def IsLMinimalElem {Z : Type*} [Add Z] (C : Set Z) (𝒜 : Set (Set Z))
    (A : Set Z) : Prop :=
  A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeL C B A → SetLeL C A B

theorem isLMinimalElem_def {Z : Type*} [Add Z] (C : Set Z) (𝒜 : Set (Set Z)) (A : Set Z) :
    IsLMinimalElem C 𝒜 A = (A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeL C B A → SetLeL C A B) := rfl

@[grind =]
theorem isLMinimalElem_iff {Z : Type*} [Add Z] {C : Set Z} {𝒜 : Set (Set Z)} {A : Set Z} :
    IsLMinimalElem C 𝒜 A ↔ A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeL C B A → SetLeL C A B := .rfl

/-- A set `A` is a `u`-minimal element of a family `𝒜 ⊆ 𝒫(Z)` if `A ∈ 𝒜` and every `B ∈ 𝒜`
satisfying `SetLeU C B A` also satisfies `SetLeU C A B`. -/
@[expose] def IsUMinimalElem {Z : Type*} [Sub Z] (C : Set Z) (𝒜 : Set (Set Z))
    (A : Set Z) : Prop :=
  A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeU C B A → SetLeU C A B

theorem isUMinimalElem_def {Z : Type*} [Sub Z] (C : Set Z) (𝒜 : Set (Set Z)) (A : Set Z) :
    IsUMinimalElem C 𝒜 A = (A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeU C B A → SetLeU C A B) := rfl

@[grind =]
theorem isUMinimalElem_iff {Z : Type*} [Sub Z] {C : Set Z} {𝒜 : Set (Set Z)} {A : Set Z} :
    IsUMinimalElem C 𝒜 A ↔ A ∈ 𝒜 ∧ ∀ B ∈ 𝒜, SetLeU C B A → SetLeU C A B := .rfl

end KuroiwaSetOrder

/-! ### Global and local solution concepts for set-valued optimization -/

section SolutionConcepts

/-- `(x₀, y₀)` is a global vector solution of `min_{x ∈ S} G(x)` with respect to `C` if `x₀ ∈ S`,
`y₀ ∈ G x₀`, and `y₀` is `C`-minimal in the image union `⋃ x ∈ S, G x`. -/
@[expose] def IsGlobalVectorSol {X Z : Type*} [Sub Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) (y₀ : Z) : Prop :=
  x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ IsConeMinimal C (⋃ x ∈ S, G x) y₀

theorem isGlobalVectorSol_def {X Z : Type*} [Sub Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) (y₀ : Z) :
    IsGlobalVectorSol C S G x₀ y₀ =
      (x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ IsConeMinimal C (⋃ x ∈ S, G x) y₀) := rfl

@[grind =]
theorem isGlobalVectorSol_iff {X Z : Type*} [Sub Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} {y₀ : Z} :
    IsGlobalVectorSol C S G x₀ y₀ ↔
      x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ IsConeMinimal C (⋃ x ∈ S, G x) y₀ := .rfl

/-- Elementwise unpacking of `IsGlobalVectorSol` avoiding explicit set-union membership. -/
theorem isGlobalVectorSol_iff_forall {X Z : Type*} [Sub Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} {y₀ : Z} :
    IsGlobalVectorSol C S G x₀ y₀ ↔
      x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ ∀ x ∈ S, ∀ y ∈ G x, coneLe C y y₀ → coneLe C y₀ y := by
  rw [isGlobalVectorSol_iff, isConeMinimal_iff]
  refine ⟨fun ⟨hx₀, hy₀, _, hmin⟩ ↦ ⟨hx₀, hy₀, fun x hx y hy ↦ hmin y (Set.mem_biUnion hx hy)⟩,
    fun ⟨hx₀, hy₀, hmin⟩ ↦ ⟨hx₀, hy₀, Set.mem_biUnion hx₀ hy₀, fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
  exact hmin x hx y hyx

/-- `x₀` is a global `l`-minimal solution of `min_{x ∈ S} G(x)` if `x₀ ∈ S` and every `x ∈ S`
satisfying `SetLeL C (G x) (G x₀)` also satisfies `SetLeL C (G x₀) (G x)`. -/
@[expose] def IsGlobalLMinimalSol {X Z : Type*} [Add Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x)

theorem isGlobalLMinimalSol_def {X Z : Type*} [Add Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) :
    IsGlobalLMinimalSol C S G x₀ =
      (x₀ ∈ S ∧ ∀ x ∈ S, SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x)) := rfl

@[grind =]
theorem isGlobalLMinimalSol_iff {X Z : Type*} [Add Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} :
    IsGlobalLMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∀ x ∈ S, SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x) := .rfl

/-- For `x₀ ∈ S`, `IsGlobalLMinimalSol C S G x₀` is equivalent to `IsLMinimalElem` of `G x₀` in
the image family `G '' S`. -/
theorem isGlobalLMinimalSol_iff_isLMinimalElem_image {X Z : Type*} [Add Z] {C : Set Z} {S : Set X}
    {G : X → Set Z} {x₀ : X} (hx₀ : x₀ ∈ S) :
    IsGlobalLMinimalSol C S G x₀ ↔ IsLMinimalElem C (G '' S) (G x₀) := by
  rw [isGlobalLMinimalSol_iff, isLMinimalElem_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨x₀, hx₀, rfl⟩, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hx₀, fun x hx ↦ h (G x) ⟨x, hx, rfl⟩⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- `x₀` is a global `u`-minimal solution of `min_{x ∈ S} G(x)` if `x₀ ∈ S` and every `x ∈ S`
satisfying `SetLeU C (G x) (G x₀)` also satisfies `SetLeU C (G x₀) (G x)`. -/
@[expose] def IsGlobalUMinimalSol {X Z : Type*} [Sub Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x)

theorem isGlobalUMinimalSol_def {X Z : Type*} [Sub Z] (C : Set Z) (S : Set X) (G : X → Set Z)
    (x₀ : X) :
    IsGlobalUMinimalSol C S G x₀ =
      (x₀ ∈ S ∧ ∀ x ∈ S, SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x)) := rfl

@[grind =]
theorem isGlobalUMinimalSol_iff {X Z : Type*} [Sub Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} :
    IsGlobalUMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∀ x ∈ S, SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x) := .rfl

/-- For `x₀ ∈ S`, `IsGlobalUMinimalSol C S G x₀` is equivalent to `IsUMinimalElem` of `G x₀` in
the image family `G '' S`. -/
theorem isGlobalUMinimalSol_iff_isUMinimalElem_image {X Z : Type*} [Sub Z] {C : Set Z} {S : Set X}
    {G : X → Set Z} {x₀ : X} (hx₀ : x₀ ∈ S) :
    IsGlobalUMinimalSol C S G x₀ ↔ IsUMinimalElem C (G '' S) (G x₀) := by
  rw [isGlobalUMinimalSol_iff, isUMinimalElem_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨x₀, hx₀, rfl⟩, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hx₀, fun x hx ↦ h (G x) ⟨x, hx, rfl⟩⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- `(x₀, y₀)` is a local vector solution of `min_{x ∈ S} G(x)` if `x₀ ∈ S`, `y₀ ∈ G x₀`, and
there exists `ε > 0` such that `y₀` is `C`-minimal in `⋃ x ∈ S ∩ Metric.ball x₀ ε, G x`. -/
@[expose] def IsLocalVectorSol {X Z : Type*} [PseudoMetricSpace X] [Sub Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) (y₀ : Z) : Prop :=
  x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ ∃ ε > 0, IsConeMinimal C (⋃ x ∈ S ∩ Metric.ball x₀ ε, G x) y₀

theorem isLocalVectorSol_def {X Z : Type*} [PseudoMetricSpace X] [Sub Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) (y₀ : Z) :
    IsLocalVectorSol C S G x₀ y₀ =
      (x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ ∃ ε > 0, IsConeMinimal C (⋃ x ∈ S ∩ Metric.ball x₀ ε, G x) y₀) := rfl

@[grind =]
theorem isLocalVectorSol_iff {X Z : Type*} [PseudoMetricSpace X] [Sub Z] {C : Set Z} {S : Set X}
    {G : X → Set Z} {x₀ : X} {y₀ : Z} :
    IsLocalVectorSol C S G x₀ y₀ ↔
      x₀ ∈ S ∧ y₀ ∈ G x₀ ∧ ∃ ε > 0, IsConeMinimal C (⋃ x ∈ S ∩ Metric.ball x₀ ε, G x) y₀ := .rfl

/-- `x₀` is a local `l`-minimal solution of `min_{x ∈ S} G(x)` if `x₀ ∈ S` and there exists
`ε > 0` such that `SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x)` for all
`x ∈ S ∩ Metric.ball x₀ ε`. -/
@[expose] def IsLocalLMinimalSol {X Z : Type*} [PseudoMetricSpace X] [Add Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε, SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x)

theorem isLocalLMinimalSol_def {X Z : Type*} [PseudoMetricSpace X] [Add Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) :
    IsLocalLMinimalSol C S G x₀ =
      (x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
        SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x)) := rfl

@[grind =]
theorem isLocalLMinimalSol_iff {X Z : Type*} [PseudoMetricSpace X] [Add Z] {C : Set Z} {S : Set X}
    {G : X → Set Z} {x₀ : X} :
    IsLocalLMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
        SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x) := .rfl

/-- `x₀` is a local `u`-minimal solution of `min_{x ∈ S} G(x)` if `x₀ ∈ S` and there exists
`ε > 0` such that `SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x)` for all
`x ∈ S ∩ Metric.ball x₀ ε`. -/
@[expose] def IsLocalUMinimalSol {X Z : Type*} [PseudoMetricSpace X] [Sub Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε, SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x)

theorem isLocalUMinimalSol_def {X Z : Type*} [PseudoMetricSpace X] [Sub Z] (C : Set Z) (S : Set X)
    (G : X → Set Z) (x₀ : X) :
    IsLocalUMinimalSol C S G x₀ =
      (x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
        SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x)) := rfl

@[grind =]
theorem isLocalUMinimalSol_iff {X Z : Type*} [PseudoMetricSpace X] [Sub Z] {C : Set Z} {S : Set X}
    {G : X → Set Z} {x₀ : X} :
    IsLocalUMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
        SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x) := .rfl

/-- Every global vector solution is a local vector solution. -/
theorem IsGlobalVectorSol.isLocalVectorSol {X Z : Type*} [PseudoMetricSpace X] [Sub Z]
    {C : Set Z} {S : Set X} {G : X → Set Z} {x₀ : X} {y₀ : Z}
    (h : IsGlobalVectorSol C S G x₀ y₀) : IsLocalVectorSol C S G x₀ y₀ := by
  refine ⟨h.1, h.2.1, 1, zero_lt_one, h.2.2.mono_subset ?_ ?_⟩
  · exact Set.biUnion_mono Set.inter_subset_left fun _ _ ↦ Set.Subset.rfl
  · exact Set.mem_biUnion ⟨h.1, Metric.mem_ball_self zero_lt_one⟩ h.2.1

/-- Every global `l`-minimal solution is a local `l`-minimal solution. -/
theorem IsGlobalLMinimalSol.isLocalLMinimalSol {X Z : Type*} [PseudoMetricSpace X] [Add Z]
    {C : Set Z} {S : Set X} {G : X → Set Z} {x₀ : X}
    (h : IsGlobalLMinimalSol C S G x₀) : IsLocalLMinimalSol C S G x₀ :=
  ⟨h.1, 1, zero_lt_one, fun x hx ↦ h.2 x hx.1⟩

/-- Every global `u`-minimal solution is a local `u`-minimal solution. -/
theorem IsGlobalUMinimalSol.isLocalUMinimalSol {X Z : Type*} [PseudoMetricSpace X] [Sub Z]
    {C : Set Z} {S : Set X} {G : X → Set Z} {x₀ : X}
    (h : IsGlobalUMinimalSol C S G x₀) : IsLocalUMinimalSol C S G x₀ :=
  ⟨h.1, 1, zero_lt_one, fun x hx ↦ h.2 x hx.1⟩

end SolutionConcepts

section SeminormedBalls
variable {X : Type*} [SeminormedAddCommGroup X]

/-- Norm-ball characterization of `IsLocalVectorSol` in a seminormed group. -/
theorem isLocalVectorSol_iff_norm {Z : Type*} [Sub Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} {y₀ : Z} :
    IsLocalVectorSol C S G x₀ y₀ ↔
      x₀ ∈ S ∧ y₀ ∈ G x₀ ∧
        ∃ ε > 0, ∀ x ∈ S, ‖x - x₀‖ < ε → ∀ y ∈ G x, coneLe C y y₀ → coneLe C y₀ y := by
  rw [isLocalVectorSol_iff]
  refine ⟨fun ⟨hx₀, hy₀, ε, hε, _, hmin⟩ ↦ ⟨hx₀, hy₀, ε, hε, fun x hx hnorm y hy ↦
      hmin y (Set.mem_biUnion ⟨hx, by rwa [Metric.mem_ball, dist_eq_norm]⟩ hy)⟩,
    fun ⟨hx₀, hy₀, ε, hε, hmin⟩ ↦ ⟨hx₀, hy₀, ε, hε,
      Set.mem_biUnion ⟨hx₀, Metric.mem_ball_self hε⟩ hy₀, fun y hy ↦ ?_⟩⟩
  obtain ⟨x, ⟨hx, hball⟩, hyx⟩ := Set.mem_iUnion₂.mp hy
  rw [Metric.mem_ball, dist_eq_norm] at hball
  exact hmin x hx hball y hyx

/-- Norm-ball characterization of `IsLocalLMinimalSol` in a seminormed group. -/
theorem isLocalLMinimalSol_iff_norm {Z : Type*} [Add Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} :
    IsLocalLMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S, ‖x - x₀‖ < ε → SetLeL C (G x) (G x₀) → SetLeL C (G x₀) (G x) := by
  rw [isLocalLMinimalSol_iff]
  refine and_congr_right' (exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · intro h x hx hnorm
    exact h x ⟨hx, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  · intro h x hx
    have hnorm : ‖x - x₀‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hx.2
    exact h x hx.1 hnorm

/-- Norm-ball characterization of `IsLocalUMinimalSol` in a seminormed group. -/
theorem isLocalUMinimalSol_iff_norm {Z : Type*} [Sub Z] {C : Set Z} {S : Set X} {G : X → Set Z}
    {x₀ : X} :
    IsLocalUMinimalSol C S G x₀ ↔
      x₀ ∈ S ∧ ∃ ε > 0, ∀ x ∈ S, ‖x - x₀‖ < ε → SetLeU C (G x) (G x₀) → SetLeU C (G x₀) (G x) := by
  rw [isLocalUMinimalSol_iff]
  refine and_congr_right' (exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · intro h x hx hnorm
    exact h x ⟨hx, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  · intro h x hx
    have hnorm : ‖x - x₀‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hx.2
    exact h x hx.1 hnorm

end SeminormedBalls

/-! ### Scalar extended-real (`EReal`) calculus for `[0, ∞)` set orders -/

section ScalarEReal

/-- Universal infimum monotonicity in `EReal`: `A ≤_{[0, ∞)}^l B` implies `inf A ≤ inf B` for all
subsets `A, B : Set ℝ` (empty or nonempty, bounded or unbounded). -/
theorem sInf_coe_le_of_setLeL_Ici_zero {A B : Set ℝ}
    (h : SetLeL (Set.Ici (0 : ℝ)) A B) :
    sInf ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' B) := by
  refine le_sInf ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨a, ha, hab⟩ := setLeL_Ici_zero_iff.mp h b hb
  exact (sInf_le (Set.mem_image_of_mem _ ha)).trans (EReal.coe_le_coe_iff.mpr hab)

/-- Universal supremum monotonicity in `EReal`: `A ≤_{[0, ∞)}^u B` implies `sup A ≤ sup B` for all
subsets `A, B : Set ℝ` (empty or nonempty, bounded or unbounded). -/
theorem sSup_coe_le_of_setLeU_Ici_zero {A B : Set ℝ}
    (h : SetLeU (Set.Ici (0 : ℝ)) A B) :
    sSup ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' B) := by
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hab⟩ := setLeU_Ici_zero_iff.mp h a ha
  exact (EReal.coe_le_coe_iff.mpr hab).trans (le_sSup (Set.mem_image_of_mem _ hb))

/-- Strict infimum inequality in `EReal` implies `SetLeL (Set.Ici 0) A B`. -/
theorem setLeL_Ici_zero_of_sInf_coe_lt {A B : Set ℝ}
    (h : sInf ((fun r : ℝ ↦ (r : EReal)) '' A) < sInf ((fun r : ℝ ↦ (r : EReal)) '' B)) :
    SetLeL (Set.Ici (0 : ℝ)) A B := by
  rw [setLeL_Ici_zero_iff]
  intro b hb
  have hlt : sInf ((fun r : ℝ ↦ (r : EReal)) '' A) < (b : EReal) :=
    h.trans_le (sInf_le (Set.mem_image_of_mem _ hb))
  obtain ⟨_, ⟨a, ha, rfl⟩, hab⟩ := sInf_lt_iff.mp hlt
  exact ⟨a, ha, (EReal.coe_lt_coe_iff.mp hab).le⟩

/-- Strict supremum inequality in `EReal` implies `SetLeU (Set.Ici 0) A B`. -/
theorem setLeU_Ici_zero_of_sSup_coe_lt {A B : Set ℝ}
    (h : sSup ((fun r : ℝ ↦ (r : EReal)) '' A) < sSup ((fun r : ℝ ↦ (r : EReal)) '' B)) :
    SetLeU (Set.Ici (0 : ℝ)) A B := by
  rw [setLeU_Ici_zero_iff]
  intro a ha
  have hlt : (a : EReal) < sSup ((fun r : ℝ ↦ (r : EReal)) '' B) :=
    (le_sSup (Set.mem_image_of_mem _ ha)).trans_lt h
  obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := lt_sSup_iff.mp hlt
  exact ⟨b, hb, (EReal.coe_lt_coe_iff.mp hab).le⟩

/-- Lower attainment criterion: if `a₀ ∈ A` satisfies `(a₀ : EReal) ≤ inf B`, then
`SetLeL (Set.Ici 0) A B`. -/
theorem setLeL_Ici_zero_of_mem_of_coe_le_sInf {A B : Set ℝ} {a₀ : ℝ}
    (ha₀ : a₀ ∈ A) (hle : (a₀ : EReal) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' B)) :
    SetLeL (Set.Ici (0 : ℝ)) A B := by
  rw [setLeL_Ici_zero_iff]
  intro b hb
  exact ⟨a₀, ha₀, EReal.coe_le_coe_iff.mp (hle.trans (sInf_le (Set.mem_image_of_mem _ hb)))⟩

/-- Upper attainment criterion: if `b₀ ∈ B` satisfies `sup A ≤ (b₀ : EReal)`, then
`SetLeU (Set.Ici 0) A B`. -/
theorem setLeU_Ici_zero_of_mem_of_sSup_le_coe {A B : Set ℝ} {b₀ : ℝ}
    (hb₀ : b₀ ∈ B) (hle : sSup ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ (b₀ : EReal)) :
    SetLeU (Set.Ici (0 : ℝ)) A B := by
  rw [setLeU_Ici_zero_iff]
  intro a ha
  exact ⟨b₀, hb₀, EReal.coe_le_coe_iff.mp ((le_sSup (Set.mem_image_of_mem _ ha)).trans hle)⟩

/-- Strict non-attainment criterion for `SetLeL`: if `inf A ≤ inf B` and no `b ∈ B` attains
`inf B`, then `SetLeL (Set.Ici 0) A B`. -/
theorem setLeL_Ici_zero_of_sInf_coe_le_of_forall_gt {A B : Set ℝ}
    (hle : sInf ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' B))
    (hstrict : ∀ b ∈ B, sInf ((fun r : ℝ ↦ (r : EReal)) '' B) < (b : EReal)) :
    SetLeL (Set.Ici (0 : ℝ)) A B := by
  rw [setLeL_Ici_zero_iff]
  intro b hb
  obtain ⟨_, ⟨a, ha, rfl⟩, hab⟩ := sInf_lt_iff.mp (hle.trans_lt (hstrict b hb))
  exact ⟨a, ha, (EReal.coe_lt_coe_iff.mp hab).le⟩

/-- Strict non-attainment criterion for `SetLeU`: if `sup A ≤ sup B` and no `a ∈ A` attains
`sup A`, then `SetLeU (Set.Ici 0) A B`. -/
theorem setLeU_Ici_zero_of_sSup_coe_le_of_forall_lt {A B : Set ℝ}
    (hle : sSup ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' B))
    (hstrict : ∀ a ∈ A, (a : EReal) < sSup ((fun r : ℝ ↦ (r : EReal)) '' A)) :
    SetLeU (Set.Ici (0 : ℝ)) A B := by
  rw [setLeU_Ici_zero_iff]
  intro a ha
  obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := lt_sSup_iff.mp ((hstrict a ha).trans_le hle)
  exact ⟨b, hb, (EReal.coe_lt_coe_iff.mp hab).le⟩

/-- Closed-set converse for `SetLeL`: whenever `A ⊆ ℝ` is closed (empty or nonempty, bounded or
unbounded), `inf A ≤ inf B` in `EReal` implies `SetLeL (Set.Ici 0) A B`. -/
theorem setLeL_Ici_zero_of_sInf_coe_le_of_isClosed {A B : Set ℝ}
    (hA : IsClosed A)
    (hle : sInf ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' B)) :
    SetLeL (Set.Ici (0 : ℝ)) A B := by
  rw [setLeL_Ici_zero_iff]
  intro b hb
  have hInfA_le : sInf ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ (b : EReal) :=
    hle.trans (sInf_le (Set.mem_image_of_mem _ hb))
  have hAne : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Set.image_empty, sInf_empty, top_le_iff, EReal.coe_ne_top] at hInfA_le
  by_cases hAbdd : BddBelow A
  · refine ⟨sInf A, hA.csInf_mem hAne hAbdd, ?_⟩
    have hcoe_le : ((sInf A : ℝ) : EReal) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' A) := by
      refine le_sInf ?_
      rintro _ ⟨a, ha, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le hAbdd ha)
    exact EReal.coe_le_coe_iff.mp (hcoe_le.trans hInfA_le)
  · rw [not_bddBelow_iff] at hAbdd
    obtain ⟨a, ha, hab⟩ := hAbdd b
    exact ⟨a, ha, hab.le⟩

/-- Closed-set converse for `SetLeU`: whenever `B ⊆ ℝ` is closed (empty or nonempty, bounded or
unbounded), `sup A ≤ sup B` in `EReal` implies `SetLeU (Set.Ici 0) A B`. -/
theorem setLeU_Ici_zero_of_sSup_coe_le_of_isClosed {A B : Set ℝ}
    (hB : IsClosed B)
    (hle : sSup ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' B)) :
    SetLeU (Set.Ici (0 : ℝ)) A B := by
  rw [setLeU_Ici_zero_iff]
  intro a ha
  have ha_le_SupB : (a : EReal) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' B) :=
    (le_sSup (Set.mem_image_of_mem _ ha)).trans hle
  have hBne : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Set.image_empty, sSup_empty, le_bot_iff, EReal.coe_ne_bot] at ha_le_SupB
  by_cases hBbdd : BddAbove B
  · refine ⟨sSup B, hB.csSup_mem hBne hBbdd, ?_⟩
    have hSup_le : sSup ((fun r : ℝ ↦ (r : EReal)) '' B) ≤ ((sSup B : ℝ) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨b, hb, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (le_csSup hBbdd hb)
    exact EReal.coe_le_coe_iff.mp (ha_le_SupB.trans hSup_le)
  · rw [not_bddAbove_iff] at hBbdd
    obtain ⟨b, hb, hab⟩ := hBbdd a
    exact ⟨b, hb, hab.le⟩

/-- Exact characterization of `SetLeL (Set.Ici 0) A B` when `A` is closed in `ℝ`. -/
theorem setLeL_Ici_zero_iff_sInf_coe_le_of_isClosed {A B : Set ℝ} (hA : IsClosed A) :
    SetLeL (Set.Ici (0 : ℝ)) A B ↔
      sInf ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' B) :=
  ⟨sInf_coe_le_of_setLeL_Ici_zero, setLeL_Ici_zero_of_sInf_coe_le_of_isClosed hA⟩

/-- Exact characterization of `SetLeU (Set.Ici 0) A B` when `B` is closed in `ℝ`. -/
theorem setLeU_Ici_zero_iff_sSup_coe_le_of_isClosed {A B : Set ℝ} (hB : IsClosed B) :
    SetLeU (Set.Ici (0 : ℝ)) A B ↔
      sSup ((fun r : ℝ ↦ (r : EReal)) '' A) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' B) :=
  ⟨sSup_coe_le_of_setLeU_Ici_zero, setLeU_Ici_zero_of_sSup_coe_le_of_isClosed hB⟩

/-- Sharpness witness showing closedness of `A` cannot be omitted in
`setLeL_Ici_zero_of_sInf_coe_le_of_isClosed`: `A = (0, 1]` and `B = [0, 1]` satisfy
`inf A ≤ inf B` in `EReal`, yet `¬ SetLeL (Set.Ici 0) (0, 1] [0, 1]`. -/
theorem not_setLeL_Ici_zero_Ioc_Icc :
    sInf ((fun r : ℝ ↦ (r : EReal)) '' Set.Ioc 0 1) ≤
        sInf ((fun r : ℝ ↦ (r : EReal)) '' Set.Icc 0 1) ∧
      ¬ SetLeL (Set.Ici (0 : ℝ)) (Set.Ioc 0 1) (Set.Icc 0 1) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hle0 : sInf ((fun r : ℝ ↦ (r : EReal)) '' Set.Ioc 0 1) ≤ ((0 : ℝ) : EReal) := by
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨x, hx0, hxs⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
      have hm : min x 1 ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_min (EReal.coe_lt_coe_iff.mp hx0) zero_lt_one, min_le_right _ _⟩
      exact hxs.not_ge ((sInf_le (Set.mem_image_of_mem _ hm)).trans
        (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))
    refine hle0.trans (le_sInf ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hb.1
  · obtain ⟨a, ha, ha0⟩ := setLeL_Ici_zero_iff.mp h 0 ⟨le_rfl, zero_le_one⟩
    linarith [ha.1]

/-- Sharpness witness showing closedness of `B` cannot be omitted in
`setLeU_Ici_zero_of_sSup_coe_le_of_isClosed`: `A = [0, 1]` and `B = [0, 1)` satisfy
`sup A ≤ sup B` in `EReal`, yet `¬ SetLeU (Set.Ici 0) [0, 1] [0, 1)`. -/
theorem not_setLeU_Ici_zero_Icc_Ico :
    sSup ((fun r : ℝ ↦ (r : EReal)) '' Set.Icc 0 1) ≤
        sSup ((fun r : ℝ ↦ (r : EReal)) '' Set.Ico 0 1) ∧
      ¬ SetLeU (Set.Ici (0 : ℝ)) (Set.Icc 0 1) (Set.Ico 0 1) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have h1le : ((1 : ℝ) : EReal) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' Set.Ico 0 1) := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, hxs, hx1⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have hm : max x 0 ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_lt (EReal.coe_lt_coe_iff.mp hx1) zero_lt_one⟩
      exact hxs.not_ge ((EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans
        (le_sSup (Set.mem_image_of_mem _ hm)))
    refine (sSup_le ?_).trans h1le
    rintro _ ⟨a, ha, rfl⟩
    exact EReal.coe_le_coe_iff.mpr ha.2
  · obtain ⟨b, hb, h1b⟩ := setLeU_Ici_zero_iff.mp h 1 ⟨zero_le_one, le_rfl⟩
    linarith [hb.2]

/-- Every global `l`-minimal solution of a scalar set-valued problem minimizes the `EReal` infimum
value function globally over `S`. -/
theorem IsGlobalLMinimalSol.sInf_coe_le {X : Type*} {S : Set X} {G : X → Set ℝ} {x₀ : X}
    (h : IsGlobalLMinimalSol (Set.Ici (0 : ℝ)) S G x₀) {x : X} (hx : x ∈ S) :
    sInf ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' G x) := by
  by_contra hlt
  rw [not_le] at hlt
  have hle := h.2 x hx (setLeL_Ici_zero_of_sInf_coe_lt hlt)
  exact hlt.not_ge (sInf_coe_le_of_setLeL_Ici_zero hle)

/-- Every local `l`-minimal solution of a scalar set-valued problem minimizes the `EReal` infimum
value function on some metric ball around `x₀`. -/
theorem IsLocalLMinimalSol.exists_pos_sInf_coe_le {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {G : X → Set ℝ} {x₀ : X} (h : IsLocalLMinimalSol (Set.Ici (0 : ℝ)) S G x₀) :
    ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
      sInf ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' G x) := by
  obtain ⟨_, ε, hε, hloc⟩ := h
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hle := hloc x hx (setLeL_Ici_zero_of_sInf_coe_lt hlt)
  exact hlt.not_ge (sInf_coe_le_of_setLeL_Ici_zero hle)

/-- Every global `u`-minimal solution of a scalar set-valued problem minimizes the `EReal` supremum
value function globally over `S`. -/
theorem IsGlobalUMinimalSol.sSup_coe_le {X : Type*} {S : Set X} {G : X → Set ℝ} {x₀ : X}
    (h : IsGlobalUMinimalSol (Set.Ici (0 : ℝ)) S G x₀) {x : X} (hx : x ∈ S) :
    sSup ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' G x) := by
  by_contra hlt
  rw [not_le] at hlt
  have hle := h.2 x hx (setLeU_Ici_zero_of_sSup_coe_lt hlt)
  exact hlt.not_ge (sSup_coe_le_of_setLeU_Ici_zero hle)

/-- Every local `u`-minimal solution of a scalar set-valued problem minimizes the `EReal` supremum
value function on some metric ball around `x₀`. -/
theorem IsLocalUMinimalSol.exists_pos_sSup_coe_le {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {G : X → Set ℝ} {x₀ : X} (h : IsLocalUMinimalSol (Set.Ici (0 : ℝ)) S G x₀) :
    ∃ ε > 0, ∀ x ∈ S ∩ Metric.ball x₀ ε,
      sSup ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' G x) := by
  obtain ⟨_, ε, hε, hloc⟩ := h
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hle := hloc x hx (setLeU_Ici_zero_of_sSup_coe_lt hlt)
  exact hlt.not_ge (sSup_coe_le_of_setLeU_Ici_zero hle)

/-- Converse for global `l`-minimal optimality when `G x₀` is closed in `ℝ`. -/
theorem isGlobalLMinimalSol_Ici_zero_of_sInf_coe_le_of_isClosed {X : Type*} {S : Set X}
    {G : X → Set ℝ} {x₀ : X} (hx₀ : x₀ ∈ S) (hclosed : IsClosed (G x₀))
    (hmin : ∀ x ∈ S,
      sInf ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' G x)) :
    IsGlobalLMinimalSol (Set.Ici (0 : ℝ)) S G x₀ :=
  ⟨hx₀, fun x hx _ ↦ setLeL_Ici_zero_of_sInf_coe_le_of_isClosed hclosed (hmin x hx)⟩

/-- Converse for local `l`-minimal optimality when `G x₀` is closed in `ℝ`. -/
theorem isLocalLMinimalSol_Ici_zero_of_sInf_coe_le_of_isClosed {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {G : X → Set ℝ} {x₀ : X} (hx₀ : x₀ ∈ S) (hclosed : IsClosed (G x₀))
    {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ x ∈ S ∩ Metric.ball x₀ ε,
      sInf ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sInf ((fun r : ℝ ↦ (r : EReal)) '' G x)) :
    IsLocalLMinimalSol (Set.Ici (0 : ℝ)) S G x₀ :=
  ⟨hx₀, ε, hε, fun x hx _ ↦ setLeL_Ici_zero_of_sInf_coe_le_of_isClosed hclosed (hmin x hx)⟩

/-- Converse for global `u`-minimal optimality when `G` is closed-valued on `S`. -/
theorem isGlobalUMinimalSol_Ici_zero_of_sSup_coe_le_of_isClosed {X : Type*} {S : Set X}
    {G : X → Set ℝ} {x₀ : X} (hx₀ : x₀ ∈ S) (hclosed : ∀ x ∈ S, IsClosed (G x))
    (hmin : ∀ x ∈ S,
      sSup ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' G x)) :
    IsGlobalUMinimalSol (Set.Ici (0 : ℝ)) S G x₀ :=
  ⟨hx₀, fun x hx _ ↦ setLeU_Ici_zero_of_sSup_coe_le_of_isClosed (hclosed x hx) (hmin x hx)⟩

/-- Converse for local `u`-minimal optimality when `G` is closed-valued on
`S ∩ Metric.ball x₀ ε`. -/
theorem isLocalUMinimalSol_Ici_zero_of_sSup_coe_le_of_isClosed {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {G : X → Set ℝ} {x₀ : X} (hx₀ : x₀ ∈ S) {ε : ℝ} (hε : 0 < ε)
    (hclosed : ∀ x ∈ S ∩ Metric.ball x₀ ε, IsClosed (G x))
    (hmin : ∀ x ∈ S ∩ Metric.ball x₀ ε,
      sSup ((fun r : ℝ ↦ (r : EReal)) '' G x₀) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' G x)) :
    IsLocalUMinimalSol (Set.Ici (0 : ℝ)) S G x₀ :=
  ⟨hx₀, ε, hε, fun x hx _ ↦ setLeU_Ici_zero_of_sSup_coe_le_of_isClosed (hclosed x hx) (hmin x hx)⟩

end ScalarEReal

end PaperLib.Multiobjective
