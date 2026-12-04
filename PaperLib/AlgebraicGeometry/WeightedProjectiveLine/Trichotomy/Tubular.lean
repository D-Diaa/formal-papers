module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.Torsion
public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Domestic
import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Star

/-!
# Tubular Weight Sequences, Affine Star Diagrams, and Exact Dualizing Torsion Order

Tubular-branch theory for `PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy`:
torsion characterization `IsTubularWeight p ↔ IsOfFinAddOrder (StringGroup.dualizing p)`,
singularity and non-finite-type of the associated star Cartan matrix, complete normalized tubular
classification into $(2, 2, 2, 2)$, $(3, 3, 3)$, $(2, 4, 4)$, and $(2, 3, 6)$, bridges to
`TauCeti.AffineDynkinType` ($\tilde{D}_4$, $\tilde{E}_6$, $\tilde{E}_7$, $\tilde{E}_8$), and the
exact dualizing torsion order `addOrderOf (StringGroup.dualizing p) = lcmWeight p` with concrete
tubular witnesses.

## Main declarations

* `AlgebraicGeometry.isTubularWeight_iff_isOfFinAddOrder_dualizing`,
  `AlgebraicGeometry.det_starCartanMatrix_eq_zero_of_isTubularWeight`,
  `AlgebraicGeometry.not_isFiniteType_starCartanMatrix_of_isTubularWeight`
* `AlgebraicGeometry.isTubularWeight_fin_four_iff`,
  `AlgebraicGeometry.isTubularWeight_fin_three_iff`,
  `AlgebraicGeometry.isTubularWeight_iff_of_isNormalizedWeight`
* `AlgebraicGeometry.StarHasAffineCartanType`, `AlgebraicGeometry.starIndexEquivAffineD4`,
  `AlgebraicGeometry.starHasAffineCartanType_two_two_two_two`,
  `AlgebraicGeometry.starHasAffineCartanType_three_three_three`,
  `AlgebraicGeometry.starHasAffineCartanType_two_four_four`,
  `AlgebraicGeometry.starHasAffineCartanType_two_three_six`,
  `AlgebraicGeometry.exists_affineDynkinType_of_isTubularWeight`
* `AlgebraicGeometry.StringGroup.modProj_dualizing`,
  `AlgebraicGeometry.StringGroup.zsmul_dualizing_eq_zero_iff`,
  `AlgebraicGeometry.StringGroup.nsmul_dualizing_eq_zero_iff`,
  `AlgebraicGeometry.StringGroup.addOrderOf_dualizing_of_isTubularWeight`,
  `AlgebraicGeometry.addOrderOf_dualizing_two_two_two_two`,
  `AlgebraicGeometry.addOrderOf_dualizing_three_three_three`,
  `AlgebraicGeometry.addOrderOf_dualizing_two_four_four`,
  `AlgebraicGeometry.isTubularWeight_two_three_six`,
  `AlgebraicGeometry.addOrderOf_dualizing_two_three_six`
-/

public section

namespace AlgebraicGeometry

/-! ### 1. Tubular classification, affine star diagrams, and exact dualizing torsion order -/

section TubularClassificationAndOrder

private lemma sorted_fin_three_props {p : Fin 3 → ℕ} (hp : IsNormalizedWeight p) :
    let q : Fin 3 → ℕ := p ∘ Tuple.sort p
    IsNormalizedWeight q ∧ q 0 ≤ q 1 ∧ q 1 ≤ q 2 ∧ q = ![q 0, q 1, q 2] :=
  ⟨(isNormalizedWeight_comp_equiv p (Tuple.sort p)).mpr hp,
    Tuple.monotone_sort p (by decide), Tuple.monotone_sort p (by decide),
    by ext i; fin_cases i <;> rfl⟩

private lemma inv_le_of_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

/-- Characterization of tubular weight sequences (`0 < p i`): `p` is tubular iff `dualizing p` is
torsion. -/
theorem isTubularWeight_iff_isOfFinAddOrder_dualizing {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsTubularWeight p ↔ IsOfFinAddOrder (StringGroup.dualizing p) := by
  rw [isTubularWeight_iff_degree_dualizing_eq_zero hp, ← AddMonoidHom.mem_ker,
    StringGroup.mem_ker_degree_iff_isOfFinAddOrder hp]

/-- Every positive tubular weight sequence (`0 < p i`) has singular star Cartan matrix
(`det = 0`). -/
theorem det_starCartanMatrix_eq_zero_of_isTubularWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (htub : IsTubularWeight p) :
    (TauCeti.starCartanMatrix (armExcess p)).det = 0 := by
  have hcast := det_starCartanMatrix_armExcess hp
  rw [isTubularWeight_iff.mp htub, zero_mul] at hcast; exact_mod_cast hcast

/-- No positive tubular weight sequence (`0 < p i`) has a star Cartan matrix of finite
Cartan–Killing type. -/
theorem not_isFiniteType_starCartanMatrix_of_isTubularWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (htub : IsTubularWeight p) :
    ¬ TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess p)) := by
  rw [← isDomesticWeight_iff_isFiniteType_starCartanMatrix hp]; exact htub.not_isDomesticWeight

/-- The unique normalized four-arm tubular weight sequence is `![2, 2, 2, 2]`. -/
theorem isTubularWeight_fin_four_iff {p : Fin 4 → ℕ} (hp : IsNormalizedWeight p) :
    IsTubularWeight p ↔ p = ![2, 2, 2, 2] := by
  rw [isTubularWeight_iff, orbifoldEulerChar_fin_four]
  have hle : ∀ i : Fin 4, (p i : ℚ)⁻¹ ≤ 1 / 2 :=
    fun i ↦ by simpa using inv_le_of_nat_le (by decide) (isNormalizedWeight_iff.mp hp i)
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have h00 := hle 0; have h01 := hle 1; have h02 := hle 2; have h03 := hle 3
  have heq : ∀ i : Fin 4, (p i : ℚ)⁻¹ = 1 / 2 := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  ext i; have hi := heq i; have hp0 : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp.pos i).ne'
  have hp_val : p i = 2 := by exact_mod_cast (by field_simp [hp0] at hi; linarith : (p i : ℚ) = 2)
  fin_cases i <;> exact hp_val

/-- Normalized three-arm tubular sequences sort to `(3, 3, 3)`, `(2, 4, 4)`, or `(2, 3, 6)`. -/
theorem isTubularWeight_fin_three_iff {p : Fin 3 → ℕ} (hp : IsNormalizedWeight p) :
    IsTubularWeight p ↔ p ∘ Tuple.sort p = ![3, 3, 3] ∨ p ∘ Tuple.sort p = ![2, 4, 4] ∨
      p ∘ Tuple.sort p = ![2, 3, 6] := by
  obtain ⟨hq, h01, h12, hq_eq⟩ := sorted_fin_three_props hp
  set q : Fin 3 → ℕ := p ∘ Tuple.sort p
  rw [← isTubularWeight_comp_equiv p (Tuple.sort p)]
  change IsTubularWeight q ↔ q = ![3, 3, 3] ∨ q = ![2, 4, 4] ∨ q = ![2, 3, 6]
  rw [isTubularWeight_iff, orbifoldEulerChar_fin_three]
  refine ⟨fun h0 ↦ ?_, by rintro (h | h | h) <;> rw [h] <;> norm_num⟩
  have hq0 := isNormalizedWeight_iff.mp hq 0
  have hpos2 : (q 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hq.pos 2).ne'
  have hq03 : q 0 ≤ 3 := by
    by_contra h4
    have i0 := inv_le_of_nat_le (by decide) (by omega : 4 ≤ q 0)
    have i1 := inv_le_of_nat_le (by decide) (by omega : 4 ≤ q 1)
    have i2 := inv_le_of_nat_le (by decide) (by omega : 4 ≤ q 2)
    norm_num at i0 i1 i2; linarith
  interval_cases hq0v : q 0
  · have hq14 : q 1 ≤ 4 := by
      by_contra h5
      have i1 := inv_le_of_nat_le (by decide) (by omega : 5 ≤ q 1)
      have i2 := inv_le_of_nat_le (by decide) (by omega : 5 ≤ q 2)
      norm_num at h0 i1 i2; linarith
    interval_cases hq1v : q 1
    · linarith [inv_pos.mpr (Nat.cast_pos.mpr (hq.pos 2) : (0 : ℚ) < q 2),
        show (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 by norm_num]
    · have hinv6 : (q 2 : ℚ)⁻¹ = 1 / 6 := by norm_num at h0; linarith
      have hq2v : q 2 = 6 := by
        exact_mod_cast (by field_simp [hpos2] at hinv6; linarith : (q 2 : ℚ) = 6)
      exact Or.inr (Or.inr (hq_eq.trans (by rw [hq2v])))
    · have hinv4 : (q 2 : ℚ)⁻¹ = 1 / 4 := by norm_num at h0; linarith
      have hq2v : q 2 = 4 := by
        exact_mod_cast (by field_simp [hpos2] at hinv4; linarith : (q 2 : ℚ) = 4)
      exact Or.inr (Or.inl (hq_eq.trans (by rw [hq2v])))
  · have hq23 : q 2 = 3 := by
      by_contra hne
      have i1 := inv_le_of_nat_le (by decide) (by omega : 3 ≤ q 1)
      have i2 := inv_le_of_nat_le (by decide) (by omega : 4 ≤ q 2)
      norm_num at h0 i1 i2; linarith
    exact Or.inl (hq_eq.trans (by rw [show q 1 = 3 by omega, hq23]))

/-- Complete classification of normalized tubular weight sequences `p : Fin t → ℕ`. -/
theorem isTubularWeight_iff_of_isNormalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) :
    IsTubularWeight p ↔ (t = 4 ∧ ∀ i, p i = 2) ∨ ∃ ht : t = 3,
      let q : Fin 3 → ℕ := p ∘ finCongr ht.symm
      q ∘ Tuple.sort q = ![3, 3, 3] ∨ q ∘ Tuple.sort q = ![2, 4, 4] ∨
        q ∘ Tuple.sort q = ![2, 3, 6] := by
  refine ⟨fun htub ↦ ?_, ?_⟩
  · by_cases ht2 : t ≤ 2
    · exact absurd (isDomesticWeight_of_le_two hp.pos ht2) htub.not_isDomesticWeight
    · by_cases ht5 : 5 ≤ t
      · have ht5q : (5 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht5
        linarith [orbifoldEulerChar_le_two_sub_half_of_isNormalizedWeight hp,
          isTubularWeight_iff.mp htub]
      · rcases (by omega : t = 3 ∨ t = 4) with rfl | rfl
        · exact Or.inr ⟨rfl, (isTubularWeight_fin_three_iff hp).mp htub⟩
        · have hp4 := (isTubularWeight_fin_four_iff hp).mp htub
          exact Or.inl ⟨rfl, fun i ↦ by rw [hp4]; fin_cases i <;> rfl⟩
  · rintro (⟨rfl, h4⟩ | ⟨rfl, h3⟩)
    · exact (isTubularWeight_fin_four_iff hp).mpr (by ext i; fin_cases i <;> exact h4 _)
    · exact (isTubularWeight_fin_three_iff hp).mpr h3

/-- A star with arm lengths `ℓ` realizes the affine Dynkin diagram `T : TauCeti.AffineDynkinType`
when `TauCeti.starCartanMatrix ℓ` matches `T.cartanMatrix` under a vertex bijection. -/
def StarHasAffineCartanType {α : Type*} [DecidableEq α] (ℓ : α → ℕ)
    (T : TauCeti.AffineDynkinType) : Prop :=
  ∃ e : TauCeti.StarIndex ℓ ≃ Fin T.nodes,
    ∀ v w, TauCeti.starCartanMatrix ℓ v w = T.cartanMatrix (e v) (e w)

/-- Definitional unfolding of `StarHasAffineCartanType`. -/
theorem starHasAffineCartanType_def {α : Type*} [DecidableEq α] (ℓ : α → ℕ)
    (T : TauCeti.AffineDynkinType) : StarHasAffineCartanType ℓ T =
      (∃ e : TauCeti.StarIndex ℓ ≃ Fin T.nodes,
        ∀ v w, TauCeti.starCartanMatrix ℓ v w = T.cartanMatrix (e v) (e w)) := by rfl

/-- Characterization of `StarHasAffineCartanType ℓ T` by existence of a Cartan-preserving vertex
bijection. -/
@[grind =] theorem starHasAffineCartanType_iff {α : Type*} [DecidableEq α] (ℓ : α → ℕ)
    (T : TauCeti.AffineDynkinType) : StarHasAffineCartanType ℓ T ↔
      ∃ e : TauCeti.StarIndex ℓ ≃ Fin T.nodes,
        ∀ v w, TauCeti.starCartanMatrix ℓ v w = T.cartanMatrix (e v) (e w) := Iff.rfl

/-- `StarHasAffineCartanType` is preserved under reindexing arms by an equivalence `e : α ≃ β`. -/
theorem StarHasAffineCartanType.comp {α β : Type*} [DecidableEq α] [DecidableEq β] {m : β → ℕ}
    {T : TauCeti.AffineDynkinType} (h : StarHasAffineCartanType m T) (e : α ≃ β) :
    StarHasAffineCartanType (m ∘ e) T := by
  obtain ⟨f, hf⟩ := (starHasAffineCartanType_iff m T).mp h
  exact (starHasAffineCartanType_iff (m ∘ e) T).mpr ⟨(TauCeti.starIndexCongrArms e m).trans f,
    fun v w ↦ (TauCeti.starCartanMatrix_comp_apply e m v w).trans (hf _ _)⟩

/-- `StarHasAffineCartanType` is invariant under arm reindexing `e : α ≃ β`. -/
theorem starHasAffineCartanType_comp_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m : β → ℕ} {T : TauCeti.AffineDynkinType} (e : α ≃ β) :
    StarHasAffineCartanType (m ∘ e) T ↔ StarHasAffineCartanType m T :=
  ⟨fun h ↦ (show m = (m ∘ e) ∘ e.symm from funext fun _ ↦ by simp) ▸ h.comp e.symm,
    fun h ↦ h.comp e⟩

/-- Explicit vertex bijection identifying `![1, 1, 1, 1]` with the nodes of affine $\tilde{D}_4$. -/
def starIndexEquivAffineD4 :
    TauCeti.StarIndex (![1, 1, 1, 1] : Fin 4 → ℕ) ≃ Fin (TauCeti.AffineDynkinType.D 4).nodes where
  toFun | none => 1 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 2 | some ⟨2, _⟩ => 3 | some ⟨3, _⟩ => 4
  invFun
    | 0 => some ⟨0, ⟨0, by decide⟩⟩ | 1 => none | 2 => some ⟨1, ⟨0, by decide⟩⟩
    | 3 => some ⟨2, ⟨0, by decide⟩⟩ | 4 => some ⟨3, ⟨0, by decide⟩⟩
  left_inv | none => rfl | some ⟨i, s⟩ => by fin_cases i <;> fin_cases s <;> rfl
  right_inv v := by fin_cases v <;> rfl

/-- `starIndexEquivAffineD4` sends the central hub `none` to node `1` of $\tilde{D}_4$. -/
theorem starIndexEquivAffineD4_none :
    starIndexEquivAffineD4 none = 1 := by rfl

/-- `starIndexEquivAffineD4` sends the arm-`0` vertex to node `0` of $\tilde{D}_4$. -/
theorem starIndexEquivAffineD4_some_zero (s : Fin (![1, 1, 1, 1] 0)) :
    starIndexEquivAffineD4 (some ⟨0, s⟩) = 0 := by rfl

/-- `starIndexEquivAffineD4` sends the arm-`1` vertex to node `2` of $\tilde{D}_4$. -/
theorem starIndexEquivAffineD4_some_one (s : Fin (![1, 1, 1, 1] 1)) :
    starIndexEquivAffineD4 (some ⟨1, s⟩) = 2 := by rfl

/-- `starIndexEquivAffineD4` sends the arm-`2` vertex to node `3` of $\tilde{D}_4$. -/
theorem starIndexEquivAffineD4_some_two (s : Fin (![1, 1, 1, 1] 2)) :
    starIndexEquivAffineD4 (some ⟨2, s⟩) = 3 := by rfl

/-- `starIndexEquivAffineD4` sends the arm-`3` vertex to node `4` of $\tilde{D}_4$. -/
theorem starIndexEquivAffineD4_some_three (s : Fin (![1, 1, 1, 1] 3)) :
    starIndexEquivAffineD4 (some ⟨3, s⟩) = 4 := by rfl

/-- `starIndexEquivAffineD4.symm` sends node `0` of $\tilde{D}_4$ to the arm-`0` vertex. -/
theorem starIndexEquivAffineD4_symm_zero :
    starIndexEquivAffineD4.symm 0 = some ⟨0, ⟨0, by decide⟩⟩ := by rfl

/-- `starIndexEquivAffineD4.symm` sends node `1` of $\tilde{D}_4$ to the central hub `none`. -/
theorem starIndexEquivAffineD4_symm_one :
    starIndexEquivAffineD4.symm 1 = none := by rfl

/-- `starIndexEquivAffineD4.symm` sends node `2` of $\tilde{D}_4$ to the arm-`1` vertex. -/
theorem starIndexEquivAffineD4_symm_two :
    starIndexEquivAffineD4.symm 2 = some ⟨1, ⟨0, by decide⟩⟩ := by rfl

/-- `starIndexEquivAffineD4.symm` sends node `3` of $\tilde{D}_4$ to the arm-`2` vertex. -/
theorem starIndexEquivAffineD4_symm_three :
    starIndexEquivAffineD4.symm 3 = some ⟨2, ⟨0, by decide⟩⟩ := by rfl

/-- `starIndexEquivAffineD4.symm` sends node `4` of $\tilde{D}_4$ to the arm-`3` vertex. -/
theorem starIndexEquivAffineD4_symm_four :
    starIndexEquivAffineD4.symm 4 = some ⟨3, ⟨0, by decide⟩⟩ := by rfl

/-- The tubular weight sequence `![2, 2, 2, 2]` realizes affine Dynkin type $\tilde{D}_4$. -/
theorem starHasAffineCartanType_two_two_two_two :
    StarHasAffineCartanType (armExcess ![2, 2, 2, 2]) (TauCeti.AffineDynkinType.D 4) := by
  classical
  rw [show armExcess ![2, 2, 2, 2] = ![1, 1, 1, 1] by ext i; fin_cases i <;> simp,
    starHasAffineCartanType_iff]
  refine ⟨starIndexEquivAffineD4, fun v w ↦ ?_⟩
  have hadj : ∀ a b : Fin (TauCeti.AffineDynkinType.D 4).nodes,
      (TauCeti.AffineDynkinType.D 4).graph.Adj a b ↔
        ((a : ℕ) = 1 ∧ (b : ℕ) ≠ 1) ∨ ((b : ℕ) = 1 ∧ (a : ℕ) ≠ 1) := fun a b ↦
    (TauCeti.AffineDynkinType.graph_D_adj (le_rfl : 4 ≤ 4) (i := a) (j := b)).trans
      (by have ha : (a : ℕ) < 5 := a.isLt; have hb : (b : ℕ) < 5 := b.isLt; omega)
  have hcm : ∀ a b : Fin (TauCeti.AffineDynkinType.D 4).nodes,
      (TauCeti.AffineDynkinType.D 4).cartanMatrix a b =
        if a = b then 2 else if ((a : ℕ) = 1 ∧ (b : ℕ) ≠ 1) ∨ ((b : ℕ) = 1 ∧ (a : ℕ) ≠ 1)
        then -1 else 0 := fun a b ↦ by
    convert TauCeti.AffineDynkinType.cartanMatrix_apply
      (TauCeti.AffineDynkinType.isGraphical_D 4) a b using 1
    split_ifs
    all_goals first | rfl | exact absurd ((hadj a b).mpr ‹_›) ‹_› |
      exact absurd ((hadj a b).mp ‹_›) ‹_›
  rw [hcm]; rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩
  · simp [starIndexEquivAffineD4]
  · fin_cases j <;> fin_cases u <;> (simp only [TauCeti.starCartanMatrix_none_some]; decide)
  · fin_cases i <;> fin_cases s <;> (simp only [TauCeti.starCartanMatrix_some_none]; decide)
  · fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases u <;>
      (simp only [TauCeti.starCartanMatrix_some_some]; decide)

/-- The tubular weight sequence `![3, 3, 3]` realizes affine Dynkin type $\tilde{E}_6$. -/
theorem starHasAffineCartanType_three_three_three :
    StarHasAffineCartanType (armExcess ![3, 3, 3]) TauCeti.AffineDynkinType.E6 := by
  rw [show armExcess ![3, 3, 3] = ![2, 2, 2] by ext i; fin_cases i <;> simp,
    starHasAffineCartanType_iff]
  exact ⟨TauCeti.AffineDynkinType.starIndexEquivE6, fun v w ↦ by
    rw [TauCeti.AffineDynkinType.starCartanMatrix_two_two_two_eq_submatrix_E6,
      Matrix.submatrix_apply]⟩

/-- The tubular weight sequence `![2, 4, 4]` realizes affine Dynkin type $\tilde{E}_7$. -/
theorem starHasAffineCartanType_two_four_four :
    StarHasAffineCartanType (armExcess ![2, 4, 4]) TauCeti.AffineDynkinType.E7 := by
  rw [show armExcess ![2, 4, 4] = ![1, 3, 3] by ext i; fin_cases i <;> simp,
    starHasAffineCartanType_iff]
  exact ⟨TauCeti.AffineDynkinType.starIndexEquivE7, fun v w ↦ by
    rw [TauCeti.AffineDynkinType.starCartanMatrix_one_three_three_eq_submatrix_E7,
      Matrix.submatrix_apply]⟩

/-- The tubular weight sequence `![2, 3, 6]` realizes affine Dynkin type $\tilde{E}_8$. -/
theorem starHasAffineCartanType_two_three_six :
    StarHasAffineCartanType (armExcess ![2, 3, 6]) TauCeti.AffineDynkinType.E8 := by
  rw [show armExcess ![2, 3, 6] = ![1, 2, 5] by ext i; fin_cases i <;> simp,
    starHasAffineCartanType_iff]
  exact ⟨TauCeti.AffineDynkinType.starIndexEquivE8, fun v w ↦ by
    rw [TauCeti.AffineDynkinType.starCartanMatrix_one_two_five_eq_submatrix_E8,
      Matrix.submatrix_apply]⟩

/-- Negative witness for `StarHasAffineCartanType`: `![2, 2, 2, 2]` has 5 star vertices and
therefore does not realize affine Dynkin type $\tilde{E}_6$ (which has 7 nodes). -/
theorem not_starHasAffineCartanType_two_two_two_two_E6 :
    ¬ StarHasAffineCartanType (armExcess ![2, 2, 2, 2]) TauCeti.AffineDynkinType.E6 := by
  rintro ⟨e, _⟩
  have hcard := Fintype.card_congr e
  rw [card_starIndex_armExcess, Fin.sum_univ_four, Fintype.card_fin,
    TauCeti.AffineDynkinType.nodes_E6] at hcard
  norm_num at hcard

/-- Every positive tubular weight sequence realizes one of $\tilde{D}_4, \tilde{E}_6, \tilde{E}_7,
\tilde{E}_8$. -/
theorem exists_affineDynkinType_of_isTubularWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (htub : IsTubularWeight p) :
    ∃ T ∈ ({TauCeti.AffineDynkinType.D 4, .E6, .E7, .E8} : Set TauCeti.AffineDynkinType),
      StarHasAffineCartanType (armExcess p) T := by
  have hex : ∀ {r : ℕ} (q : Fin r → ℕ), IsNormalizedWeight q → IsTubularWeight q →
      ∃ T ∈ ({TauCeti.AffineDynkinType.D 4, .E6, .E7, .E8} : Set TauCeti.AffineDynkinType),
        StarHasAffineCartanType (armExcess q) T := by
    intro r q hq hqt
    rcases (isTubularWeight_iff_of_isNormalizedWeight hq).mp hqt with ⟨rfl, h4⟩ | ⟨rfl, h3⟩
    · exact ⟨.D 4, by simp,
        (show q = ![2, 2, 2, 2] by ext i; fin_cases i <;> exact h4 _) ▸
          starHasAffineCartanType_two_two_two_two⟩
    · have hb : ∀ T, StarHasAffineCartanType (armExcess (q ∘ Tuple.sort q)) T →
          StarHasAffineCartanType (armExcess q) T := fun _ hT ↦ by
        rwa [armExcess_comp_fin, starHasAffineCartanType_comp_iff] at hT
      rcases h3 with h333 | h244 | h236
      · exact ⟨.E6, by simp, hb _ (h333 ▸ starHasAffineCartanType_three_three_three)⟩
      · exact ⟨.E7, by simp, hb _ (h244 ▸ starHasAffineCartanType_two_four_four)⟩
      · exact ⟨.E8, by simp, hb _ (h236 ▸ starHasAffineCartanType_two_three_six)⟩
  obtain ⟨T, hTmem, ⟨f, hf⟩⟩ := hex (normalizedWeight p) (isNormalizedWeight_normalizedWeight p)
    ((isTubularWeight_normalizedWeight_iff hp).mpr htub)
  refine ⟨T, hTmem, (starIndexNormalizedEquiv p).symm.trans f, fun v w ↦ ?_⟩
  have hsub := congrFun₂ (starCartanMatrix_normalizedWeight p)
    ((starIndexNormalizedEquiv p).symm v) ((starIndexNormalizedEquiv p).symm w)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at hsub; exact hsub.symm.trans (hf _ _)

namespace StringGroup

/-- Each modular projection `modProj p · i : StringGroup p →+ ZMod (p i)` maps `dualizing p` to
`-1`. -/
@[simp, grind =] theorem modProj_dualizing {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    modProj p (dualizing p) i = -1 := by
  rw [dualizing_def, map_sub, map_zsmul, map_sum, modProj_canonical, smul_zero, zero_sub,
    Pi.neg_apply, Finset.sum_apply]; simp only [modProj_gen]
  rw [Fintype.sum_eq_single i fun j hji ↦ Pi.single_eq_of_ne hji.symm 1, Pi.single_eq_same]

/-- For every positive tubular weight sequence `p` and `m : ℤ`,
`m • dualizing p = 0 ↔ (lcmWeight p : ℤ) ∣ m`. -/
theorem zsmul_dualizing_eq_zero_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (htub : IsTubularWeight p) (m : ℤ) : m • dualizing p = 0 ↔ (lcmWeight p : ℤ) ∣ m := by
  refine ⟨fun hm ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, lcmWeight_dvd_iff]; intro i
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [map_zsmul, modProj_dualizing, zsmul_eq_mul] using congrArg (fun y ↦ modProj p y i) hm
  · have hlcm : (lcmWeight p : ℤ) • dualizing p = 0 := by
      rw [lcmWeight_zsmul_eq_degree_zsmul_canonical,
        (isTubularWeight_iff_degree_dualizing_eq_zero hp).mp htub, zero_zsmul]
    rw [hk, mul_comm, mul_zsmul, hlcm, smul_zero]

/-- For every positive tubular weight sequence `p` and `n : ℕ`,
`n • dualizing p = 0 ↔ lcmWeight p ∣ n`. -/
theorem nsmul_dualizing_eq_zero_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (htub : IsTubularWeight p) (n : ℕ) : n • dualizing p = 0 ↔ lcmWeight p ∣ n := by
  rw [← natCast_zsmul, zsmul_dualizing_eq_zero_iff hp htub, Int.natCast_dvd_natCast]

/-- Exact additive order `addOrderOf (dualizing p) = lcmWeight p` for positive tubular `p`. -/
theorem addOrderOf_dualizing_of_isTubularWeight {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (htub : IsTubularWeight p) : addOrderOf (dualizing p) = lcmWeight p := by
  rw [addOrderOf_eq_iff (lcmWeight_pos hp)]
  exact ⟨(nsmul_dualizing_eq_zero_iff hp htub _).mpr dvd_rfl, fun m hmlt hmpos hm0 ↦
    absurd (Nat.le_of_dvd hmpos ((nsmul_dualizing_eq_zero_iff hp htub m).mp hm0)) (not_le.mpr hmlt)⟩

end StringGroup

/-- Exact dualizing order `2` for the normalized tubular sequence `![2, 2, 2, 2]`. -/
theorem addOrderOf_dualizing_two_two_two_two :
    addOrderOf (StringGroup.dualizing ![2, 2, 2, 2]) = 2 := by
  rw [StringGroup.addOrderOf_dualizing_of_isTubularWeight (by decide)
    (by rw [isTubularWeight_iff, orbifoldEulerChar_fin_four]; norm_num), lcmWeight_def]
  decide

/-- Exact dualizing order `3` for the normalized tubular sequence `![3, 3, 3]`. -/
theorem addOrderOf_dualizing_three_three_three :
    addOrderOf (StringGroup.dualizing ![3, 3, 3]) = 3 := by
  rw [StringGroup.addOrderOf_dualizing_of_isTubularWeight (by decide)
    (by rw [isTubularWeight_iff, orbifoldEulerChar_fin_three]; norm_num), lcmWeight_def]
  decide

/-- Exact dualizing order `4` for the normalized tubular sequence `![2, 4, 4]`. -/
theorem addOrderOf_dualizing_two_four_four : addOrderOf (StringGroup.dualizing ![2, 4, 4]) = 4 := by
  rw [StringGroup.addOrderOf_dualizing_of_isTubularWeight (by decide)
    (by rw [isTubularWeight_iff, orbifoldEulerChar_fin_three]; norm_num), lcmWeight_def]
  decide

/-- `![2, 3, 6]` is a normalized tubular weight sequence. -/
theorem isTubularWeight_two_three_six : IsTubularWeight ![2, 3, 6] := by
  rw [isTubularWeight_iff, orbifoldEulerChar_fin_three]; norm_num

/-- Exact dualizing order `6` for the normalized tubular sequence `![2, 3, 6]`. -/
theorem addOrderOf_dualizing_two_three_six : addOrderOf (StringGroup.dualizing ![2, 3, 6]) = 6 := by
  rw [StringGroup.addOrderOf_dualizing_of_isTubularWeight (by decide)
    isTubularWeight_two_three_six, lcmWeight_def]
  decide

end TubularClassificationAndOrder

end AlgebraicGeometry
