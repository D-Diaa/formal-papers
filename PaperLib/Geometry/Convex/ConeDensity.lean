module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.Matrix

/-!
# Quantitative Subgroup and Cone Subsemigroup Density

Quantitative metric density for additive subgroups and subsemigroups in finite-dimensional real
vector spaces and convex-cone geometry helpers over `Mathlib`: closed/strict $\eta$-density
(`Set.IsEtaDenseIn`, `Set.IsStrictEtaDenseIn`), the conical hull `Convex.posConeSpan`
(`PointedCone.hull ℝ S`), quantitative $2d$-generator extraction (Dang–Glorieux), Benoist's cone
subsemigroup density lemma, supporting functionals for closed convex cones, eventual ray
containment, open-cone basis selection, and concrete positive/negative witnesses.
-/

public section

open scoped Pointwise Topology

/-! ### Quantitative `η`-density predicates -/

namespace Set

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `S` is `η`-dense in `T` if every `x ∈ T` has `y ∈ S` with `‖x - y‖ ≤ η`. -/
def IsEtaDenseIn (η : ℝ) (S T : Set E) : Prop := ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ ≤ η

/-- Definitional unfolding of `Set.IsEtaDenseIn`. -/
theorem isEtaDenseIn_def (η : ℝ) (S T : Set E) :
    IsEtaDenseIn η S T ↔ ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ ≤ η := Iff.rfl

/-- Characterization of `Set.IsEtaDenseIn` via norm distance. -/
@[simp, grind =] theorem isEtaDenseIn_iff {η : ℝ} {S T : Set E} :
    IsEtaDenseIn η S T ↔ ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ ≤ η := Iff.rfl

/-- `S` is strictly `η`-dense in `T` if every `x ∈ T` has `y ∈ S` with `‖x - y‖ < η`. -/
def IsStrictEtaDenseIn (η : ℝ) (S T : Set E) : Prop := ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ < η

/-- Definitional unfolding of `Set.IsStrictEtaDenseIn`. -/
theorem isStrictEtaDenseIn_def (η : ℝ) (S T : Set E) :
    IsStrictEtaDenseIn η S T ↔ ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ < η := Iff.rfl

/-- Characterization of `Set.IsStrictEtaDenseIn` via strict norm distance. -/
@[simp, grind =] theorem isStrictEtaDenseIn_iff {η : ℝ} {S T : Set E} :
    IsStrictEtaDenseIn η S T ↔ ∀ x ∈ T, ∃ y ∈ S, ‖x - y‖ < η := Iff.rfl

/-- Characterization of `Set.IsEtaDenseIn` via closed metric balls. -/
theorem isEtaDenseIn_iff_closedBall {η : ℝ} {S T : Set E} :
    IsEtaDenseIn η S T ↔ ∀ x ∈ T, (S ∩ Metric.closedBall x η).Nonempty := by
  simp only [isEtaDenseIn_iff, Set.Nonempty, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
    norm_sub_rev]

/-- Characterization of `Set.IsStrictEtaDenseIn` via open metric balls. -/
theorem isStrictEtaDenseIn_iff_ball {η : ℝ} {S T : Set E} :
    IsStrictEtaDenseIn η S T ↔ ∀ x ∈ T, (S ∩ Metric.ball x η).Nonempty := by
  simp only [isStrictEtaDenseIn_iff, Set.Nonempty, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
    norm_sub_rev]

/-- Every set is `η`-dense in `∅`. -/
theorem isEtaDenseIn_empty_right (η : ℝ) (S : Set E) :
    IsEtaDenseIn η S ∅ := fun _ h ↦ h.elim

/-- Every set is strictly `η`-dense in `∅`. -/
theorem isStrictEtaDenseIn_empty_right (η : ℝ) (S : Set E) :
    IsStrictEtaDenseIn η S ∅ := fun _ h ↦ h.elim

/-- Monotonicity of `Set.IsEtaDenseIn` in `η`. -/
theorem IsEtaDenseIn.mono_eta {η₁ η₂ : ℝ} {S T : Set E} (h : IsEtaDenseIn η₁ S T) (hη : η₁ ≤ η₂) :
    IsEtaDenseIn η₂ S T := fun x hx ↦ let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, hxy.trans hη⟩

/-- Monotonicity of `Set.IsEtaDenseIn` in `S`. -/
theorem IsEtaDenseIn.mono_left {η : ℝ} {S₁ S₂ T : Set E} (h : IsEtaDenseIn η S₁ T) (hS : S₁ ⊆ S₂) :
    IsEtaDenseIn η S₂ T := fun x hx ↦ let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hS hy, hxy⟩

/-- Antitonicity of `Set.IsEtaDenseIn` in `T`. -/
theorem IsEtaDenseIn.mono_right {η : ℝ} {S T₁ T₂ : Set E} (h : IsEtaDenseIn η S T₂) (hT : T₁ ⊆ T₂) :
    IsEtaDenseIn η S T₁ := fun x hx ↦ h x (hT hx)

/-- Monotonicity of `Set.IsStrictEtaDenseIn` in `η`. -/
theorem IsStrictEtaDenseIn.mono_eta {η₁ η₂ : ℝ} {S T : Set E} (h : IsStrictEtaDenseIn η₁ S T)
    (hη : η₁ ≤ η₂) : IsStrictEtaDenseIn η₂ S T := fun x hx ↦
  let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, hxy.trans_le hη⟩

/-- Monotonicity of `Set.IsStrictEtaDenseIn` in `S`. -/
theorem IsStrictEtaDenseIn.mono_left {η : ℝ} {S₁ S₂ T : Set E} (h : IsStrictEtaDenseIn η S₁ T)
    (hS : S₁ ⊆ S₂) : IsStrictEtaDenseIn η S₂ T := fun x hx ↦
  let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hS hy, hxy⟩

/-- Antitonicity of `Set.IsStrictEtaDenseIn` in `T`. -/
theorem IsStrictEtaDenseIn.mono_right {η : ℝ} {S T₁ T₂ : Set E} (h : IsStrictEtaDenseIn η S T₂)
    (hT : T₁ ⊆ T₂) : IsStrictEtaDenseIn η S T₁ := fun x hx ↦ h x (hT hx)

/-- Strict `η`-density implies closed `η`-density. -/
theorem IsStrictEtaDenseIn.isEtaDenseIn {η : ℝ} {S T : Set E} (h : IsStrictEtaDenseIn η S T) :
    IsEtaDenseIn η S T := fun x hx ↦ let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, hxy.le⟩

/-- Closed `η₁`-density implies strict `η₂`-density for `η₁ < η₂`. -/
theorem IsEtaDenseIn.isStrictEtaDenseIn_of_lt {η₁ η₂ : ℝ} {S T : Set E} (h : IsEtaDenseIn η₁ S T)
    (hη : η₁ < η₂) : IsStrictEtaDenseIn η₂ S T := fun x hx ↦
  let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, hxy.trans_lt hη⟩

/-- Every topologically dense set is strictly `η`-dense in `Set.univ` for every `η > 0`. -/
theorem IsStrictEtaDenseIn.of_dense {S : Set E} (hS : Dense S) {η : ℝ} (hη : 0 < η) :
    IsStrictEtaDenseIn η S Set.univ := fun x _ ↦ by
  obtain ⟨y, hy_ball, hyS⟩ := Metric.dense_iff.mp hS x η hη
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball; exact ⟨y, hyS, hy_ball⟩

/-- Every topologically dense set is `η`-dense in `Set.univ` for every `η > 0`. -/
theorem IsEtaDenseIn.of_dense {S : Set E} (hS : Dense S) {η : ℝ} (hη : 0 < η) :
    IsEtaDenseIn η S Set.univ := (IsStrictEtaDenseIn.of_dense hS hη).isEtaDenseIn

/-- Translation preserves `Set.IsEtaDenseIn`. -/
theorem IsEtaDenseIn.vadd {η : ℝ} {S T : Set E} (h : IsEtaDenseIn η S T) (v : E) :
    IsEtaDenseIn η (v +ᵥ S) (v +ᵥ T) := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hxy⟩ := h x hx
  exact ⟨v +ᵥ y, ⟨y, hy, rfl⟩, by simpa [vadd_eq_add] using hxy⟩

/-- `Set.IsEtaDenseIn` is invariant under simultaneous translation. -/
theorem isEtaDenseIn_vadd_iff {η : ℝ} {S T : Set E} (v : E) :
    IsEtaDenseIn η (v +ᵥ S) (v +ᵥ T) ↔ IsEtaDenseIn η S T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Translation preserves `Set.IsStrictEtaDenseIn`. -/
theorem IsStrictEtaDenseIn.vadd {η : ℝ} {S T : Set E} (h : IsStrictEtaDenseIn η S T) (v : E) :
    IsStrictEtaDenseIn η (v +ᵥ S) (v +ᵥ T) := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hxy⟩ := h x hx
  exact ⟨v +ᵥ y, ⟨y, hy, rfl⟩, by simpa [vadd_eq_add] using hxy⟩

/-- `Set.IsStrictEtaDenseIn` is invariant under simultaneous translation. -/
theorem isStrictEtaDenseIn_vadd_iff {η : ℝ} {S T : Set E} (v : E) :
    IsStrictEtaDenseIn η (v +ᵥ S) (v +ᵥ T) ↔ IsStrictEtaDenseIn η S T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Triangle-inequality transitivity of `Set.IsEtaDenseIn`. -/
theorem IsEtaDenseIn.trans {η₁ η₂ : ℝ} {S T U : Set E} (hST : IsEtaDenseIn η₁ S T)
    (hTU : IsEtaDenseIn η₂ T U) : IsEtaDenseIn (η₁ + η₂) S U := fun x hx ↦ by
  obtain ⟨y, hyT, hxy⟩ := hTU x hx; obtain ⟨z, hzS, hyz⟩ := hST y hyT
  exact ⟨z, hzS, by rw [← sub_add_sub_cancel x y z]; linarith [norm_add_le (x - y) (y - z)]⟩

/-- Triangle-inequality transitivity of `Set.IsStrictEtaDenseIn`. -/
theorem IsStrictEtaDenseIn.trans {η₁ η₂ : ℝ} {S T U : Set E} (hST : IsStrictEtaDenseIn η₁ S T)
    (hTU : IsStrictEtaDenseIn η₂ T U) : IsStrictEtaDenseIn (η₁ + η₂) S U := fun x hx ↦ by
  obtain ⟨y, hyT, hxy⟩ := hTU x hx; obtain ⟨z, hzS, hyz⟩ := hST y hyT
  exact ⟨z, hzS, by rw [← sub_add_sub_cancel x y z]; linarith [norm_add_le (x - y) (y - z)]⟩

end SeminormedAddCommGroup

end Set

/-! ### Conical hull (`Convex.posConeSpan`) -/

namespace Convex

section PosConeSpan

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The conical hull of `S`, realized as `(PointedCone.hull ℝ S : Set E)`. -/
@[expose] def posConeSpan (S : Set E) : Set E := (PointedCone.hull ℝ S : Set E)

/-- Definitional unfolding of `Convex.posConeSpan`. -/
theorem posConeSpan_def (S : Set E) : posConeSpan S = (PointedCone.hull ℝ S : Set E) := rfl

/-- Characterization of `Convex.posConeSpan` via finitely supported nonnegative combinations. -/
theorem mem_posConeSpan_iff {S : Set E} {x : E} :
    x ∈ posConeSpan S ↔
      ∃ c : E →₀ ℝ, (c.support : Set E) ⊆ S ∧ (∀ y, 0 ≤ c y) ∧ c.sum (fun m r ↦ r • m) = x :=
  PointedCone.mem_hull_set

/-- `Convex.posConeSpan S` is convex. -/
theorem convex_posConeSpan (S : Set E) : Convex ℝ (posConeSpan S) := (PointedCone.hull ℝ S).convex

/-- The origin belongs to `Convex.posConeSpan S`. -/
@[simp] theorem zero_mem_posConeSpan (S : Set E) : (0 : E) ∈ posConeSpan S :=
  (PointedCone.hull ℝ S).zero_mem

/-- `Convex.posConeSpan S` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_posConeSpan {S : Set E} {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : x ∈ posConeSpan S) :
    c • x ∈ posConeSpan S :=
  Submodule.smul_mem (PointedCone.hull ℝ S) (⟨c, hc⟩ : {r : ℝ // 0 ≤ r}) hx

/-- `Convex.posConeSpan S` is closed under addition. -/
theorem add_mem_posConeSpan {S : Set E} {x y : E}
    (hx : x ∈ posConeSpan S) (hy : y ∈ posConeSpan S) : x + y ∈ posConeSpan S :=
  (PointedCone.hull ℝ S).add_mem hx hy

/-- Every set `S` is contained in `Convex.posConeSpan S`. -/
theorem subset_posConeSpan (S : Set E) : S ⊆ posConeSpan S := PointedCone.subset_hull

/-- Monotonicity of `Convex.posConeSpan`. -/
theorem posConeSpan_mono {S T : Set E} (h : S ⊆ T) : posConeSpan S ⊆ posConeSpan T :=
  Submodule.span_mono h

/-- Explicit finite-family characterization of `Convex.posConeSpan (Set.range l)` as the set of
nonnegative linear combinations `∑ i, c i • l i`. -/
theorem mem_posConeSpan_range_iff {ι : Type*} [Fintype ι] (l : ι → E) {x : E} :
    x ∈ posConeSpan (Set.range l) ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • l i := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, fun _ ↦ le_rfl, by simp⟩ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, fun i ↦ by by_cases h : i = j <;> simp [h], by simp⟩
    · rintro _ _ _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      exact ⟨c₁ + c₂, fun i ↦ add_nonneg (hc₁ i) (hc₂ i),
        by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro ⟨r, hr⟩ _ _ ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ r * c i, fun i ↦ mul_nonneg hr (hc i), ?_⟩
      change r • ∑ i, c i • l i = ∑ i, (r * c i) • l i
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
  · rintro ⟨c, hc, rfl⟩
    exact (PointedCone.hull ℝ (Set.range l)).sum_mem fun i _ ↦
      smul_mem_posConeSpan (hc i) (subset_posConeSpan _ (Set.mem_range_self i))

/-- Translating a conical hull by any point inside an existing translate stays within it. -/
theorem vadd_posConeSpan_subset_of_mem {S : Set E} {v₀ v : E} (hv : v ∈ v₀ +ᵥ posConeSpan S) :
    v +ᵥ posConeSpan S ⊆ v₀ +ᵥ posConeSpan S := by
  obtain ⟨u, hu, rfl⟩ := hv; rintro _ ⟨w, hw, rfl⟩
  exact ⟨u + w, add_mem_posConeSpan hu hw, by simp [vadd_eq_add, add_assoc]⟩

end PosConeSpan

/-! ### Shared compactness pigeonhole helper -/

private lemma exists_ne_norm_sub_lt_of_infinite_subset_isCompact {E : Type*}
    [SeminormedAddCommGroup E] {K T : Set E} (hK : IsCompact K) (hTK : T ⊆ K) (hT : T.Infinite)
    {δ : ℝ} (hδ : 0 < δ) : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ‖x - y‖ < δ := by
  obtain ⟨C₀, hC₀⟩ := hK.elim_finite_subcover (fun c : E ↦ Metric.ball c (δ / 2))
    (fun _ ↦ Metric.isOpen_ball) fun c _ ↦
      Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self (half_pos hδ)⟩
  by_contra hall; push Not at hall
  refine hT ((C₀.finite_toSet.biUnion (t := fun c ↦ T ∩ Metric.ball c (δ / 2)) fun c _ ↦
    Set.Subsingleton.finite fun x ⟨hxT, hxB⟩ y ⟨hyT, hyB⟩ ↦ by
      by_contra hne
      rw [Metric.mem_ball, dist_eq_norm] at hxB hyB
      have hge := hall x hxT y hyT hne
      rw [show x - y = (x - c) - (y - c) by abel] at hge
      linarith [norm_sub_le (x - c) (y - c)]).subset fun x hxT ↦ ?_)
  obtain ⟨c, hcC₀, hxc⟩ := Set.mem_iUnion₂.mp (hC₀ (hTK hxT))
  exact Set.mem_iUnion₂.mpr ⟨c, hcC₀, hxT, hxc⟩

/-! ### Quantitative `2d`-generator extraction -/

private noncomputable def basisFract {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (x : E) : E := ∑ i : Fin d, Int.fract (b.repr x i) • b i

private lemma sub_basisFract_mem_closure {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (x : E) :
    x - basisFract b x ∈ AddSubgroup.closure (Set.range b) := by
  rw [show x - basisFract b x = ∑ i : Fin d, (⌊b.repr x i⌋ : ℤ) • b i by
    nth_rw 1 [← b.sum_repr x]; rw [basisFract, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← sub_smul, Int.self_sub_fract, Int.cast_smul_eq_zsmul ℝ]]
  exact AddSubgroup.sum_mem _ fun i _ ↦
    zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _

private lemma repr_mem_closure_basis_int {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) {g : E} (hg : g ∈ AddSubgroup.closure (Set.range b))
    (i : Fin d) : ∃ k : ℤ, b.repr g i = k := by
  refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hg
  · rintro _ ⟨j, rfl⟩; by_cases h : i = j <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  · rintro _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩; exact ⟨k₁ + k₂, by simp [map_add, hk₁, hk₂]⟩
  · rintro _ _ ⟨k, hk⟩; exact ⟨-k, by simp [map_neg, hk]⟩

private lemma basisFract_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (x y : E) :
    basisFract b x = basisFract b y ↔ x - y ∈ AddSubgroup.closure (Set.range b) := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
  · rw [show x - y = (x - basisFract b x) - (y - basisFract b y) by rw [h]; abel]
    exact sub_mem (sub_basisFract_mem_closure b x) (sub_basisFract_mem_closure b y)
  · obtain ⟨k, hk⟩ := repr_mem_closure_basis_int b hxy i
    have hdiff : b.repr x i - b.repr y i = (k : ℝ) := by simpa [map_sub] using hk
    rw [show b.repr x i = b.repr y i + (k : ℝ) by linarith, Int.fract_add_intCast]

private lemma exists_small_nonzero_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) ℝ E) {S : Set E}
    (hS : Dense (AddSubgroup.closure S : Set E)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card ≤ 2 ∧
      ∃ u ∈ AddSubgroup.closure (Set.range b ∪ (F : Set E)), u ≠ 0 ∧ ‖u‖ < δ := by
  classical
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let K : Set E := (fun c : Fin d → ℝ ↦ ∑ i, c i • b i) '' Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  have hK_cpt : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
  have hfr_K : ∀ x : E, basisFract b x ∈ K := fun x ↦
    ⟨fun i ↦ Int.fract (b.repr x i), fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have hmem_fr : ∀ {F : Finset E} {x y : E},
      x - y ∈ AddSubgroup.closure (Set.range b ∪ (F : Set E)) →
      basisFract b x - basisFract b y ∈ AddSubgroup.closure (Set.range b ∪ (F : Set E)) :=
    fun {F x y} hxy ↦ by
      rw [show basisFract b x - basisFract b y =
        (x - y) - (x - basisFract b x) + (y - basisFract b y) by abel]
      exact add_mem (sub_mem hxy (AddSubgroup.closure_mono Set.subset_union_left
        (sub_basisFract_mem_closure b x)))
        (AddSubgroup.closure_mono Set.subset_union_left (sub_basisFract_mem_closure b y))
  by_cases hinf_orbit : ∃ s ∈ S, (Set.range (fun n : ℕ ↦ basisFract b (n • s))).Infinite
  · obtain ⟨s, hsS, hinf⟩ := hinf_orbit
    obtain ⟨_, ⟨n₁, rfl⟩, _, ⟨n₂, rfl⟩, hne, hlt⟩ :=
      exists_ne_norm_sub_lt_of_infinite_subset_isCompact hK_cpt
        (by rintro _ ⟨n, rfl⟩; exact hfr_K _) hinf hδ
    exact ⟨{s}, by simpa using hsS, by simp, basisFract b (n₁ • s) - basisFract b (n₂ • s),
      hmem_fr (sub_mem (nsmul_mem (AddSubgroup.subset_closure (Or.inr (by simp))) n₁)
        (nsmul_mem (AddSubgroup.subset_closure (Or.inr (by simp))) n₂)),
      sub_ne_zero.mpr hne, hlt⟩
  · push Not at hinf_orbit
    have hinf_img : (basisFract b '' S).Infinite := fun hfin_img ↦ by
      have hfin_order : ∀ s ∈ S, ∃ k : ℕ, 0 < k ∧ k • s ∈ AddSubgroup.closure (Set.range b) :=
        fun s hsS ↦ by
          have : Finite ↥(Set.range (fun n : ℕ ↦ basisFract b (n • s))) :=
            (hinf_orbit s hsS).to_subtype
          obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
            (fun n : ℕ ↦ (⟨basisFract b (n • s), Set.mem_range_self n⟩ :
              Set.range (fun n : ℕ ↦ basisFract b (n • s))))
          have heq' : basisFract b (n₁ • s) = basisFract b (n₂ • s) := congrArg Subtype.val heq
          wlog hlt : n₁ < n₂ generalizing n₁ n₂
          · exact this n₂ n₁ hne.symm heq.symm heq'.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
          exact ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, by
            rw [eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hlt.le] :
              (n₂ - n₁) • s + n₁ • s = n₂ • s), ← basisFract_eq_iff]; exact heq'.symm⟩
      let F_img : Finset E := hfin_img.toFinset
      choose s_of _ hs_eq k_of hk_pos hk_mem using (fun y hy ↦ by
        obtain ⟨s, hsS, hsy⟩ := hfin_img.mem_toFinset.mp hy
        obtain ⟨k, hk_pos, hks⟩ := hfin_order s hsS; exact ⟨s, hsS, hsy, k, hk_pos, hks⟩
        : ∀ y ∈ F_img, ∃ s ∈ S, basisFract b s = y ∧
            ∃ k : ℕ, 0 < k ∧ k • s ∈ AddSubgroup.closure (Set.range b))
      let K_ord : ℕ := ∏ y ∈ F_img.attach, k_of y.1 y.2
      have hK_pos : 0 < K_ord := Finset.prod_pos fun y _ ↦ hk_pos y.1 y.2
      have hK_cl : ∀ g ∈ AddSubgroup.closure S, K_ord • g ∈ AddSubgroup.closure (Set.range b) :=
        fun g hg ↦ AddSubgroup.closure_induction (fun s hsS ↦ by
          set y : F_img := ⟨basisFract b s, hfin_img.mem_toFinset.mpr ⟨s, hsS, rfl⟩⟩
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : F_img ↦ k_of z.1 z.2)
            (Finset.mem_attach _ y)
          rw [show s = s_of y.1 y.2 + (s - s_of y.1 y.2) by abel, smul_add,
            show K_ord = k_of y.1 y.2 * q from hq, mul_nsmul]
          exact add_mem (nsmul_mem (hk_mem y.1 y.2) q)
            (nsmul_mem ((basisFract_eq_iff b _ _).mp (hs_eq y.1 y.2).symm) (k_of y.1 y.2 * q)))
          (by simp) (fun _ _ _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv)
          (fun _ _ hu ↦ by rw [smul_neg]; exact neg_mem hu) hg
      let i0 : Fin d := ⟨0, hd⟩; let f : E → ℝ := fun v ↦ (K_ord : ℝ) * b.repr v i0
      have hx0 : f ((1 / (2 * (K_ord : ℝ))) • b i0) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hKr : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK_pos
        rw [show f ((1 / (2 * (K_ord : ℝ))) • b i0) = 1 / 2 by simp [f]; field_simp]
        exact ⟨by norm_num, by norm_num⟩
      obtain ⟨g, hg_open, hg_cl⟩ := hS.inter_open_nonempty (f ⁻¹' Set.Ioo 0 1)
        (isOpen_Ioo.preimage <| continuous_const.mul <|
          (continuous_apply i0).comp b.equivFun.toLinearMap.continuous_of_finiteDimensional)
        ⟨_, hx0⟩
      obtain ⟨z, hz⟩ := repr_mem_closure_basis_int b (hK_cl g hg_cl) i0
      rw [Set.mem_preimage, show f g = (z : ℝ) by
        rw [← hz, ← Nat.cast_smul_eq_nsmul ℝ K_ord g, map_smul]; rfl, Set.mem_Ioo] at hg_open
      have : (0 : ℤ) < z := by exact_mod_cast hg_open.1
      have : z < (1 : ℤ) := by exact_mod_cast hg_open.2
      omega
    obtain ⟨_, ⟨s₁, hs₁S, rfl⟩, _, ⟨s₂, hs₂S, rfl⟩, hne, hlt⟩ :=
      exists_ne_norm_sub_lt_of_infinite_subset_isCompact hK_cpt
        (by rintro _ ⟨s, _, rfl⟩; exact hfr_K s) hinf_img hδ
    exact ⟨{s₁, s₂}, by simp [Set.insert_subset_iff, hs₁S, hs₂S],
      (Finset.card_insert_le s₁ {s₂}).trans (by simp), basisFract b s₁ - basisFract b s₂,
      hmem_fr (sub_mem (AddSubgroup.subset_closure (Or.inr (by simp)))
        (AddSubgroup.subset_closure (Or.inr (by simp)))),
      sub_ne_zero.mpr hne, hlt⟩

private theorem exists_finset_card_le_two_mul_aux :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (b : Module.Basis (Fin d) ℝ E) {S : Set E}, Dense (AddSubgroup.closure S : Set E) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card ≤ 2 * d ∧
        Set.IsStrictEtaDenseIn ε
          (AddSubgroup.closure (Set.range b ∪ (F : Set E)) : Set E) Set.univ
  | 0, _, _, _, b, _, _, _, hε =>
    ⟨∅, by simp, by simp, fun x _ ↦ ⟨0, AddSubgroup.zero_mem _, by
      simpa [show x = 0 by rw [← b.sum_repr x]; simp] using hε⟩⟩
  | k + 1, E, _, _, b, S, hS, ε, hε => by
    classical
    have : FiniteDimensional ℝ E := Module.Finite.of_basis b
    obtain ⟨F₀, hF₀S, hF₀card, u, hu_mem, hu_ne, hu_norm⟩ :=
      exists_small_nonzero_of_dense (Nat.succ_pos k) b hS (half_pos hε)
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (k + 1), b.repr u i0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu_ne (by rw [← b.sum_repr u]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i])
    let V' : Submodule ℝ E := LinearMap.ker (b.coord i0)
    let ell : E →ₗ[ℝ] ℝ := (b.repr u i0)⁻¹ • b.coord i0
    let p_lin : E →ₗ[ℝ] V' := LinearMap.codRestrict V' (LinearMap.id - ell.smulRight u) fun x ↦ by
      simp only [V', LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_sub, map_smul, ell, LinearMap.smul_apply,
        Module.Basis.coord_apply, smul_eq_mul]; field_simp [hi0]; ring
    have hp_val : ∀ x : E, (p_lin x : E) = x - ell x • u := fun _ ↦ rfl
    have hp_surj : Function.Surjective p_lin := fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext <| by
      simp [hp_val, ell, show b.repr v i0 = 0 from hv]⟩
    let b'_vec : Fin k → V' := fun j ↦ ⟨b (i0.succAbove j), by
      simp [V', LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self,
        (i0.succAbove_ne j).symm]⟩
    have hb'_ind : LinearIndependent ℝ b'_vec := by
      have hind := b.linearIndependent.comp i0.succAbove Fin.succAbove_right_injective
      rw [Fintype.linearIndependent_iff] at hind ⊢
      exact fun c hc ↦ hind c (by simpa [b'_vec] using congrArg Subtype.val hc)
    have hb'_span : Submodule.span ℝ (Set.range b'_vec) = ⊤ := eq_top_iff.mpr fun ⟨v, hv⟩ _ ↦ by
      rw [show (⟨v, hv⟩ : V') = ∑ j : Fin k, b.repr v (i0.succAbove j) • b'_vec j from
        Subtype.ext <| by
          simp only [Submodule.coe_sum, SetLike.val_smul, b'_vec]
          nth_rw 1 [← b.sum_repr v]
          rw [Fin.sum_univ_succAbove _ i0, show b.repr v i0 = 0 from hv, zero_smul, zero_add]]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    let b' : Module.Basis (Fin k) ℝ V' := Module.Basis.mk hb'_ind hb'_span.ge
    have hS'_dense : Dense (AddSubgroup.closure (p_lin '' S) : Set V') := by
      rw [show (AddSubgroup.closure (p_lin '' S) : Set V') =
          p_lin '' (AddSubgroup.closure S : Set E) by
        change (AddSubgroup.closure (p_lin.toAddMonoidHom '' S) : Set V') =
          (AddSubgroup.map p_lin.toAddMonoidHom (AddSubgroup.closure S) : Set V')
        rw [AddMonoidHom.map_closure]]
      exact hp_surj.denseRange.dense_image p_lin.continuous_of_finiteDimensional hS
    obtain ⟨F', hF'S, hF'card, hF'dense⟩ :=
      exists_finset_card_le_two_mul_aux k b' hS'_dense (half_pos hε)
    choose lift hlift_S hlift_eq using
      (fun y (hy : y ∈ F') ↦ hF'S hy : ∀ y ∈ F', ∃ s ∈ S, p_lin s = y)
    let F₁ : Finset E := F'.attach.image fun y ↦ lift y.1 y.2
    refine ⟨F₀ ∪ F₁, by rw [Finset.coe_union]; exact Set.union_subset hF₀S (fun x hx ↦ by
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hlift_S y hy),
      by have := Finset.card_union_le F₀ F₁
         have : F₁.card ≤ 2 * k := Finset.card_image_le.trans (by simpa using hF'card); omega, ?_⟩
    let G : AddSubgroup E := AddSubgroup.closure (Set.range b ∪ ((F₀ ∪ F₁ : Finset E) : Set E))
    have huG : u ∈ G := AddSubgroup.closure_mono
      (Set.union_subset_union_right _ (by rw [Finset.coe_union]; exact Set.subset_union_left))
      hu_mem
    have hG_lift : AddSubgroup.closure (Set.range b' ∪ (F' : Set V')) ≤
        AddSubgroup.map p_lin.toAddMonoidHom G := by
      rw [AddSubgroup.closure_le]; rintro y (⟨j, rfl⟩ | hyF')
      · exact ⟨b (i0.succAbove j), AddSubgroup.subset_closure (Or.inl (Set.mem_range_self _)),
          Subtype.ext <| by simp [hp_val, ell, Module.Basis.coord_apply, Module.Basis.repr_self,
            (i0.succAbove_ne j).symm, b', b'_vec]⟩
      · exact ⟨lift y hyF', AddSubgroup.subset_closure (Or.inr (by
          rw [Finset.coe_union]; exact Or.inr (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨⟨y, hyF'⟩, Finset.mem_attach _ _, rfl⟩)))), hlift_eq y hyF'⟩
    intro x _
    obtain ⟨g', hg'_mem, hg'_dist⟩ := hF'dense (p_lin x) (Set.mem_univ _)
    obtain ⟨g, hgG, rfl⟩ := hG_lift hg'_mem
    refine ⟨g + ⌊ell (x - g)⌋ • u, add_mem hgG (zsmul_mem huG _), ?_⟩
    rw [show x - (g + ⌊ell (x - g)⌋ • u) =
      Int.fract (ell (x - g)) • u + ((p_lin x - p_lin g : V') : E) by
        rw [Submodule.coe_sub, hp_val, hp_val, Int.fract, map_sub, sub_smul, sub_smul,
          Int.cast_smul_eq_zsmul ℝ]; abel]
    have hnorm1 : ‖Int.fract (ell (x - g)) • u‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      nlinarith [Int.fract_lt_one (ell (x - g)), norm_nonneg u]
    have hnorm2 : ‖((p_lin x - p_lin g : V') : E)‖ < ε / 2 := hg'_dist
    linarith [norm_add_le (Int.fract (ell (x - g)) • u) ((p_lin x - p_lin g : V') : E)]

/-- Quantitative $2d$-generator extraction (strict form): if `S` generates a dense additive
subgroup of a finite-dimensional real normed space `E` and `b` is a basis of `E`, then for every
`ε > 0` there exists `F : Finset E` with `F ⊆ S` and `F.card ≤ 2 * Module.finrank ℝ E` such that
`AddSubgroup.closure (Set.range b ∪ F)` is strictly `ε`-dense in `E`. -/
theorem exists_finset_card_le_two_mul_finrank_isStrictEtaDenseIn_univ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Dense (AddSubgroup.closure S : Set E))
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card ≤ 2 * Module.finrank ℝ E ∧
      Set.IsStrictEtaDenseIn ε
        (AddSubgroup.closure (Set.range b ∪ (F : Set E)) : Set E) Set.univ :=
  exists_finset_card_le_two_mul_aux (Module.finrank ℝ E) b hS hε

/-- Quantitative $2d$-generator extraction (closed form). -/
theorem exists_finset_card_le_two_mul_finrank_isEtaDenseIn_univ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Dense (AddSubgroup.closure S : Set E))
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card ≤ 2 * Module.finrank ℝ E ∧
      Set.IsEtaDenseIn ε
        (AddSubgroup.closure (Set.range b ∪ (F : Set E)) : Set E) Set.univ :=
  let ⟨F, hFS, hFcard, hFdense⟩ :=
    exists_finset_card_le_two_mul_finrank_isStrictEtaDenseIn_univ hS b hε
  ⟨F, hFS, hFcard, hFdense.isEtaDenseIn⟩

/-! ### Benoist's cone subsemigroup density lemma -/

private lemma mem_addSubgroup_closure_range_iff {E : Type*} [AddCommGroup E]
    {m : ℕ} (l : Fin m → E) {g : E} :
    g ∈ AddSubgroup.closure (Set.range l) ↔ ∃ a : Fin m → ℤ, g = ∑ i, a i • l i := by
  classical
  constructor
  · intro hg
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      exact ⟨a₁ + a₂, by simp [add_zsmul, Finset.sum_add_distrib]⟩
    · rintro _ _ ⟨a, rfl⟩; exact ⟨-a, by simp [Finset.sum_neg_distrib]⟩
  · rintro ⟨a, rfl⟩
    exact AddSubgroup.sum_mem _ fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _

private lemma exists_vadd_of_finite_cover_unitCube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (l : Fin m → E) (G₀ : Finset E)
    (hG₀ : (G₀ : Set E) ⊆ AddSubgroup.closure (Set.range l)) :
    ∃ v₀ : E, ∀ u ∈ posConeSpan (Set.range l),
      ∃ r : Fin m → ℝ, (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ g ∈ G₀, ∃ y ∈ AddSubmonoid.closure (Set.range l),
          (v₀ +ᵥ u) - y = (∑ i, r i • l i) - g := by
  classical
  have hsum_submon : ∀ a : Fin m → ℕ, ∑ i, a i • l i ∈ AddSubmonoid.closure (Set.range l) :=
    fun a ↦ AddSubmonoid.sum_mem _ fun i _ ↦
      nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  choose a ha using fun g (hg : g ∈ G₀) ↦ (mem_addSubgroup_closure_range_iff l).mp (hG₀ hg)
  let N : ℕ := G₀.attach.sup fun g ↦ Finset.univ.sup fun i ↦ (-(a g.1 g.2 i)).toNat
  let v₀ : E := ∑ i : Fin m, (N : ℝ) • l i
  have hv₀ : ∀ g ∈ G₀, v₀ + g ∈ AddSubmonoid.closure (Set.range l) := fun g hg ↦ by
    have hge : ∀ i : Fin m, 0 ≤ (N : ℤ) + a g hg i := fun i ↦ by
      have : (-(a g hg i)).toNat ≤ N :=
        (Finset.le_sup (f := fun j ↦ (-(a g hg j)).toNat) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun g' : G₀ ↦ Finset.univ.sup fun j ↦ (-(a g'.1 g'.2 j)).toNat)
            (Finset.mem_attach G₀ ⟨g, hg⟩))
      omega
    rw [show v₀ + g = ∑ i : Fin m, ((N : ℤ) + a g hg i).toNat • l i by
      conv_lhs => rw [ha g hg]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, ← Nat.cast_smul_eq_nsmul ℝ,
          show (((N : ℤ) + a g hg i).toNat : ℝ) = (N : ℝ) + (a g hg i : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg (hge i)]]
    exact hsum_submon _
  refine ⟨v₀, fun u hu ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := (mem_posConeSpan_range_iff l).mp hu
  refine ⟨fun i ↦ c i - Nat.floor (c i),
    fun i ↦ ⟨sub_nonneg.mpr (Nat.floor_le (hc i)), by linarith [Nat.lt_floor_add_one (c i)]⟩,
    fun g hg ↦ ⟨(∑ i, Nat.floor (c i) • l i) + (v₀ + g), add_mem (hsum_submon _) (hv₀ g hg), ?_⟩⟩
  rw [vadd_eq_add, show ∑ i, c i • l i =
      (∑ i, Nat.floor (c i) • l i) + ∑ i, (c i - Nat.floor (c i)) • l i by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ (Nat.floor (c i)) (l i), ← add_smul, add_sub_cancel]]; abel

/-- Benoist's Lemma 6.2 (strict version in arbitrary real normed spaces): if the additive subgroup
generated by `l : Fin m → E` is strictly `η`-dense in `E`, then the additive submonoid generated
by `l` is strictly `η`-dense in a translate `v₀ +ᵥ posConeSpan (Set.range l)`. -/
theorem exists_vadd_posCone_isStrictEtaDenseIn_addSubmonoid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (l : Fin m → E) {η : ℝ}
    (hM : Set.IsStrictEtaDenseIn η (AddSubgroup.closure (Set.range l) : Set E) Set.univ) :
    ∃ v₀ : E, Set.IsStrictEtaDenseIn η
      (AddSubmonoid.closure (Set.range l) : Set E) (v₀ +ᵥ posConeSpan (Set.range l)) := by
  classical
  let K : Set E := (fun c : Fin m → ℝ ↦ ∑ i, c i • l i) '' Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
  obtain ⟨G₀, hG₀_sub, hG₀_fin, hG₀_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) (fun x _ ↦
      let ⟨g, hg, hxg⟩ := hM x (Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨g, hg, by rwa [Metric.mem_ball, dist_eq_norm]⟩)
  obtain ⟨v₀, hv₀⟩ :=
    exists_vadd_of_finite_cover_unitCube l hG₀_fin.toFinset (by simpa using hG₀_sub)
  refine ⟨v₀, ?_⟩; rintro _ ⟨u, hu, rfl⟩
  obtain ⟨r, hr, hshift⟩ := hv₀ u hu
  obtain ⟨g, hgG₀, hxg⟩ := Set.mem_iUnion₂.mp (hG₀_cov ⟨r, fun i _ ↦ hr i, rfl⟩)
  obtain ⟨y, hy, hsub⟩ := hshift g (hG₀_fin.mem_toFinset.mpr hgG₀)
  exact ⟨y, hy, by rw [hsub]; rwa [Metric.mem_ball, dist_eq_norm] at hxg⟩

private lemma discrete_or_strictEtaDense_of_countable_addSubgroup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : AddSubgroup E} (hM_cnt : (M : Set E).Countable) {η : ℝ} (hη : 0 < η)
    (hM_dense : Set.IsEtaDenseIn η (M : Set E) Set.univ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ M, g ≠ 0 → δ ≤ ‖g‖) ∨
      Set.IsStrictEtaDenseIn η (M : Set E) Set.univ := by
  classical
  by_contra h; push Not at h; obtain ⟨hnot_disc, hnot_strict⟩ := h
  rw [Set.isStrictEtaDenseIn_iff] at hnot_strict; push Not at hnot_strict
  obtain ⟨x₀, _, hx₀⟩ := hnot_strict
  choose u huM hu_ne hu_lt using fun n : ℕ ↦ hnot_disc (1 / ((n : ℝ) + 1)) (by positivity)
  let w : ℕ → E := fun n ↦ (‖u n‖)⁻¹ • u n
  obtain ⟨v, hv_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (x := w) fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hu_ne n))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_sph
  have hline_cl : ∀ t : ℝ, t • v ∈ closure (M : Set E) := fun t ↦ by
    let a : ℕ → ℤ := fun k ↦ ⌊t / ‖u (φ k)‖⌋
    have hnorm_lim : Filter.Tendsto (fun k ↦ ‖u (φ k)‖) Filter.atTop (nhds (0 : ℝ)) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hu_lt (φ k)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have hcoeff_lim : Filter.Tendsto (fun k ↦ (a k : ℝ) * ‖u (φ k)‖) Filter.atTop (nhds t) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hnorm_lim) ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
      have hupos : 0 < ‖u (φ k)‖ := norm_pos_iff.mpr (hu_ne (φ k))
      have h3 : (a k : ℝ) * ‖u (φ k)‖ ≤ t := (le_div_iff₀ hupos).mp (Int.floor_le _)
      have h4 : t - ‖u (φ k)‖ < (a k : ℝ) * ‖u (φ k)‖ := by
        have := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (t / ‖u (φ k)‖)) hupos
        rwa [sub_mul, div_mul_cancel₀ _ hupos.ne', one_mul] at this
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have heq : (fun k ↦ a k • u (φ k)) =
        fun k ↦ ((a k : ℝ) * ‖u (φ k)‖) • w (φ k) := funext fun k ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ, show w (φ k) = (‖u (φ k)‖)⁻¹ • u (φ k) from rfl, smul_smul,
        mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr (hu_ne (φ k)))]
    exact mem_closure_of_tendsto (heq ▸ hcoeff_lim.smul hφ_lim)
      (Filter.Eventually.of_forall fun k ↦ zsmul_mem (huM (φ k)) (a k))
  have hdist_ge : ∀ t : ℝ, ∀ g ∈ M, η ≤ ‖(x₀ + t • v) - g‖ := fun t g hgM ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨h, hhM, hht⟩ := Metric.mem_closure_iff.mp (hline_cl t)
      (η - ‖(x₀ + t • v) - g‖) (sub_pos.mpr hlt)
    rw [dist_eq_norm] at hht; refine not_lt_of_ge (hx₀ (g - h) (sub_mem hgM hhM)) ?_
    rw [show x₀ - (g - h) = ((x₀ + t • v) - g) - (t • v - h) by abel]
    linarith [norm_sub_le ((x₀ + t • v) - g) (t • v - h)]
  choose f hf using (fun t : ℝ ↦
    let ⟨g, hgM, hg_le⟩ := hM_dense (x₀ + t • v) (Set.mem_univ _); ⟨⟨g, hgM⟩, hg_le⟩
    : ∀ t : ℝ, ∃ g : M, ‖(x₀ + t • v) - (g : E)‖ ≤ η)
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have : Countable M := hM_cnt.to_subtype; have : Countable ℝ := hinj.countable
    exact Cardinal.not_countable_real (Set.to_countable Set.univ)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨t₁, t₂, hf_eq, ht_ne⟩ := hnot_inj
  set g : E := (f t₁ : E); set a : E := (x₀ + t₁ • v) - g; set b : E := (x₀ + t₂ • v) - g
  have h1 : ‖a‖ ≤ η := hf t₁; have h2 : ‖b‖ ≤ η := by simpa [b, g, hf_eq] using hf t₂
  have hpar := parallelogram_law_with_norm ℝ a b
  have hsub_pos : 0 < ‖a - b‖ := by
    rw [show a - b = (t₁ - t₂) • v by simp only [a, b]; module,
      norm_smul, Real.norm_eq_abs, hv_norm, mul_one]; exact abs_pos.mpr (sub_ne_zero.mpr ht_ne)
  rw [show ‖a + b‖ = 2 * ‖(x₀ + ((t₁ + t₂) / 2) • v) - g‖ by
    rw [show a + b = (2 : ℝ) • ((x₀ + ((t₁ + t₂) / 2) • v) - g) by simp only [a, b]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]] at hpar
  exact not_lt_of_ge (hdist_ge ((t₁ + t₂) / 2) g (f t₁).2) <| by
    nlinarith [sq_pos_of_pos hsub_pos, norm_nonneg a, norm_nonneg b,
      norm_nonneg ((x₀ + ((t₁ + t₂) / 2) • v) - g), hη]

/-- Benoist's Lemma 6.2 (closed version in finite-dimensional real inner product spaces): if the
additive subgroup generated by `l : Fin m → E` is `η`-dense in `E` (`0 < η`), then the additive
submonoid generated by `l` is `η`-dense in a translate `v₀ +ᵥ posConeSpan (Set.range l)`. -/
theorem exists_vadd_posCone_isEtaDenseIn_addSubmonoid
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (l : Fin m → E) {η : ℝ} (hη : 0 < η)
    (hM : Set.IsEtaDenseIn η (AddSubgroup.closure (Set.range l) : Set E) Set.univ) :
    ∃ v₀ : E, Set.IsEtaDenseIn η
      (AddSubmonoid.closure (Set.range l) : Set E) (v₀ +ᵥ posConeSpan (Set.range l)) := by
  classical
  have hM_cnt : (AddSubgroup.closure (Set.range l) : Set E).Countable := by
    rw [show (AddSubgroup.closure (Set.range l) : Set E) =
      Set.range (fun a : Fin m → ℤ ↦ ∑ i, a i • l i) by
        ext g; exact (mem_addSubgroup_closure_range_iff l).trans (by simp [Set.mem_range, eq_comm])]
    exact Set.countable_range _
  rcases discrete_or_strictEtaDense_of_countable_addSubgroup hM_cnt hη hM with
    ⟨δ, hδ, hdisc⟩ | hstrict
  · let R : ℝ := (∑ i : Fin m, ‖l i‖) + η
    have hfin : ((AddSubgroup.closure (Set.range l) : Set E) ∩ Metric.closedBall 0 R).Finite := by
      by_contra hinf
      obtain ⟨g₁, ⟨hg₁, _⟩, g₂, ⟨hg₂, _⟩, hne, hlt⟩ :=
        exists_ne_norm_sub_lt_of_infinite_subset_isCompact (isCompact_closedBall 0 R)
          Set.inter_subset_right hinf hδ
      exact not_lt_of_ge (hdisc (g₁ - g₂) (sub_mem hg₁ hg₂) (sub_ne_zero.mpr hne)) hlt
    obtain ⟨v₀, hv₀⟩ := exists_vadd_of_finite_cover_unitCube l hfin.toFinset
      (fun g hg ↦ (hfin.mem_toFinset.mp hg).1)
    refine ⟨v₀, ?_⟩; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨r, hr, hshift⟩ := hv₀ u hu; set x : E := ∑ i, r i • l i
    obtain ⟨g, hgM, hxg⟩ := hM x (Set.mem_univ x)
    have hx_norm : ‖x‖ ≤ ∑ i : Fin m, ‖l i‖ := (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hr i).2
    have hg_ball : g ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, show g = x - (x - g) by abel]
      exact (norm_sub_le x (x - g)).trans (add_le_add hx_norm hxg)
    obtain ⟨y, hy, hsub⟩ := hshift g (hfin.mem_toFinset.mpr ⟨hgM, hg_ball⟩)
    exact ⟨y, hy, by rwa [hsub]⟩
  · exact let ⟨v₀, hv₀⟩ := exists_vadd_posCone_isStrictEtaDenseIn_addSubmonoid l hstrict
      ⟨v₀, hv₀.isEtaDenseIn⟩

/-- `η`-density in `v₀ +ᵥ posConeSpan T` passes to `v +ᵥ posConeSpan T` whenever
`v ∈ v₀ +ᵥ posConeSpan T`. -/
theorem isEtaDenseIn_vadd_posConeSpan_of_mem {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {η : ℝ} {S T : Set E} {v₀ v : E}
    (h : Set.IsEtaDenseIn η S (v₀ +ᵥ posConeSpan T)) (hv : v ∈ v₀ +ᵥ posConeSpan T) :
    Set.IsEtaDenseIn η S (v +ᵥ posConeSpan T) := h.mono_right (vadd_posConeSpan_subset_of_mem hv)

/-- Strict `η`-density in `v₀ +ᵥ posConeSpan T` passes to `v +ᵥ posConeSpan T`. -/
theorem isStrictEtaDenseIn_vadd_posConeSpan_of_mem {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {η : ℝ} {S T : Set E} {v₀ v : E}
    (h : Set.IsStrictEtaDenseIn η S (v₀ +ᵥ posConeSpan T)) (hv : v ∈ v₀ +ᵥ posConeSpan T) :
    Set.IsStrictEtaDenseIn η S (v +ᵥ posConeSpan T) :=
  h.mono_right (vadd_posConeSpan_subset_of_mem hv)

/-! ### Convex cone geometry helpers -/

private lemma smul_mem_interior_of_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) {c : ℝ} (hc : 0 < c)
    {x : E} (hx : x ∈ interior C) : c • x ∈ interior C := by
  have hC_eq : c • C = C := Set.ext fun y ↦ ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ hC_cone c hc.le z hz,
    fun hy ↦ ⟨c⁻¹ • y, hC_cone c⁻¹ (inv_nonneg.mpr hc.le) y hy, smul_inv_smul₀ hc.ne' y⟩⟩
  have hmem : c • x ∈ c • interior C := ⟨x, hx, rfl⟩
  rwa [← interior_smul₀ hc.ne' C, hC_eq] at hmem

private lemma isOpen_pi_forall {ι α : Type*} [Finite ι] [TopologicalSpace α]
    {s : Set α} (hs : IsOpen s) : IsOpen {f : ι → α | ∀ i : ι, f i ∈ s} := by
  rw [show {f : ι → α | ∀ i : ι, f i ∈ s} = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' s by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ hs.preimage (continuous_apply i)

private lemma isOpen_pos_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) :
    IsOpen {v : E | ∀ i : ι, 0 < b.repr v i} :=
  (isOpen_pi_forall isOpen_Ioi).preimage b.equivFun.toLinearMap.continuous_of_finiteDimensional

/-- Supporting functional at any non-interior point of a closed convex cone `C`: there exists
`φ : StrongDual ℝ E`, `φ ≠ 0`, with `φ ≤ 0` on `C` and `0 ≤ φ θ`. -/
theorem exists_supporting_functional_of_notMem_interior_convexCone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) (hC_ne : C.Nonempty)
    {θ : E} (hθ : θ ∉ interior C) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ (∀ x ∈ C, φ x ≤ 0) ∧ 0 ≤ φ θ := by
  have h0C : (0 : E) ∈ C := let ⟨x₀, hx₀⟩ := hC_ne; by simpa using hC_cone 0 le_rfl x₀ hx₀
  by_cases hθC : θ ∈ C
  · by_cases hint_ne : (interior C).Nonempty
    · obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hθ
      obtain ⟨y₀, hy₀⟩ := hint_ne
      have hφθ : 0 ≤ φ θ := by
        by_contra hlt; push Not at hlt
        have hsmall : ∀ c : ℝ, 0 < c → c * φ y₀ < φ θ := fun c hc ↦ by
          simpa [map_smul] using hφ (c • y₀) (smul_mem_interior_of_cone hC_cone hc hy₀)
        rcases le_or_gt 0 (φ y₀) with _ | hy0_neg
        · linarith [hsmall 1 zero_lt_one]
        · have h1 := hsmall (φ θ / (2 * φ y₀)) (div_pos_of_neg_of_neg hlt (by linarith))
          rw [show φ θ / (2 * φ y₀) * φ y₀ = φ θ / 2 by field_simp [hy0_neg.ne]] at h1; linarith
      refine ⟨φ, fun h0 ↦ by have := hφ y₀ hy₀; simp [h0] at this, fun x hxC ↦ ?_, hφθ⟩
      by_contra hpos; push Not at hpos
      let c : ℝ := max 0 ((φ θ - φ y₀ + 1) / φ x)
      have hmem : c • x + y₀ ∈ interior C := by
        rw [show c • x + y₀ = (1 / 2 : ℝ) • ((2 * c) • x) + (1 / 2 : ℝ) • ((2 : ℝ) • y₀) by module]
        exact hC_conv.combo_self_interior_mem_interior (hC_cone (2 * c) (by positivity) x hxC)
          (smul_mem_interior_of_cone hC_cone (by norm_num) hy₀)
          (by norm_num) (by norm_num) (by norm_num)
      have hlt := hφ (c • x + y₀) hmem; rw [map_add, map_smul, smul_eq_mul] at hlt
      linarith [(div_le_iff₀ hpos).mp (le_max_right 0 ((φ θ - φ y₀ + 1) / φ x))]
    · rw [Set.not_nonempty_iff_eq_empty] at hint_ne
      have hspan_ne : Submodule.span ℝ C ≠ ⊤ := fun htop ↦ by
        classical
        obtain ⟨I, hIC, hI_span, hI_ind⟩ := exists_linearIndependent ℝ C
        let b : Module.Basis I ℝ E :=
          Module.Basis.mk hI_ind (by rw [Subtype.range_coe]; exact (hI_span.trans htop).ge)
        have : Finite I := hI_ind.finite; have : Fintype I := Fintype.ofFinite I
        have hC_add : ∀ x y : E, x ∈ C → y ∈ C → x + y ∈ C := fun x y hx hy ↦ by
          simpa [smul_add, smul_smul] using hC_cone 2 (by norm_num) _
            (hC_conv hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
        have hU_sub : {v : E | ∀ i : I, 0 < b.repr v i} ⊆ C := fun v hv ↦ by
          rw [show v = ∑ i : I, b.repr v i • (i : E) by simpa [b] using (b.sum_repr v).symm]
          exact Finset.sum_induction (fun i : I ↦ b.repr v i • (i : E)) (· ∈ C) hC_add h0C
            fun i _ ↦ hC_cone (b.repr v i) (hv i).le (i : E) (hIC i.2)
        have h0_in : (∑ i : I, (1 : ℝ) • b i) ∈ interior C := interior_maximal hU_sub
          (isOpen_pos_repr b) fun i ↦ by
            simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
        simp [hint_ne] at h0_in
      obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ C := by
        by_contra hall; push Not at hall; exact hspan_ne (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨φ, u, hφ_sub, hφ_w⟩ := geometric_hahn_banach_closed_point
        (Submodule.span ℝ C).convex (Submodule.isClosed_of_finiteDimensional _) hw
      have hφ_zero : ∀ x ∈ Submodule.span ℝ C, φ x = 0 := fun x hx ↦ by
        by_contra hne
        have h1 := hφ_sub (((u + 1) / φ x) • x) (Submodule.smul_mem _ _ hx)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1; linarith
      refine ⟨φ, fun h0 ↦ by
        linarith [show (0 : ℝ) < u by simpa [h0] using hφ_sub 0 (Submodule.zero_mem _),
          show u < 0 by simpa [h0] using hφ_w],
        fun x hx ↦ (hφ_zero x (Submodule.subset_span hx)).le,
        (hφ_zero θ (Submodule.subset_span hθC)).ge⟩
  · obtain ⟨φ, u, hφC_lt, hφθ_gt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hθC
    have hu_pos : 0 < u := by simpa using hφC_lt 0 h0C
    have hφθ_pos : 0 < φ θ := lt_trans hu_pos hφθ_gt
    refine ⟨φ, fun h0 ↦ by simp [h0] at hφθ_pos, fun x hxC ↦ ?_, hφθ_pos.le⟩
    by_contra hpos; push Not at hpos
    have hlt := hφC_lt ((u / φ x) • x) (hC_cone _ (div_nonneg hu_pos.le hpos.le) x hxC)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt; exact lt_irrefl u hlt

/-- Supporting functional at a boundary point `θ ∈ C \ interior C` of a closed convex cone `C`. -/
theorem exists_supporting_functional_of_mem_convexCone_notMem_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) (hC_ne : C.Nonempty)
    {θ : E} (hθ_mem : θ ∈ C) (hθ : θ ∉ interior C) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ (∀ x ∈ C, φ x ≤ 0) ∧ φ θ = 0 :=
  let ⟨φ, hφ_ne, hφC, hφθ⟩ :=
    exists_supporting_functional_of_notMem_interior_convexCone hC_conv hC_closed hC_cone hC_ne hθ
  ⟨φ, hφ_ne, hφC, le_antisymm (hφC θ hθ_mem) hφθ⟩

/-- Eventual ray containment: if `C` is closed under nonnegative scaling and `θ ∈ interior C`, then
every ray `t ↦ v + t • θ` eventually lies in any translate `v₀ +ᵥ C`. -/
theorem exists_ray_subset_vadd_of_mem_interior_convexCone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    {θ : E} (hθ : θ ∈ interior C) (v v₀ : E) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → v + t • θ ∈ v₀ +ᵥ C := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ)
  refine ⟨max 1 ((‖v - v₀‖ + 1) / r), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hball : θ + t⁻¹ • (v - v₀) ∈ Metric.ball θ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht_pos), inv_mul_lt_iff₀ ht_pos]
    linarith [(div_le_iff₀ hr_pos).mp ((le_max_right _ _).trans ht)]
  refine ⟨t • (θ + t⁻¹ • (v - v₀)), hC_cone t ht_pos.le _ (hr_sub hball), ?_⟩
  dsimp only; rw [vadd_eq_add, smul_add, smul_inv_smul₀ ht_pos.ne']; abel

/-- Open-cone basis selection inside an interior direction of a cone: if `C` is closed under
nonnegative scaling, `θ ∈ interior C` is nonzero, and `0 < d = Module.finrank ℝ E`, then there
exist `d` nonempty open cones `Ω i ⊆ interior C` such that any tuple `w : Fin d → E` with
`w i ∈ Ω i` is linearly independent and satisfies `θ ∈ interior (posConeSpan (Set.range w))`. -/
theorem exists_openCones_basis_and_mem_interior_posConeSpan
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    {θ : E} (hθ : θ ∈ interior C) (hθ_ne : θ ≠ 0) (hd : 0 < Module.finrank ℝ E) :
    ∃ Ω : Fin (Module.finrank ℝ E) → Set E,
      (∀ i, IsOpen (Ω i)) ∧ (∀ i, (Ω i).Nonempty) ∧
      (∀ i, ∀ c : ℝ, 0 < c → ∀ x ∈ Ω i, c • x ∈ Ω i) ∧ (∀ i, Ω i ⊆ interior C) ∧
      ∀ w : Fin (Module.finrank ℝ E) → E, (∀ i, w i ∈ Ω i) →
        LinearIndependent ℝ w ∧ θ ∈ interior (posConeSpan (Set.range w)) := by
  classical
  set d : ℕ := Module.finrank ℝ E; have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let i0 : Fin d := ⟨0, hd⟩; have : Nonempty (Fin d) := ⟨i0⟩
  have hind_θ : LinearIndepOn ℝ id ({θ} : Set E) := by
    rw [linearIndepOn_singleton_iff]; exact hθ_ne
  let bI := Module.Basis.extend hind_θ
  have : Fintype (hind_θ.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let e_raw : Fin d ≃ _ := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bI).symm).symm
  let θ_I : hind_θ.extend (Set.subset_univ _) := ⟨θ, hind_θ.subset_extend _ (Set.mem_singleton θ)⟩
  let e : Module.Basis (Fin d) ℝ E := bI.reindex ((Equiv.swap i0 (e_raw.symm θ_I)).trans e_raw).symm
  have he0 : e i0 = θ := by simp [e, bI, θ_I]
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθ
  let M_e : ℝ := (∑ j : Fin d, ‖e j‖) + 1
  have hMe_pos : 0 < M_e := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (e j)]
  let r : ℝ := ρ / (4 * M_e); have hr_pos : 0 < r := div_pos hρ_pos (by linarith)
  let v_vec : Fin d → E := fun j ↦ θ + r • (e j - if j = i0 then ∑ k, e k else 0)
  have hv_sum : ∑ k : Fin d, v_vec k = (d : ℝ) • θ := by
    simp only [v_vec, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, smul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hv_ind : LinearIndependent ℝ v_vec := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hexpand : ∑ k : Fin d, c k • v_vec k =
        ∑ k : Fin d, ((if k = i0 then ∑ m, c m else 0) + r * (c k - c i0)) • e k := by
      simp only [v_vec, smul_add, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib,
        smul_smul, ← Finset.sum_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, ← he0]
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      have hcomm : ∑ k : Fin d, (c k * r) • e k = ∑ k : Fin d, (r * c k) • e k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
      rw [hcomm, mul_comm (c i0) r]
    have hcoeff := Fintype.linearIndependent_iff.mp e.linearIndependent _ (hexpand ▸ hc)
    have hc_eq : ∀ j : Fin d, c j = c i0 := fun j ↦ by
      by_cases hj : j = i0
      · exact hj ▸ rfl
      · have h0 := hcoeff j; simp only [hj, ↓reduceIte, zero_add] at h0
        linarith [(mul_eq_zero.mp h0).resolve_left hr_pos.ne']
    have hc0 : c i0 = 0 := by
      have h0 := hcoeff i0
      simp only [↓reduceIte, sub_self, mul_zero, add_zero, hc_eq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hd_pos_r.ne'
    exact fun j ↦ by rw [hc_eq j, hc0]
  have hv_mem : ∀ j : Fin d, v_vec j ∈ interior C := fun j ↦ hρ_sub <| by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [v_vec, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hite : ‖if j = i0 then ∑ k, e k else (0 : E)‖ ≤ ∑ k, ‖e k‖ := by
      split_ifs
      · exact norm_sum_le _ _
      · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle : ‖e j - if j = i0 then ∑ k, e k else 0‖ ≤ 2 * M_e := by
      linarith [norm_sub_le (e j) (if j = i0 then ∑ k, e k else 0),
        Finset.single_le_sum (f := fun k ↦ ‖e k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)]
    have hrM : r * (2 * M_e) = ρ / 2 := by simp only [r]; field_simp [hMe_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hle hr_pos.le]
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hv_ind (Fintype.card_fin d)
  have hb₀_repr : ∀ i : Fin d, b₀.repr ((d : ℝ) • θ) i = 1 := fun i ↦ by
    rw [show (d : ℝ) • θ = ∑ j : Fin d, (1 : ℝ) • b₀ j by simp [b₀, hv_sum]]
    simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
  let mat : (Fin d → E) → Matrix (Fin d) (Fin d) ℝ := fun u j i ↦ b₀.repr (u i) j
  have hmat_cont : Continuous mat := continuous_matrix fun j i ↦
    ((continuous_apply j).comp
      b₀.equivFun.toLinearMap.continuous_of_finiteDimensional).comp (continuous_apply i)
  have hmat_b₀ : mat (fun i ↦ b₀ i) = 1 := by
    ext j i; simp [mat, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hinv_at : ContinuousAt (fun u ↦ (mat u)⁻¹) (fun i ↦ b₀ i) :=
    (hmat_b₀ ▸ continuousAt_matrix_inv 1 (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)).comp
      hmat_cont.continuousAt
  let coeff : (Fin d → E) → (Fin d → ℝ) := fun u ↦ (mat u)⁻¹.mulVec (fun _ ↦ 1)
  have hcoeff_at : ContinuousAt coeff (fun i ↦ b₀ i) :=
    (continuous_pi fun i ↦ by
      change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j : Fin d, M i j * 1)
      fun_prop : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        M.mulVec (fun _ ↦ 1))).continuousAt.comp hinv_at
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (Filter.inter_mem
      (((isOpen_ne (x := (0 : ℝ))).preimage hmat_cont.matrix_det).mem_nhds (by simp [hmat_b₀]))
      (hcoeff_at.preimage_mem_nhds
        ((isOpen_pi_forall (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds fun i ↦ by
          simp [coeff, hmat_b₀])))
    ((isOpen_pi_forall isOpen_interior).mem_nhds fun i ↦ by simpa [b₀] using hv_mem i)
  let Ω : Fin d → Set E := fun i ↦ ⋃ c ∈ Set.Ioi (0 : ℝ), c • Metric.ball (b₀ i) δ
  refine ⟨Ω, fun i ↦ isOpen_biUnion fun c hc ↦ Metric.isOpen_ball.smul₀ hc.ne',
    fun i ↦ ⟨b₀ i, Set.mem_iUnion₂.mpr
      ⟨1, zero_lt_one, b₀ i, Metric.mem_ball_self hδ_pos, one_smul _ _⟩⟩,
    fun i a ha x hx ↦ let ⟨c, hc, y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨a * c, mul_pos ha hc, y, hy, hxy ▸ mul_smul a c y⟩,
    fun i x hx ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨c, hc, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    have huy : Function.update (fun j ↦ b₀ j) i y ∈ Metric.ball (fun j ↦ b₀ j) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro j
      by_cases hij : j = i <;> [subst hij; simp [Function.update_of_ne hij, hδ_pos]]
      simpa using Metric.mem_ball.mp hy
    exact smul_mem_interior_of_cone hC_cone hc (by simpa using (hδ_sub huy).2 i)
  · choose c hc u hu hcu using (fun i ↦
      let ⟨c, hc, u, hu, hcu⟩ := Set.mem_iUnion₂.mp (hw i); ⟨c, hc, u, hu, hcu⟩
      : ∀ i : Fin d, ∃ c : ℝ, 0 < c ∧ ∃ u ∈ Metric.ball (b₀ i) δ, c • u = w i)
    have hu_ball : u ∈ Metric.ball (fun j ↦ b₀ j) δ :=
      Metric.mem_ball.mpr ((dist_pi_lt_iff hδ_pos).mpr fun i ↦ Metric.mem_ball.mp (hu i))
    have hdet_unit : IsUnit (mat u).det := isUnit_iff_ne_zero.mpr (hδ_sub hu_ball).1.1
    have hcoeff_pos : ∀ i : Fin d, 0 < coeff u i := (hδ_sub hu_ball).1.2
    have hu_ind : LinearIndependent ℝ u := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
      have ha0 := congrArg (fun x ↦ (mat u)⁻¹.mulVec x) (show (mat u).mulVec a = 0 by
        ext j; simpa [Matrix.mulVec, dotProduct, mat, map_sum, map_smul, mul_comm] using
          congrArg (fun x ↦ b₀.repr x j) ha)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at ha0; exact congrFun ha0
    have hw_ind : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun a ha i ↦
      (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hu_ind (fun j ↦ a j * c j)
        (by simpa [← hcu, mul_smul] using ha) i)).resolve_right (hc i).ne'
    refine ⟨hw_ind, ?_⟩
    let bw := basisOfLinearIndependentOfCardEqFinrank hw_ind (Fintype.card_fin d)
    have hθ_eq : (d : ℝ) • θ = ∑ i : Fin d, (coeff u i / c i) • w i := by
      apply b₀.repr.injective; ext j
      have hmul : (mat u).mulVec (coeff u) = fun _ ↦ 1 := by
        simp [coeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit]
      change b₀.coord j ((d : ℝ) • θ) = b₀.coord j (∑ i : Fin d, (coeff u i / c i) • w i)
      rw [Module.Basis.coord_apply, hb₀_repr j, ← congrFun hmul j, map_sum]
      simp only [Matrix.mulVec, dotProduct, mat, map_smul, Module.Basis.coord_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hcu i, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp [(hc i).ne']
    have hdθ_int : (d : ℝ) • θ ∈ interior (posConeSpan (Set.range w)) :=
      interior_maximal (t := {x : E | ∀ i : Fin d, 0 < bw.repr x i})
        (fun x hx ↦ (mem_posConeSpan_range_iff w).mpr ⟨fun i ↦ bw.repr x i, fun i ↦ (hx i).le,
          by simpa [bw] using (bw.sum_repr x).symm⟩) (isOpen_pos_repr bw) fun i ↦ by
        have hrepr : bw.repr ((d : ℝ) • θ) i = coeff u i / c i := by
          conv_lhs => rw [hθ_eq]
          simp [show ∀ j, w j = bw j from fun j ↦ by simp [bw], map_sum, Module.Basis.repr_self,
            Finsupp.single_apply]
        rw [hrepr]; exact div_pos (hcoeff_pos i) (hc i)
    simpa [inv_smul_smul₀ hd_pos_r.ne'] using smul_mem_interior_of_cone
      (fun a ha _ hx ↦ smul_mem_posConeSpan ha hx) (inv_pos.mpr hd_pos_r) hdθ_int

/-! ### Concrete positive and negative witnesses -/

/-- Positive witness: `AddSubgroup.closure {1, √2}` is topologically dense in `ℝ`. -/
theorem dense_addSubgroupClosure_one_sqrt_two :
    Dense (AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ) : Set ℝ) := by
  rcases AddSubgroup.dense_or_isCyclic (AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ)) with
    hdense | ⟨⟨a, _⟩, ha⟩
  · exact hdense
  · obtain ⟨m, hm⟩ := ha ⟨1, AddSubgroup.subset_closure (by simp)⟩
    obtain ⟨n, hn⟩ := ha ⟨Real.sqrt 2, AddSubgroup.subset_closure (by simp)⟩
    have hm' : (m : ℝ) * a = 1 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hm
    have hn' : (n : ℝ) * a = Real.sqrt 2 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hn
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hm'
    exact absurd ⟨(n : ℚ) / (m : ℚ), by
      push_cast; rw [← mul_div_mul_right _ _ ha_ne, hm', hn', div_one]⟩ irrational_sqrt_two

/-- Positive witness: `AddSubgroup.closure {1, √2}` is strictly `ε`-dense in `ℝ` for `ε > 0`. -/
theorem isStrictEtaDenseIn_addSubgroupClosure_one_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    Set.IsStrictEtaDenseIn ε (AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ) : Set ℝ) Set.univ :=
  Set.IsStrictEtaDenseIn.of_dense dense_addSubgroupClosure_one_sqrt_two hε

/-- Negative witness: the integer lattice `ℤ ⊆ ℝ` is not `(1 / 3)`-dense in `ℝ`. -/
theorem not_isEtaDenseIn_int_cast_one_third :
    ¬ Set.IsEtaDenseIn (1 / 3 : ℝ) (Int.cast '' (Set.univ : Set ℤ) : Set ℝ) Set.univ := fun h ↦ by
  obtain ⟨_, ⟨z, _, rfl⟩, hle⟩ := h (1 / 2 : ℝ) (Set.mem_univ _)
  rw [Real.norm_eq_abs, abs_le] at hle
  rcases le_or_gt z 0 with hz | hz
  · linarith [(Int.cast_nonpos (R := ℝ)).mpr hz]
  · linarith [show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz]

/-- Negative witness: `0 ∉ interior [0, ∞)` in `ℝ`, witnessed by `-id : StrongDual ℝ ℝ`. -/
theorem zero_notMem_interior_Ici_zero_and_supporting_functional :
    (0 : ℝ) ∉ interior (Set.Ici (0 : ℝ)) ∧
      ∃ φ : StrongDual ℝ ℝ, φ = -(ContinuousLinearMap.id ℝ ℝ) ∧ φ ≠ 0 ∧
        (∀ x ∈ Set.Ici (0 : ℝ), φ x ≤ 0) ∧ φ 0 = 0 :=
  ⟨by rw [interior_Ici]; simp, -(ContinuousLinearMap.id ℝ ℝ), rfl,
    fun h0 ↦ by have := congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) h0; norm_num at this,
    fun _ hx ↦ by simpa using hx, by simp⟩

/-- Sharpness witness for `exists_openCones_basis_and_mem_interior_posConeSpan`: `θ ≠ 0` is
necessary, since no basis `w : Fin 1 → ℝ` of `ℝ` has `0 ∈ interior (posConeSpan (Set.range w))`. -/
theorem zero_notMem_interior_posConeSpan_basis_fin_one
    (w : Fin 1 → ℝ) (hw : LinearIndependent ℝ w) :
    (0 : ℝ) ∉ interior (posConeSpan (Set.range w)) := fun h0 ↦ by
  have hw0 : w 0 ≠ 0 := hw.ne_zero 0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hmem : (-(r / 2) * (w 0 / |w 0|)) ∈ posConeSpan (Set.range w) := interior_subset <|
    hr_sub <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (half_pos hr_pos), abs_div, abs_abs, div_self (abs_pos.mpr hw0).ne', mul_one]
      exact half_lt_self hr_pos
  obtain ⟨c, hc, heq⟩ := (mem_posConeSpan_range_iff w).mp hmem
  rw [Fin.sum_univ_one, smul_eq_mul] at heq
  rcases lt_or_gt_of_ne hw0 with hneg | hpos
  · rw [abs_of_neg hneg, div_neg, div_self hneg.ne, mul_neg_one, neg_neg] at heq
    linarith [mul_nonpos_of_nonneg_of_nonpos (hc 0) hneg.le]
  · rw [abs_of_pos hpos, div_self hpos.ne', mul_one] at heq; linarith [mul_nonneg (hc 0) hpos.le]

end Convex
