module

public import PaperLib.Analysis.BanachLattice.LocallySolid.LebesgueTopology
public import Mathlib.Analysis.Normed.Module.Dual

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Riesz Pseudonorms, Aliprantis–Burkinshaw Generation, and Unbounded Topologies

Theory of Riesz pseudonorms, topological generation of locally solid vector lattices, and the
unbounded seminorm (`um`), unbounded norm (`un`), and unbounded absolute weak (`uaw`) topologies on
real vector lattices and normed vector lattices:

1. **Riesz pseudonorms and generated topologies**: `PaperLib.RieszPseudonorm`,
   `PaperLib.RieszPseudonorm.GeneratesTopology`, `PaperLib.RieszPseudonorm.inducedTopology`,
   linear locally solid structure, net convergence, and Hausdorff criterion.
2. **Birkhoff–Kakutani converse, boundedness, and Fréchet sharpness**:
   `PaperLib.LatticeOrderedAddCommGroup.IsSolid.add`,
   `PaperLib.RieszPseudonorm.generatesTopology_continuous`,
   `PaperLib.locallySolidTopology_iff_exists_generatesTopology`, boundedness on von Neumann
   bounded sets, and `PaperLib.RieszPseudonorm.frechetReal` (`x ↦ |x| / (1 + |x|)`).
3. **Unbounded topologies (`um`, `un`, `uaw`)**: `PaperLib.RieszSeminorm`,
   `PaperLib.RieszSeminorm.truncatedPseudonorm`, `PaperLib.umTopology`, `PaperLib.unTopology`,
   coincidence with the norm topology under `Order.IsStrongOrderUnit`, metrizability via
   `PaperLib.quasiInteriorMetricSpace` under `PaperLib.IsQuasiInteriorPoint`, and
   `PaperLib.uawTopology`.

## Main declarations

- `PaperLib.RieszPseudonorm`, `PaperLib.RieszPseudonorm.GeneratesTopology`,
  `PaperLib.RieszPseudonorm.inducedTopology`,
  `PaperLib.RieszPseudonorm.generatesTopology_inducedTopology`,
  `PaperLib.RieszPseudonorm.GeneratesTopology.tendsto_iff`,
  `PaperLib.RieszPseudonorm.GeneratesTopology.t2Space_iff`
- `PaperLib.LatticeOrderedAddCommGroup.IsSolid.add`,
  `PaperLib.RieszPseudonorm.generatesTopology_continuous`,
  `PaperLib.locallySolidTopology_iff_exists_generatesTopology`,
  `PaperLib.RieszPseudonorm.isBounded_image_of_isVonNBounded`,
  `PaperLib.RieszPseudonorm.inv_nat_mul_le_map_inv_nat_smul`,
  `PaperLib.RieszPseudonorm.frechetReal`,
  `PaperLib.RieszPseudonorm.frechetReal_generatesTopology`,
  `PaperLib.RieszPseudonorm.half_mul_frechetReal_one_lt`
- `PaperLib.RieszSeminorm`, `PaperLib.RieszSeminorm.truncatedPseudonorm`, `PaperLib.UMTendsto`,
  `PaperLib.umTopology`, `PaperLib.UNTendsto`, `PaperLib.unTopology`,
  `PaperLib.unTopology_eq_of_isStrongOrderUnit`, `PaperLib.IsQuasiInteriorPoint`,
  `PaperLib.quasiInteriorMetricSpace`, `PaperLib.UAWTendsto`, `PaperLib.uawTopology`,
  `PaperLib.tendsto_uawTopology_iff_uawTendsto`
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace PaperLib

/-! ### Section 1: Riesz Pseudonorms and Basic Calculus -/

/-- A *Riesz pseudonorm* on a real vector lattice `E` is a nonnegative subadditive functional
`ρ : E → ℝ` vanishing at `0`, monotone in the lattice modulus (`|x| ≤ |y| → ρ x ≤ ρ y`), and
continuous along scalar rays at `0` (`c → 0` implies `ρ (c • x) → 0`). -/
structure RieszPseudonorm (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] where
  /-- Underlying real-valued function of a `RieszPseudonorm`. -/
  toFun : E → ℝ
  /-- Every Riesz pseudonorm takes nonnegative values. -/
  apply_nonneg' : ∀ x : E, 0 ≤ toFun x
  /-- Every Riesz pseudonorm maps `0` to `0`. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity: `ρ (x + y) ≤ ρ x + ρ y`. -/
  map_add_le' : ∀ x y : E, toFun (x + y) ≤ toFun x + toFun y
  /-- Modulus monotonicity: `|x| ≤ |y|` implies `ρ x ≤ ρ y`. -/
  mono_abs' : ∀ ⦃x y : E⦄, |x| ≤ |y| → toFun x ≤ toFun y
  /-- Continuity along scalar rays at `0`: `ρ (c • x) → 0` as `c → 0` in `ℝ`. -/
  tendsto_smul_zero' : ∀ x : E, Tendsto (fun c : ℝ ↦ toFun (c • x)) (𝓝 0) (𝓝 0)

namespace RieszPseudonorm

section LatticeModule
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `FunLike` coercion from `RieszPseudonorm E` to `E → ℝ`. -/
instance instFunLike : FunLike (RieszPseudonorm E) E ℝ where
  coe := RieszPseudonorm.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two Riesz pseudonorms agreeing pointwise are equal. -/
@[ext] theorem ext {ρ₁ ρ₂ : RieszPseudonorm E} (h : ∀ x : E, ρ₁ x = ρ₂ x) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

@[simp, grind =] lemma mk_apply (toFun : E → ℝ) (h₁ : ∀ x, 0 ≤ toFun x) (h₂ : toFun 0 = 0)
    (h₃ : ∀ x y, toFun (x + y) ≤ toFun x + toFun y)
    (h₄ : ∀ ⦃x y⦄, |x| ≤ |y| → toFun x ≤ toFun y)
    (h₅ : ∀ x, Tendsto (fun c : ℝ ↦ toFun (c • x)) (𝓝 0) (𝓝 0)) (x : E) :
    (RieszPseudonorm.mk toFun h₁ h₂ h₃ h₄ h₅) x = toFun x := by rfl

/-- Nonnegativity of a Riesz pseudonorm: `0 ≤ ρ x`. -/
theorem apply_nonneg (ρ : RieszPseudonorm E) (x : E) : 0 ≤ ρ x := ρ.apply_nonneg' x

/-- A Riesz pseudonorm vanishes at `0`. -/
@[simp, grind =] theorem map_zero (ρ : RieszPseudonorm E) : ρ 0 = 0 := ρ.map_zero'

/-- Subadditivity of a Riesz pseudonorm: `ρ (x + y) ≤ ρ x + ρ y`. -/
theorem map_add_le (ρ : RieszPseudonorm E) (x y : E) : ρ (x + y) ≤ ρ x + ρ y := ρ.map_add_le' x y

/-- Modulus monotonicity of a Riesz pseudonorm: `|x| ≤ |y| → ρ x ≤ ρ y`. -/
theorem mono_abs (ρ : RieszPseudonorm E) {x y : E} (h : |x| ≤ |y|) : ρ x ≤ ρ y := ρ.mono_abs' h

/-- Symmetry of a Riesz pseudonorm under negation: `ρ (-x) = ρ x`. -/
@[simp, grind =] theorem map_neg (ρ : RieszPseudonorm E) (x : E) : ρ (-x) = ρ x :=
  le_antisymm (ρ.mono_abs (abs_neg x).le) (ρ.mono_abs (abs_neg x).ge)

/-- Subadditivity on differences: `ρ (x - y) ≤ ρ x + ρ y`. -/
theorem map_sub_le (ρ : RieszPseudonorm E) (x y : E) : ρ (x - y) ≤ ρ x + ρ y := by
  simpa [sub_eq_add_neg] using ρ.map_add_le x (-y)

/-- Reverse triangle inequality for a Riesz pseudonorm: `|ρ x - ρ y| ≤ ρ (x - y)`. -/
theorem abs_sub_map_le (ρ : RieszPseudonorm E) (x y : E) : |ρ x - ρ y| ≤ ρ (x - y) := by
  refine abs_sub_le_iff.mpr ⟨by linarith [sub_add_cancel x y ▸ ρ.map_add_le (x - y) y], ?_⟩
  have hneg : ρ (y - x) = ρ (x - y) := by rw [← neg_sub, ρ.map_neg]
  linarith [sub_add_cancel y x ▸ ρ.map_add_le (y - x) x]

/-- Natural-multiple subadditivity: `ρ (n • x) ≤ n * ρ x`. -/
theorem map_nsmul_le (ρ : RieszPseudonorm E) (n : ℕ) (x : E) : ρ (n • x) ≤ (n : ℝ) * ρ x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact (ρ.map_add_le (k • x) x).trans (add_le_add_left ih _)

/-- Subadditive reciprocal-integer lower bound: `(n : ℝ)⁻¹ * ρ x ≤ ρ ((n : ℝ)⁻¹ • x)` for
`0 < n`. -/
theorem inv_nat_mul_le_map_inv_nat_smul (ρ : RieszPseudonorm E) (x : E) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * ρ x ≤ ρ ((n : ℝ)⁻¹ • x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : n • ((n : ℝ)⁻¹ • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  exact (inv_mul_le_iff₀ hn_pos).mpr (by simpa only [hmul] using ρ.map_nsmul_le n ((n : ℝ)⁻¹ • x))

/-- Scalar ray continuity at `0`: `ρ (c • x) → 0` as `c → 0`. -/
theorem tendsto_smul_zero (ρ : RieszPseudonorm E) (x : E) :
    Tendsto (fun c : ℝ ↦ ρ (c • x)) (𝓝 0) (𝓝 0) := ρ.tendsto_smul_zero' x

/-- Reciprocal-natural ray convergence: `ρ ((n : ℝ)⁻¹ • x) → 0` as `n → ∞`. -/
theorem tendsto_nat_inv_smul_zero (ρ : RieszPseudonorm E) (x : E) :
    Tendsto (fun n : ℕ ↦ ρ ((n : ℝ)⁻¹ • x)) atTop (𝓝 0) :=
  (ρ.tendsto_smul_zero x).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end LatticeModule

section OrderedLatticeModule
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- A Riesz pseudonorm is invariant under the lattice modulus: `ρ |x| = ρ x`. -/
@[simp, grind =] theorem map_abs (ρ : RieszPseudonorm E) (x : E) : ρ |x| = ρ x :=
  le_antisymm (ρ.mono_abs (abs_abs x).le) (ρ.mono_abs (abs_abs x).ge)

/-- Order monotonicity of a Riesz pseudonorm on the positive cone: `0 ≤ x ≤ y → ρ x ≤ ρ y`. -/
theorem mono_nonneg (ρ : RieszPseudonorm E) {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : ρ x ≤ ρ y :=
  ρ.mono_abs (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)

end OrderedLatticeModule

section VectorLattice
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E]

/-- Unit-interval scalar contraction: `|c| ≤ 1` implies `ρ (c • x) ≤ ρ x`. -/
theorem map_smul_le_of_abs_le_one (ρ : RieszPseudonorm E) {c : ℝ} (hc : |c| ≤ 1) (x : E) :
    ρ (c • x) ≤ ρ x := by
  refine ρ.mono_abs ?_
  rw [VectorLattice.abs_smul]
  have hsub : 0 ≤ (1 - |c|) • |x| := smul_nonneg (sub_nonneg.mpr hc) (abs_nonneg x)
  rwa [sub_smul, one_smul, sub_nonneg] at hsub

private lemma map_smul_le_nat_mul (ρ : RieszPseudonorm E) (c : ℝ) (x : E) {m : ℕ}
    (hm : |c| ≤ (m : ℝ)) : ρ (c • x) ≤ (m : ℝ) * ρ x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hc0 : c = 0 := abs_nonpos_iff.mp (by simpa using hm); simp [hc0]
  · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hd : |c / (m : ℝ)| ≤ 1 := by rwa [abs_div, abs_of_pos hm_real, div_le_one hm_real]
    have hsplit : c • x = m • ((c / (m : ℝ)) • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hm_real.ne']
    rw [hsplit]
    exact (ρ.map_nsmul_le m _).trans
      (mul_le_mul_of_nonneg_left (ρ.map_smul_le_of_abs_le_one hd x) hm_real.le)

end VectorLattice

/-! ### Section 2: Generated Topologies and Induced Locally Solid Structure -/

section GeneratedTopology
variable {J E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A family `ρ : J → RieszPseudonorm E` *generates* a topology on `E` if for every `x₀ : E`,
`𝓝 x₀` has the basis of finite intersections `⋂ j ∈ F, {x : E | ρ j (x - x₀) < ε}` (`0 < ε`). -/
@[expose]
def GeneratesTopology (ρ : J → RieszPseudonorm E) [TopologicalSpace E] : Prop :=
  ∀ x₀ : E, (𝓝 x₀).HasBasis (fun p : Finset J × ℝ ↦ 0 < p.2)
    (fun p ↦ ⋂ j ∈ p.1, {x : E | ρ j (x - x₀) < p.2})

lemma generatesTopology_def (ρ : J → RieszPseudonorm E) [TopologicalSpace E] :
    GeneratesTopology ρ = (∀ x₀ : E, (𝓝 x₀).HasBasis (fun p : Finset J × ℝ ↦ 0 < p.2)
      (fun p ↦ ⋂ j ∈ p.1, {x : E | ρ j (x - x₀) < p.2})) := by rfl

@[grind =] lemma generatesTopology_iff {ρ : J → RieszPseudonorm E} [TopologicalSpace E] :
    GeneratesTopology ρ ↔ ∀ x₀ : E, (𝓝 x₀).HasBasis (fun p : Finset J × ℝ ↦ 0 < p.2)
      (fun p ↦ ⋂ j ∈ p.1, {x : E | ρ j (x - x₀) < p.2}) := by rfl

/-- Neighborhood-basis projection at `x₀` from `GeneratesTopology`. -/
theorem GeneratesTopology.hasBasis_nhds {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) (x₀ : E) :
    (𝓝 x₀).HasBasis (fun p : Finset J × ℝ ↦ 0 < p.2)
      (fun p ↦ ⋂ j ∈ p.1, {x : E | ρ j (x - x₀) < p.2}) := h x₀

/-- Zero-neighborhood basis projection from `GeneratesTopology`. -/
theorem GeneratesTopology.hasBasis_nhds_zero {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) :
    (𝓝 (0 : E)).HasBasis (fun p : Finset J × ℝ ↦ 0 < p.2)
      (fun p ↦ ⋂ j ∈ p.1, {x : E | ρ j x < p.2}) := by simpa only [sub_zero] using h (0 : E)

/-- Explicit neighborhood membership criterion under `GeneratesTopology`. -/
theorem GeneratesTopology.mem_nhds_iff {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) {x₀ : E} {U : Set E} :
    U ∈ 𝓝 x₀ ↔ ∃ (F : Finset J) (ε : ℝ), 0 < ε ∧ (⋂ j ∈ F, {x : E | ρ j (x - x₀) < ε}) ⊆ U := by
  rw [(h x₀).mem_iff]
  exact ⟨fun ⟨⟨F, ε⟩, hε, hsub⟩ ↦ ⟨F, ε, hε, hsub⟩, fun ⟨F, ε, hε, hsub⟩ ↦ ⟨⟨F, ε⟩, hε, hsub⟩⟩

/-- At most one topology on `E` is generated by a given family of Riesz pseudonorms. -/
theorem GeneratesTopology.eq_of_generatesTopology {ρ : J → RieszPseudonorm E}
    {t₁ t₂ : TopologicalSpace E}
    (h₁ : @GeneratesTopology J E _ _ _ ρ t₁) (h₂ : @GeneratesTopology J E _ _ _ ρ t₂) :
    t₁ = t₂ := TopologicalSpace.ext_nhds fun x₀ ↦ (h₁ x₀).eq_of_same_basis (h₂ x₀)

@[instance_reducible]
private def filterBasis (ρ : J → RieszPseudonorm E) : AddGroupFilterBasis E where
  sets := {V : Set E | ∃ (F : Finset J) (ε : ℝ), 0 < ε ∧ V = ⋂ j ∈ F, {x : E | ρ j x < ε}}
  nonempty := ⟨univ, ∅, 1, one_pos, by simp⟩
  inter_sets := by
    rintro _ _ ⟨F₁, ε₁, hε₁, rfl⟩ ⟨F₂, ε₂, hε₂, rfl⟩; classical
    refine ⟨⋂ j ∈ F₁ ∪ F₂, {x : E | ρ j x < min ε₁ ε₂},
      ⟨F₁ ∪ F₂, min ε₁ ε₂, lt_min hε₁ hε₂, rfl⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
    · simp only [mem_iInter, mem_ofPred_eq] at hx ⊢
      exact fun j hj ↦ (hx j (Finset.mem_union_left F₂ hj)).trans_le (min_le_left _ _)
    · simp only [mem_iInter, mem_ofPred_eq] at hx ⊢
      exact fun j hj ↦ (hx j (Finset.mem_union_right F₁ hj)).trans_le (min_le_right _ _)
  zero' := by rintro _ ⟨_, ε, hε, rfl⟩; simp [hε]
  add' := by
    rintro _ ⟨F, ε, hε, rfl⟩
    refine ⟨⋂ j ∈ F, {x : E | ρ j x < ε / 2}, ⟨F, ε / 2, half_pos hε, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩; simp only [mem_iInter, mem_ofPred_eq] at hx hy ⊢
    exact fun j hj ↦ ((ρ j).map_add_le x y).trans_lt
      ((add_lt_add (hx j hj) (hy j hj)).trans_eq (add_halves ε))
  neg' := by
    rintro _ ⟨F, ε, hε, rfl⟩
    exact ⟨⋂ j ∈ F, {x : E | ρ j x < ε}, ⟨F, ε, hε, rfl⟩, fun _ hx ↦ by
      simpa only [mem_preimage, mem_iInter, mem_ofPred_eq, map_neg] using hx⟩
  conj' x₀ := by
    rintro _ ⟨F, ε, hε, rfl⟩
    exact ⟨⋂ j ∈ F, {x : E | ρ j x < ε}, ⟨F, ε, hε, rfl⟩, fun _ hx ↦ by
      simpa [add_neg_cancel_comm] using hx⟩

/-- The canonical topology on `E` induced by an indexed family `ρ : J → RieszPseudonorm E`. -/
@[instance_reducible]
def inducedTopology (ρ : J → RieszPseudonorm E) : TopologicalSpace E :=
  (filterBasis ρ).topology

/-- The topology `RieszPseudonorm.inducedTopology ρ` is generated by `ρ`. -/
theorem generatesTopology_inducedTopology (ρ : J → RieszPseudonorm E) :
    @GeneratesTopology J E _ _ _ ρ (inducedTopology ρ) := fun x₀ ↦
  Filter.HasBasis.mk fun U ↦ by
    rw [((filterBasis ρ).nhds_hasBasis x₀).mem_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨F, ε, hε, rfl⟩, hsub⟩
      exact ⟨(F, ε), hε, fun x hx ↦ hsub ⟨x - x₀, by simpa using hx, add_sub_cancel x₀ x⟩⟩
    · rintro ⟨⟨F, ε⟩, hε, hsub⟩
      refine ⟨⋂ j ∈ F, {y : E | ρ j y < ε}, ⟨F, ε, hε, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; exact hsub (by simpa [add_sub_cancel_left] using hy)

/-- Any topology generated by `ρ` coincides with `RieszPseudonorm.inducedTopology ρ`. -/
theorem GeneratesTopology.eq_inducedTopology {ρ : J → RieszPseudonorm E} [t : TopologicalSpace E]
    (h : GeneratesTopology ρ) : t = inducedTopology ρ :=
  h.eq_of_generatesTopology (generatesTopology_inducedTopology ρ)

/-- Any topology generated by Riesz pseudonorms makes `E` a topological additive group. -/
theorem GeneratesTopology.isTopologicalAddGroup {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) : IsTopologicalAddGroup E := by
  rw [h.eq_inducedTopology]; exact (filterBasis ρ).isTopologicalAddGroup

/-- Any topology generated by Riesz pseudonorms is locally solid. -/
theorem GeneratesTopology.locallySolidTopology {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) : LocallySolidTopology E := by
  refine LocallySolidTopology.of_exists_solid_subset fun U hU ↦ ?_
  obtain ⟨⟨F, ε⟩, hε, hsub⟩ := h.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨⋂ j ∈ F, {x : E | ρ j x < ε}, h.hasBasis_nhds_zero.mem_of_mem hε,
    fun _ hx _ hyx ↦ ?_, hsub⟩
  simp only [mem_iInter, mem_ofPred_eq] at hx ⊢
  exact fun j hj ↦ ((ρ j).mono_abs hyx).trans_lt (hx j hj)

/-- Every Riesz pseudonorm in a generating family is continuous. -/
theorem GeneratesTopology.continuous {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) (j : J) : Continuous (ρ j) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  refine Filter.mem_of_superset ((h x₀).mem_of_mem (i := ({j}, ε)) hε) fun x hx ↦ ?_
  change dist (ρ j x) (ρ j x₀) < ε
  rw [Real.dist_eq]; exact ((ρ j).abs_sub_map_le x x₀).trans_lt (by simpa using hx)

/-- **Filter/net convergence criterion**: under `GeneratesTopology ρ`, `f` tends to `x₀` along `l`
if and only if `ρ j (f a - x₀) → 0` in `ℝ` for every `j : J`. -/
theorem GeneratesTopology.tendsto_iff {α : Type*} {ρ : J → RieszPseudonorm E}
    [TopologicalSpace E] (h : GeneratesTopology ρ) {f : α → E} {l : Filter α} {x₀ : E} :
    Tendsto f l (𝓝 x₀) ↔ ∀ j : J, Tendsto (fun a ↦ ρ j (f a - x₀)) l (𝓝 0) := by
  rw [(h x₀).tendsto_right_iff]
  refine ⟨fun hf j ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ (hf ({j}, ε) hε).mono fun a ha ↦ ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg ((ρ j).apply_nonneg _)]; simpa using ha
  · rintro hf ⟨F, ε⟩ hε
    refine ((Filter.eventually_all_finset F).mpr fun j _ ↦
      (hf j).eventually (Iio_mem_nhds hε)).mono fun _ ha ↦ by simpa using ha

/-- **Hausdorff separation criterion**: a topology generated by `ρ : J → RieszPseudonorm E` is
`T2Space` if and only if `(∀ j, ρ j x = 0) → x = 0`. -/
theorem GeneratesTopology.t2Space_iff {ρ : J → RieszPseudonorm E} [t : TopologicalSpace E]
    (h : GeneratesTopology ρ) : T2Space E ↔ ∀ x : E, (∀ j : J, ρ j x = 0) → x = 0 := by
  have heq : (filterBasis ρ).topology = t := h.eq_inducedTopology.symm
  rw [(filterBasis ρ).t2Space_iff_sInter_subset heq]; constructor
  · intro hs x hx
    refine hs fun V hV ↦ ?_
    rcases hV with ⟨F, ε, hε, rfl⟩
    simp only [mem_iInter, mem_ofPred_eq]; exact fun j _ ↦ by rw [hx j]; exact hε
  · intro hs x hx
    refine mem_singleton_iff.mpr (hs x fun j ↦ le_antisymm ?_ ((ρ j).apply_nonneg x))
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    simpa [zero_add] using (hx _ ⟨{j}, ε, hε, rfl⟩ : x ∈ ⋂ k ∈ ({j} : Finset J), {y | ρ k y < ε})

end GeneratedTopology

section GeneratedContinuousSMul
variable {J E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E]

/-- On a real vector lattice, any topology generated by Riesz pseudonorms satisfies
`ContinuousSMul ℝ E`. -/
theorem GeneratesTopology.continuousSMul {ρ : J → RieszPseudonorm E} [TopologicalSpace E]
    (h : GeneratesTopology ρ) : ContinuousSMul ℝ E := by
  have _ : IsTopologicalAddGroup E := h.isTopologicalAddGroup
  refine ContinuousSMul.of_basis_zero h.hasBasis_nhds_zero ?_ ?_ ?_
  · rintro ⟨F, ε⟩ hε
    refine ⟨Metric.closedBall (0 : ℝ) 1, Metric.closedBall_mem_nhds 0 one_pos, (F, ε), hε, ?_⟩
    rintro _ ⟨c, hc, x, hx, rfl⟩
    have hc1 : |c| ≤ 1 := by simpa [Real.norm_eq_abs] using hc
    simp only [mem_iInter, mem_ofPred_eq] at hx ⊢
    exact fun j hj ↦ ((ρ j).map_smul_le_of_abs_le_one hc1 x).trans_lt (hx j hj)
  · rintro c₀ ⟨F, ε⟩ hε
    obtain ⟨k, hk⟩ := exists_nat_ge |c₀|
    let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hc_le : |c₀| ≤ (m : ℝ) := hk.trans (Nat.cast_le.mpr (Nat.le_succ k))
    refine ⟨(F, ε / (m : ℝ)), div_pos hε hm_pos, fun x hx ↦ ?_⟩
    simp only [mem_iInter, mem_ofPred_eq] at hx ⊢
    exact fun j hj ↦ ((ρ j).map_smul_le_nat_mul c₀ x hc_le).trans_lt
      ((mul_lt_mul_of_pos_left (hx j hj) hm_pos).trans_eq (mul_div_cancel₀ ε hm_pos.ne'))
  · rintro m₀ ⟨F, ε⟩ hε
    refine ((Filter.eventually_all_finset F).mpr fun j _ ↦
      ((ρ j).tendsto_smul_zero m₀).eventually (Iio_mem_nhds hε)).mono fun _ hc ↦ by simpa using hc

end GeneratedContinuousSMul

end RieszPseudonorm

/-! ### Section 3: Birkhoff–Kakutani Converse, Boundedness, and Fréchet Pseudonorm -/

/-- Pointwise sums of solid subsets in a lattice-ordered additive group are solid, by signed Riesz
decomposition (`VectorLattice.riesz_decomp_abs_le`). -/
theorem LatticeOrderedAddCommGroup.IsSolid.add {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s t : Set E} (hs : LatticeOrderedAddCommGroup.IsSolid s)
    (ht : LatticeOrderedAddCommGroup.IsSolid t) :
    LatticeOrderedAddCommGroup.IsSolid (s + t) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ y hy
  obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := VectorLattice.riesz_decomp_abs_le (abs_nonneg a)
    (abs_nonneg b) (hy.trans (abs_add_le a b))
  exact ⟨y₁, hs ha hy₁, y₂, ht hb hy₂, rfl⟩

namespace RieszPseudonorm

section BKGroup
variable {E : Type*} [AddCommGroup E]

private def bkRem (U : ℕ → Set E) (k m : ℕ) : Set E := if m % 2 = 1 then U (k + 1) else 0

private lemma bkRem_zero {U : ℕ → Set E} {k m : ℕ} (h : m % 2 = 0) : bkRem U k m = 0 := by
  simp [bkRem, h]

private lemma bkRem_one {U : ℕ → Set E} {k m : ℕ} (h : m % 2 = 1) : bkRem U k m = U (k + 1) := by
  simp [bkRem, h]

private def bkSet (U : ℕ → Set E) : ℕ → ℕ → Set E
  | 0, 0 => 0
  | 0, _ + 1 => univ
  | k + 1, m => bkSet U k (m / 2) + bkRem U k m

private lemma bkSet_zero (U : ℕ → Set E) (k : ℕ) : bkSet U k 0 = 0 := by
  induction k with | zero => rfl | succ _ ih => simp [bkSet, bkRem, ih]

private lemma zero_mem_bkSet {U : ℕ → Set E} (hU0 : ∀ n, (0 : E) ∈ U n) :
    ∀ k m : ℕ, (0 : E) ∈ bkSet U k m
  | 0, 0 => Set.zero_mem_zero
  | 0, _ + 1 => trivial
  | k + 1, m => ⟨0, zero_mem_bkSet hU0 k (m / 2), 0, by
      dsimp [bkRem]; split_ifs; exacts [hU0 (k + 1), Set.zero_mem_zero], add_zero 0⟩

private lemma bkSet_succ_one (U : ℕ → Set E) (k : ℕ) : bkSet U (k + 1) 1 = U (k + 1) := by
  simp [bkSet, bkRem, bkSet_zero]

private lemma subset_bkSet_one (U : ℕ → Set E) (k : ℕ) : U k ⊆ bkSet U k 1 := by
  cases k with | zero => exact subset_univ _ | succ k => rw [bkSet_succ_one]

private lemma bkSet_succ_two_mul (U : ℕ → Set E) (k m : ℕ) :
    bkSet U (k + 1) (2 * m) = bkSet U k m := by
  simp [bkSet, bkRem, Nat.mul_div_right m two_pos, Nat.mul_mod_right 2 m]

private lemma bkSet_add_pow (U : ℕ → Set E) (k : ℕ) :
    ∀ d m : ℕ, bkSet U (k + d) (2 ^ d * m) = bkSet U k m
  | 0, m => by simp
  | d + 1, m => by
    rw [← Nat.add_assoc, show 2 ^ (d + 1) * m = 2 * (2 ^ d * m) by ring,
      bkSet_succ_two_mul, bkSet_add_pow U k d m]

private lemma bkSet_add_subset {U : ℕ → Set E} (hU_add : ∀ n, U (n + 1) + U (n + 1) ⊆ U n) :
    ∀ k m₁ m₂ : ℕ, bkSet U k m₁ + bkSet U k m₂ ⊆ bkSet U k (m₁ + m₂)
  | 0, 0, 0 => by simp [bkSet]
  | 0, 0, _ + 1 => by simp [bkSet]
  | 0, n + 1, m => by rw [show n + 1 + m = (n + m) + 1 by omega]; exact subset_univ _
  | k + 1, m₁, m₂ => by
    change (bkSet U k (m₁ / 2) + bkRem U k m₁) + (bkSet U k (m₂ / 2) + bkRem U k m₂) ⊆
      bkSet U k ((m₁ + m₂) / 2) + bkRem U k (m₁ + m₂)
    rw [add_add_add_comm]
    have ih := bkSet_add_subset hU_add k (m₁ / 2) (m₂ / 2)
    rcases Nat.mod_two_eq_zero_or_one m₁ with h₁ | h₁ <;>
      rcases Nat.mod_two_eq_zero_or_one m₂ with h₂ | h₂
    · rw [bkRem_zero h₁, bkRem_zero h₂, bkRem_zero (by omega),
        show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 by omega, add_zero, add_zero, add_zero]; exact ih
    · rw [bkRem_zero h₁, bkRem_one h₂, bkRem_one (by omega),
        show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 by omega, zero_add]; exact Set.add_subset_add_right ih
    · rw [bkRem_one h₁, bkRem_zero h₂, bkRem_one (by omega),
        show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 by omega, add_zero]; exact Set.add_subset_add_right ih
    · rw [bkRem_one h₁, bkRem_one h₂, bkRem_zero (by omega),
        show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 + 1 by omega, add_zero]
      exact (Set.add_subset_add ih ((hU_add k).trans (subset_bkSet_one U k))).trans
        (bkSet_add_subset hU_add k (m₁ / 2 + m₂ / 2) 1)

private lemma bkSet_mono_nat {U : ℕ → Set E} (hU0 : ∀ n, (0 : E) ∈ U n)
    (hU_add : ∀ n, U (n + 1) + U (n + 1) ⊆ U n) (k : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    bkSet U k m₁ ⊆ bkSet U k m₂ := fun x hx ↦ by
  have hsum := bkSet_add_subset hU_add k m₁ (m₂ - m₁)
    ⟨x, hx, 0, zero_mem_bkSet hU0 k (m₂ - m₁), rfl⟩
  dsimp only at hsum; rwa [add_zero, Nat.add_sub_of_le hle] at hsum

private lemma bkSet_mono_dyadic {U : ℕ → Set E} (hU0 : ∀ n, (0 : E) ∈ U n)
    (hU_add : ∀ n, U (n + 1) + U (n + 1) ⊆ U n) {k₁ m₁ k₂ m₂ : ℕ}
    (hle : (m₁ : ℝ) / (2 : ℝ) ^ k₁ ≤ (m₂ : ℝ) / (2 : ℝ) ^ k₂) :
    bkSet U k₁ m₁ ⊆ bkSet U k₂ m₂ := by
  have hmul_real : ((2 ^ k₂ * m₁ : ℕ) : ℝ) ≤ ((2 ^ k₁ * m₂ : ℕ) : ℝ) := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle; linarith
  rw [← bkSet_add_pow U k₁ k₂ m₁, ← bkSet_add_pow U k₂ k₁ m₂, Nat.add_comm k₂ k₁]
  exact bkSet_mono_nat hU0 hU_add (k₁ + k₂) (Nat.cast_le.mp hmul_real)

private def bkSetReal (U : ℕ → Set E) (x : E) : Set ℝ :=
  {r : ℝ | ∃ k m : ℕ, x ∈ bkSet U k m ∧ r = (m : ℝ) / (2 : ℝ) ^ k}

private lemma one_mem_bkSetReal (U : ℕ → Set E) (x : E) : 1 ∈ bkSetReal U x :=
  ⟨0, 1, trivial, by simp⟩

private lemma bddBelow_bkSetReal (U : ℕ → Set E) (x : E) : BddBelow (bkSetReal U x) :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩

private noncomputable abbrev bkFun (U : ℕ → Set E) (x : E) : ℝ := sInf (bkSetReal U x)

end BKGroup

section BKSolid
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

private lemma isSolid_zero_set : LatticeOrderedAddCommGroup.IsSolid (0 : Set E) := by
  intro x hx y hy
  obtain rfl : x = 0 := Set.mem_zero.mp hx
  rw [abs_zero] at hy
  have hy0 : |y| = 0 := le_antisymm hy (abs_nonneg y)
  exact Set.mem_zero.mpr
    (le_antisymm ((le_abs_self y).trans_eq hy0) (neg_nonpos.mp ((neg_le_abs y).trans_eq hy0)))

private lemma isSolid_bkSet {U : ℕ → Set E}
    (hUs : ∀ n, LatticeOrderedAddCommGroup.IsSolid (U n)) :
    ∀ k m : ℕ, LatticeOrderedAddCommGroup.IsSolid (bkSet U k m)
  | 0, 0 => isSolid_zero_set
  | 0, _ + 1 => fun _ _ _ _ ↦ trivial
  | k + 1, m => LatticeOrderedAddCommGroup.IsSolid.add (isSolid_bkSet hUs k (m / 2)) <| by
      dsimp [bkRem]; split_ifs; exacts [hUs (k + 1), isSolid_zero_set]

private lemma exists_birkhoffKakutani_rieszPseudonorm [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallySolidTopology E]
    {U₀ : Set E} (hU₀ : U₀ ∈ 𝓝 (0 : E)) (hU₀s : LatticeOrderedAddCommGroup.IsSolid U₀) :
    ∃ ρ : RieszPseudonorm E, Continuous ρ ∧ {x : E | ρ x < (2 : ℝ)⁻¹} ⊆ U₀ := by
  have hstep : ∀ W : Set E, W ∈ 𝓝 (0 : E) →
      ∃ V : Set E, V ∈ 𝓝 (0 : E) ∧ LatticeOrderedAddCommGroup.IsSolid V ∧ V + V ⊆ W := by
    intro W hW
    have hmem : (fun p : E × E ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : E), (0 : E)) :=
      continuous_add.continuousAt (by simpa using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := hmem
    obtain ⟨V, hV₀, hVs, hVAB⟩ := LocallySolidTopology.exists_solid_subset (Filter.inter_mem hA hB)
    refine ⟨V, hV₀, hVs, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact hAB (mk_mem_prod (hVAB hx).1 (hVAB hy).2)
  choose nextV hnext_nhds hnext_solid hnext_add using
    fun W : {S : Set E // S ∈ 𝓝 (0 : E)} ↦ hstep W.1 W.2
  let seq : ℕ → {S : Set E // S ∈ 𝓝 (0 : E)} := fun n ↦
    Nat.rec ⟨U₀, hU₀⟩ (fun _ W ↦ ⟨nextV W, hnext_nhds W⟩) n
  let U : ℕ → Set E := fun n ↦ (seq n).1
  have hU_nhds : ∀ n, U n ∈ 𝓝 (0 : E) := fun n ↦ (seq n).2
  have hU0 : ∀ n, (0 : E) ∈ U n := fun n ↦ mem_of_mem_nhds (hU_nhds n)
  have hUs : ∀ n, LatticeOrderedAddCommGroup.IsSolid (U n) := fun n ↦ by
    cases n with | zero => exact hU₀s | succ k => exact hnext_solid (seq k)
  have hU_add : ∀ n, U (n + 1) + U (n + 1) ⊆ U n := fun n ↦ hnext_add (seq n)
  have hg_nonneg : ∀ x : E, 0 ≤ bkFun U x := fun x ↦
    le_csInf ⟨1, one_mem_bkSetReal U x⟩ fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ by positivity
  have hg_zero : bkFun U 0 = 0 :=
    le_antisymm (csInf_le (bddBelow_bkSetReal U 0) ⟨0, 0, Set.zero_mem_zero, by simp⟩)
      (hg_nonneg 0)
  have hg_add : ∀ x y : E, bkFun U (x + y) ≤ bkFun U x + bkFun U y := fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨k₁, m₁, hx₁, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_bkSetReal U x⟩
      (show bkFun U x < bkFun U x + ε / 2 by linarith [half_pos hε])
    obtain ⟨_, ⟨k₂, m₂, hy₂, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_bkSetReal U y⟩
      (show bkFun U y < bkFun U y + ε / 2 by linarith [half_pos hε])
    have hmem : x + y ∈ bkSet U (k₁ + k₂) (2 ^ k₂ * m₁ + 2 ^ k₁ * m₂) := by
      refine bkSet_add_subset hU_add (k₁ + k₂) (2 ^ k₂ * m₁) (2 ^ k₁ * m₂) ?_
      rw [bkSet_add_pow U k₁ k₂ m₁, Nat.add_comm k₁ k₂, bkSet_add_pow U k₂ k₁ m₂]
      exact ⟨x, hx₁, y, hy₂, rfl⟩
    have hval : ((2 ^ k₂ * m₁ + 2 ^ k₁ * m₂ : ℕ) : ℝ) / (2 : ℝ) ^ (k₁ + k₂) =
        (m₁ : ℝ) / (2 : ℝ) ^ k₁ + (m₂ : ℝ) / (2 : ℝ) ^ k₂ := by
      push_cast; rw [pow_add]; field_simp
    have hle : bkFun U (x + y) ≤ ((2 ^ k₂ * m₁ + 2 ^ k₁ * m₂ : ℕ) : ℝ) / (2 : ℝ) ^ (k₁ + k₂) :=
      csInf_le (bddBelow_bkSetReal U (x + y))
        ⟨k₁ + k₂, 2 ^ k₂ * m₁ + 2 ^ k₁ * m₂, hmem, rfl⟩
    linarith
  have hg_mono : ∀ ⦃x y : E⦄, |x| ≤ |y| → bkFun U x ≤ bkFun U y := fun x y hxy ↦
    csInf_le_csInf (bddBelow_bkSetReal U x) ⟨1, one_mem_bkSetReal U y⟩
      fun _ ⟨k, m, hy, hr⟩ ↦ ⟨k, m, isSolid_bkSet hUs k m hy hxy, hr⟩
  have hg_le_pow : ∀ (k : ℕ) {x : E}, x ∈ U (k + 1) → bkFun U x ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
    intro k x hx
    have hmem : x ∈ bkSet U (k + 1) 1 := by rwa [bkSet_succ_one]
    simpa [inv_pow] using (csInf_le (bddBelow_bkSetReal U x) ⟨k + 1, 1, hmem, rfl⟩ :
      bkFun U x ≤ ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))
  have hg_tendsto_zero : Tendsto (bkFun U) (𝓝 (0 : E)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine Filter.mem_of_superset (hU_nhds (k + 1)) fun x hx ↦ ?_
    change dist (bkFun U x) 0 < ε; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg x)]
    exact (hg_le_pow k hx).trans_lt
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)).trans_lt hk)
  let ρ : RieszPseudonorm E :=
    { toFun := bkFun U, apply_nonneg' := hg_nonneg, map_zero' := hg_zero,
      map_add_le' := hg_add, mono_abs' := hg_mono,
      tendsto_smul_zero' := fun x ↦ hg_tendsto_zero.comp
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ x)) }
  have hcont : Continuous ρ := by
    rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' x₀ 0 (sub_self x₀)
    refine ((hg_tendsto_zero.comp hsub).eventually (Metric.ball_mem_nhds 0 hε)).mono fun x hx ↦ ?_
    have hx' : bkFun U (x - x₀) < ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (hg_nonneg _)] using hx
    change dist (ρ x) (ρ x₀) < ε; rw [Real.dist_eq]; exact (ρ.abs_sub_map_le x x₀).trans_lt hx'
  refine ⟨ρ, hcont, fun x hx ↦ ?_⟩
  obtain ⟨_, ⟨k, m, hxm, rfl⟩, hr⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_bkSetReal U x⟩ hx
  have hle : (m : ℝ) / (2 : ℝ) ^ k ≤ ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 1 := by norm_num at hr ⊢; linarith
  have hx1 : x ∈ U 1 := by simpa [bkSet_succ_one] using bkSet_mono_dyadic hU0 hU_add hle hxm
  exact hU_add 0 ⟨x, hx1, 0, hU0 1, add_zero x⟩

/-- **Aliprantis–Burkinshaw converse**: every locally solid linear topology on a real vector lattice
`E` is generated by the family of all continuous Riesz pseudonorms on `E`. -/
theorem generatesTopology_continuous [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallySolidTopology E] :
    GeneratesTopology (Subtype.val : {ρ : RieszPseudonorm E // Continuous ρ} → RieszPseudonorm E) :=
  fun x₀ ↦ Filter.HasBasis.mk fun U ↦ by
    constructor
    · intro hU
      have hshift : (fun y : E ↦ y + x₀) ⁻¹' U ∈ 𝓝 (0 : E) :=
        (continuous_id.add continuous_const).continuousAt (x := 0) (by simpa using hU)
      obtain ⟨U₀, hU₀, hU₀s, hU₀U⟩ := LocallySolidTopology.exists_solid_subset hshift
      obtain ⟨ρ, hcont, hsep⟩ := exists_birkhoffKakutani_rieszPseudonorm hU₀ hU₀s
      refine ⟨({⟨ρ, hcont⟩}, (2 : ℝ)⁻¹), by positivity, fun x hx ↦ ?_⟩
      have hmem : (x - x₀) + x₀ ∈ U := hU₀U (hsep (by simpa using hx))
      rwa [sub_add_cancel] at hmem
    · rintro ⟨⟨F, ε⟩, hε, hsub⟩
      refine Filter.mem_of_superset ((biInter_finset_mem F).mpr fun j _ ↦ ?_) hsub
      have hcont : Continuous fun x : E ↦ j.1 (x - x₀) :=
        j.2.comp (continuous_id.sub (continuous_const (y := x₀)))
      exact hcont.continuousAt (x := x₀) (by simpa using Iio_mem_nhds hε)

end BKSolid

end RieszPseudonorm

section LocallySolidCharacterization
universe u

/-- **Riesz pseudonorm characterization of locally solid vector lattices**: a linear topology on a
real vector lattice `E : Type u` satisfies `LocallySolidTopology E` if and only if it is generated
by an
indexed family of Riesz pseudonorms on `E`. -/
theorem locallySolidTopology_iff_exists_generatesTopology {E : Type u} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    LocallySolidTopology E ↔ ∃ (J : Type u) (ρ : J → RieszPseudonorm E),
      RieszPseudonorm.GeneratesTopology ρ :=
  ⟨fun _ ↦ ⟨{ρ : RieszPseudonorm E // Continuous ρ}, Subtype.val,
      RieszPseudonorm.generatesTopology_continuous⟩,
   fun ⟨_, _, hρ⟩ ↦ hρ.locallySolidTopology⟩

end LocallySolidCharacterization

namespace RieszPseudonorm

section Boundedness
variable {J E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] [TopologicalSpace E]

/-- Every continuous Riesz pseudonorm maps von Neumann bounded sets (`Bornology.IsVonNBounded ℝ`)
to metrically bounded subsets of `ℝ`. -/
theorem isBounded_image_of_isVonNBounded (ρ : RieszPseudonorm E) (hρ : Continuous ρ) {A : Set E}
    (hA : Bornology.IsVonNBounded ℝ A) : Bornology.IsBounded (ρ '' A) := by
  have hV : ρ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : E) :=
    hρ.continuousAt (x := 0) (by simpa using Metric.ball_mem_nhds (0 : ℝ) one_pos)
  obtain ⟨r, _, hr⟩ := (hA hV).exists_pos
  obtain ⟨k, hk⟩ := exists_nat_ge r
  let N : ℕ := k + 1
  have hN_ge : r ≤ ‖(N : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg N)]; exact hk.trans (Nat.cast_le.mpr (Nat.le_succ k))
  rw [isBounded_iff_forall_norm_le]; refine ⟨(N : ℝ), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp (hr (N : ℝ) hN_ge ha)
  have hv1 : ρ v ≤ 1 := (le_abs_self _).trans ((by simpa [Real.dist_eq] using hv : |ρ v| < 1).le)
  rw [Real.norm_of_nonneg (ρ.apply_nonneg _), Nat.cast_smul_eq_nsmul]
  exact (ρ.map_nsmul_le N v).trans (mul_le_of_le_one_right (Nat.cast_nonneg N) hv1)

/-- If `ρ : J → RieszPseudonorm E` generates the topology on `E` and `A` is von Neumann bounded,
then `ρ j '' A` is bounded in `ℝ` for every `j : J`. -/
theorem GeneratesTopology.isBounded_image_of_isVonNBounded {ρ : J → RieszPseudonorm E}
    (h : GeneratesTopology ρ) {A : Set E} (hA : Bornology.IsVonNBounded ℝ A) (j : J) :
    Bornology.IsBounded (ρ j '' A) := (ρ j).isBounded_image_of_isVonNBounded (h.continuous j) hA

end Boundedness

section FrechetReal

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-- The Fréchet Riesz pseudonorm `x ↦ |x| / (1 + |x|)` on `ℝ`. -/
noncomputable def frechetReal : RieszPseudonorm ℝ where
  toFun x := |x| / (1 + |x|)
  apply_nonneg' x := div_nonneg (abs_nonneg x) (by linarith [abs_nonneg x])
  map_zero' := by simp
  map_add_le' x y := by
    have hx : 0 ≤ |x| := abs_nonneg x
    have hy : 0 ≤ |y| := abs_nonneg y
    calc |x + y| / (1 + |x + y|)
        ≤ (|x| + |y|) / (1 + (|x| + |y|)) := div_one_add_mono (abs_nonneg _) (abs_add_le x y)
      _ = |x| / (1 + |x| + |y|) + |y| / (1 + |x| + |y|) := by rw [← add_div, add_assoc]
      _ ≤ |x| / (1 + |x|) + |y| / (1 + |y|) :=
          add_le_add (div_le_div_of_nonneg_left hx (by linarith) (by linarith))
            (div_le_div_of_nonneg_left hy (by linarith) (by linarith))
  mono_abs' _ _ h := div_one_add_mono (abs_nonneg _) h
  tendsto_smul_zero' x := by
    have hcont : Continuous fun c : ℝ ↦ |c • x| / (1 + |c • x|) :=
      (continuous_id.smul continuous_const).abs.div
        (continuous_const.add (continuous_id.smul continuous_const).abs)
        fun c ↦ by linarith [abs_nonneg (c • x)]
    exact hcont.tendsto' 0 0 (by simp)

@[simp, grind =] lemma frechetReal_apply (x : ℝ) : frechetReal x = |x| / (1 + |x|) := by rfl

/-- The Fréchet Riesz pseudonorm `frechetReal` generates the standard Euclidean topology on `ℝ`. -/
theorem frechetReal_generatesTopology : GeneratesTopology (fun _ : Unit ↦ frechetReal) :=
  fun x₀ ↦ Filter.HasBasis.mk fun U ↦ by
    constructor
    · intro hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨({()}, δ / (1 + δ)), div_pos hδ (by linarith), fun x hx ↦ hball ?_⟩
      have hlt : |x - x₀| / (1 + |x - x₀|) < δ / (1 + δ) := by simpa using hx
      rw [div_lt_div_iff₀ (by linarith [abs_nonneg (x - x₀)]) (by linarith)] at hlt
      rw [Metric.mem_ball, Real.dist_eq]; linarith
    · rintro ⟨⟨F, ε⟩, hε, hsub⟩
      have hcont : Continuous fun x : ℝ ↦ frechetReal (x - x₀) :=
        ((continuous_id.sub continuous_const).abs.div
          (continuous_const.add (continuous_id.sub continuous_const).abs)
          fun x ↦ by linarith [abs_nonneg (x - x₀)])
      refine Filter.mem_of_superset ((biInter_finset_mem F).mpr fun _ _ ↦ ?_) hsub
      exact hcont.continuousAt (x := x₀) (by simpa using Iio_mem_nhds hε)

/-- Strict inequality `(1 / 2) * frechetReal 1 < frechetReal (1 / 2)` (`1 / 4 < 1 / 3`). -/
theorem half_mul_frechetReal_one_lt :
    (2 : ℝ)⁻¹ * frechetReal 1 < frechetReal ((2 : ℝ)⁻¹ • (1 : ℝ)) := by
  simp only [frechetReal_apply, smul_eq_mul, mul_one]; norm_num

/-- Sharpness witness: `ρ ((n : ℝ)⁻¹ • x) ≤ (n : ℝ)⁻¹ * ρ x` fails in general on `ℝ`. -/
theorem not_forall_map_inv_nat_smul_le :
    ¬ ∀ (ρ : RieszPseudonorm ℝ) (x : ℝ) (n : ℕ), 0 < n →
        ρ ((n : ℝ)⁻¹ • x) ≤ (n : ℝ)⁻¹ * ρ x :=
  fun h ↦ half_mul_frechetReal_one_lt.not_ge (by simpa using h frechetReal 1 2 two_pos)

end FrechetReal

end RieszPseudonorm

/-! ### Section 4: Riesz Seminorms and the Unbounded Seminorm (`um`) Topology -/

/-- A *Riesz seminorm* on a real vector lattice `E` is a nonnegative subadditive, absolutely
homogeneous (`μ (c • x) = |c| * μ x`), modulus-monotone (`|x| ≤ |y| → μ x ≤ μ y`) functional. -/
structure RieszSeminorm (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] where
  /-- Underlying real-valued function of a `RieszSeminorm`. -/
  toFun : E → ℝ
  /-- Nonnegativity: `0 ≤ μ x`. -/
  apply_nonneg' : ∀ x : E, 0 ≤ toFun x
  /-- Absolute scalar homogeneity: `μ (c • x) = |c| * μ x`. -/
  map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = |c| * toFun x
  /-- Subadditivity: `μ (x + y) ≤ μ x + μ y`. -/
  map_add_le' : ∀ x y : E, toFun (x + y) ≤ toFun x + toFun y
  /-- Modulus monotonicity: `|x| ≤ |y|` implies `μ x ≤ μ y`. -/
  mono_abs' : ∀ ⦃x y : E⦄, |x| ≤ |y| → toFun x ≤ toFun y

namespace RieszSeminorm

section Basic
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `FunLike` coercion from `RieszSeminorm E` to `E → ℝ`. -/
instance instFunLike : FunLike (RieszSeminorm E) E ℝ where
  coe := RieszSeminorm.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two Riesz seminorms agreeing pointwise are equal. -/
@[ext] theorem ext {μ₁ μ₂ : RieszSeminorm E} (h : ∀ x : E, μ₁ x = μ₂ x) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

@[simp, grind =] lemma mk_apply (toFun : E → ℝ) (h₁ : ∀ x, 0 ≤ toFun x)
    (h₂ : ∀ c x, toFun (c • x) = |c| * toFun x) (h₃ : ∀ x y, toFun (x + y) ≤ toFun x + toFun y)
    (h₄ : ∀ ⦃x y⦄, |x| ≤ |y| → toFun x ≤ toFun y) (x : E) :
    (RieszSeminorm.mk toFun h₁ h₂ h₃ h₄) x = toFun x := by rfl

/-- Nonnegativity of a Riesz seminorm: `0 ≤ μ x`. -/
theorem apply_nonneg (μ : RieszSeminorm E) (x : E) : 0 ≤ μ x := μ.apply_nonneg' x

/-- Absolute homogeneity of a Riesz seminorm: `μ (c • x) = |c| * μ x`. -/
@[simp, grind =] theorem map_smul (μ : RieszSeminorm E) (c : ℝ) (x : E) :
    μ (c • x) = |c| * μ x := μ.map_smul' c x

/-- Every Riesz seminorm vanishes at `0`. -/
@[simp, grind =] theorem map_zero (μ : RieszSeminorm E) : μ 0 = 0 := by simpa using μ.map_smul 0 0

/-- Subadditivity of a Riesz seminorm: `μ (x + y) ≤ μ x + μ y`. -/
theorem map_add_le (μ : RieszSeminorm E) (x y : E) : μ (x + y) ≤ μ x + μ y := μ.map_add_le' x y

/-- Modulus monotonicity of a Riesz seminorm: `|x| ≤ |y| → μ x ≤ μ y`. -/
theorem mono_abs (μ : RieszSeminorm E) {x y : E} (h : |x| ≤ |y|) : μ x ≤ μ y := μ.mono_abs' h

/-- Symmetry of a Riesz seminorm under negation: `μ (-x) = μ x`. -/
@[simp, grind =] theorem map_neg (μ : RieszSeminorm E) (x : E) : μ (-x) = μ x :=
  le_antisymm (μ.mono_abs (abs_neg x).le) (μ.mono_abs (abs_neg x).ge)

/-- Every Riesz seminorm is a Riesz pseudonorm. -/
@[expose]
def toRieszPseudonorm (μ : RieszSeminorm E) : RieszPseudonorm E where
  toFun := μ
  apply_nonneg' := μ.apply_nonneg
  map_zero' := μ.map_zero
  map_add_le' := μ.map_add_le
  mono_abs' _ _ h := μ.mono_abs h
  tendsto_smul_zero' x := by
    simp_rw [μ.map_smul]; exact (continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)

@[simp, grind =] lemma toRieszPseudonorm_apply (μ : RieszSeminorm E) (x : E) :
    μ.toRieszPseudonorm x = μ x := by rfl

end Basic

section Ordered
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Lattice-modulus invariance of a Riesz seminorm: `μ |x| = μ x`. -/
@[simp, grind =] theorem map_abs (μ : RieszSeminorm E) (x : E) : μ |x| = μ x :=
  le_antisymm (μ.mono_abs (abs_abs x).le) (μ.mono_abs (abs_abs x).ge)

/-- Positive-cone monotonicity of a Riesz seminorm: `0 ≤ x ≤ y → μ x ≤ μ y`. -/
theorem mono_nonneg (μ : RieszSeminorm E) {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : μ x ≤ μ y :=
  μ.mono_abs (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)

/-- The truncated functional `x ↦ μ (|x| ⊓ u)` (`0 ≤ u`) is a Riesz pseudonorm on `E`. -/
def truncatedPseudonorm (μ : RieszSeminorm E) {u : E} (hu : 0 ≤ u) : RieszPseudonorm E where
  toFun x := μ (|x| ⊓ u)
  apply_nonneg' x := μ.apply_nonneg (|x| ⊓ u)
  map_zero' := by rw [abs_zero, inf_eq_left.mpr hu, μ.map_zero]
  map_add_le' x y := by
    have h₁ : |x + y| ⊓ u ≤ |x| ⊓ u + |y| ⊓ u :=
      (inf_le_inf_right u (abs_add_le x y)).trans
        (BanachLattice.add_inf_le_add_inf (abs_nonneg x) (abs_nonneg y) hu)
    exact (μ.mono_nonneg (le_inf (abs_nonneg _) hu) h₁).trans (μ.map_add_le _ _)
  mono_abs' x _ h := μ.mono_nonneg (le_inf (abs_nonneg x) hu) (inf_le_inf_right u h)
  tendsto_smul_zero' x := by
    refine squeeze_zero (fun _ ↦ μ.apply_nonneg _) (fun c ↦ ?_)
      ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp : |(0 : ℝ)| * μ x = 0))
    calc μ (|c • x| ⊓ u) ≤ μ |c • x| := μ.mono_nonneg (le_inf (abs_nonneg _) hu) inf_le_left
      _ = |c| * μ x := by rw [μ.map_abs, μ.map_smul]

@[simp, grind =] lemma truncatedPseudonorm_apply (μ : RieszSeminorm E) {u : E} (hu : 0 ≤ u)
    (x : E) : μ.truncatedPseudonorm hu x = μ (|x| ⊓ u) := by rfl

end Ordered

section NormAndDual

/-- The solid norm on a normed real vector lattice bundled as a `RieszSeminorm`. -/
@[expose]
def ofNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [HasSolidNorm E] : RieszSeminorm E where
  toFun x := ‖x‖
  apply_nonneg' := norm_nonneg
  map_smul' c x := by rw [norm_smul, Real.norm_eq_abs]
  map_add_le' := norm_add_le
  mono_abs' _ _ h := HasSolidNorm.solid h

@[simp, grind =] lemma ofNorm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [HasSolidNorm E] (x : E) : ofNorm E x = ‖x‖ := by rfl

/-- The Riesz seminorm `x ↦ f |x|` associated to a positive functional `f : StrongDual ℝ E`. -/
@[expose]
def ofPosDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] (f : StrongDual ℝ E)
    (hf : ∀ z : E, 0 ≤ z → 0 ≤ f z) : RieszSeminorm E where
  toFun x := f |x|
  apply_nonneg' x := hf |x| (abs_nonneg x)
  map_smul' c x := by rw [VectorLattice.abs_smul, f.map_smul, smul_eq_mul]
  map_add_le' x y := by
    have h := hf _ (sub_nonneg.mpr (abs_add_le x y)); rw [map_sub, map_add] at h; linarith
  mono_abs' _ _ hxy := by have h := hf _ (sub_nonneg.mpr hxy); rw [map_sub] at h; linarith

@[simp, grind =] lemma ofPosDual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] (f : StrongDual ℝ E)
    (hf : ∀ z : E, 0 ≤ z → 0 ≤ f z) (x : E) : ofPosDual f hf x = f |x| := by rfl

end NormAndDual

end RieszSeminorm

section UMTopology

/-- A net `x : Γ → E` *unbounded `μ`-converges* (`UMTendsto μ x a`) to `a : E` if
`μ l (|x α - a| ⊓ u) → 0` for every `l : Λ` and `u ≥ 0`. -/
@[expose]
def UMTendsto {Γ Λ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [Module ℝ E]
    (μ : Λ → RieszSeminorm E) (x : Γ → E) (a : E) : Prop :=
  ∀ (l : Λ) (u : E), 0 ≤ u → Tendsto (fun α ↦ μ l (|x α - a| ⊓ u)) atTop (𝓝 0)

lemma umTendsto_def {Γ Λ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [Module ℝ E]
    (μ : Λ → RieszSeminorm E) (x : Γ → E) (a : E) :
    UMTendsto μ x a =
      (∀ (l : Λ) (u : E), 0 ≤ u → Tendsto (fun α ↦ μ l (|x α - a| ⊓ u)) atTop (𝓝 0)) := by rfl

@[grind =] lemma umTendsto_iff {Γ Λ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    [Module ℝ E] {μ : Λ → RieszSeminorm E} {x : Γ → E} {a : E} :
    UMTendsto μ x a ↔
      ∀ (l : Λ) (u : E), 0 ≤ u → Tendsto (fun α ↦ μ l (|x α - a| ⊓ u)) atTop (𝓝 0) := by rfl

variable {Λ E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Generating family `(l, u) ↦ (x ↦ μ l (|x| ⊓ u))` for `umTopology`. -/
@[expose]
def umPseudonormFamily (μ : Λ → RieszSeminorm E)
    (p : Λ × {u : E // 0 ≤ u}) : RieszPseudonorm E := (μ p.1).truncatedPseudonorm p.2.2

@[simp, grind =] lemma umPseudonormFamily_apply (μ : Λ → RieszSeminorm E)
    (p : Λ × {u : E // 0 ≤ u}) (x : E) : umPseudonormFamily μ p x = μ p.1 (|x| ⊓ p.2.1) := by rfl

/-- The *unbounded seminorm topology* (`umTopology μ`) on `E` generated by `umPseudonormFamily μ`.
-/
@[expose, instance_reducible]
def umTopology (μ : Λ → RieszSeminorm E) : TopologicalSpace E :=
  RieszPseudonorm.inducedTopology (umPseudonormFamily μ)

lemma umTopology_def (μ : Λ → RieszSeminorm E) :
    umTopology μ = RieszPseudonorm.inducedTopology (umPseudonormFamily μ) := by rfl

/-- `umPseudonormFamily μ` generates `umTopology μ`. -/
theorem generatesTopology_umTopology (μ : Λ → RieszSeminorm E) :
    @RieszPseudonorm.GeneratesTopology _ E _ _ _ (umPseudonormFamily μ) (umTopology μ) :=
  RieszPseudonorm.generatesTopology_inducedTopology (umPseudonormFamily μ)

/-- `(E, umTopology μ)` is a topological additive group. -/
theorem isTopologicalAddGroup_umTopology (μ : Λ → RieszSeminorm E) :
    @IsTopologicalAddGroup E (umTopology μ) _ := by
  let _ : TopologicalSpace E := umTopology μ
  exact (generatesTopology_umTopology μ).isTopologicalAddGroup

/-- `(E, umTopology μ)` has jointly continuous scalar multiplication. -/
theorem continuousSMul_umTopology [PosSMulMono ℝ E] (μ : Λ → RieszSeminorm E) :
    @ContinuousSMul ℝ E _ _ (umTopology μ) := by
  let _ : TopologicalSpace E := umTopology μ
  exact (generatesTopology_umTopology μ).continuousSMul

/-- `(E, umTopology μ)` is locally solid. -/
theorem locallySolidTopology_umTopology (μ : Λ → RieszSeminorm E) :
    @LocallySolidTopology E _ _ (umTopology μ) := by
  let _ : TopologicalSpace E := umTopology μ
  exact (generatesTopology_umTopology μ).locallySolidTopology

/-- `umTopology μ` is Hausdorff if and only if `(∀ l, μ l x = 0) → x = 0`. -/
theorem t2Space_umTopology_iff (μ : Λ → RieszSeminorm E) :
    @T2Space E (umTopology μ) ↔ ∀ x : E, (∀ l : Λ, μ l x = 0) → x = 0 := by
  let _ : TopologicalSpace E := umTopology μ
  rw [(generatesTopology_umTopology μ).t2Space_iff]
  refine ⟨fun h x hx ↦ h x fun ⟨l, u, hu⟩ ↦ le_antisymm ?_ ((μ l).apply_nonneg _), fun h x hx ↦ ?_⟩
  · calc μ l (|x| ⊓ u) ≤ μ l |x| := (μ l).mono_nonneg (le_inf (abs_nonneg x) hu) inf_le_left
      _ = 0 := by rw [(μ l).map_abs, hx l]
  · exact h x fun l ↦ by
      simpa [umPseudonormFamily_apply, inf_idem] using hx (l, ⟨|x|, abs_nonneg x⟩)

/-- If `μ` separates points (`(∀ l, μ l x = 0) → x = 0`), then `umTopology μ` is `T2Space`. -/
theorem t2Space_umTopology_of_separating (μ : Λ → RieszSeminorm E)
    (hsep : ∀ x : E, (∀ l : Λ, μ l x = 0) → x = 0) : @T2Space E (umTopology μ) :=
  (t2Space_umTopology_iff μ).mpr hsep

/-- Filter convergence in `umTopology μ` holds iff `μ i (|f b - a| ⊓ u) → 0` for all `i` and
`u ≥ 0`. -/
theorem tendsto_umTopology_iff {α : Type*} (μ : Λ → RieszSeminorm E) {f : α → E} {l : Filter α}
    {a : E} : Tendsto f l (@nhds E (umTopology μ) a) ↔
      ∀ (i : Λ) (u : E), 0 ≤ u → Tendsto (fun b ↦ μ i (|f b - a| ⊓ u)) l (𝓝 0) := by
  let _ : TopologicalSpace E := umTopology μ
  rw [(generatesTopology_umTopology μ).tendsto_iff]
  exact ⟨fun h i u hu ↦ h (i, ⟨u, hu⟩), fun h ⟨i, u, hu⟩ ↦ h i u hu⟩

/-- Net convergence in `umTopology μ` coincides with `UMTendsto μ`. -/
theorem tendsto_umTopology_iff_umTendsto {Γ : Type*} [Preorder Γ] (μ : Λ → RieszSeminorm E)
    {x : Γ → E} {a : E} : Tendsto x atTop (@nhds E (umTopology μ) a) ↔ UMTendsto μ x a :=
  tendsto_umTopology_iff μ

end UMTopology

/-! ### Section 5: Unbounded Norm (`un`) Topology, Strong Units, and Quasi-Interior Points -/

section UNTopology

/-- A net `x : Γ → E` *unbounded norm converges* (`UNTendsto x a`) to `a : E` if
`‖|x α - a| ⊓ u‖ → 0` for every `u ≥ 0` in `E`. -/
@[expose]
def UNTendsto {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∀ u : E, 0 ≤ u → Tendsto (fun α ↦ ‖|x α - a| ⊓ u‖) atTop (𝓝 0)

lemma unTendsto_def {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) :
    UNTendsto x a = (∀ u : E, 0 ≤ u → Tendsto (fun α ↦ ‖|x α - a| ⊓ u‖) atTop (𝓝 0)) := by rfl

@[grind =] lemma unTendsto_iff {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    UNTendsto x a ↔ ∀ u : E, 0 ≤ u → Tendsto (fun α ↦ ‖|x α - a| ⊓ u‖) atTop (𝓝 0) := by rfl

/-- `UNTendsto` agrees with `VectorLattice.UTauTendsto` for the norm topology on `E`. -/
theorem unTendsto_iff_uTauTendsto {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} : UNTendsto x a ↔ VectorLattice.UTauTendsto x a :=
  forall₂_congr fun _ _ ↦ tendsto_zero_iff_norm_tendsto_zero.symm

/-- The *unbounded norm topology* (`unTopology E`) on a normed real vector lattice `E`. -/
@[expose, instance_reducible]
def unTopology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] : TopologicalSpace E :=
  umTopology (fun _ : Unit ↦ RieszSeminorm.ofNorm E)

lemma unTopology_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] :
    unTopology E = umTopology (fun _ : Unit ↦ RieszSeminorm.ofNorm E) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- `umPseudonormFamily (fun _ : Unit ↦ RieszSeminorm.ofNorm E)` generates `unTopology E`. -/
theorem generatesTopology_unTopology :
    @RieszPseudonorm.GeneratesTopology _ E _ _ _
      (umPseudonormFamily (fun _ : Unit ↦ RieszSeminorm.ofNorm E)) (unTopology E) :=
  generatesTopology_umTopology _

/-- `(E, unTopology E)` is a topological additive group. -/
theorem isTopologicalAddGroup_unTopology : @IsTopologicalAddGroup E (unTopology E) _ :=
  isTopologicalAddGroup_umTopology _

/-- `(E, unTopology E)` has jointly continuous scalar multiplication. -/
theorem continuousSMul_unTopology [PosSMulMono ℝ E] : @ContinuousSMul ℝ E _ _ (unTopology E) :=
  continuousSMul_umTopology _

/-- `(E, unTopology E)` is locally solid. -/
theorem locallySolidTopology_unTopology : @LocallySolidTopology E _ _ (unTopology E) :=
  locallySolidTopology_umTopology _

/-- `unTopology E` is Hausdorff (`T2Space`). -/
theorem t2Space_unTopology : @T2Space E (unTopology E) :=
  t2Space_umTopology_of_separating _ fun _ h ↦ norm_eq_zero.mp (h ())

/-- Filter convergence in `unTopology E` holds iff `‖|f b - a| ⊓ u‖ → 0` for every `u ≥ 0`. -/
theorem tendsto_unTopology_iff {α : Type*} {f : α → E} {l : Filter α} {a : E} :
    Tendsto f l (@nhds E (unTopology E) a) ↔
      ∀ u : E, 0 ≤ u → Tendsto (fun b ↦ ‖|f b - a| ⊓ u‖) l (𝓝 0) := by
  rw [unTopology_def, tendsto_umTopology_iff]
  exact ⟨fun h u hu ↦ h () u hu, fun h _ u hu ↦ h u hu⟩

/-- Net convergence in `unTopology E` is equivalent to `UNTendsto`. -/
theorem tendsto_unTopology_iff_unTendsto {Γ : Type*} [Preorder Γ] {x : Γ → E} {a : E} :
    Tendsto x atTop (@nhds E (unTopology E) a) ↔ UNTendsto x a := tendsto_unTopology_iff

end UNTopology

section StrongOrderUnitUN

private lemma posPart_inf_eq_zero_of_inf_le_zero {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a h : E} (hh : 0 ≤ h) (hle : a ⊓ h ≤ 0) : a⁺ ⊓ h = 0 := by
  let w : E := a⁺ ⊓ h
  have hw_sub : w - a⁻ ≤ a ⊓ h := le_inf
    ((sub_le_sub_right inf_le_left a⁻).trans_eq (posPart_sub_negPart a))
    ((sub_le_self w (negPart_nonneg a)).trans inf_le_right)
  exact le_antisymm
    ((le_inf inf_le_left (sub_nonpos.mp (hw_sub.trans hle))).trans_eq
      (posPart_inf_negPart_eq_zero a))
    (le_inf (posPart_nonneg a) hh)

private lemma abs_le_half_of_inf_le_half {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {u y : E}
    (hu : Order.IsStrongOrderUnit u) (hle : |y| ⊓ u ≤ (2 : ℝ)⁻¹ • u) : |y| ≤ (2 : ℝ)⁻¹ • u := by
  let h : E := (2 : ℝ)⁻¹ • u
  have hh0 : 0 ≤ h := smul_nonneg (by positivity) hu.nonneg
  have htwo : h + h = u := by dsimp [h]; rw [← add_smul]; norm_num
  have hinf_sub : (|y| - h) ⊓ h ≤ 0 := by
    have h1 : (|y| - h) ⊓ h = (|y| ⊓ (h + h)) - h := by
      rw [sub_eq_add_neg, sub_eq_add_neg, inf_add, add_neg_cancel_right]
    rw [h1, htwo]; exact sub_nonpos.mpr hle
  have hdisj : (|y| - h)⁺ ⊓ h = 0 := posPart_inf_eq_zero_of_inf_le_zero hh0 hinf_sub
  obtain ⟨n, hn⟩ := hu.2 (|y| - h)⁺
  have hp_le : (|y| - h)⁺ ≤ (n + n) • h :=
    ((abs_of_nonneg (posPart_nonneg _)).symm.trans_le hn).trans_eq
      (by rw [← htwo, nsmul_add, ← add_nsmul])
  have hp_zero : (|y| - h)⁺ = 0 := by
    rw [← inf_eq_left.mpr hp_le]
    exact BanachLattice.inf_nsmul_eq_zero (posPart_nonneg _) hh0 hdisj (n + n)
  exact sub_nonpos.mp ((le_posPart (|y| - h)).trans_eq hp_zero)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- In a real Banach lattice possessing a strong order unit `u`, `unTopology E` coincides with the
norm topology on `E`. -/
theorem unTopology_eq_of_isStrongOrderUnit {u : E} (hu : Order.IsStrongOrderUnit u) :
    unTopology E = (inferInstance : TopologicalSpace E) := by
  let F : ℕ → Set E := fun n ↦ Icc (-((n + 1) • u)) ((n + 1) • u)
  have hF_univ : ⋃ n, F n = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, h₁, h₂⟩ := (Order.isStrongOrderUnit_iff_neg_nsmul_le_and_le.mp hu).2 x
    have hle : n • u ≤ (n + 1) • u := nsmul_le_nsmul_left hu.nonneg (Nat.le_succ n)
    exact ⟨n, (neg_le_neg hle).trans h₁, h₂.trans hle⟩
  obtain ⟨k, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_Icc) hF_univ
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hbound_r : ∀ w : E, ‖w‖ < r → |w| ≤ ((k + 1 : ℕ) : ℝ) • u := by
    intro w hw
    have hp : x₀ + w ∈ F k := hball (by simpa [dist_eq_norm] using hw)
    have hm : x₀ - w ∈ F k := hball (by simpa [dist_eq_norm, norm_neg] using hw)
    have hm1 : w - x₀ ≤ (k + 1) • u := by simpa [neg_sub] using neg_le_neg hm.1
    have hp1 : -w - x₀ ≤ (k + 1) • u := by simpa [sub_eq_add_neg, add_comm] using neg_le_neg hp.1
    have hw_pos : (2 : ℝ) • w ≤ (2 : ℝ) • (((k + 1 : ℕ) : ℝ) • u) := by
      rw [two_smul, two_smul, Nat.cast_smul_eq_nsmul]
      simpa [show (x₀ + w) + (w - x₀) = w + w by abel] using add_le_add hp.2 hm1
    have hw_neg : -((2 : ℝ) • w) ≤ (2 : ℝ) • (((k + 1 : ℕ) : ℝ) • u) := by
      rw [← smul_neg, two_smul, two_smul, Nat.cast_smul_eq_nsmul]
      simpa [show (x₀ - w) + (-w - x₀) = -w + -w by abel] using add_le_add hm.2 hp1
    have habs2 : (2 : ℝ) • |w| ≤ (2 : ℝ) • (((k + 1 : ℕ) : ℝ) • u) := by
      have h3 : |(2 : ℝ) • w| ≤ (2 : ℝ) • (((k + 1 : ℕ) : ℝ) • u) := abs_le'.mpr ⟨hw_pos, hw_neg⟩
      rwa [VectorLattice.abs_smul, abs_of_pos two_pos] at h3
    simpa [smul_smul] using
      smul_le_smul_of_nonneg_left habs2 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  let M : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := r / M
  have hδ_pos : 0 < δ := div_pos hr_pos hM_pos
  have hbound_δ : ∀ z : E, ‖z‖ < δ → |z| ≤ (2 : ℝ)⁻¹ • u := by
    intro z hz
    have hMz : ‖M • z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
      exact (mul_lt_mul_of_pos_left hz hM_pos).trans_eq (mul_div_cancel₀ r hM_pos.ne')
    have hle := hbound_r (M • z) hMz; rw [VectorLattice.abs_smul, abs_of_pos hM_pos] at hle
    have hsmul := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
    have hinv : M⁻¹ * ((k + 1 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by dsimp [M]; field_simp
    rwa [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul, smul_smul, hinv] at hsmul
  have hgen := generatesTopology_unTopology (E := E)
  have htwo_u : (2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • u = u := by rw [← add_smul]; norm_num
  have hnhds_zero : @nhds E (unTopology E) 0 = 𝓝 (0 : E) := by
    refine le_antisymm ?_ ?_
    · rw [Metric.nhds_basis_ball.ge_iff]; intro ε hε
      let η : ℝ := min ε δ
      have hmem := (@RieszPseudonorm.GeneratesTopology.hasBasis_nhds_zero _ E _ _ _ _
        (unTopology E) hgen).mem_of_mem (i := ({((), ⟨u, hu.nonneg⟩)}, η)) (lt_min hε hδ_pos)
      refine Filter.mem_of_superset hmem fun y hy ↦ ?_
      have hy_lt : ‖|y| ⊓ u‖ < η := by simpa using hy
      have hz_le : |(|y| ⊓ u)| ≤ (2 : ℝ)⁻¹ • u :=
        hbound_δ (|y| ⊓ u) (hy_lt.trans_le (min_le_right _ _))
      rw [abs_of_nonneg (le_inf (abs_nonneg y) hu.nonneg)] at hz_le
      have hy_half : |y| ≤ (2 : ℝ)⁻¹ • u := abs_le_half_of_inf_le_half hu hz_le
      have hy_u : |y| ≤ u := (hy_half.trans
        (le_add_of_nonneg_right (smul_nonneg (by positivity) hu.nonneg))).trans_eq htwo_u
      rw [inf_eq_left.mpr hy_u, norm_abs_eq_norm] at hy_lt
      simpa [Metric.mem_ball, dist_zero_right] using hy_lt.trans_le (min_le_left _ _)
    · rw [(@RieszPseudonorm.GeneratesTopology.hasBasis_nhds_zero _ E _ _ _ _
        (unTopology E) hgen).ge_iff]
      rintro ⟨s, ε⟩ hε
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hε) fun y hy ↦ ?_
      simp only [mem_iInter, mem_ofPred_eq, umPseudonormFamily_apply, RieszSeminorm.ofNorm_apply]
      intro j _
      have hy_lt : ‖y‖ < ε := by simpa [Metric.mem_ball] using hy
      exact (norm_le_norm_of_nonneg_of_le (le_inf (abs_nonneg y) j.2.2) inf_le_left).trans_lt
        ((norm_abs_eq_norm y).trans_lt hy_lt)
  refine TopologicalSpace.ext_nhds fun x₀ ↦ ?_
  have _ : @IsTopologicalAddGroup E (unTopology E) _ := isTopologicalAddGroup_unTopology
  rw [← @nhds_translation_add_neg E (unTopology E) _ _ x₀, hnhds_zero, nhds_translation_add_neg x₀]

/-- In a real Banach lattice possessing a strong order unit `u`, `UNTendsto x a` is equivalent to
norm convergence `Tendsto x atTop (𝓝 a)`. -/
theorem unTendsto_iff_tendsto_of_isStrongOrderUnit {Γ : Type*} [Preorder Γ] {u : E}
    (hu : Order.IsStrongOrderUnit u) {x : Γ → E} {a : E} :
    UNTendsto x a ↔ Tendsto x atTop (𝓝 a) := by
  rw [← tendsto_unTopology_iff_unTendsto, unTopology_eq_of_isStrongOrderUnit hu]

end StrongOrderUnitUN

section QuasiInterior

/-- An element `u` of a normed lattice-ordered group `E` is a *quasi-interior point* if `0 ≤ u`
and the principal order ideal `{z : E | ∃ n : ℕ, |z| ≤ n • u}` is norm-dense in `E`. -/
@[expose]
def IsQuasiInteriorPoint {E : Type*} [NormedAddCommGroup E] [Lattice E] (u : E) : Prop :=
  0 ≤ u ∧ Dense {z : E | ∃ n : ℕ, |z| ≤ n • u}

lemma isQuasiInteriorPoint_def {E : Type*} [NormedAddCommGroup E] [Lattice E] (u : E) :
    IsQuasiInteriorPoint u = (0 ≤ u ∧ Dense {z : E | ∃ n : ℕ, |z| ≤ n • u}) := by rfl

@[grind =] lemma isQuasiInteriorPoint_iff {E : Type*} [NormedAddCommGroup E] [Lattice E]
    {u : E} : IsQuasiInteriorPoint u ↔ 0 ≤ u ∧ Dense {z : E | ∃ n : ℕ, |z| ≤ n • u} := by rfl

/-- Every strong order unit in a normed lattice-ordered group is a quasi-interior point. -/
theorem Order.IsStrongOrderUnit.isQuasiInteriorPoint {E : Type*} [NormedAddCommGroup E] [Lattice E]
    {u : E} (hu : Order.IsStrongOrderUnit u) : IsQuasiInteriorPoint u :=
  ⟨hu.1, dense_univ.mono fun z _ ↦ hu.2 z⟩

private lemma inf_nsmul_le_nsmul_inf {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {w u : E} (hw : 0 ≤ w) (hu : 0 ≤ u) : ∀ n : ℕ, w ⊓ (n • u) ≤ n • (w ⊓ u)
  | 0 => by simp [inf_eq_right.mpr hw]
  | k + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact (BanachLattice.inf_add_le_add_inf hw (nsmul_nonneg hu k) hu).trans
      (add_le_add (inf_nsmul_le_nsmul_inf hw hu k) le_rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- **Metrization of `unTopology` via a quasi-interior point**: if `u : E` is a quasi-interior
point, then `dist x y := ‖|x - y| ⊓ u‖` defines a `MetricSpace E` inducing `unTopology E`. -/
@[instance_reducible]
noncomputable def quasiInteriorMetricSpace {u : E}
    (hu : IsQuasiInteriorPoint u) : MetricSpace E := by
  refine @MetricSpace.ofDistTopology E (unTopology E) (fun x y ↦ ‖|x - y| ⊓ u‖)
    (fun _ ↦ by simp [inf_eq_left.mpr hu.1]) (fun _ _ ↦ by rw [abs_sub_comm])
    (fun x y z ↦ by
      have h := ((RieszSeminorm.ofNorm E).truncatedPseudonorm hu.1).map_add_le (x - y) (y - z)
      simpa only [RieszSeminorm.truncatedPseudonorm_apply, RieszSeminorm.ofNorm_apply,
        sub_add_sub_cancel] using h) (fun s ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [@isOpen_iff_mem_nhds E (unTopology E)]; refine forall₂_congr fun x₀ _ ↦ ?_
    rw [@RieszPseudonorm.GeneratesTopology.mem_nhds_iff _ E _ _ _ _ (unTopology E)
      generatesTopology_unTopology]
    constructor
    · rintro ⟨F, ε, hε, hsub⟩
      let v : E := ∑ j ∈ F, j.2.1
      obtain ⟨z, ⟨n, hzn⟩, hzv⟩ := Metric.mem_closure_iff.mp (hu.2 v) (ε / 2) (half_pos hε)
      let m : ℕ := n + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hzm : |z| ≤ m • u := hzn.trans (nsmul_le_nsmul_left hu.1 (Nat.le_succ n))
      refine ⟨(ε / 2) / (m : ℝ), div_pos (half_pos hε) hm_pos, fun y hy ↦ hsub ?_⟩
      simp only [mem_iInter, mem_ofPred_eq, umPseudonormFamily_apply, RieszSeminorm.ofNorm_apply]
      intro j hj
      let w : E := |y - x₀|
      have hw_lt : ‖w ⊓ u‖ < (ε / 2) / (m : ℝ) := by simpa [w, abs_sub_comm] using hy
      have hv_le : v ≤ |v - z| + m • u :=
        (sub_add_cancel v z ▸ add_le_add (le_abs_self (v - z)) (le_abs_self z)).trans
          (add_le_add_right hzm _)
      have hinf_le : w ⊓ j.2.1 ≤ |v - z| + m • (w ⊓ u) := by
        have hjv : j.2.1 ≤ v := Finset.single_le_sum (fun i _ ↦ i.2.2) hj
        calc w ⊓ j.2.1 ≤ w ⊓ (|v - z| + m • u) := inf_le_inf_left w (hjv.trans hv_le)
          _ ≤ w ⊓ |v - z| + w ⊓ (m • u) :=
            BanachLattice.inf_add_le_add_inf (abs_nonneg _) (abs_nonneg _) (nsmul_nonneg hu.1 m)
          _ ≤ |v - z| + m • (w ⊓ u) :=
            add_le_add inf_le_right (inf_nsmul_le_nsmul_inf (abs_nonneg _) hu.1 m)
      calc ‖w ⊓ j.2.1‖
          ≤ ‖|v - z| + m • (w ⊓ u)‖ :=
            norm_le_norm_of_nonneg_of_le (le_inf (abs_nonneg _) j.2.2) hinf_le
        _ ≤ ‖|v - z|‖ + ‖m • (w ⊓ u)‖ := norm_add_le _ _
        _ = ‖v - z‖ + (m : ℝ) * ‖w ⊓ u‖ := by
            rw [norm_abs_eq_norm, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
              Real.norm_of_nonneg hm_pos.le]
        _ < ε / 2 + (m : ℝ) * ((ε / 2) / (m : ℝ)) :=
            add_lt_add (by simpa [dist_eq_norm] using hzv) (mul_lt_mul_of_pos_left hw_lt hm_pos)
        _ = ε := by rw [mul_div_cancel₀ _ hm_pos.ne', add_halves]
    · rintro ⟨ε, hε, hball⟩
      refine ⟨{((), ⟨u, hu.1⟩)}, ε, hε, fun y hy ↦ hball y ?_⟩
      have hlt : ‖|y - x₀| ⊓ u‖ < ε := by simpa using hy
      rwa [abs_sub_comm]
  · have hinf0 : |x - y| ⊓ u = 0 := norm_eq_zero.mp hxy
    let S : Set E := {z : E | |x - y| ⊓ |z| = 0}
    have hS_closed : IsClosed S :=
      isClosed_singleton.preimage (continuous_const.inf LocallySolidTopology.continuous_abs)
    have hS_dense : Dense S := hu.2.mono fun z hz ↦ by
      rcases hz with ⟨n, hzn⟩
      exact le_antisymm ((inf_le_inf_left |x - y| hzn).trans_eq
        (BanachLattice.inf_nsmul_eq_zero (abs_nonneg _) hu.1 hinf0 n))
        (le_inf (abs_nonneg _) (abs_nonneg _))
    have hS_univ : S = univ := by rw [← hS_closed.closure_eq, hS_dense.closure_eq]
    have habs0 : |x - y| = 0 := by simpa [S] using (hS_univ ▸ trivial : x - y ∈ S)
    exact sub_eq_zero.mp (le_antisymm ((le_abs_self _).trans_eq habs0)
      (neg_nonpos.mp ((neg_le_abs _).trans_eq habs0)))

/-- Distance formula in `quasiInteriorMetricSpace hu`. -/
theorem quasiInteriorMetricSpace_dist {u : E} (hu : IsQuasiInteriorPoint u) (x y : E) :
    (quasiInteriorMetricSpace hu).dist x y = ‖|x - y| ⊓ u‖ := by rfl

/-- The topology underlying `quasiInteriorMetricSpace hu` coincides with `unTopology E`. -/
theorem quasiInteriorMetricSpace_toTopologicalSpace {u : E} (hu : IsQuasiInteriorPoint u) :
    (quasiInteriorMetricSpace hu).toUniformSpace.toTopologicalSpace = unTopology E := by rfl

/-- At a quasi-interior point `u`, `UNTendsto x a` reduces to `‖|x α - a| ⊓ u‖ → 0`. -/
theorem unTendsto_iff_of_isQuasiInteriorPoint {Γ : Type*} [Preorder Γ] {u : E}
    (hu : IsQuasiInteriorPoint u) {x : Γ → E} {a : E} :
    UNTendsto x a ↔ Tendsto (fun α ↦ ‖|x α - a| ⊓ u‖) atTop (𝓝 0) := by
  refine ⟨fun h ↦ h u hu.1, fun h ↦ ?_⟩
  let m : MetricSpace E := quasiInteriorMetricSpace hu
  rw [← tendsto_unTopology_iff_unTendsto, ← quasiInteriorMetricSpace_toTopologicalSpace hu,
    @Metric.tendsto_nhds E Γ m.toPseudoMetricSpace]
  exact fun ε hε ↦ (h.eventually (Iio_mem_nhds hε)).mono fun _ hα ↦ hα

end QuasiInterior

/-! ### Section 6: Unbounded Absolute Weak (`uaw`) Topology -/

section UAWTopology

/-- A net `x : Γ → E` *unbounded absolute weak converges* (`UAWTendsto x a`) to `a : E` if
`f (|x α - a| ⊓ u) → 0` for every `u ≥ 0` in `E` and every `f : StrongDual ℝ E`. -/
@[expose]
def UAWTendsto {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∀ u : E, 0 ≤ u → ∀ f : StrongDual ℝ E, Tendsto (fun α ↦ f (|x α - a| ⊓ u)) atTop (𝓝 0)

lemma uawTendsto_def {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (x : Γ → E) (a : E) :
    UAWTendsto x a = (∀ u : E, 0 ≤ u → ∀ f : StrongDual ℝ E,
      Tendsto (fun α ↦ f (|x α - a| ⊓ u)) atTop (𝓝 0)) := by rfl

@[grind =] lemma uawTendsto_iff {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] {x : Γ → E} {a : E} :
    UAWTendsto x a ↔ ∀ u : E, 0 ≤ u → ∀ f : StrongDual ℝ E,
      Tendsto (fun α ↦ f (|x α - a| ⊓ u)) atTop (𝓝 0) := by rfl

/-- Unbounded norm convergence implies unbounded absolute weak convergence. -/
theorem UNTendsto.uawTendsto {Γ E : Type*} [Preorder Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] {x : Γ → E} {a : E} (h : UNTendsto x a) : UAWTendsto x a :=
  fun u hu f ↦
    (f.continuous.tendsto' 0 0 (map_zero f)).comp (tendsto_zero_iff_norm_tendsto_zero.mpr (h u hu))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

/-- Generating family `(f, u) ↦ (x ↦ f (|x| ⊓ u))` for `uawTopology E`. -/
@[expose]
def uawPseudonormFamily
    (p : {f : StrongDual ℝ E // ∀ z : E, 0 ≤ z → 0 ≤ f z} × {u : E // 0 ≤ u}) :
    RieszPseudonorm E :=
  umPseudonormFamily
    (fun f : {f : StrongDual ℝ E // ∀ z : E, 0 ≤ z → 0 ≤ f z} ↦ RieszSeminorm.ofPosDual f.1 f.2) p

@[simp, grind =] lemma uawPseudonormFamily_apply
    (p : {f : StrongDual ℝ E // ∀ z : E, 0 ≤ z → 0 ≤ f z} × {u : E // 0 ≤ u}) (x : E) :
    uawPseudonormFamily p x = p.1.1 (|x| ⊓ p.2.1) :=
  congr_arg p.1.1 (abs_of_nonneg (le_inf (abs_nonneg x) p.2.2))

variable (E) in
/-- The *unbounded absolute weak topology* (`uawTopology E`) on a normed real vector lattice `E`,
generated by `x ↦ f (|x| ⊓ u)` over positive strong dual functionals `f` and `u ≥ 0`. -/
@[expose, instance_reducible]
def uawTopology : TopologicalSpace E :=
  umTopology
    (fun f : {f : StrongDual ℝ E // ∀ z : E, 0 ≤ z → 0 ≤ f z} ↦ RieszSeminorm.ofPosDual f.1 f.2)

lemma uawTopology_def :
    uawTopology E = umTopology (fun f : {f : StrongDual ℝ E // ∀ z : E, 0 ≤ z → 0 ≤ f z} ↦
      RieszSeminorm.ofPosDual f.1 f.2) := by rfl

/-- `uawPseudonormFamily` generates `uawTopology E`. -/
theorem generatesTopology_uawTopology :
    @RieszPseudonorm.GeneratesTopology _ E _ _ _ uawPseudonormFamily (uawTopology E) :=
  generatesTopology_umTopology _

/-- `(E, uawTopology E)` is a topological additive group. -/
theorem isTopologicalAddGroup_uawTopology : @IsTopologicalAddGroup E (uawTopology E) _ :=
  isTopologicalAddGroup_umTopology _

/-- `(E, uawTopology E)` has jointly continuous scalar multiplication. -/
theorem continuousSMul_uawTopology : @ContinuousSMul ℝ E _ _ (uawTopology E) :=
  continuousSMul_umTopology _

/-- `(E, uawTopology E)` is locally solid. -/
theorem locallySolidTopology_uawTopology : @LocallySolidTopology E _ _ (uawTopology E) :=
  locallySolidTopology_umTopology _

/-- On any normed real vector lattice with a solid norm, `uawTopology E` is Hausdorff (`T2Space`).
-/
theorem t2Space_uawTopology [HasSolidNorm E] : @T2Space E (uawTopology E) := by
  refine t2Space_umTopology_of_separating _ fun x hx ↦ ?_
  by_contra hx0
  have hnorm_ne : ‖|x|‖ ≠ 0 := by rw [norm_abs_eq_norm]; exact norm_ne_zero_iff.mpr hx0
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ |x| hnorm_ne
  let gPos : StrongDual ℝ E := BanachLattice.dualPosPart g
  have hgPos0 : gPos |x| = 0 := hx ⟨gPos, fun _ hz ↦ BanachLattice.dualPosPart_nonneg g hz⟩
  have hpos : 0 < g |x| := by rw [hg, norm_abs_eq_norm]; exact norm_pos_iff.mpr hx0
  linarith [BanachLattice.apply_le_dualPosPart g (abs_nonneg x)]

/-- Filter convergence in `uawTopology E` holds iff `f (|g b - a| ⊓ u) → 0` for all `u ≥ 0` and
`f : StrongDual ℝ E`. -/
theorem tendsto_uawTopology_iff [HasSolidNorm E] {α : Type*} {g : α → E} {l : Filter α} {a : E} :
    Tendsto g l (@nhds E (uawTopology E) a) ↔
      ∀ u : E, 0 ≤ u → ∀ f : StrongDual ℝ E, Tendsto (fun b ↦ f (|g b - a| ⊓ u)) l (𝓝 0) := by
  rw [uawTopology_def, tendsto_umTopology_iff]; constructor
  · intro h u hu f
    let fPos : StrongDual ℝ E := BanachLattice.dualPosPart f
    let fNeg : StrongDual ℝ E := fPos - f
    have hp := h ⟨fPos, fun _ hz ↦ BanachLattice.dualPosPart_nonneg f hz⟩ u hu
    have hn := h ⟨fNeg, fun _ hz ↦ sub_nonneg.mpr (BanachLattice.apply_le_dualPosPart f hz)⟩ u hu
    have hdiff : Tendsto (fun b ↦ fPos (|g b - a| ⊓ u) - fNeg (|g b - a| ⊓ u)) l (𝓝 0) := by
      simpa only [RieszSeminorm.ofPosDual_apply,
        abs_of_nonneg (le_inf (abs_nonneg _) hu), sub_zero] using hp.sub hn
    exact hdiff.congr fun _ ↦ by simp [fNeg]
  · intro h ⟨f, _⟩ u hu
    simpa only [RieszSeminorm.ofPosDual_apply,
      abs_of_nonneg (le_inf (abs_nonneg _) hu)] using h u hu f

/-- Net convergence in `uawTopology E` coincides with `UAWTendsto`. -/
theorem tendsto_uawTopology_iff_uawTendsto [HasSolidNorm E] {Γ : Type*} [Preorder Γ] {x : Γ → E}
    {a : E} : Tendsto x atTop (@nhds E (uawTopology E) a) ↔ UAWTendsto x a :=
  tendsto_uawTopology_iff

end UAWTopology

end PaperLib

end
