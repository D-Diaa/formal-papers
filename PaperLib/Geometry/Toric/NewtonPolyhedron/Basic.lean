module

public import PaperLib.Geometry.Toric.NormalFan
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.WellQuasiOrder
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Newton Polyhedra, Dickson Reduction, and Facet Presentations

Foundational theory of Newton polyhedra of nonnegative integral exponent sets `B ⊆ ℕⁿ`, proved
under standard Lean axioms:

- **Positive orthant and Newton polyhedron**: `orthant`, `natToRealVec`, `realNewtonPolyhedron`,
  Minkowski decomposition `realNewtonPolyhedron_eq_convexHull_add_orthant`, membership
  `mem_realNewtonPolyhedron_iff`, convexity, orthant closure, cone hull characterization
  `orthant_eq_hull_range_single`, and closedness for finite generators.
- **Dickson's lemma reduction**: finiteness of minimal exponent vectors (`Pi.wellQuasiOrderedLE`),
  extracting a finite subset `B₀ ⊆ B` generating the same polyhedron
  (`exists_finite_subset_realNewtonPolyhedron_eq`) and proving closedness
  (`isClosed_realNewtonPolyhedron`).
- **Facet representation via Minkowski–Weyl**: `vecDualEquiv`, `ℚ`-homogenization in
  `(Fin n → ℚ) × ℚ`, `PointedCone.fg_iff_dualFG`, scalar extension `ℚ ↪ ℝ`, height-`1` slicing,
  and denominator clearing (`exists_facetPolyhedron_eq_realNewtonPolyhedron`).

## Main declarations

- `NewtonPolyhedron.orthant`, `NewtonPolyhedron.orthant_eq_hull_range_single`,
  `NewtonPolyhedron.natToRealVec`, `NewtonPolyhedron.realNewtonPolyhedron`,
  `NewtonPolyhedron.realNewtonPolyhedron_eq_convexHull_add_orthant`,
  `NewtonPolyhedron.mem_realNewtonPolyhedron_iff`,
  `NewtonPolyhedron.isClosed_realNewtonPolyhedron_of_finite`.
- `NewtonPolyhedron.exists_finite_subset_realNewtonPolyhedron_eq`,
  `NewtonPolyhedron.isClosed_realNewtonPolyhedron`.
- `NewtonPolyhedron.vecDualEquiv`, `NewtonPolyhedron.mem_facetPolyhedron_vecDualEquiv_iff`,
  `NewtonPolyhedron.exists_facetPolyhedron_eq_realNewtonPolyhedron`.
-/

public section

noncomputable section

open Set Pointwise
open scoped Matrix

namespace NewtonPolyhedron

open TauCeti.Toric

/-! ### 1. Positive orthant, natural-to-real inclusion, and Newton polyhedron -/

section Basic

/-- The positive orthant `{x : Fin n → ℝ | ∀ j, 0 ≤ x j}` in `ℝⁿ`. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, 0 ≤ x j}

/-- Unfolding equation for `orthant n`. -/
theorem orthant_def (n : ℕ) : orthant n = {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := (rfl)

/-- Membership criterion for `orthant n`. -/
@[simp, grind =]
theorem mem_orthant {n : ℕ} {x : Fin n → ℝ} : x ∈ orthant n ↔ ∀ j, 0 ≤ x j := Iff.rfl

/-- The origin belongs to the positive orthant. -/
theorem zero_mem_orthant (n : ℕ) : (0 : Fin n → ℝ) ∈ orthant n := fun _ ↦ le_rfl

/-- The positive orthant is closed under addition. -/
theorem add_mem_orthant {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ orthant n) (hy : y ∈ orthant n) :
    x + y ∈ orthant n := fun j ↦ add_nonneg (hx j) (hy j)

/-- The positive orthant is closed under nonnegative scalar multiplication. -/
theorem smul_mem_orthant {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : Fin n → ℝ} (hx : x ∈ orthant n) :
    r • x ∈ orthant n := fun j ↦ mul_nonneg hr (hx j)

/-- The positive orthant is convex. -/
theorem convex_orthant (n : ℕ) : Convex ℝ (orthant n) := fun _ hx _ hy _ _ ha hb _ j ↦
  add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- The positive orthant is closed in `Fin n → ℝ`. -/
theorem isClosed_orthant (n : ℕ) : IsClosed (orthant n) := by
  have heq : orthant n = ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} := by ext x; simp
  rw [heq]; exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

/-- Adding the positive orthant to itself leaves it unchanged. -/
@[simp]
theorem orthant_add_orthant (n : ℕ) : orthant n + orthant n = orthant n :=
  Subset.antisymm (fun _ ⟨_, hx, _, hy, h⟩ ↦ h ▸ add_mem_orthant hx hy)
    fun x hx ↦ ⟨x, hx, 0, zero_mem_orthant n, add_zero x⟩

/-- Standard coordinatewise inclusion `ℕⁿ → ℝⁿ`. -/
def natToRealVec {n : ℕ} (I : Fin n → ℕ) : Fin n → ℝ := fun j ↦ (I j : ℝ)

/-- Unfolding equation for `natToRealVec`. -/
theorem natToRealVec_def {n : ℕ} (I : Fin n → ℕ) : natToRealVec I = fun j ↦ (I j : ℝ) := (rfl)

/-- Coordinate evaluation of `natToRealVec`. -/
@[simp, grind =]
theorem natToRealVec_apply {n : ℕ} (I : Fin n → ℕ) (j : Fin n) :
    natToRealVec I j = (I j : ℝ) := (rfl)

/-- Every image of `natToRealVec` lies in the positive orthant. -/
theorem natToRealVec_mem_orthant {n : ℕ} (I : Fin n → ℕ) : natToRealVec I ∈ orthant n :=
  fun j ↦ Nat.cast_nonneg (I j)

/-- `natToRealVec` is injective. -/
theorem natToRealVec_injective {n : ℕ} : Function.Injective (natToRealVec (n := n)) :=
  fun _ _ h ↦ funext fun j ↦ Nat.cast_injective (congrFun h j)

/-- `natToRealVec` reflects and preserves the coordinatewise partial order. -/
@[simp, grind =]
theorem natToRealVec_le_iff {n : ℕ} {I J : Fin n → ℕ} :
    natToRealVec I ≤ natToRealVec J ↔ I ≤ J := by
  simp only [Pi.le_def, natToRealVec_apply, Nat.cast_le]

/-- The **Newton polyhedron** of a set `A ⊆ ℝⁿ`. -/
def realNewtonPolyhedron (n : ℕ) (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (⋃ I ∈ A, {x | ∀ j, I j ≤ x j})

/-- Unfolding equation for `realNewtonPolyhedron`. -/
theorem realNewtonPolyhedron_def (n : ℕ) (A : Set (Fin n → ℝ)) :
    realNewtonPolyhedron n A = convexHull ℝ (⋃ I ∈ A, {x | ∀ j, I j ≤ x j}) := (rfl)

/-- The Newton polyhedron of the empty set is empty. -/
@[simp]
theorem realNewtonPolyhedron_empty (n : ℕ) : realNewtonPolyhedron n ∅ = ∅ := by
  simp [realNewtonPolyhedron_def]

/-- Monotonicity of `realNewtonPolyhedron` with respect to set inclusion. -/
@[gcongr]
theorem realNewtonPolyhedron_mono {n : ℕ} {A B : Set (Fin n → ℝ)} (h : A ⊆ B) :
    realNewtonPolyhedron n A ⊆ realNewtonPolyhedron n B :=
  convexHull_mono (biUnion_subset_biUnion_left h)

/-- Every Newton polyhedron is convex. -/
theorem convex_realNewtonPolyhedron (n : ℕ) (A : Set (Fin n → ℝ)) :
    Convex ℝ (realNewtonPolyhedron n A) := convex_convexHull ℝ _

/-- Minkowski-sum decomposition `realNewtonPolyhedron n A = convexHull ℝ A + orthant n`. -/
theorem realNewtonPolyhedron_eq_convexHull_add_orthant (n : ℕ) (A : Set (Fin n → ℝ)) :
    realNewtonPolyhedron n A = convexHull ℝ A + orthant n := by
  refine Subset.antisymm ?_ ?_
  · rw [realNewtonPolyhedron_def]
    refine convexHull_min ?_ ((convex_convexHull ℝ A).add (convex_orthant n))
    intro x hx; obtain ⟨I, hIA, hIx⟩ := mem_iUnion₂.1 hx
    refine ⟨I, subset_convexHull ℝ A hIA, x - I, fun j ↦ sub_nonneg.2 (hIx j), ?_⟩; abel_nf
  · rintro _ ⟨a, ha, w, hw, rfl⟩; rw [mem_convexHull_iff_exists_fintype] at ha
    obtain ⟨ι, _, c, p, hc0, hc1, hpA, rfl⟩ := ha
    have hsum : (∑ i, c i • p i) + w = ∑ i, c i • (p i + w) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc1, one_smul]
    change (∑ i, c i • p i) + w ∈ realNewtonPolyhedron n A; rw [hsum, realNewtonPolyhedron_def]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hc0 i) hc1 fun i _ ↦
      subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨p i, hpA i, fun j ↦ le_add_of_nonneg_right (hw j)⟩)

/-- Membership criterion for `realNewtonPolyhedron n A`. -/
theorem mem_realNewtonPolyhedron_iff {n : ℕ} {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ realNewtonPolyhedron n A ↔ ∃ a ∈ convexHull ℝ A, ∀ j, a j ≤ x j := by
  rw [realNewtonPolyhedron_eq_convexHull_add_orthant]
  refine ⟨fun ⟨a, ha, w, hw, haw⟩ ↦ ⟨a, ha, fun j ↦ ?_⟩,
    fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, x - a, fun j ↦ sub_nonneg.2 (hax j), add_sub_cancel a x⟩⟩
  rw [← haw]; exact le_add_of_nonneg_right (hw j)

/-- Every generator in `A` belongs to `realNewtonPolyhedron n A`. -/
theorem subset_realNewtonPolyhedron {n : ℕ} (A : Set (Fin n → ℝ)) : A ⊆ realNewtonPolyhedron n A :=
  fun a ha ↦ mem_realNewtonPolyhedron_iff.2 ⟨a, subset_convexHull ℝ A ha, fun _ ↦ le_rfl⟩

/-- `realNewtonPolyhedron n A` is invariant under translation by vectors in `orthant n`. -/
theorem add_orthant_subset_realNewtonPolyhedron {n : ℕ} {A : Set (Fin n → ℝ)} {x w : Fin n → ℝ}
    (hx : x ∈ realNewtonPolyhedron n A) (hw : w ∈ orthant n) : x + w ∈ realNewtonPolyhedron n A :=
  let ⟨a, ha, hax⟩ := mem_realNewtonPolyhedron_iff.1 hx
  mem_realNewtonPolyhedron_iff.2 ⟨a, ha, fun j ↦ (hax j).trans (le_add_of_nonneg_right (hw j))⟩

/-- `realNewtonPolyhedron n A + orthant n = realNewtonPolyhedron n A`. -/
@[simp]
theorem realNewtonPolyhedron_add_orthant (n : ℕ) (A : Set (Fin n → ℝ)) :
    realNewtonPolyhedron n A + orthant n = realNewtonPolyhedron n A :=
  Subset.antisymm (fun _ ⟨_, hx, _, hw, h⟩ ↦ h ▸ add_orthant_subset_realNewtonPolyhedron hx hw)
    fun x hx ↦ ⟨x, hx, 0, zero_mem_orthant n, add_zero x⟩

/-- Any vector coordinatewise at least a point of `realNewtonPolyhedron n A` remains in it. -/
theorem mem_realNewtonPolyhedron_of_le {n : ℕ} {A : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ realNewtonPolyhedron n A) (hxy : ∀ j, x j ≤ y j) : y ∈ realNewtonPolyhedron n A := by
  rw [← add_sub_cancel x y]
  exact add_orthant_subset_realNewtonPolyhedron hx fun j ↦ sub_nonneg.2 (hxy j)

/-- A Newton polyhedron generated by points of `orthant n` stays inside `orthant n`. -/
theorem realNewtonPolyhedron_subset_orthant {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A ⊆ orthant n) :
    realNewtonPolyhedron n A ⊆ orthant n := fun _ hx j ↦
  let ⟨_, ha, hax⟩ := mem_realNewtonPolyhedron_iff.1 hx
  (convexHull_min hA (convex_orthant n) ha j).trans (hax j)

/-- The Newton polyhedron of a finite set `A ⊆ ℝⁿ` is closed. -/
theorem isClosed_realNewtonPolyhedron_of_finite {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A.Finite) :
    IsClosed (realNewtonPolyhedron n A) := by
  rw [realNewtonPolyhedron_eq_convexHull_add_orthant]
  exact (isClosed_orthant n).add_left_of_isCompact (hA.isCompact_convexHull ℝ)

end Basic

/-! ### 2. Dickson's lemma reduction -/

section Dickson

private lemma finite_minimal_subset {n : ℕ} (B : Set (Fin n → ℕ)) :
    {I : Fin n → ℕ | Minimal (· ∈ B) I}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain
    fun _ hI _ hJ hne hle ↦ hne (le_antisymm hle (hJ.le_of_le hI.prop hle))

private lemma exists_minimal_le_of_mem {n : ℕ} {B : Set (Fin n → ℕ)} {I : Fin n → ℕ} (hI : I ∈ B) :
    ∃ J ∈ {K : Fin n → ℕ | Minimal (· ∈ B) K}, J ≤ I :=
  let ⟨J, hJI, hJmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ B) I hI; ⟨J, hJmin, hJI⟩

/-- **Dickson's lemma reduction for Newton polyhedra.** For every `B ⊆ ℕⁿ`, there exists a finite
subset `B₀ ⊆ B` generating the same Newton polyhedron. -/
theorem exists_finite_subset_realNewtonPolyhedron_eq {n : ℕ} (B : Set (Fin n → ℕ)) :
    ∃ B₀ : Finset (Fin n → ℕ), (B₀ : Set (Fin n → ℕ)) ⊆ B ∧
      realNewtonPolyhedron n (natToRealVec '' B) =
        realNewtonPolyhedron n (natToRealVec '' (B₀ : Set (Fin n → ℕ))) := by
  have hfin := finite_minimal_subset B
  refine ⟨hfin.toFinset, fun I hI ↦ (hfin.mem_toFinset.1 hI).prop, Subset.antisymm ?_
    (realNewtonPolyhedron_mono (image_mono fun I hI ↦ (hfin.mem_toFinset.1 hI).prop))⟩
  rw [realNewtonPolyhedron_def, realNewtonPolyhedron_def]
  refine convexHull_mono (iUnion₂_subset ?_)
  rintro v ⟨I, hIB, rfl⟩; obtain ⟨J, hJmin, hJI⟩ := exists_minimal_le_of_mem hIB
  refine subset_iUnion₂_of_subset (natToRealVec J) ⟨J, hfin.mem_toFinset.2 hJmin, rfl⟩ ?_
  exact fun _ hx j ↦ le_trans (natToRealVec_le_iff.2 hJI j) (hx j)

/-- For every `B : Set (Fin n → ℕ)`, `realNewtonPolyhedron n (natToRealVec '' B)` is closed. -/
theorem isClosed_realNewtonPolyhedron {n : ℕ} (B : Set (Fin n → ℕ)) :
    IsClosed (realNewtonPolyhedron n (natToRealVec '' B)) := by
  obtain ⟨B₀, -, heq⟩ := exists_finite_subset_realNewtonPolyhedron_eq B
  rw [heq]; exact isClosed_realNewtonPolyhedron_of_finite (B₀.finite_toSet.image natToRealVec)

end Dickson

/-! ### 3. Dual pairing equivalence and facet representation via Minkowski–Weyl -/

section FacetRepresentation

/-- Canonical continuous linear equivalence identifying `Fin n → ℝ` with
`StrongDual ℝ (Fin n → ℝ)` via the standard dot product. -/
def vecDualEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  let toFun : (Fin n → ℝ) →L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
    { toLinearMap :=
        { toFun := fun x ↦ ∑ j : Fin n, x j • ContinuousLinearMap.proj j
          map_add' := fun _ _ ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by ext v; simp [mul_assoc, Finset.mul_sum] }
      cont := continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const }
  let invFun : StrongDual ℝ (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap :=
        { toFun := fun φ j ↦ φ (Pi.single j 1)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      cont := continuous_pi fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous }
  ContinuousLinearEquiv.equivOfInverse toFun invFun
    (fun x ↦ by
      ext k; simp only [toFun, invFun, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
    (fun φ ↦ by
      ext v; simp only [toFun, invFun, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm])

/-- Evaluation of `vecDualEquiv n x` on `v` equals the dot product `v ⬝ᵥ x`. -/
@[simp, grind =]
theorem vecDualEquiv_apply {n : ℕ} (x v : Fin n → ℝ) : vecDualEquiv n x v = v ⬝ᵥ x := by
  simp only [vecDualEquiv, ContinuousLinearEquiv.equivOfInverse_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, mul_comm]

/-- Evaluation of `(vecDualEquiv n).symm φ` at coordinate `j` gives `φ (e_j)`. -/
@[simp, grind =]
theorem vecDualEquiv_symm_apply {n : ℕ} (φ : StrongDual ℝ (Fin n → ℝ)) (j : Fin n) :
    (vecDualEquiv n).symm φ j = φ (Pi.single j 1) := (rfl)

/-- Evaluating `vecDualEquiv n x` on an integer vector `u` computes `∑ j, (u j : ℝ) * x j`. -/
theorem vecDualEquiv_apply_intCast {n : ℕ} (u : Fin n → ℤ) (x : Fin n → ℝ) :
    vecDualEquiv n x ((Int.castAddHom ℝ).compLeft (Fin n) u) = ∑ j, (u j : ℝ) * x j := by
  rw [vecDualEquiv_apply]
  simp only [dotProduct, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom]

/-- Membership of `vecDualEquiv n x` in `facetPolyhedron` for the standard lattice `ℤⁿ ↪ ℝⁿ`. -/
@[grind =]
theorem mem_facetPolyhedron_vecDualEquiv_iff {n : ℕ} {ι : Type*}
    (u : ι → Fin n → ℤ) (c : ι → ℝ) (x : Fin n → ℝ) :
    vecDualEquiv n x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c ↔
      ∀ k, c k ≤ ∑ j, (u k j : ℝ) * x j := by
  simp only [mem_facetPolyhedron, vecDualEquiv_apply_intCast]

private def castQVec (n : ℕ) : (Fin n → ℚ) × ℚ →ₗ[ℚ] (Fin n → ℝ) × ℝ where
  toFun v := (fun j ↦ (v.1 j : ℝ), (v.2 : ℝ))
  map_add' _ _ := by ext <;> simp
  map_smul' q v := by
    ext j <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Rat.cast_mul, RingHom.id_apply] <;> rfl

private def extendQDual (n : ℕ) (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) :
    (Fin n → ℝ) × ℝ →ₗ[ℝ] ℝ where
  toFun z := (φ (0, 1) : ℝ) * z.2 + ∑ j : Fin n, (φ (Pi.single j 1, 0) : ℝ) * z.1 j
  map_add' _ _ := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r z := by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma extendQDual_castQVec {n : ℕ} (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ))
    (v : (Fin n → ℚ) × ℚ) : extendQDual n φ (castQVec n v) = (φ v : ℝ) := by
  have hv : v = v.2 • ((0 : Fin n → ℚ), (1 : ℚ)) +
      ∑ j : Fin n, v.1 j • (Pi.single j (1 : ℚ), (0 : ℚ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [extendQDual, castQVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum,
    map_smul, smul_eq_mul, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, mul_comm]

private lemma cone_eq_top_of_signed_basis {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (C : PointedCone K ((Fin n → K) × K))
    (h01 : ((0 : Fin n → K), (1 : K)) ∈ C) (h0n1 : ((0 : Fin n → K), (-1 : K)) ∈ C)
    (hj1 : ∀ j, (Pi.single j (1 : K), (0 : K)) ∈ C)
    (hjn1 : ∀ j, (-Pi.single j (1 : K), (0 : K)) ∈ C) : C = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ ?_
  have hz : z = (0, z.2) + ∑ j : Fin n, (Pi.single j (z.1 j), (0 : K)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have hs0 (r : K) : ((0 : Fin n → K), r) ∈ C := by
    rcases le_total 0 r with h | h
    · have hp : r • ((0 : Fin n → K), (1 : K)) = (0, r) := by ext <;> simp
      rw [← hp]; exact PointedCone.smul_mem C h h01
    · have hp : (-r) • ((0 : Fin n → K), (-1 : K)) = (0, r) := by ext <;> simp
      rw [← hp]; exact PointedCone.smul_mem C (neg_nonneg.2 h) h0n1
  have hsj (j : Fin n) (r : K) : (Pi.single j r, (0 : K)) ∈ C := by
    rcases le_total 0 r with h | h
    · have hp : r • ((Pi.single j (1 : K) : Fin n → K), (0 : K)) =
          ((Pi.single j r : Fin n → K), 0) := by ext k <;> simp [Pi.single_apply]
      rw [← hp]; exact PointedCone.smul_mem C h (hj1 j)
    · have hp : (-r) • (-(Pi.single j (1 : K) : Fin n → K), (0 : K)) =
          ((Pi.single j r : Fin n → K), 0) := by ext k <;> simp [Pi.single_apply]
      rw [← hp]; exact PointedCone.smul_mem C (neg_nonneg.2 h) (hjn1 j)
  rw [hz]; exact C.add_mem (hs0 z.2) (Submodule.sum_mem _ fun j _ ↦ hsj j (z.1 j))

private lemma hull_topQ_and_topR (n : ℕ) :
    ∃ E₀ : Finset ((Fin n → ℚ) × ℚ),
      PointedCone.hull ℚ (E₀ : Set ((Fin n → ℚ) × ℚ)) = ⊤ ∧
      PointedCone.hull ℝ ((E₀.image (castQVec n) : Finset ((Fin n → ℝ) × ℝ)) :
        Set ((Fin n → ℝ) × ℝ)) = ⊤ := by
  classical
  let E₀ : Finset ((Fin n → ℚ) × ℚ) :=
    {(0, 1), (0, -1)} ∪
      Finset.univ.biUnion fun j : Fin n ↦ {(Pi.single j 1, 0), (-Pi.single j 1, 0)}
  have h01 : ((0 : Fin n → ℚ), (1 : ℚ)) ∈ E₀ := by simp [E₀]
  have h0n1 : ((0 : Fin n → ℚ), (-1 : ℚ)) ∈ E₀ := by simp [E₀]
  have hj1 (j : Fin n) : (Pi.single j (1 : ℚ), (0 : ℚ)) ∈ E₀ :=
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simp⟩)
  have hjn1 (j : Fin n) : (-Pi.single j (1 : ℚ), (0 : ℚ)) ∈ E₀ :=
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simp⟩)
  refine ⟨E₀, cone_eq_top_of_signed_basis n _ (PointedCone.subset_hull h01)
    (PointedCone.subset_hull h0n1) (fun j ↦ PointedCone.subset_hull (hj1 j))
    (fun j ↦ PointedCone.subset_hull (hjn1 j)), ?_⟩
  have hm (p : (Fin n → ℚ) × ℚ) (hp : p ∈ E₀) :
      castQVec n p ∈ PointedCone.hull ℝ ((E₀.image (castQVec n) : Finset _) : Set _) :=
    PointedCone.subset_hull (Finset.mem_image_of_mem _ hp)
  refine cone_eq_top_of_signed_basis n _ ?_ ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · convert hm _ h01 using 1; ext <;> simp [castQVec]
  · convert hm _ h0n1 using 1; ext <;> simp [castQVec]
  · convert hm _ (hj1 j) using 1; ext k <;> simp [castQVec, Pi.single_apply, apply_ite]
  · convert hm _ (hjn1 j) using 1; ext k <;> simp [castQVec, Pi.single_apply, apply_ite]

private lemma image_halfspaceGenerators_castQVec (n : ℕ)
    (G : Finset ((Fin n → ℚ) × ℚ)) (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) :
    (G.halfspaceGenerators φ).image (castQVec n) =
      (G.image (castQVec n)).halfspaceGenerators (extendQDual n φ) := by
  classical
  ext w; simp only [Finset.mem_image, Finset.mem_halfspaceGenerators_iff]
  have hbc (u v : (Fin n → ℚ) × ℚ) :
      (extendQDual n φ).boundaryCombination (castQVec n u) (castQVec n v) =
        castQVec n (φ.boundaryCombination u v) := by
    simp only [LinearMap.boundaryCombination_def, extendQDual_castQVec]
    ext j <;> simp [castQVec]
  constructor
  · rintro ⟨z, (⟨hzG, hzφ⟩ | ⟨u, huG, v, hvG, hfu, hfv, rfl⟩), rfl⟩
    · refine Or.inl ⟨⟨z, hzG, rfl⟩, ?_⟩; rw [extendQDual_castQVec]; exact_mod_cast hzφ
    · refine Or.inr ⟨castQVec n u, ⟨u, huG, rfl⟩, castQVec n v, ⟨v, hvG, rfl⟩, ?_, ?_, hbc u v⟩
      · rw [extendQDual_castQVec]; exact_mod_cast hfu
      · rw [extendQDual_castQVec]; exact_mod_cast hfv
  · rintro (⟨⟨z, hzG, rfl⟩, hwφ⟩ | ⟨_, ⟨u, huG, rfl⟩, _, ⟨v, hvG, rfl⟩, hfu, hfv, rfl⟩)
    · refine ⟨z, Or.inl ⟨hzG, ?_⟩, rfl⟩; rw [extendQDual_castQVec] at hwφ; exact_mod_cast hwφ
    · refine ⟨φ.boundaryCombination u v, Or.inr ⟨u, huG, v, hvG, ?_, ?_, rfl⟩, (hbc u v).symm⟩
      · rw [extendQDual_castQVec] at hfu; exact_mod_cast hfu
      · rw [extendQDual_castQVec] at hfv; exact_mod_cast hfv

private lemma exists_finset_hull_dual_rat_and_real (n : ℕ)
    (F : Finset (Module.Dual ℚ ((Fin n → ℚ) × ℚ))) :
    ∃ G : Finset ((Fin n → ℚ) × ℚ),
      PointedCone.hull ℚ (G : Set _) =
        PointedCone.dual LinearMap.id (F : Set (Module.Dual ℚ ((Fin n → ℚ) × ℚ))) ∧
      PointedCone.hull ℝ ((G.image (castQVec n) : Finset _) : Set _) =
        PointedCone.dual LinearMap.id
          (extendQDual n '' (F : Set (Module.Dual ℚ ((Fin n → ℚ) × ℚ)))) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨E₀, hQ, hR⟩ := hull_topQ_and_topR n; exact ⟨E₀, by simpa using hQ, by simpa using hR⟩
  | @insert φ F _ ih =>
    obtain ⟨G, hGQ, hGR⟩ := ih
    refine ⟨G.halfspaceGenerators φ, ?_, ?_⟩
    · rw [Finset.coe_insert, PointedCone.dual_insert, inf_comm, ← hGQ,
        Finset.hull_halfspaceGenerators]
    · rw [Finset.coe_insert, image_insert_eq, PointedCone.dual_insert, inf_comm, ← hGR,
        image_halfspaceGenerators_castQVec, Finset.hull_halfspaceGenerators]

/-- The positive orthant `orthant n` equals the pointed convex cone generated by the standard
basis vectors `Pi.single j 1`. -/
theorem orthant_eq_hull_range_single (n : ℕ) :
    orthant n =
      (PointedCone.hull ℝ (range fun j : Fin n ↦ Pi.single j (1 : ℝ)) : Set (Fin n → ℝ)) := by
  ext x; simp only [mem_orthant, SetLike.mem_coe]
  constructor
  · intro hx
    have hxsum : x = ∑ j : Fin n, (⟨x j, hx j⟩ : Nonneg ℝ) • Pi.single j (1 : ℝ) := by
      have hsmul (j : Fin n) :
          (⟨x j, hx j⟩ : Nonneg ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ) =
            x j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := rfl
      simp_rw [hsmul]; ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hxsum]
    exact Submodule.sum_mem _ fun j _ ↦
      PointedCone.smul_mem _ (hx j) (PointedCone.subset_hull ⟨j, rfl⟩)
  · intro hx k
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨j, rfl⟩ := hy; simp [Pi.single_apply]; split_ifs <;> norm_num
    | zero => simp
    | add _ _ _ _ hy hz => exact add_nonneg hy hz
    | smul a _ _ hy => exact mul_nonneg a.2 hy

/-- **Rational facet representation of a Newton polyhedron via Minkowski–Weyl duality.**
For nonempty `B ⊆ ℕⁿ`, `realNewtonPolyhedron n (natToRealVec '' B)` is cut out by finitely many
inequalities `c k ≤ ∑ j, (u k j : ℝ) * x j` with nonnegative integral inward normals `u`
(including `x j ≥ 0`), matching `facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c`
under `vecDualEquiv n`, and admits a strict interior point `x₀`. -/
theorem exists_facetPolyhedron_eq_realNewtonPolyhedron {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → Fin n → ℤ) (c : ι → ℝ),
      (∀ k j, 0 ≤ u k j) ∧
      (realNewtonPolyhedron n (natToRealVec '' B) =
        {x : Fin n → ℝ | ∀ k, c k ≤ ∑ j, (u k j : ℝ) * x j}) ∧
      ((vecDualEquiv n) '' realNewtonPolyhedron n (natToRealVec '' B) =
        facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c) ∧
      (∀ j : Fin n, ∃ k, u k = Pi.single j 1 ∧ c k = 0) ∧
      (∃ x₀ ∈ realNewtonPolyhedron n (natToRealVec '' B),
        ∀ k, c k < ∑ j, (u k j : ℝ) * x₀ j) := by
  classical
  obtain ⟨B₀, _, hNP_eq⟩ := exists_finite_subset_realNewtonPolyhedron_eq B
  obtain ⟨I₀, hI₀B⟩ := hB
  have hB₀ne : B₀.Nonempty := by
    by_contra hB₀e
    rw [Finset.not_nonempty_iff_eq_empty.1 hB₀e, Finset.coe_empty, image_empty,
      realNewtonPolyhedron_empty] at hNP_eq
    have hm : natToRealVec I₀ ∈ realNewtonPolyhedron n (natToRealVec '' B) :=
      subset_realNewtonPolyhedron _ ⟨I₀, hI₀B, rfl⟩
    rw [hNP_eq] at hm; exact hm
  let sQ : Finset ((Fin n → ℚ) × ℚ) :=
    B₀.image (fun I ↦ (fun j ↦ (I j : ℚ), (1 : ℚ))) ∪
      Finset.univ.image (fun j : Fin n ↦ (Pi.single j (1 : ℚ), (0 : ℚ)))
  let CQ : PointedCone ℚ ((Fin n → ℚ) × ℚ) := PointedCone.hull ℚ (sQ : Set _)
  have hCQ_fg : CQ.FG := Submodule.fg_span sQ.finite_toSet
  obtain ⟨TQ, hTQ⟩ := PointedCone.fg_iff_dualFG.1 hCQ_fg
  let sR : Finset ((Fin n → ℝ) × ℝ) := sQ.image (castQVec n)
  let CR : PointedCone ℝ ((Fin n → ℝ) × ℝ) := PointedCone.hull ℝ (sR : Set _)
  have hCR_eq : CR = PointedCone.dual LinearMap.id (extendQDual n '' (TQ : Set _)) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.2 fun z hz _ hφ ↦ ?_
      obtain ⟨zQ, hzQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      obtain ⟨φ, hφTQ, rfl⟩ := hφ
      have hzCQ : zQ ∈ CQ := PointedCone.subset_hull hzQ
      rw [← hTQ] at hzCQ; rw [LinearMap.id_apply, extendQDual_castQVec]; exact_mod_cast hzCQ hφTQ
    · obtain ⟨G, hGQ, hGR⟩ := exists_finset_hull_dual_rat_and_real n TQ
      rw [← hGR]; refine Submodule.span_le.2 fun w hw ↦ ?_
      obtain ⟨g, hgG, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      have hgCQ : g ∈ CQ := by rw [← hTQ, ← hGQ]; exact PointedCone.subset_hull hgG
      obtain ⟨wt, -, hgw⟩ := Submodule.mem_span_finset.1 hgCQ
      have hcast : castQVec n g = ∑ z ∈ sQ, ((wt z : ℚ) : ℝ) • castQVec n z := by
        rw [← hgw, map_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        ext j
        · change (((wt z : ℚ) * z.1 j : ℚ) : ℝ) = ((wt z : ℚ) : ℝ) * (z.1 j : ℝ)
          push_cast; rfl
        · change (((wt z : ℚ) * z.2 : ℚ) : ℝ) = ((wt z : ℚ) : ℝ) * (z.2 : ℝ)
          push_cast; rfl
      rw [hcast]; exact Submodule.sum_mem _ fun z hz ↦ PointedCone.smul_mem CR
        (by exact_mod_cast (wt z).2) (PointedCone.subset_hull (Finset.mem_image_of_mem _ hz))
  have hsR_nonneg : ∀ z ∈ sR, 0 ≤ z.2 := by
    intro z hz; obtain ⟨zQ, hzQ, rfl⟩ := Finset.mem_image.1 hz
    rcases Finset.mem_union.1 hzQ with h1 | h2
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.1 h1; simp [castQVec]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2; simp [castQVec]
  have hpos_slice : (sR.positiveSliceGenerators : Set (Fin n → ℝ)) =
      natToRealVec '' (B₀ : Set (Fin n → ℕ)) := by
    ext x; simp only [Finset.mem_coe, Finset.mem_positiveSliceGenerators, mem_image, sR,
      Finset.mem_image, sQ, Finset.mem_union]
    refine ⟨?_, fun ⟨I, hIB₀, hIx⟩ ↦ ⟨(natToRealVec I, 1),
      ⟨(fun j ↦ (I j : ℚ), 1), Or.inl ⟨I, hIB₀, rfl⟩, by ext j <;> simp [castQVec, natToRealVec]⟩,
      zero_lt_one, hIx ▸ by ext j; simp⟩⟩
    rintro ⟨_, ⟨zQ, h1 | h2, rfl⟩, hz2, rfl⟩
    · obtain ⟨I, hIB₀, rfl⟩ := h1; exact ⟨I, hIB₀, by ext j; simp [castQVec, natToRealVec]⟩
    · obtain ⟨j, _, rfl⟩ := h2; simp [castQVec] at hz2
  have hzero_slice : (sR.zeroSliceGenerators : Set (Fin n → ℝ)) =
      range (fun j : Fin n ↦ Pi.single j (1 : ℝ)) := by
    ext x; simp only [Finset.mem_coe, Finset.mem_zeroSliceGenerators, mem_range, sR,
      Finset.mem_image, sQ, Finset.mem_union]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨(Pi.single j 1, 0), ⟨(Pi.single j 1, 0),
      Or.inr ⟨j, Finset.mem_univ j, rfl⟩, by ext k <;> simp [castQVec, Pi.single_apply, apply_ite]⟩,
      rfl, hj⟩⟩
    rintro ⟨_, ⟨zQ, h1 | h2, rfl⟩, hz2, rfl⟩
    · obtain ⟨I, _, rfl⟩ := h1; simp [castQVec] at hz2
    · obtain ⟨j, _, rfl⟩ := h2; exact ⟨j, by ext k; simp [castQVec, Pi.single_apply, apply_ite]⟩
  have hslice_eq : {x : Fin n → ℝ | (x, (1 : ℝ)) ∈ CR} =
      realNewtonPolyhedron n (natToRealVec '' (B₀ : Set (Fin n → ℕ))) := by
    rw [Finset.setOf_prod_one_mem_hull_eq_convexHull_add sR hsR_nonneg, hpos_slice, hzero_slice,
      ← orthant_eq_hull_range_single, ← realNewtonPolyhedron_eq_convexHull_add_orthant]
  let TQ' := TQ.filter fun φ ↦ ∃ j : Fin n, 0 < φ (Pi.single j 1, 0)
  let ι := {φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ) // φ ∈ TQ'} ⊕ Fin n
  have hφ_ej_nonneg (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (hφ : φ ∈ TQ) (j : Fin n) :
      0 ≤ φ (Pi.single j 1, 0) := by
    have hm : (Pi.single j (1 : ℚ), (0 : ℚ)) ∈ CQ := PointedCone.subset_hull
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩))
    rw [← hTQ] at hm; exact hm hφ
  obtain ⟨I₀', hI₀'B₀⟩ := hB₀ne
  have hφ_I0_nonneg (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (hφ : φ ∈ TQ) :
      0 ≤ φ (fun j ↦ (I₀' j : ℚ), 1) := by
    have hm : (fun j ↦ (I₀' j : ℚ), (1 : ℚ)) ∈ CQ := PointedCone.subset_hull
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨I₀', hI₀'B₀, rfl⟩))
    rw [← hTQ] at hm; exact hm hφ
  let denom (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) : ℕ := ∏ j : Fin n, (φ (Pi.single j 1, 0)).den
  have hdenom_pos (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) : 0 < denom φ :=
    Finset.prod_pos fun j _ ↦ Rat.pos _
  let coeffInt (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (j : Fin n) : ℤ :=
    (φ (Pi.single j 1, 0)).num * ((denom φ / (φ (Pi.single j 1, 0)).den : ℕ) : ℤ)
  have hcoeffInt_eq (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (j : Fin n) :
      (coeffInt φ j : ℚ) = (denom φ : ℚ) * φ (Pi.single j 1, 0) := by
    let q := φ (Pi.single j 1, 0)
    have hmul : (q.den : ℚ) * (denom φ / q.den : ℕ) = (denom φ : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel'
        (Finset.dvd_prod_of_mem (fun k ↦ (φ (Pi.single k 1, 0)).den) (Finset.mem_univ j))
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by rw [Rat.mul_den_eq_num]
    calc (coeffInt φ j : ℚ) = (q.num : ℚ) * ((denom φ / q.den : ℕ) : ℚ) := by
          dsimp only [coeffInt]; push_cast; rfl
      _ = q * ((q.den : ℚ) * ((denom φ / q.den : ℕ) : ℚ)) := by rw [hq_eq, mul_assoc]
      _ = (denom φ : ℚ) * q := by rw [hmul, mul_comm]
  let u : ι → Fin n → ℤ := Sum.elim (fun φ ↦ coeffInt φ.1) (fun j ↦ Pi.single j 1)
  let c : ι → ℝ := Sum.elim (fun φ ↦ -((denom φ.1 : ℝ) * (φ.1 (0, 1) : ℝ))) (fun _ ↦ 0)
  have hu_nonneg : ∀ k j, 0 ≤ u k j := by
    rintro (⟨φ, hφ⟩ | i) j
    · have hq : (0 : ℚ) ≤ (coeffInt φ j : ℚ) := by
        rw [hcoeffInt_eq]; exact mul_nonneg (Nat.cast_nonneg _)
          (hφ_ej_nonneg φ (Finset.mem_filter.1 hφ).1 j)
      exact_mod_cast hq
    · simp [u, Pi.single_apply]; split_ifs <;> norm_num
  have hcoeffR (φ : Module.Dual ℚ ((Fin n → ℚ) × ℚ)) (j : Fin n) :
      (coeffInt φ j : ℝ) = (denom φ : ℝ) * (φ (Pi.single j 1, 0) : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) (hcoeffInt_eq φ j); simpa using this
  have hset_eq : realNewtonPolyhedron n (natToRealVec '' B) =
      {x : Fin n → ℝ | ∀ k, c k ≤ ∑ j, (u k j : ℝ) * x j} := by
    rw [hNP_eq, ← hslice_eq]; ext x
    simp only [mem_ofPred_eq, hCR_eq, PointedCone.mem_dual, mem_image, Finset.mem_coe,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, LinearMap.id_apply]
    constructor
    · rintro hx (⟨φ, hφ⟩ | j)
      · have h0 : 0 ≤ extendQDual n φ (x, 1) := hx φ (Finset.mem_filter.1 hφ).1
        simp only [extendQDual, LinearMap.coe_mk, AddHom.coe_mk, mul_one] at h0
        have h1 : 0 ≤ (denom φ : ℝ) *
            ((φ (0, 1) : ℝ) + ∑ j, (φ (Pi.single j 1, 0) : ℝ) * x j) :=
          mul_nonneg (Nat.cast_nonneg _) h0
        rw [mul_add, Finset.mul_sum] at h1
        have hs : ∑ j : Fin n, (denom φ : ℝ) * ((φ (Pi.single j 1, 0) : ℝ) * x j) =
            ∑ j : Fin n, (coeffInt φ j : ℝ) * x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcoeffR φ j, mul_assoc]
        rw [hs] at h1; simpa [u, c] using neg_le_iff_add_nonneg'.2 h1
      · have hxCR : x ∈ {y : Fin n → ℝ | (y, (1 : ℝ)) ∈ CR} := by rw [hCR_eq]; simpa using hx
        rw [hslice_eq] at hxCR
        simpa [u, c, Pi.single_apply] using (realNewtonPolyhedron_subset_orthant
          (by rintro _ ⟨I, _, rfl⟩; exact natToRealVec_mem_orthant I) hxCR) j
    · intro hx φ hφTQ; simp only [extendQDual, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
      by_cases hposj : ∃ j : Fin n, 0 < φ (Pi.single j 1, 0)
      · have hle := hx (Sum.inl ⟨φ, Finset.mem_filter.2 ⟨hφTQ, hposj⟩⟩)
        simp only [Sum.elim_inl, u, c, neg_le_iff_add_nonneg'] at hle
        have hs : ∑ j : Fin n, (coeffInt φ j : ℝ) * x j =
            (denom φ : ℝ) * ∑ j : Fin n, (φ (Pi.single j 1, 0) : ℝ) * x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeffR φ j, mul_assoc]
        rw [hs, ← mul_add] at hle
        exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.2 (hdenom_pos φ))
      · have hzero : ∀ j : Fin n, φ (Pi.single j 1, 0) = 0 := fun j ↦
          le_antisymm (not_lt.1 fun hlt ↦ hposj ⟨j, hlt⟩) (hφ_ej_nonneg φ hφTQ j)
        have hα : 0 ≤ φ (0, 1) := by
          have h1 := hφ_I0_nonneg φ hφTQ
          have hdec : ((fun j ↦ (I₀' j : ℚ)), (1 : ℚ)) =
              (0, 1) + ∑ j : Fin n, (I₀' j : ℚ) • (Pi.single j 1, 0) := by
            ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
          rw [hdec, map_add, map_sum] at h1
          have hs0 : ∑ j : Fin n, φ ((I₀' j : ℚ) • (Pi.single j 1, 0)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hzero j, smul_zero]
          rwa [hs0, add_zero] at h1
        rw [Finset.sum_eq_zero fun j _ ↦ by simp [hzero j], add_zero]; exact_mod_cast hα
  have hfacet_eq : (vecDualEquiv n) '' realNewtonPolyhedron n (natToRealVec '' B) =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c := by
    ext ψ; rw [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hset_eq] at hx
      exact (mem_facetPolyhedron_vecDualEquiv_iff u c x).2 hx
    · intro hψ; refine ⟨(vecDualEquiv n).symm ψ, ?_, (vecDualEquiv n).apply_symm_apply ψ⟩
      rw [hset_eq]; exact (mem_facetPolyhedron_vecDualEquiv_iff u c _).1 (by simpa using hψ)
  let x₀ : Fin n → ℝ := natToRealVec I₀ + fun _ ↦ 1
  refine ⟨ι, inferInstance, u, c, hu_nonneg, hset_eq, hfacet_eq, fun j ↦ ⟨Sum.inr j, rfl, rfl⟩,
    x₀, add_orthant_subset_realNewtonPolyhedron (subset_realNewtonPolyhedron _ ⟨I₀, hI₀B, rfl⟩)
      fun _ ↦ zero_le_one, ?_⟩
  have hx₀_I₀ : natToRealVec I₀ ∈ realNewtonPolyhedron n (natToRealVec '' B) :=
    subset_realNewtonPolyhedron _ ⟨I₀, hI₀B, rfl⟩
  rw [hset_eq] at hx₀_I₀
  rintro (⟨φ, hφ⟩ | i)
  · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.1 hφ).2
    have hle := hx₀_I₀ (Sum.inl ⟨φ, hφ⟩)
    have hj₀_pos : 0 < u (Sum.inl ⟨φ, hφ⟩) j₀ := by
      have hq : (0 : ℚ) < (coeffInt φ j₀ : ℚ) := by
        rw [hcoeffInt_eq]; exact mul_pos (Nat.cast_pos.2 (hdenom_pos φ)) hj₀
      exact_mod_cast hq
    have hsum_pos : (0 : ℝ) < ∑ j : Fin n, (u (Sum.inl ⟨φ, hφ⟩) j : ℝ) :=
      Finset.sum_pos' (fun j _ ↦ by exact_mod_cast hu_nonneg _ j)
        ⟨j₀, Finset.mem_univ j₀, by exact_mod_cast hj₀_pos⟩
    have hexp : ∑ j : Fin n, (u (Sum.inl ⟨φ, hφ⟩) j : ℝ) * x₀ j =
        (∑ j : Fin n, (u (Sum.inl ⟨φ, hφ⟩) j : ℝ) * natToRealVec I₀ j) +
          ∑ j : Fin n, (u (Sum.inl ⟨φ, hφ⟩) j : ℝ) := by
      simp only [x₀, Pi.add_apply, mul_add, mul_one, Finset.sum_add_distrib]
    linarith
  · simp only [u, c, Sum.elim_inr, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
      ite_mul, one_mul, zero_mul, x₀, Pi.add_apply, natToRealVec_apply]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
    have hI0i : (0 : ℝ) ≤ (I₀ i : ℝ) := Nat.cast_nonneg _; linarith

end FacetRepresentation

end NewtonPolyhedron
