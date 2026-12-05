/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Zaslavsky

import Mathlib.Tactic.Positivity

/-!
# Essential Affine Hyperplane Arrangements and Zaslavsky's Bounded-Region Theorem

Theory of essential finite affine hyperplane arrangements (`IsEssentialAffine`), bounded regions
(`boundedRegionCount`), recession-cone and box criteria for boundedness of open polyhedra and
regions, and Zaslavsky's bounded-region formula expressing `boundedRegionCount A`
(`regionLevelCount A 0`) as `(-1) ^ (finrank ℝ V) * (charPolySet A).eval 1` for every essential
finite real affine arrangement `A : Finset (AffineHyperplane ℝ V)`.

## Main declarations

- **Essential affine arrangements**: `IsEssentialAffine`, `isEssentialAffine_def`,
  `isEssentialAffine_iff`, `isEssentialAffine_mono`, `isEssentialAffine_empty_iff`,
  `finrank_eq_zero_of_isEssentialAffine_empty`, `nonempty_of_isEssentialAffine_of_finrank_pos`,
  `isEssentialAffine_of_finrank_eq_zero`, `isEssentialAffine_mapAffine`,
  `isEssentialAffine_restrictAffine`, `isEssentialAffine_restrictAlong`.
- **Bounded regions and polyhedral criteria**: `boundedRegionCount`, `boundedRegionCount_def`,
  `boundedRegionCount_eq_regionLevelCount_zero`, `isBounded_region_iff_regionLevel_eq_zero`,
  `boundedRegionCount_eq_natCard_isBounded`, `boundedRegionCount_mapAffine`,
  `boundedRegionCount_empty`, `boundedRegionCount_empty_of_finrank_pos`,
  `isBounded_openPolyhedron_iff_span_eq_bot`,
  `isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero`, `isBounded_of_subset_box`,
  `isBounded_region_of_subset_box`.
- **Deletion–restriction and Zaslavsky's bounded-region formula**:
  `charPolySet_erase_eq_X_mul_restrictAlong`,
  `eval_one_charPolySet_eq_zero_of_not_isEssentialAffine_erase`,
  `boundedRegionCount_eq_zero_of_not_isEssentialAffine_erase`,
  `boundedRegionCount_insert_of_notMem`, `boundedRegionCount_eq_add_restrictAlong`,
  `regionLevelCount_zero_cast_eq_neg_one_pow_mul_eval_one`,
  `boundedRegionCount_cast_eq_neg_one_pow_mul_eval_one`.
- **Sharpness and non-vacuity benchmarks in `ℝ¹`**: `not_isEssentialAffine_empty_fin_one`,
  `not_boundedRegionCount_eq_eval_one_of_empty_fin_one`, `euclidPointZero`, `euclidPointOne`,
  `euclidIntervalArr`, `isEssentialAffine_euclidIntervalArr`, `charPolySet_euclidIntervalArr`,
  `boundedRegionCount_euclidIntervalArr`.
-/

public section

namespace HyperplaneArrangement

open scoped Affine Finset
open Module (finrank)
open PaperLib.Projectivization (hyperplane_injective hyperplane_mk)

/-! ### 1. Essential affine hyperplane arrangements -/

section EssentialAffine

section RingAPI

variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Predicate that a finite affine hyperplane arrangement `A` is **essential**, meaning the
common intersection `⨅ H ∈ A, H.direction` of its hyperplane direction subspaces is `⊥`. -/
def IsEssentialAffine (A : Finset (AffineHyperplane K P)) : Prop :=
  (⨅ H ∈ A, H.direction) = ⊥

lemma isEssentialAffine_def (A : Finset (AffineHyperplane K P)) :
    IsEssentialAffine A ↔ (⨅ H ∈ A, H.direction) = ⊥ := Iff.rfl

theorem isEssentialAffine_iff {A : Finset (AffineHyperplane K P)} :
    IsEssentialAffine A ↔ (⨅ H ∈ A, H.direction) = ⊥ := Iff.rfl

private lemma mem_iInf_direction_iff {A : Finset (AffineHyperplane K P)} {v : V} :
    v ∈ (⨅ H ∈ A, H.direction) ↔ ∀ H ∈ A, v ∈ H.direction := by
  simp only [Submodule.mem_iInf]

/-- Enlarging an essential affine arrangement preserves essentiality. -/
theorem isEssentialAffine_mono {A B : Finset (AffineHyperplane K P)} (hAB : A ⊆ B)
    (hA : IsEssentialAffine A) : IsEssentialAffine B := by
  rw [isEssentialAffine_iff] at hA ⊢
  refine le_bot_iff.mp (hA ▸ le_iInf₂ fun H hH ↦ ?_)
  exact iInf₂_le H (hAB hH)

/-- The empty affine arrangement on `P` is essential iff the underlying vector space `V` is a
subsingleton. -/
theorem isEssentialAffine_empty_iff :
    IsEssentialAffine (∅ : Finset (AffineHyperplane K P)) ↔ Subsingleton V := by
  rw [isEssentialAffine_iff]
  have htop : (⨅ H ∈ (∅ : Finset (AffineHyperplane K P)), H.direction) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ mem_iInf_direction_iff.mpr fun _ hH ↦
      False.elim (Finset.notMem_empty _ hH)
  rw [htop]
  exact ⟨fun h ↦ ⟨fun u v ↦ sub_eq_zero.mp <| by
    have : u - v ∈ (⊥ : Submodule K V) := h ▸ Submodule.mem_top
    exact (Submodule.mem_bot K).mp this⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- If the empty arrangement on `P` is essential, then `finrank K V = 0`. -/
theorem finrank_eq_zero_of_isEssentialAffine_empty [Nontrivial K]
    (h : IsEssentialAffine (∅ : Finset (AffineHyperplane K P))) :
    finrank K V = 0 := by
  have := (isEssentialAffine_empty_iff (P := P)).mp h
  exact Module.finrank_zero_of_subsingleton

/-- An essential affine arrangement over a space of strictly positive `finrank` is nonempty. -/
theorem nonempty_of_isEssentialAffine_of_finrank_pos [Nontrivial K]
    {A : Finset (AffineHyperplane K P)}
    (hA : IsEssentialAffine A) (hpos : 0 < finrank K V) : A.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ ?_
  subst h0
  have hz := finrank_eq_zero_of_isEssentialAffine_empty (P := P) hA
  omega

/-- Transport along any affine equivalence `e : P₁ ≃ᵃ[K] P₂` preserves `IsEssentialAffine`. -/
theorem isEssentialAffine_mapAffine {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[K] P₂) (A : Finset (AffineHyperplane K P₁)) :
    IsEssentialAffine (mapAffine e A) ↔ IsEssentialAffine A := by
  rw [isEssentialAffine_iff, isEssentialAffine_iff]
  have himg : (⨅ H' ∈ mapAffine e A, H'.direction) =
      (⨅ H ∈ A, H.direction).map e.linear.toLinearMap := by
    ext w
    rw [mem_iInf_direction_iff, Submodule.mem_map_equiv, mem_iInf_direction_iff]
    refine ⟨fun hw H hH ↦ ?_, fun hv H' hH' ↦ ?_⟩
    · have h := hw (H.map e) ((mem_mapAffine_iff_exists e).mpr ⟨H, hH, rfl⟩)
      rwa [AffineHyperplane.direction_map, Submodule.mem_map_equiv] at h
    · obtain ⟨H, hH, rfl⟩ := (mem_mapAffine_iff_exists e).mp hH'
      rw [AffineHyperplane.direction_map, Submodule.mem_map_equiv]
      exact hv H hH
  rw [himg, ← Submodule.map_bot e.linear.toLinearMap]
  exact (Submodule.map_injective_of_injective e.linear.injective).eq_iff

end RingAPI

/-- Every arrangement on a `0`-dimensional vector space over a division ring is essential. -/
theorem isEssentialAffine_of_finrank_eq_zero {K V P : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [AddTorsor V P]
    (h0 : finrank K V = 0) (A : Finset (AffineHyperplane K P)) : IsEssentialAffine A := by
  rw [isEssentialAffine_iff]
  have htop : (⊤ : Submodule K V) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [finrank_top, h0])
  exact eq_bot_iff.mpr (htop ▸ le_top)

section FieldAPI

variable {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
  [AddCommGroup W] [Module K W] [AddTorsor W Q]

/-- Intrinsic restriction `restrictAffine A H₀` of an essential affine arrangement `A` to any
hyperplane `H₀` is again essential. -/
theorem isEssentialAffine_restrictAffine {A : Finset (AffineHyperplane K P)}
    (H₀ : AffineHyperplane K P) (hA : IsEssentialAffine A) :
    IsEssentialAffine (restrictAffine A H₀) := by
  rw [isEssentialAffine_iff] at hA ⊢
  ext ⟨v, hv⟩
  rw [mem_iInf_direction_iff, Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero]
  refine ⟨fun hmem ↦ ?_, fun hv0 K' _ ↦ ?_⟩
  swap
  · have hv' : (⟨v, hv⟩ : ↥H₀.direction) = 0 := Subtype.ext hv0
    rw [hv']
    exact K'.direction.zero_mem
  have hAll : ∀ H ∈ A, v ∈ H.direction := fun H hHA ↦ by
    by_cases hne : H = H₀
    · exact hne ▸ hv
    · by_cases hinter : ((H₀ : Set P) ∩ (H : Set P)).Nonempty
      · have hK' : restrictHyperplane hne hinter ∈ restrictAffine A H₀ :=
          mem_restrictAffine_iff.mpr ⟨H, hHA, hne, hinter, rfl⟩
        have hdir := hmem (restrictHyperplane hne hinter) hK'
        rwa [direction_restrictHyperplane, Submodule.mem_comap, Submodule.coe_subtype] at hdir
      · have hpar := AffineHyperplane.parallel_of_disjoint
          (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter))
        exact (AffineHyperplane.parallel_def H₀ H).mp hpar ▸ hv
  have hv_inf : v ∈ ⨅ H ∈ A, H.direction := mem_iInf_direction_iff.mpr hAll
  rwa [hA, Submodule.mem_bot] at hv_inf

/-- Transported restriction `restrictAlong A H₀ e` of an essential affine arrangement `A` to any
hyperplane `H₀` along `e : ↥H₀ ≃ᵃ[K] Q` is essential. -/
theorem isEssentialAffine_restrictAlong {A : Finset (AffineHyperplane K P)}
    (H₀ : AffineHyperplane K P) (e : ↥H₀ ≃ᵃ[K] Q)
    (hA : IsEssentialAffine A) : IsEssentialAffine (restrictAlong A H₀ e) := by
  rw [restrictAlong_def, isEssentialAffine_mapAffine]
  exact isEssentialAffine_restrictAffine H₀ hA

end FieldAPI

end EssentialAffine

/-! ### 2. Bounded regions, `boundedRegionCount`, and polyhedral criteria -/

section BoundedRegionsAndBoxes

section BoundedDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Number of bounded regions of a finite real affine hyperplane arrangement `A`, defined as
`regionLevelCount A 0`. -/
noncomputable def boundedRegionCount (A : Finset (AffineHyperplane ℝ V)) : ℕ :=
  regionLevelCount A 0

omit [FiniteDimensional ℝ V] in
lemma boundedRegionCount_def (A : Finset (AffineHyperplane ℝ V)) :
    boundedRegionCount A = regionLevelCount A 0 := by rfl

omit [FiniteDimensional ℝ V] in
theorem boundedRegionCount_eq_regionLevelCount_zero (A : Finset (AffineHyperplane ℝ V)) :
    boundedRegionCount A = regionLevelCount A 0 := by rfl

/-- A region `R : Region A` is metrically bounded iff its Ehrenborg level `regionLevel R`
is `0`. -/
theorem isBounded_region_iff_regionLevel_eq_zero {A : Finset (AffineHyperplane ℝ V)}
    {R : Region A} : Bornology.IsBounded (R : Set V) ↔ regionLevel R = 0 := by
  rw [regionLevel_eq_subsetLevel]
  exact subsetLevel_eq_zero_iff_isBounded.symm

/-- `boundedRegionCount A` equals the cardinality of the subtype of bounded regions of `A`. -/
theorem boundedRegionCount_eq_natCard_isBounded (A : Finset (AffineHyperplane ℝ V)) :
    boundedRegionCount A = Nat.card {R : Region A // Bornology.IsBounded (R : Set V)} := by
  rw [boundedRegionCount_def, regionLevelCount_def]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ isBounded_region_iff_regionLevel_eq_zero.symm)

/-- Affine equivalences preserve `boundedRegionCount`. -/
theorem boundedRegionCount_mapAffine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (e : V ≃ᵃ[ℝ] W) (A : Finset (AffineHyperplane ℝ V)) :
    boundedRegionCount (mapAffine e A) = boundedRegionCount A := by
  rw [boundedRegionCount_eq_regionLevelCount_zero, boundedRegionCount_eq_regionLevelCount_zero,
    regionLevelCount_mapAffine]

/-- The empty arrangement on `V` has `1` bounded region when `finrank ℝ V = 0`, and `0`
otherwise. -/
theorem boundedRegionCount_empty :
    boundedRegionCount (∅ : Finset (AffineHyperplane ℝ V)) =
      if finrank ℝ V = 0 then 1 else 0 := by
  rw [boundedRegionCount_eq_regionLevelCount_zero, regionLevelCount_empty]
  simp only [eq_comm]

/-- In positive dimension, the empty arrangement has no bounded regions. -/
theorem boundedRegionCount_empty_of_finrank_pos (hpos : 0 < finrank ℝ V) :
    boundedRegionCount (∅ : Finset (AffineHyperplane ℝ V)) = 0 := by
  rw [boundedRegionCount_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

end BoundedDef

section PolyhedronAndBoxes

/-- A nonempty finite intersection `openPolyhedron g d` is metrically bounded iff the linear span
of its recession cone `polyhedronRecCone g` is `⊥`. -/
theorem isBounded_openPolyhedron_iff_span_eq_bot {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) (hne : (openPolyhedron g d).Nonempty) :
    Bornology.IsBounded (openPolyhedron g d) ↔ Submodule.span ℝ (polyhedronRecCone g) = ⊥ := by
  rw [← subsetLevel_eq_zero_iff_isBounded, subsetLevel_openPolyhedron g d hne,
    Submodule.finrank_eq_zero]

/-- A nonempty finite intersection `openPolyhedron g d` is metrically bounded iff its recession
cone `polyhedronRecCone g` is `{0}`. -/
theorem isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) (hne : (openPolyhedron g d).Nonempty) :
    Bornology.IsBounded (openPolyhedron g d) ↔ polyhedronRecCone g = {0} := by
  rw [isBounded_openPolyhedron_iff_span_eq_bot g d hne]
  refine ⟨fun hspan ↦ Set.Subset.antisymm ?_ ?_,
    fun hcone ↦ by rw [hcone, Submodule.span_zero_singleton]⟩
  · intro v hv
    have hv' : v ∈ (⊥ : Submodule ℝ E) := hspan ▸ Submodule.subset_span hv
    exact Set.mem_singleton_iff.mpr ((Submodule.mem_bot ℝ).mp hv')
  · intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact zero_mem_polyhedronRecCone g

/-- Any subset `S` of a coordinate box `{x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i}`
(such as `[-1/2, 1/2]^n`) is metrically bounded. -/
theorem isBounded_of_subset_box {ι : Type*} [Finite ι] {S : Set (EuclideanSpace ℝ ι)}
    (a b : ι → ℝ) (hS : S ⊆ {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i}) :
    Bornology.IsBounded S := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let R : ℝ := Real.sqrt (∑ i : ι, (max |a i| |b i|) ^ 2)
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
  have hxbox := hS hx
  have hsq : ‖x‖ ^ 2 ≤ ∑ i : ι, (max |a i| |b i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := hxbox i
    have habs : |x i| ≤ max |a i| |b i| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|],
        by linarith [le_abs_self (b i), le_max_right |a i| |b i|]⟩
    calc
      x i ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
      _ ≤ (max |a i| |b i|) ^ 2 := by
        nlinarith [abs_nonneg (x i), le_trans (abs_nonneg (x i)) habs]
  have hR : ‖x‖ ≤ Real.sqrt (∑ i : ι, (max |a i| |b i|) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  exact hR

/-- A region `R : Region A` in `EuclideanSpace ℝ ι` contained in a coordinate box has
`regionLevel R = 0` and is bounded. -/
theorem isBounded_region_of_subset_box {ι : Type*} [Fintype ι]
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ ι))} {R : Region A}
    (a b : ι → ℝ)
    (hR : (R : Set (EuclideanSpace ℝ ι)) ⊆
      {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i}) :
    Bornology.IsBounded (R : Set (EuclideanSpace ℝ ι)) ∧ regionLevel R = 0 :=
  have hb := isBounded_of_subset_box a b hR
  ⟨hb, isBounded_region_iff_regionLevel_eq_zero.mp hb⟩

end PolyhedronAndBoxes

end BoundedRegionsAndBoxes

/-! ### 3. Non-essential deletion: cylinders and unbounded rays -/

section NonEssentialErase

section CylinderCharPoly

variable {K E₁ E₂ : Type*} [Field K] [AddCommGroup E₁] [Module K E₁]
  [AddCommGroup E₂] [Module K E₂]

private def liftFst (H : AffineHyperplane K E₁) : AffineHyperplane K (E₁ × E₂) :=
  ⟨H.toAffineSubspace.comap (AffineMap.fst : E₁ × E₂ →ᵃ[K] E₁), isAffineHyperplane_iff.mpr ⟨
    let ⟨x, hx⟩ := H.nonempty_set
    ⟨(x, 0), AffineSubspace.mem_comap.mpr hx⟩, by
    have hne : H.toAffineSubspace.comap (AffineMap.fst : E₁ × E₂ →ᵃ[K] E₁) ≠ ⊥ := by
      obtain ⟨x, hx⟩ := H.nonempty_set
      exact (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨(x, 0), AffineSubspace.mem_comap.mpr hx⟩
    rw [AffineSubspace.direction_comap hne]
    rcases Submodule.isCoatom_comap_or_eq_top (LinearMap.fst K E₁ E₂) H.isCoatom_direction with
      hco | htop
    · exact hco
    · exfalso
      obtain ⟨v, hv⟩ : ∃ v : E₁, v ∉ H.direction := by
        by_contra hall; push Not at hall
        exact H.direction_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have hmem : (v, (0 : E₂)) ∈
          H.direction.comap (LinearMap.fst K E₁ E₂) := htop.symm ▸ Submodule.mem_top
      exact hv (Submodule.mem_comap.mp hmem)⟩⟩

private lemma mem_liftFst_iff {H : AffineHyperplane K E₁} {p : E₁ × E₂} :
    p ∈ liftFst (E₂ := E₂) H ↔ p.1 ∈ H := by rfl

private lemma direction_liftFst (H : AffineHyperplane K E₁) :
    (liftFst (E₂ := E₂) H).direction = H.direction.comap (LinearMap.fst K E₁ E₂) := by
  change (H.toAffineSubspace.comap (AffineMap.fst : E₁ × E₂ →ᵃ[K] E₁)).direction = _
  rw [AffineSubspace.direction_comap (liftFst (E₂ := E₂) H).toAffineSubspace_ne_bot]; rfl

private lemma liftFst_injective : Function.Injective (liftFst (K := K) (E₁ := E₁) (E₂ := E₂)) :=
  fun H₁ H₂ h ↦ AffineHyperplane.ext fun x ↦ by
    have hx := congrArg (fun J : AffineHyperplane K (E₁ × E₂) ↦ (x, (0 : E₂)) ∈ J) h
    simpa [mem_liftFst_iff] using hx

private lemma toDualPair_apply_eq_mul_iff' {U : Type*} [AddCommGroup U] [Module K U]
    (H : AffineHyperplane K U) {u : U} {z : K} (hz : z ≠ 0) :
    H.toDualPair.1 u = H.toDualPair.2 * z ↔ z⁻¹ • u ∈ H := by
  have hz' : H.toDualPair.1 (z⁻¹ • u) = H.toDualPair.2 ↔
      H.toDualPair.1 u = H.toDualPair.2 * z := by
    rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz, mul_comm]
  rw [← hz', ← mem_affineHyperplaneSet_iff, H.affineHyperplaneSet_toDualPair, SetLike.mem_coe]

private lemma direction_eq_ker_toDualPair' {U : Type*} [AddCommGroup U] [Module K U]
    (H : AffineHyperplane K U) : H.direction = LinearMap.ker H.toDualPair.1 := by
  conv_lhs => rw [← H.mkOfDual_toDualPair]
  exact AffineHyperplane.direction_mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2

private lemma charPolySet_map_liftFst [Module.Finite K E₁] [Module.Finite K E₂]
    (C : Finset (AffineHyperplane K E₁)) :
    charPolySet (C.map ⟨liftFst (E₂ := E₂), liftFst_injective⟩) =
      Polynomial.X ^ finrank K E₂ * charPolySet C := by
  classical
  let e : ((E₁ × E₂) × K) ≃ₗ[K] ((E₁ × K) × E₂) :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let coneL := cone (fun H : ↥(C.map ⟨liftFst (E₂ := E₂), liftFst_injective⟩) ↦ H.1.toDualPair)
  let coneC := cone (fun H : ↥C ↦ H.1.toDualPair)
  have hinf : mapDual e (infHyperplane K (E₁ × E₂)) = inlDual (infHyperplane K E₁) := by
    apply hyperplane_injective
    ext ⟨⟨u, z⟩, w⟩
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_inlDual, Submodule.mem_prod,
      mem_infHyperplane_iff, mem_infHyperplane_iff]
    simp [e]
  have hpt : ∀ H : AffineHyperplane K E₁,
      mapDual e (Projectivization.mk K (coneForm (liftFst (E₂ := E₂) H).toDualPair)
        (coneForm_ne_zero (liftFst (E₂ := E₂) H).toDualPair_fst_ne_zero)) =
      inlDual (Projectivization.mk K (coneForm H.toDualPair)
        (coneForm_ne_zero H.toDualPair_fst_ne_zero)) := fun H ↦ by
    apply hyperplane_injective
    ext ⟨⟨u, z⟩, w⟩
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_inlDual, Submodule.mem_prod,
      hyperplane_mk, hyperplane_mk, LinearMap.mem_ker,
      LinearMap.mem_ker, coneForm_apply, coneForm_apply, sub_eq_zero, sub_eq_zero]
    change (liftFst (E₂ := E₂) H).toDualPair.1 (u, w) =
        (liftFst (E₂ := E₂) H).toDualPair.2 * z ↔
      H.toDualPair.1 u = H.toDualPair.2 * z ∧ True
    rw [and_true]
    by_cases hz : z = 0
    · subst hz
      simp only [mul_zero]
      rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, ← direction_eq_ker_toDualPair',
        ← direction_eq_ker_toDualPair', direction_liftFst, Submodule.mem_comap,
        LinearMap.fst_apply]
    · rw [toDualPair_apply_eq_mul_iff' _ hz, toDualPair_apply_eq_mul_iff' _ hz, mem_liftFst_iff]
      rfl
  have hcone_eq : mapCentral e coneL =
      prodCentral coneC (∅ : Finset (Projectivization K (Module.Dual K E₂))) := by
    ext P
    rw [mem_mapCentral_iff_exists, mem_prodCentral_iff]
    simp only [Finset.notMem_empty, false_and, exists_false, or_false]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ, rfl⟩
      rcases mem_cone_iff.mp hQ with rfl | ⟨⟨J, hJ⟩, _, rfl⟩
      · exact ⟨infHyperplane K E₁, infHyperplane_mem_cone _, hinf.symm⟩
      · obtain ⟨H, hHC, rfl⟩ := Finset.mem_map.mp hJ
        exact ⟨Projectivization.mk K (coneForm H.toDualPair)
            (coneForm_ne_zero H.toDualPair_fst_ne_zero),
          mem_cone_iff.mpr (Or.inr ⟨⟨H, hHC⟩, H.toDualPair_fst_ne_zero, rfl⟩), (hpt H).symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      rcases mem_cone_iff.mp hQ with rfl | ⟨⟨H, hHC⟩, _, rfl⟩
      · exact ⟨infHyperplane K (E₁ × E₂), infHyperplane_mem_cone _, hinf⟩
      · have hmem : liftFst (E₂ := E₂) H ∈ C.map ⟨liftFst (E₂ := E₂), liftFst_injective⟩ :=
          Finset.mem_map.mpr ⟨H, hHC, rfl⟩
        exact ⟨Projectivization.mk K (coneForm (liftFst (E₂ := E₂) H).toDualPair)
            (coneForm_ne_zero (liftFst (E₂ := E₂) H).toDualPair_fst_ne_zero),
          mem_cone_iff.mpr (Or.inr ⟨⟨liftFst (E₂ := E₂) H, hmem⟩,
            (liftFst (E₂ := E₂) H).toDualPair_fst_ne_zero, rfl⟩), hpt H⟩
  have hpoly : (Polynomial.X - 1) * charPolySet (C.map ⟨liftFst (E₂ := E₂), liftFst_injective⟩) =
      (Polynomial.X - 1) * (Polynomial.X ^ finrank K E₂ * charPolySet C) := by
    rw [charPolySet_eq_charPolyAffine, ← charPolyCentral_cone, ← charPolyCentral_mapCentral e,
      hcone_eq, charPolyCentral_prodCentral, charPolyCentral_empty, charPolyCentral_cone,
      ← charPolySet_eq_charPolyAffine]
    ring
  exact mul_left_cancel₀ (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this) hpoly

end CylinderCharPoly

section NonEssentialProps

universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

private lemma not_isEssentialAffine_erase_props [DecidableEq (AffineHyperplane ℝ U)]
    {B : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ B)
    (hB : IsEssentialAffine B) (hnot : ¬ IsEssentialAffine (B.erase H₀)) :
    let W : Submodule ℝ U := ⨅ H ∈ B.erase H₀, H.direction
    W ≠ ⊥ ∧ W ⊓ H₀.direction = ⊥ ∧ finrank ℝ W = 1 ∧ IsCompl H₀.direction W ∧
      ∀ H ∈ B.erase H₀, ((H₀ : Set U) ∩ (H : Set U)).Nonempty := by
  intro W
  have hWne : W ≠ ⊥ := by
    intro hbot
    exact hnot (isEssentialAffine_iff.mpr hbot)
  have hWinf : W ⊓ H₀.direction = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← isEssentialAffine_iff.mp hB, ← Finset.insert_erase hH₀]
    refine le_iInf₂ fun H hHB ↦ ?_
    rcases Finset.mem_insert.mp hHB with rfl | hmem
    · exact inf_le_right
    · exact inf_le_left.trans (iInf₂_le H hmem)
  have hfin_pos : 1 ≤ finrank ℝ W := Submodule.one_le_finrank_iff.mpr hWne
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W H₀.direction
  rw [hWinf, finrank_bot, add_zero] at hsum
  have hle_U : finrank ℝ ↥(W ⊔ H₀.direction) ≤ finrank ℝ U := Submodule.finrank_le _
  have hdir_U := H₀.finrank_direction_add_one
  have hfinW : finrank ℝ W = 1 := by omega
  have hsup : W ⊔ H₀.direction = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hcompl : IsCompl H₀.direction W := ⟨disjoint_iff.mpr (by rwa [inf_comm]),
    codisjoint_iff.mpr (by rwa [sup_comm])⟩
  refine ⟨hWne, hWinf, hfinW, hcompl, fun H hHB ↦ ?_⟩
  by_contra hinter
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hinter
  have hpar :=
    (AffineHyperplane.parallel_def H₀ H).mp (AffineHyperplane.parallel_of_disjoint hinter)
  have hW_le : W ≤ H₀.direction := hpar ▸ iInf₂_le H hHB
  exact hWne (by rwa [← inf_eq_left.mpr hW_le])

/-- If `A` is essential and `H₀ ∈ A` is a coloop (`¬ IsEssentialAffine (A.erase H₀)`), then
`charPolySet (A.erase H₀) = Polynomial.X * charPolySet (restrictAlong A H₀ e)`. -/
theorem charPolySet_erase_eq_X_mul_restrictAlong {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DecidableEq (AffineHyperplane ℝ U)]
    {A : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A)
    (hA : IsEssentialAffine A) (hnot : ¬ IsEssentialAffine (A.erase H₀))
    (e : ↥H₀ ≃ᵃ[ℝ] W) :
    charPolySet (A.erase H₀) = Polynomial.X * charPolySet (restrictAlong A H₀ e) := by
  classical
  let D : Submodule ℝ U := ⨅ H ∈ A.erase H₀, H.direction
  obtain ⟨_, _, hfinD, hcompl, hinter⟩ := not_isEssentialAffine_erase_props hH₀ hA hnot
  obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
  let e₀ : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥H₀)).symm
  let eProd := (Submodule.prodEquivOfIsCompl H₀.direction D hcompl).symm
  let e₁ : U ≃ᵃ[ℝ] (↥H₀.direction × ↥D) :=
    ((AffineEquiv.vaddConst ℝ p₀).symm).trans eProd.toAffineEquiv
  have he₁_symm : ∀ (u : ↥H₀.direction) (w : ↥D),
      e₁.symm (u, w) = (e₀.symm u : U) + w.1 := fun u w ↦ by
    change (eProd.symm (u, w) +ᵥ p₀ : U) = (u.1 +ᵥ p₀) + w.1
    change (u.1 + w.1) + p₀ = (u.1 + p₀) + w.1
    abel
  have hmap : mapAffine e₁ (A.erase H₀) =
      (restrictAlong A H₀ e₀).map ⟨liftFst, liftFst_injective⟩ := by
    ext K'
    rw [mem_mapAffine_iff_exists, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨H, hHA, rfl⟩
      have hne : H ≠ H₀ := (Finset.mem_erase.mp hHA).1
      have hHA' : H ∈ A := (Finset.mem_erase.mp hHA).2
      have hinterH := hinter H hHA
      refine ⟨(restrictHyperplane hne hinterH).map e₀, ?_, AffineHyperplane.ext fun ⟨u, w⟩ ↦ ?_⟩
      · rw [restrictAlong_def, mem_mapAffine_iff_exists]
        exact ⟨restrictHyperplane hne hinterH,
          mem_restrictAffine_iff.mpr ⟨H, hHA', hne, hinterH, rfl⟩, rfl⟩
      · dsimp only [Function.Embedding.coeFn_mk]
        rw [mem_liftFst_iff, AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff,
          AffineHyperplane.mem_map_iff, he₁_symm]
        dsimp only
        have hwD : w.1 ∈ H.direction := (iInf₂_le H hHA : D ≤ H.direction) w.2
        rw [add_comm ((e₀.symm u : U)) w.1, ← vadd_eq_add,
          ← H.mem_toAffineSubspace, ← H.mem_toAffineSubspace]
        exact (H.toAffineSubspace.vadd_mem_iff_mem_of_mem_direction hwD).symm
    · rintro ⟨J, hJ, rfl⟩
      rw [restrictAlong_def, mem_mapAffine_iff_exists] at hJ
      obtain ⟨J₀, hJ₀, rfl⟩ := hJ
      obtain ⟨H, hHA, hne, hinterH, rfl⟩ := mem_restrictAffine_iff.mp hJ₀
      refine ⟨H, Finset.mem_erase.mpr ⟨hne, hHA⟩, AffineHyperplane.ext fun ⟨u, w⟩ ↦ ?_⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [AffineHyperplane.mem_map_iff, mem_liftFst_iff, AffineHyperplane.mem_map_iff,
        mem_restrictHyperplane_iff, he₁_symm]
      dsimp only
      have hwD : w.1 ∈ H.direction :=
        (iInf₂_le H (Finset.mem_erase.mpr ⟨hne, hHA⟩) : D ≤ H.direction) w.2
      rw [add_comm ((e₀.symm u : U)) w.1, ← vadd_eq_add,
        ← H.mem_toAffineSubspace, ← H.mem_toAffineSubspace]
      exact H.toAffineSubspace.vadd_mem_iff_mem_of_mem_direction hwD
  rw [← charPolySet_mapAffine e₁ (A.erase H₀), hmap, charPolySet_map_liftFst, hfinD, pow_one,
    restrictAlong_def, restrictAlong_def, charPolySet_mapAffine, charPolySet_mapAffine]

/-- If `A` is essential and `H₀ ∈ A` is a coloop (`¬ IsEssentialAffine (A.erase H₀)`), then
`(charPolySet A).eval 1 = 0`. -/
theorem eval_one_charPolySet_eq_zero_of_not_isEssentialAffine_erase
    [DecidableEq (AffineHyperplane ℝ U)]
    {A : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A)
    (hA : IsEssentialAffine A) (hnot : ¬ IsEssentialAffine (A.erase H₀)) :
    (charPolySet A).eval 1 = 0 := by
  obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
  let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥H₀)).symm
  rw [charPolySet_eq_sub_restrictAlong hH₀ e,
    charPolySet_erase_eq_X_mul_restrictAlong hH₀ hA hnot e]
  simp

/-- If `A` is essential and `H₀ ∈ A` is a coloop (`¬ IsEssentialAffine (A.erase H₀)`), then every
region of `A` contains an unbounded ray and `boundedRegionCount A = 0`. -/
theorem boundedRegionCount_eq_zero_of_not_isEssentialAffine_erase
    [DecidableEq (AffineHyperplane ℝ U)]
    {A : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A)
    (hA : IsEssentialAffine A) (hnot : ¬ IsEssentialAffine (A.erase H₀)) :
    boundedRegionCount A = 0 := by
  classical
  let D : Submodule ℝ U := ⨅ H ∈ A.erase H₀, H.direction
  obtain ⟨hDne, hDinf, _, _, _⟩ := not_isEssentialAffine_erase_props hH₀ hA hnot
  obtain ⟨w₀, hw₀D, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
  have hw₀_notH₀ : H₀.toDualPair.1 w₀ ≠ 0 := fun h0 ↦ by
    have hw₀H₀ : w₀ ∈ H₀.direction := by
      rw [direction_eq_ker_toDualPair' H₀]; exact LinearMap.mem_ker.mpr h0
    have hbot : w₀ ∈ D ⊓ H₀.direction := ⟨hw₀D, hw₀H₀⟩
    rw [hDinf, Submodule.mem_bot] at hbot
    exact hw₀ne hbot
  rw [boundedRegionCount_eq_natCard_isBounded]
  suffices hEmpty : IsEmpty {R : Region A // Bornology.IsBounded (R : Set U)} from
    Nat.card_of_isEmpty
  refine ⟨fun ⟨R, hRb⟩ ↦ ?_⟩
  obtain ⟨σ, _, hRσ⟩ := (isRegion_iff_exists_openSignChamber A (R : Set U)).mp R.isRegion
  obtain ⟨x₀, hx₀R⟩ := R.nonempty
  have hx₀σ : x₀ ∈ openSignChamber A σ := hRσ ▸ hx₀R
  let v : U := if σ ⟨H₀, hH₀⟩ then (if 0 < H₀.toDualPair.1 w₀ then w₀ else -w₀)
    else (if H₀.toDualPair.1 w₀ < 0 then w₀ else -w₀)
  have hvne : v ≠ 0 := by
    dsimp [v]; split_ifs <;> simp [hw₀ne]
  have hvD : v ∈ D := by
    dsimp [v]
    split_ifs <;> first | exact hw₀D | exact D.neg_mem hw₀D
  have hv_ray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ (R : Set U) := fun t ht ↦ by
    rw [hRσ, mem_openSignChamber_iff]
    intro ⟨H, hHA⟩
    have hx₀H := mem_openSignChamber_iff.mp hx₀σ ⟨H, hHA⟩
    by_cases hH : H = H₀
    · subst hH
      have hσ' : σ ⟨H, hHA⟩ = σ ⟨H, hH₀⟩ := congrArg σ (Subtype.ext rfl)
      rw [hσ'] at hx₀H ⊢
      cases hσ : σ ⟨H, hH₀⟩
      · rw [hσ] at hx₀H
        simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_smul, smul_eq_mul] at hx₀H ⊢
        have hvneg : H.toDualPair.1 v < 0 := by
          dsimp [v]; rw [hσ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hlt
          · exact hlt
          · rw [map_neg, neg_lt_zero]
            exact lt_of_le_of_ne (not_lt.mp hlt) hw₀_notH₀.symm
        nlinarith
      · rw [hσ] at hx₀H
        simp only [↓reduceIte, map_add, map_smul, smul_eq_mul] at hx₀H ⊢
        have hvpos : 0 < H.toDualPair.1 v := by
          dsimp [v]; rw [hσ]
          simp only [↓reduceIte]
          split_ifs with hlt
          · exact hlt
          · rw [map_neg, neg_pos]
            exact lt_of_le_of_ne (not_lt.mp hlt) hw₀_notH₀
        nlinarith
    · have hvker : H.toDualPair.1 v = 0 := by
        rw [← LinearMap.mem_ker, ← direction_eq_ker_toDualPair']
        exact (iInf₂_le H (Finset.mem_erase.mpr ⟨hH, hHA⟩) : D ≤ H.direction) hvD
      simp only [map_add, map_smul, smul_eq_mul, hvker, mul_zero, add_zero]
      exact hx₀H
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hRb
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let t : ℝ := (max M 0 + ‖x₀‖ + 1) / ‖v‖
  have ht : 0 ≤ t := by positivity
  have hle := hM (x₀ + t • v) (hv_ray t ht)
  have hnorm : t * ‖v‖ - ‖x₀‖ ≤ ‖x₀ + t • v‖ := by
    have h1 := norm_add_le (x₀ + t • v) (-x₀)
    simp only [add_neg_cancel_comm, norm_smul, Real.norm_of_nonneg ht, norm_neg] at h1
    linarith
  have hmul : t * ‖v‖ = max M 0 + ‖x₀‖ + 1 := div_mul_cancel₀ _ hvnorm.ne'
  linarith [le_max_left M 0]

end NonEssentialProps

end NonEssentialErase

/-! ### 4. Essential deletion–restriction and Zaslavsky's bounded-region theorem -/

section DeletionRestrictionAndMain

universe u

private lemma card_restrictAlong_lt {U Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q] {A : Finset (AffineHyperplane ℝ U)}
    {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A) (e : ↥H₀ ≃ᵃ[ℝ] Q) :
    (restrictAlong A H₀ e).card < A.card := by
  classical
  rw [restrictAlong_def, card_mapAffine]
  let S := A.filter fun H ↦ H ≠ H₀ ∧ ((H₀ : Set U) ∩ (H : Set U)).Nonempty
  let φ : ↥S → AffineHyperplane ℝ ↥H₀ := fun x ↦
    restrictHyperplane (Finset.mem_filter.mp x.2).2.1 (Finset.mem_filter.mp x.2).2.2
  have hsub : restrictAffine A H₀ ⊆ S.attach.image φ := fun K' hK' ↦ by
    obtain ⟨H, hHA, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK'
    exact Finset.mem_image.mpr ⟨⟨H, Finset.mem_filter.mpr ⟨hHA, hne, hinter⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hlt : S.card < A.card := Finset.card_lt_card
    ⟨Finset.filter_subset _ A, fun h ↦ (Finset.mem_filter.mp (h hH₀)).2.1 rfl⟩
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_image_le.trans_lt (by rwa [Finset.card_attach]))

section EssentialInsertRecurrence

variable {U W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma split_gt_nonempty {A : Finset (AffineHyperplane ℝ U)}
    {R : Region A} {f : U →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ}
    (hinter : ((R : Set U) ∩ {x : U | f x = c}).Nonempty) :
    ((R : Set U) ∩ {x : U | c < f x}).Nonempty := by
  obtain ⟨x₀, hx₀R, hfx₀⟩ := hinter
  obtain ⟨w, hw⟩ : ∃ w : U, f w ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  let v : U := (f w)⁻¹ • w
  have hfv : f v = 1 := by simp [v, inv_mul_cancel₀ hw]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R.isOpen x₀ hx₀R
  let δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := by positivity
  have hmul : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
  refine ⟨x₀ + δ • v, hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [norm_nonneg v]), ?_⟩
  change c < f (x₀ + δ • v)
  have hx₀' : f x₀ = c := hfx₀
  simp [map_add, map_smul, hx₀', hfv, hδ]

omit [FiniteDimensional ℝ U] in
private lemma chamber_disjoint_sign_side {A : Finset (AffineHyperplane ℝ U)} {σ : ↥A → Bool}
    {f : U →ₗ[ℝ] ℝ} {c : ℝ} (hdisj : ¬ ((openSignChamber A σ) ∩ {x : U | f x = c}).Nonempty) :
    openSignChamber A σ ⊆ {x : U | c < f x} ∨ openSignChamber A σ ⊆ {x : U | f x < c} := by
  by_contra hnot
  push Not at hnot
  simp only [Set.not_subset, Set.mem_ofPred_eq, not_lt] at hnot
  obtain ⟨⟨y, hy, hy_le⟩, ⟨x, hx, hx_ge⟩⟩ := hnot
  have hy_lt : f y < c := lt_of_le_of_ne hy_le fun heq ↦ hdisj ⟨y, hy, heq⟩
  have hx_gt : c < f x := lt_of_le_of_ne hx_ge fun heq ↦ hdisj ⟨x, hx, heq.symm⟩
  let t : ℝ := (f x - c) / (f x - f y)
  have hden : 0 < f x - f y := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hmid : (1 - t) • x + t • y ∈ openSignChamber A σ :=
    (convex_openSignChamber A σ) hx hy (sub_nonneg.mpr ht1) ht0 (by ring)
  have hfmid : f ((1 - t) • x + t • y) = c := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hmul : t * (f x - f y) = f x - c := div_mul_cancel₀ _ hden.ne'
    linarith
  exact hdisj ⟨(1 - t) • x + t • y, hmid, hfmid⟩

omit [FiniteDimensional ℝ U] in
private lemma pointed_polyhedronRecCone_of_isEssentialAffine
    {A : Finset (AffineHyperplane ℝ U)} (hA : IsEssentialAffine A) (σ : ↥A → Bool) :
    let gA : ↥A → (U →ₗ[ℝ] ℝ) := fun j ↦ if σ j then j.1.toDualPair.1 else -j.1.toDualPair.1
    ∀ u ∈ polyhedronRecCone gA, ∀ v ∈ polyhedronRecCone gA, u + v = 0 → u = 0 := by
  intro gA u hu v hv huv
  have hneg : u ∈ (⨅ H ∈ A, H.direction) := by
    rw [mem_iInf_direction_iff]
    intro H hHA
    rw [direction_eq_ker_toDualPair' H, LinearMap.mem_ker]
    have hu0 : 0 ≤ gA ⟨H, hHA⟩ u := (mem_polyhedronRecCone_iff.mp hu) ⟨H, hHA⟩
    have hv0 : 0 ≤ gA ⟨H, hHA⟩ v := (mem_polyhedronRecCone_iff.mp hv) ⟨H, hHA⟩
    have hsum : gA ⟨H, hHA⟩ u + gA ⟨H, hHA⟩ v = 0 := by
      rw [← map_add, huv, map_zero]
    have hgu : gA ⟨H, hHA⟩ u = 0 := by linarith
    dsimp [gA] at hgu
    split_ifs at hgu
    · exact hgu
    · simpa using hgu
  rw [isEssentialAffine_iff.mp hA, Submodule.mem_bot] at hneg
  exact hneg

section BoundedSliceHelpers

private lemma slice_bounded_dichotomy {A : Finset (AffineHyperplane ℝ U)}
    {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∉ A) (hA : IsEssentialAffine A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) (σ : ↥A → Bool) (hne : (openSignChamber A σ).Nonempty)
    (hR : ((openSignChamber A σ) ∩ (H₀ : Set U)).Nonempty) :
    let f₀ := H₀.toDualPair.1
    let c₀ := H₀.toDualPair.2
    let R : Region A := ⟨openSignChamber A σ,
      (isRegion_iff_exists_openSignChamber A _).mpr ⟨σ, hne, rfl⟩⟩
    let Rpos := openSignChamber A σ ∩ {x : U | c₀ < f₀ x}
    let Rneg := openSignChamber A σ ∩ {x : U | f₀ x < c₀}
    let Q := splitRegionEquivRestrict hH₀ e ⟨R, hR⟩
    (Bornology.IsBounded (openSignChamber A σ) →
      Bornology.IsBounded Rpos ∧ Bornology.IsBounded Rneg ∧ Bornology.IsBounded (Q : Set W)) ∧
    (¬ Bornology.IsBounded (openSignChamber A σ) → Bornology.IsBounded (Q : Set W) →
      (Bornology.IsBounded Rpos ∧ ¬ Bornology.IsBounded Rneg) ∨
        (¬ Bornology.IsBounded Rpos ∧ Bornology.IsBounded Rneg)) ∧
    (¬ Bornology.IsBounded (openSignChamber A σ) → ¬ Bornology.IsBounded (Q : Set W) →
      ¬ Bornology.IsBounded Rpos ∧ ¬ Bornology.IsBounded Rneg) := by
  classical
  intro f₀ c₀ R Rpos Rneg Q
  let gA : ↥A → (U →ₗ[ℝ] ℝ) := fun j ↦ if σ j then j.1.toDualPair.1 else -j.1.toDualPair.1
  let dA : ↥A → ℝ := fun j ↦ if σ j then j.1.toDualPair.2 else -j.1.toDualPair.2
  have hR_eq : openSignChamber A σ = openPolyhedron gA dA := openSignChamber_def A σ
  let gPos : Option ↥A → (U →ₗ[ℝ] ℝ) := fun o ↦ o.casesOn f₀ gA
  let dPos : Option ↥A → ℝ := fun o ↦ o.casesOn c₀ dA
  let gNeg : Option ↥A → (U →ₗ[ℝ] ℝ) := fun o ↦ o.casesOn (-f₀) gA
  let dNeg : Option ↥A → ℝ := fun o ↦ o.casesOn (-c₀) dA
  have hPos_eq : Rpos = openPolyhedron gPos dPos := by
    ext x
    rw [Set.mem_inter_iff, hR_eq, mem_openPolyhedron_iff, mem_openPolyhedron_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxR, hxc⟩ o ↦ o.casesOn hxc hxR, fun h ↦ ⟨fun j ↦ h (some j), h none⟩⟩
  have hNeg_eq : Rneg = openPolyhedron gNeg dNeg := by
    ext x
    rw [Set.mem_inter_iff, hR_eq, mem_openPolyhedron_iff, mem_openPolyhedron_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxR, hxc⟩ o ↦ o.casesOn (neg_lt_neg hxc) hxR,
      fun h ↦ ⟨fun j ↦ h (some j), neg_lt_neg_iff.mp (h none)⟩⟩
  have hinter_eq : ((R : Set U) ∩ {x : U | f₀ x = c₀}).Nonempty := by
    obtain ⟨x, hxσ, hxH₀⟩ := hR
    have hx_eq : f₀ x = c₀ := by
      have hx' : x ∈ (H₀ : Set U) := hxH₀
      rwa [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hx'
    exact ⟨x, hxσ, hx_eq⟩
  have hne_pos : (openPolyhedron gPos dPos).Nonempty := hPos_eq ▸
    split_gt_nonempty H₀.toDualPair_fst_ne_zero hinter_eq
  have hne_neg : (openPolyhedron gNeg dNeg).Nonempty := by
    have hinter' : ((R : Set U) ∩ {x : U | (-f₀) x = -c₀}).Nonempty := by
      obtain ⟨x, hxR, hfx⟩ := hinter_eq
      exact ⟨x, hxR, by simp [hfx]⟩
    have hpos' := split_gt_nonempty (neg_ne_zero.mpr H₀.toDualPair_fst_ne_zero) hinter'
    rw [← hNeg_eq]
    obtain ⟨x, hxR, hxlt⟩ := hpos'
    refine ⟨x, hxR, ?_⟩
    simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_lt_neg_iff] at hxlt
    exact hxlt
  let g : W →ᵃ[ℝ] U := H₀.subtype.comp e.symm.toAffineMap
  have hg_apply : ∀ w : W, g w = g.linear w + g 0 := fun w ↦
    eq_add_of_sub_eq (by simpa [vsub_eq_sub] using (g.linear_apply_vsub w (0 : W)).symm)
  let gW : ↥A → (W →ₗ[ℝ] ℝ) := fun j ↦ (gA j).comp g.linear
  let dW : ↥A → ℝ := fun j ↦ dA j - gA j (g 0)
  have hQ_eq : (Q : Set W) = openPolyhedron gW dW := by
    ext w
    rw [coe_splitRegionEquivRestrict, Set.mem_image, mem_openPolyhedron_iff]
    refine ⟨fun ⟨x, hxR, hxw⟩ j ↦ ?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · subst hxw
      have hxj : dA j < gA j x.1 := by
        change (x : U) ∈ openSignChamber A σ at hxR
        rw [hR_eq, mem_openPolyhedron_iff] at hxR
        exact hxR j
      have hgx' := congrArg (gA j) ((hg_apply (e x)).symm.trans (by simp [g] : g (e x) = x.1))
      rw [map_add] at hgx'
      change dA j - gA j (g 0) < gA j (g.linear (e x))
      linarith
    · change (e.symm w : U) ∈ openSignChamber A σ
      rw [hR_eq, mem_openPolyhedron_iff]
      intro j
      have hwj : dA j - gA j (g 0) < gA j (g.linear w) := hw j
      change dA j < gA j (g w)
      rw [hg_apply, map_add]
      linarith
  have hR_bdd : Bornology.IsBounded (openSignChamber A σ) ↔
      ∀ v ∈ polyhedronRecCone gA, v = 0 := by
    rw [hR_eq, isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero gA dA (hR_eq ▸ hne)]
    exact ⟨fun h v hv ↦ Set.mem_singleton_iff.mp (h ▸ hv),
      fun h ↦ Set.Subset.antisymm (fun v hv ↦ Set.mem_singleton_iff.mpr (h v hv))
        (Set.singleton_subset_iff.mpr (zero_mem_polyhedronRecCone gA))⟩
  have hPos_bdd : Bornology.IsBounded Rpos ↔
      ∀ v ∈ polyhedronRecCone gA, 0 ≤ f₀ v → v = 0 := by
    rw [hPos_eq, isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero gPos dPos hne_pos]
    simp only [Set.eq_singleton_iff_unique_mem, mem_polyhedronRecCone_iff]
    refine ⟨fun ⟨_, hu⟩ v hv hfv ↦ ?_, fun h ↦ ⟨fun o ↦ ?_, fun v hv ↦ ?_⟩⟩
    · exact hu v fun o ↦ o.casesOn hfv hv
    · exact o.casesOn (by simp) fun j ↦ (mem_polyhedronRecCone_iff.mp
        (zero_mem_polyhedronRecCone gA)) j
    · exact h v (fun j ↦ hv (some j)) (hv none)
  have hNeg_bdd : Bornology.IsBounded Rneg ↔
      ∀ v ∈ polyhedronRecCone gA, f₀ v ≤ 0 → v = 0 := by
    rw [hNeg_eq, isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero gNeg dNeg hne_neg]
    simp only [Set.eq_singleton_iff_unique_mem, mem_polyhedronRecCone_iff]
    refine ⟨fun ⟨_, hu⟩ v hv hfv ↦ ?_, fun h ↦ ⟨fun o ↦ ?_, fun v hv ↦ ?_⟩⟩
    · exact hu v fun o ↦ o.casesOn (neg_nonneg.mpr hfv) hv
    · exact o.casesOn (by simp) fun j ↦ (mem_polyhedronRecCone_iff.mp
        (zero_mem_polyhedronRecCone gA)) j
    · exact h v (fun j ↦ hv (some j)) (neg_nonneg.mp (hv none))
  have hQ_bdd : Bornology.IsBounded (Q : Set W) ↔
      ∀ v ∈ polyhedronRecCone gA, f₀ v = 0 → v = 0 := by
    rw [hQ_eq, isBounded_openPolyhedron_iff_polyhedronRecCone_eq_zero gW dW (hQ_eq ▸ Q.nonempty)]
    simp only [Set.eq_singleton_iff_unique_mem, mem_polyhedronRecCone_iff]
    refine ⟨fun ⟨_, hu⟩ v hv hfv ↦ ?_, fun h ↦ ⟨fun _ ↦ by simp, fun w hw ↦ ?_⟩⟩
    · have hvH₀ : v ∈ H₀.direction :=
        (direction_eq_ker_toDualPair' H₀).symm ▸ LinearMap.mem_ker.mpr hfv
      let w : W := e.linear ⟨v, hvH₀⟩
      have hgw : g.linear w = v := by
        change H₀.direction.subtype (e.symm.linear (e.linear ⟨v, hvH₀⟩)) = v
        simp
      have hw0 := hu w fun j ↦ by
        dsimp [gW]; rw [hgw]; exact hv j
      rw [← hgw, hw0, map_zero]
    · have hgf0 : f₀ (g.linear w) = 0 := by
        rw [← LinearMap.mem_ker, ← direction_eq_ker_toDualPair']
        exact Submodule.coe_mem (e.symm.linear w)
      have hv0 := h (g.linear w) hw hgf0
      exact (g.linear_injective_iff.mpr fun _ _ heq ↦ e.symm.injective (Subtype.ext heq))
        (hv0.trans (map_zero g.linear).symm)
  refine ⟨fun hR_is ↦ ?_, fun hR_not hQ_is ↦ ?_, fun hR_not hQ_not ↦ ?_⟩
  · have hRb := hR_bdd.mp hR_is
    exact ⟨hPos_bdd.mpr fun v hv _ ↦ hRb v hv,
      hNeg_bdd.mpr fun v hv _ ↦ hRb v hv, hQ_bdd.mpr fun v hv _ ↦ hRb v hv⟩
  · have hRb : ¬ ∀ v ∈ polyhedronRecCone gA, v = 0 := fun h ↦ hR_not (hR_bdd.mpr h)
    push Not at hRb
    obtain ⟨v₀, hv₀C, hv₀ne⟩ := hRb
    have hQb := hQ_bdd.mp hQ_is
    have hptd := pointed_polyhedronRecCone_of_isEssentialAffine hA σ
    have hf₀v₀ : f₀ v₀ ≠ 0 := fun h0 ↦ hv₀ne (hQb v₀ hv₀C h0)
    have hno_opp : ∀ u ∈ polyhedronRecCone gA, ∀ v ∈ polyhedronRecCone gA,
        0 < f₀ u → f₀ v < 0 → False := fun u hu v hv hfu hfv ↦ by
      let w : U := (-f₀ v) • u + (f₀ u) • v
      have hwC : w ∈ polyhedronRecCone gA := add_mem_polyhedronRecCone
        (smul_mem_polyhedronRecCone (neg_pos.mpr hfv).le hu)
        (smul_mem_polyhedronRecCone hfu.le hv)
      have hfw : f₀ w = 0 := by
        dsimp [w]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hw0 : w = 0 := hQb w hwC hfw
      have hsm0 : (-f₀ v) • u = 0 := hptd ((-f₀ v) • u)
        (smul_mem_polyhedronRecCone (neg_pos.mpr hfv).le hu) ((f₀ u) • v)
        (smul_mem_polyhedronRecCone hfu.le hv) hw0
      have hu0 : u = 0 := (smul_eq_zero.mp hsm0).resolve_left (neg_pos.mpr hfv).ne'
      rw [hu0, map_zero] at hfu; exact lt_irrefl 0 hfu
    rcases lt_or_gt_of_ne hf₀v₀ with hv₀_neg | hv₀_pos
    · have hbPos : Bornology.IsBounded Rpos :=
        hPos_bdd.mpr fun u hu hfu ↦ by
          by_contra hune
          have hfu_pos : 0 < f₀ u := lt_of_le_of_ne hfu fun h0 ↦ hune (hQb u hu h0.symm)
          exact hno_opp u hu v₀ hv₀C hfu_pos hv₀_neg
      have hNeg_not : ¬ Bornology.IsBounded Rneg :=
        fun h ↦ hv₀ne (hNeg_bdd.mp h v₀ hv₀C hv₀_neg.le)
      exact Or.inl ⟨hbPos, hNeg_not⟩
    · have hbNeg : Bornology.IsBounded Rneg :=
        hNeg_bdd.mpr fun v hv hfv ↦ by
          by_contra hvne
          have hfv_neg : f₀ v < 0 := lt_of_le_of_ne hfv fun h0 ↦ hvne (hQb v hv h0)
          exact hno_opp v₀ hv₀C v hv hv₀_pos hfv_neg
      have hPos_not : ¬ Bornology.IsBounded Rpos :=
        fun h ↦ hv₀ne (hPos_bdd.mp h v₀ hv₀C hv₀_pos.le)
      exact Or.inr ⟨hPos_not, hbNeg⟩
  · have hQb : ¬ ∀ v ∈ polyhedronRecCone gA, f₀ v = 0 → v = 0 :=
      fun h ↦ hQ_not (hQ_bdd.mpr h)
    push Not at hQb
    obtain ⟨v₁, hv₁C, hfv₁, hv₁ne⟩ := hQb
    exact ⟨fun h ↦ hv₁ne (hPos_bdd.mp h v₁ hv₁C hfv₁.ge),
      fun h ↦ hv₁ne (hNeg_bdd.mp h v₁ hv₁C hfv₁.le)⟩

private lemma card_bounded_eq_natCard_signChamber (B : Finset (AffineHyperplane ℝ U)) :
    boundedRegionCount B =
      Nat.card {σ : ↥B → Bool //
        (openSignChamber B σ).Nonempty ∧ Bornology.IsBounded (openSignChamber B σ)} := by
  let T :=
    {σ : ↥B → Bool // (openSignChamber B σ).Nonempty ∧ Bornology.IsBounded (openSignChamber B σ)}
  let φ : T → {R : Region B // Bornology.IsBounded (R : Set U)} :=
    fun s ↦ ⟨⟨openSignChamber B s.1,
      (isRegion_iff_exists_openSignChamber B _).mpr ⟨s.1, s.2.1, rfl⟩⟩, s.2.2⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun s₁ s₂ heq ↦ Subtype.ext ?_, fun ⟨R, hRb⟩ ↦ ?_⟩
    · have hset : openSignChamber B s₁.1 = openSignChamber B s₂.1 :=
        congrArg (fun x ↦ (x.1 : Set U)) heq
      by_contra hne
      obtain ⟨x, hx⟩ := s₁.2.1
      exact Set.disjoint_left.mp (disjoint_openSignChamber hne) hx (hset ▸ hx)
    · obtain ⟨σ, hne, hRσ⟩ := (isRegion_iff_exists_openSignChamber B (R : Set U)).mp R.isRegion
      refine ⟨⟨σ, hRσ ▸ hne, hRσ ▸ hRb⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
      change openSignChamber B σ = (R : Set U)
      exact hRσ.symm
  rw [boundedRegionCount_eq_natCard_isBounded, Nat.card_congr (Equiv.ofBijective φ hbij).symm]

end BoundedSliceHelpers

/-- Adding a hyperplane `H₀ ∉ A` to an essential arrangement `A` increases `boundedRegionCount`
by `boundedRegionCount (restrictAlong A H₀ e)`. -/
theorem boundedRegionCount_insert_of_notMem [DecidableEq (AffineHyperplane ℝ U)]
    {A : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∉ A)
    (hA : IsEssentialAffine A) (e : ↥H₀ ≃ᵃ[ℝ] W) :
    boundedRegionCount (insert H₀ A) =
      boundedRegionCount A + boundedRegionCount (restrictAlong A H₀ e) := by
  classical
  let equivOpt : Option ↥A ≃ ↥(insert H₀ A) :=
    { toFun := fun o ↦ o.casesOn ⟨H₀, Finset.mem_insert_self H₀ A⟩
        fun j ↦ ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      invFun := fun k ↦ if hk : k.1 = H₀ then none
        else some ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some j =>
          have hne : j.1 ≠ H₀ := fun h ↦ hH₀ (h ▸ j.2)
          simp [hne]
      right_inv := fun k ↦ by
        by_cases hk : k.1 = H₀
        · dsimp only
          simp only [hk, ↓reduceDIte]
          exact Subtype.ext hk.symm
        · dsimp only
          simp only [hk, ↓reduceDIte] }
  have heq_none : ∀ k : ↥(insert H₀ A), k.1 = H₀ → equivOpt.symm k = none := fun k hk ↦ by
    change (if hk' : k.1 = H₀ then none else _) = none
    simp [hk]
  have heq_some : ∀ (k : ↥(insert H₀ A)) (hkA : k.1 ∈ A),
      equivOpt.symm k = some ⟨k.1, hkA⟩ := fun k hkA ↦ by
    have hk : k.1 ≠ H₀ := fun h ↦ hH₀ (h ▸ hkA)
    have hdef : equivOpt.symm k =
        if hk' : k.1 = H₀ then none
        else some ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk'⟩ := rfl
    rw [hdef]
    simp [hk]
  let signPair : Bool × (↥A → Bool) ≃ (↥(insert H₀ A) → Bool) :=
    { toFun := fun p k ↦ (equivOpt.symm k).casesOn p.1 p.2
      invFun := fun σ' ↦ (σ' ⟨H₀, Finset.mem_insert_self H₀ A⟩,
        fun j ↦ σ' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      left_inv := fun ⟨b, σ⟩ ↦ Prod.ext
        (by
          change Option.casesOn (equivOpt.symm (equivOpt none)) b σ = b
          rw [equivOpt.symm_apply_apply])
        (funext fun j ↦ by
          change Option.casesOn (equivOpt.symm (equivOpt (some j))) b σ = σ j
          rw [equivOpt.symm_apply_apply])
      right_inv := fun σ' ↦ funext fun k ↦ by
        rcases Finset.mem_insert.mp k.2 with hk0 | hkA
        · have hsymm : equivOpt.symm k = none := heq_none k hk0
          change Option.casesOn (equivOpt.symm k) _ _ = σ' k
          rw [hsymm]
          exact congrArg σ' (Subtype.ext hk0.symm)
        · have hsymm : equivOpt.symm k = some ⟨k.1, hkA⟩ := heq_some k hkA
          change Option.casesOn (equivOpt.symm k) _ _ = σ' k
          rw [hsymm] }
  have hsign_none : ∀ (b : Bool) (σ : ↥A → Bool) (k : ↥(insert H₀ A)),
      k.1 = H₀ → signPair (b, σ) k = b := fun b σ k hk ↦ by
    change Option.casesOn (equivOpt.symm k) b σ = b
    rw [heq_none k hk]
  have hsign_some : ∀ (b : Bool) (σ : ↥A → Bool) (k : ↥(insert H₀ A)) (hkA : k.1 ∈ A),
      signPair (b, σ) k = σ ⟨k.1, hkA⟩ := fun b σ k hkA ↦ by
    change Option.casesOn (equivOpt.symm k) b σ = σ ⟨k.1, hkA⟩
    rw [heq_some k hkA]
  have hchamber_true : ∀ σ : ↥A → Bool,
      openSignChamber (insert H₀ A) (signPair (true, σ)) =
        openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x} := fun σ ↦ by
    ext x
    rw [Set.mem_inter_iff, mem_openSignChamber_iff, mem_openSignChamber_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hxσ, hxH⟩ k ↦ ?_⟩
    · have hj := hx ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      have hkj := hsign_some true σ ⟨j.1, Finset.mem_insert_of_mem j.2⟩ j.2
      simp only [hkj] at hj
      exact hj
    · have h0 := hx ⟨H₀, Finset.mem_insert_self H₀ A⟩
      have hk0 := hsign_none true σ ⟨H₀, Finset.mem_insert_self H₀ A⟩ rfl
      simp only [hk0, ↓reduceIte] at h0
      exact h0
    · rcases Finset.mem_insert.mp k.2 with hk0 | hkA
      · have hkeq : k.1 = H₀ := hk0
        simp only [hsign_none true σ k hk0, ↓reduceIte, hkeq, hxH]
      · simp only [hsign_some true σ k hkA]
        exact hxσ ⟨k.1, hkA⟩
  have hchamber_false : ∀ σ : ↥A → Bool,
      openSignChamber (insert H₀ A) (signPair (false, σ)) =
        openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2} := fun σ ↦ by
    ext x
    rw [Set.mem_inter_iff, mem_openSignChamber_iff, mem_openSignChamber_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hxσ, hxH⟩ k ↦ ?_⟩
    · have hj := hx ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      have hkj := hsign_some false σ ⟨j.1, Finset.mem_insert_of_mem j.2⟩ j.2
      simp only [hkj] at hj
      exact hj
    · have h0 := hx ⟨H₀, Finset.mem_insert_self H₀ A⟩
      have hk0 := hsign_none false σ ⟨H₀, Finset.mem_insert_self H₀ A⟩ rfl
      simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h0
      exact h0
    · rcases Finset.mem_insert.mp k.2 with hk0 | hkA
      · have hkeq : k.1 = H₀ := hk0
        simp only [hsign_none false σ k hk0, Bool.false_eq_true, ↓reduceIte, hkeq, hxH]
      · simp only [hsign_some false σ k hkA]
        exact hxσ ⟨k.1, hkA⟩
  have hLHS : boundedRegionCount (insert H₀ A) = ∑ σ : ↥A → Bool,
      ((if (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty ∧
          Bornology.IsBounded
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x})
          then 1 else 0) +
       (if (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty ∧
          Bornology.IsBounded
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2})
          then 1 else 0)) := by
    rw [card_bounded_eq_natCard_signChamber (insert H₀ A), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_equiv signPair.symm
      (fun σ' : ↥(insert H₀ A) → Bool ↦
        if (openSignChamber (insert H₀ A) σ').Nonempty ∧
          Bornology.IsBounded (openSignChamber (insert H₀ A) σ') then 1 else 0)
      (fun p : Bool × (↥A → Bool) ↦
        if (openSignChamber (insert H₀ A) (signPair p)).Nonempty ∧
          Bornology.IsBounded (openSignChamber (insert H₀ A) (signPair p)) then 1 else 0)
      (fun σ' ↦ by simp)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hchamber_true σ, hchamber_false σ]
  let baseTerm (σ : ↥A → Bool) : ℕ :=
    if (openSignChamber A σ).Nonempty ∧ Bornology.IsBounded (openSignChamber A σ)
    then 1 else 0
  let resTerm (σ : ↥A → Bool) : ℕ :=
    if (openSignChamber A σ).Nonempty ∧ ((openSignChamber A σ) ∩ (H₀ : Set U)).Nonempty ∧
      Bornology.IsBounded (e '' ((Subtype.val : ↥H₀ → U) ⁻¹' openSignChamber A σ))
    then 1 else 0
  have hpoint : ∀ σ : ↥A → Bool,
      ((if (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty ∧
          Bornology.IsBounded
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x})
          then 1 else 0) +
       (if (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty ∧
          Bornology.IsBounded
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2})
          then 1 else 0)) = baseTerm σ + resTerm σ := fun σ ↦ by
    by_cases hne : (openSignChamber A σ).Nonempty
    · by_cases hR : ((openSignChamber A σ) ∩ (H₀ : Set U)).Nonempty
      · let R : Region A :=
          ⟨openSignChamber A σ, (isRegion_iff_exists_openSignChamber A _).mpr ⟨σ, hne, rfl⟩⟩
        have hinter_eq :
            ((R : Set U) ∩ {x : U | H₀.toDualPair.1 x = H₀.toDualPair.2}).Nonempty := by
          obtain ⟨x, hxσ, hxH₀⟩ := hR
          have hx' : x ∈ (H₀ : Set U) := hxH₀
          rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hx'
          exact ⟨x, hxσ, hx'⟩
        have hne_pos :
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty :=
          split_gt_nonempty H₀.toDualPair_fst_ne_zero hinter_eq
        have hne_neg :
            (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty := by
          have hinter' :
              ((R : Set U) ∩ {x : U | (-H₀.toDualPair.1) x = -H₀.toDualPair.2}).Nonempty := by
            obtain ⟨x, hxR, hfx⟩ := hinter_eq
            exact ⟨x, hxR, by simp [hfx]⟩
          obtain ⟨x, hxR, hxlt⟩ :=
            split_gt_nonempty (neg_ne_zero.mpr H₀.toDualPair_fst_ne_zero) hinter'
          refine ⟨x, hxR, ?_⟩
          simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_lt_neg_iff] at hxlt
          exact hxlt
        obtain ⟨h_bdd, h_not_Q, h_not_not⟩ := slice_bounded_dichotomy hH₀ hA e σ hne hR
        have hQ_eq : e '' ((Subtype.val : ↥H₀ → U) ⁻¹' openSignChamber A σ) =
            ((splitRegionEquivRestrict hH₀ e ⟨R, hR⟩ : Region _) : Set W) :=
          (coe_splitRegionEquivRestrict hH₀ e ⟨R, hR⟩).symm
        simp only [baseTerm, resTerm, hne, hR, hne_pos, hne_neg, true_and, hQ_eq]
        dsimp only [R]
        by_cases hRb : Bornology.IsBounded (openSignChamber A σ)
        · obtain ⟨hbPos, hbNeg, hbQ⟩ := h_bdd hRb
          simp only [hbPos, hbNeg, hRb, hbQ, ↓reduceIte]
        · by_cases hQb : Bornology.IsBounded
              ((splitRegionEquivRestrict hH₀ e ⟨⟨openSignChamber A σ,
                (isRegion_iff_exists_openSignChamber A _).mpr ⟨σ, hne, rfl⟩⟩, hR⟩ :
                Region _) : Set W)
          · rcases h_not_Q hRb hQb with ⟨hbPos, hNeg_not⟩ | ⟨hPos_not, hbNeg⟩
            · simp only [hbPos, hNeg_not, hRb, hQb, ↓reduceIte]
            · simp only [hPos_not, hbNeg, hRb, hQb, ↓reduceIte]
          · obtain ⟨hPos_not, hNeg_not⟩ := h_not_not hRb hQb
            simp only [hPos_not, hNeg_not, hRb, hQb, ↓reduceIte]
      · have hdisj :
            ¬ ((openSignChamber A σ) ∩
              {x : U | H₀.toDualPair.1 x = H₀.toDualPair.2}).Nonempty := by
          rintro ⟨x, hxσ, hfx⟩
          have hxH₀ : x ∈ (H₀ : Set U) := by
            rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff]
            exact hfx
          exact hR ⟨x, hxσ, hxH₀⟩
        rcases chamber_disjoint_sign_side hdisj with hsub_gt | hsub_lt
        · have hinter_gt :
              openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x} =
                openSignChamber A σ := Set.inter_eq_left.mpr hsub_gt
          have hne_lt :
              ¬ (openSignChamber A σ ∩
                {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty :=
            fun ⟨x, hx1, hx2⟩ ↦ lt_asymm
              (show H₀.toDualPair.2 < H₀.toDualPair.1 x from hsub_gt hx1)
              (show H₀.toDualPair.1 x < H₀.toDualPair.2 from hx2)
          simp [baseTerm, resTerm, hne, hR, hinter_gt, hne_lt]
        · have hinter_lt :
              openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2} =
                openSignChamber A σ := Set.inter_eq_left.mpr hsub_lt
          have hne_gt :
              ¬ (openSignChamber A σ ∩
                {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty :=
            fun ⟨x, hx1, hx2⟩ ↦ lt_asymm
              (show H₀.toDualPair.2 < H₀.toDualPair.1 x from hx2)
              (show H₀.toDualPair.1 x < H₀.toDualPair.2 from hsub_lt hx1)
          simp [baseTerm, resTerm, hne, hR, hinter_lt, hne_gt]
    · have hne1 :
          ¬ (openSignChamber A σ ∩ {x : U | H₀.toDualPair.2 < H₀.toDualPair.1 x}).Nonempty :=
        fun ⟨x, hx⟩ ↦ hne ⟨x, hx.1⟩
      have hne2 :
          ¬ (openSignChamber A σ ∩ {x : U | H₀.toDualPair.1 x < H₀.toDualPair.2}).Nonempty :=
        fun ⟨x, hx⟩ ↦ hne ⟨x, hx.1⟩
      simp [baseTerm, resTerm, hne, hne1, hne2]
  have hsum_base : (∑ σ : ↥A → Bool, baseTerm σ) = boundedRegionCount A := by
    rw [card_bounded_eq_natCard_signChamber A, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
  have hsum_res : (∑ σ : ↥A → Bool, resTerm σ) = boundedRegionCount (restrictAlong A H₀ e) := by
    let T_res :=
      {σ : ↥A → Bool // (openSignChamber A σ).Nonempty ∧
        ((openSignChamber A σ) ∩ (H₀ : Set U)).Nonempty ∧
        Bornology.IsBounded (e '' ((Subtype.val : ↥H₀ → U) ⁻¹' openSignChamber A σ))}
    let eT : T_res ≃ {Q : Region (restrictAlong A H₀ e) // Bornology.IsBounded (Q : Set W)} :=
      { toFun := fun s ↦
          let R : Region A := ⟨openSignChamber A s.1,
            (isRegion_iff_exists_openSignChamber A _).mpr ⟨s.1, s.2.1, rfl⟩⟩
          ⟨splitRegionEquivRestrict hH₀ e ⟨R, s.2.2.1⟩, by
            rw [coe_splitRegionEquivRestrict]
            exact s.2.2.2⟩
        invFun := fun q ↦
          let r := (splitRegionEquivRestrict hH₀ e).symm q.1
          have hex := (isRegion_iff_exists_openSignChamber A (r.1 : Set U)).mp r.1.isRegion
          let σ := Classical.choose hex
          have hspec := Classical.choose_spec hex
          ⟨σ, hspec.2 ▸ hspec.1, hspec.2 ▸ r.2, by
            rw [← hspec.2, ← coe_splitRegionEquivRestrict hH₀ e r,
              (splitRegionEquivRestrict hH₀ e).apply_symm_apply q.1]
            exact q.2⟩
        left_inv := fun s ↦ Subtype.ext <| by
          let R : Region A := ⟨openSignChamber A s.1,
            (isRegion_iff_exists_openSignChamber A _).mpr ⟨s.1, s.2.1, rfl⟩⟩
          let r' := (splitRegionEquivRestrict hH₀ e).symm
            (splitRegionEquivRestrict hH₀ e ⟨R, s.2.2.1⟩)
          have hex := (isRegion_iff_exists_openSignChamber A (r'.1 : Set U)).mp r'.1.isRegion
          have hspec := Classical.choose_spec hex
          have hr'_set : (r'.1 : Set U) = openSignChamber A s.1 :=
            (congrArg (fun x : {R : Region A // ((R : Set U) ∩ (H₀ : Set U)).Nonempty} ↦
              (x.1 : Set U)) ((splitRegionEquivRestrict hH₀ e).symm_apply_apply
                ⟨R, s.2.2.1⟩)).trans (Region.coe_mk _ _)
          have heq : openSignChamber A (Classical.choose hex) = openSignChamber A s.1 :=
            hspec.2.symm.trans hr'_set
          by_contra hne
          obtain ⟨x, hx⟩ := s.2.1
          exact Set.disjoint_left.mp (disjoint_openSignChamber hne) (heq ▸ hx) hx
        right_inv := fun q ↦ Subtype.ext <| by
          let r := (splitRegionEquivRestrict hH₀ e).symm q.1
          have hex := (isRegion_iff_exists_openSignChamber A (r.1 : Set U)).mp r.1.isRegion
          have hspec := Classical.choose_spec hex
          let R' : Region A := ⟨openSignChamber A (Classical.choose hex),
            (isRegion_iff_exists_openSignChamber A _).mpr
              ⟨Classical.choose hex, hspec.2 ▸ hspec.1, rfl⟩⟩
          have hR'_eq : (R' : Set U) = openSignChamber A (Classical.choose hex) :=
            Region.coe_mk _ _
          have hr_sub : (⟨R', by rw [hR'_eq, ← hspec.2]; exact r.2⟩ :
              {R : Region A // ((R : Set U) ∩ (H₀ : Set U)).Nonempty}) = r :=
            Subtype.ext (SetLike.coe_injective (hR'_eq.trans hspec.2.symm))
          dsimp only
          rw [hr_sub]
          exact (splitRegionEquivRestrict hH₀ e).apply_symm_apply q.1 }
    rw [boundedRegionCount_eq_natCard_isBounded, Nat.card_congr eT.symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
  rw [hLHS]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, hsum_base, hsum_res]

/-- Essential deletion–restriction recurrence for `boundedRegionCount` along `H₀ ∈ A` when
`A.erase H₀` remains essential. -/
theorem boundedRegionCount_eq_add_restrictAlong [DecidableEq (AffineHyperplane ℝ U)]
    {A : Finset (AffineHyperplane ℝ U)} {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A)
    (hErase : IsEssentialAffine (A.erase H₀)) (e : ↥H₀ ≃ᵃ[ℝ] W) :
    boundedRegionCount A =
      boundedRegionCount (A.erase H₀) + boundedRegionCount (restrictAlong A H₀ e) := by
  have h := boundedRegionCount_insert_of_notMem (Finset.notMem_erase H₀ A) hErase e
  rwa [Finset.insert_erase hH₀, ← restrictAlong_insert_self (A.erase H₀) H₀ e,
    Finset.insert_erase hH₀] at h

end EssentialInsertRecurrence

/-- **Zaslavsky's Bounded-Region Formula** (in terms of `boundedRegionCount`): for any essential
finite real affine hyperplane arrangement `A` on a finite-dimensional real normed space `U`,
`(boundedRegionCount A : ℤ) = (-1) ^ (finrank ℝ U) * (charPolySet A).eval 1`. -/
theorem boundedRegionCount_cast_eq_neg_one_pow_mul_eval_one
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (A : Finset (AffineHyperplane ℝ U)) (hA : IsEssentialAffine A) :
    (boundedRegionCount A : ℤ) = (-1 : ℤ) ^ (finrank ℝ U) * (charPolySet A).eval 1 := by
  suffices ∀ (n : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] (B : Finset (AffineHyperplane ℝ V)),
      B.card = n → IsEssentialAffine B →
        (boundedRegionCount B : ℤ) = (-1 : ℤ) ^ (finrank ℝ V) * (charPolySet B).eval 1 from
    this A.card A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn hB
    classical
    rcases B.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
    · have hdim : finrank ℝ V = 0 := finrank_eq_zero_of_isEssentialAffine_empty hB
      rw [boundedRegionCount_empty, charPolySet_empty, hdim]
      simp
    · by_cases hErase : IsEssentialAffine (B.erase H₀)
      · obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
        let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥H₀)).symm
        have hRes : IsEssentialAffine (restrictAlong B H₀ e) :=
          isEssentialAffine_restrictAlong H₀ e hB
        have ih_del := ih _ (hn ▸ Finset.card_erase_lt_of_mem hH₀) (B.erase H₀) rfl hErase
        have ih_res := ih _ (hn ▸ card_restrictAlong_lt hH₀ e) (restrictAlong B H₀ e) rfl hRes
        rw [boundedRegionCount_eq_add_restrictAlong hH₀ hErase e, Nat.cast_add, ih_del, ih_res,
          charPolySet_eq_sub_restrictAlong hH₀ e, Polynomial.eval_sub,
          H₀.finrank_direction_add_one.symm, pow_succ]
        ring
      · rw [boundedRegionCount_eq_zero_of_not_isEssentialAffine_erase hH₀ hB hErase,
          eval_one_charPolySet_eq_zero_of_not_isEssentialAffine_erase hH₀ hB hErase]
        simp

/-- **Zaslavsky's Bounded-Region Formula** (in terms of `regionLevelCount A 0`): for any essential
finite real affine hyperplane arrangement `A` on a finite-dimensional real normed space `U`,
`(regionLevelCount A 0 : ℤ) = (-1) ^ (finrank ℝ U) * (charPolySet A).eval 1`. -/
theorem regionLevelCount_zero_cast_eq_neg_one_pow_mul_eval_one
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (A : Finset (AffineHyperplane ℝ U)) (hA : IsEssentialAffine A) :
    (regionLevelCount A 0 : ℤ) = (-1 : ℤ) ^ (finrank ℝ U) * (charPolySet A).eval 1 := by
  rw [← boundedRegionCount_eq_regionLevelCount_zero]
  exact boundedRegionCount_cast_eq_neg_one_pow_mul_eval_one A hA

end DeletionRestrictionAndMain

/-! ### 5. Hypothesis-sharpness and non-vacuity benchmarks in `ℝ¹` -/

section EuclideanLineBenchmarks

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private abbrev LineArr : Type := Finset (AffineHyperplane ℝ E1)

private def euclidLineCoord : E1 →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma euclidLineCoord_apply (x : E1) : euclidLineCoord x = x 0 := rfl

private lemma euclidLineCoord_ne_zero : euclidLineCoord ≠ 0 := fun h ↦ by
  have h1 := LinearMap.congr_fun h (!₂[1] : E1)
  simp at h1

/-- Sharpness witness in `ℝ¹`: the empty arrangement on `EuclideanSpace ℝ (Fin 1)` is not
essential. -/
theorem not_isEssentialAffine_empty_fin_one :
    ¬ IsEssentialAffine (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)))) := by
  intro h
  have hz := finrank_eq_zero_of_isEssentialAffine_empty h
  rw [finrank_euclideanSpace_fin] at hz
  omega

/-- Sharpness counterexample in `ℝ¹`: without essentiality, Zaslavsky's bounded-region formula
fails for the empty arrangement on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_boundedRegionCount_eq_eval_one_of_empty_fin_one :
    (boundedRegionCount (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)))) : ℤ) ≠
      (-1 : ℤ) ^ (finrank ℝ (EuclideanSpace ℝ (Fin 1))) *
        (charPolySet (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1))))).eval 1 := by
  rw [boundedRegionCount_empty, charPolySet_empty, finrank_euclideanSpace_fin]
  norm_num

/-- Point hyperplane `{x : ℝ¹ | x 0 = 0}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclidPointZero : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)) :=
  AffineHyperplane.mkOfDual euclidLineCoord_ne_zero 0

/-- Point hyperplane `{x : ℝ¹ | x 0 = 1}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclidPointOne : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)) :=
  AffineHyperplane.mkOfDual euclidLineCoord_ne_zero 1

/-- Essential two-point arrangement `{x₀ = 0, x₀ = 1}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclidIntervalArr : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1))) := by
  classical exact insert euclidPointOne {euclidPointZero}

/-- `euclidIntervalArr` is essential in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isEssentialAffine_euclidIntervalArr : IsEssentialAffine euclidIntervalArr := by
  classical
  rw [isEssentialAffine_iff, eq_bot_iff]
  intro v hv
  have hmem : euclidPointZero ∈ euclidIntervalArr := by
    rw [euclidIntervalArr]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hv0 : v ∈ euclidPointZero.direction :=
    mem_iInf_direction_iff.mp hv euclidPointZero hmem
  rw [euclidPointZero, AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker,
    euclidLineCoord_apply] at hv0
  rw [Submodule.mem_bot]
  ext i
  fin_cases i
  exact hv0

/-- The characteristic polynomial of `{x₀ = 0, x₀ = 1}` in `ℝ¹` is `X - 2`. -/
theorem charPolySet_euclidIntervalArr :
    charPolySet euclidIntervalArr = Polynomial.X - 2 := by
  classical
  have hne : euclidPointOne ≠ euclidPointZero := fun h ↦ by
    have h0 : (0 : E1) ∈ euclidPointZero := by simp [euclidPointZero]
    rw [← h] at h0
    simp [euclidPointOne] at h0
  have hnot : euclidPointOne ∉ ({euclidPointZero} : LineArr) :=
    Finset.notMem_singleton.mpr hne
  rw [euclidIntervalArr]
  have hsub := charPolySet_eq_sub (A := insert euclidPointOne ({euclidPointZero} : LineArr))
    (Finset.mem_insert_self _ _)
  have hrest : restrictAffine (insert euclidPointOne ({euclidPointZero} : LineArr))
      euclidPointOne = ∅ := by
    ext K'
    simp only [mem_restrictAffine_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_exists]
    rintro H ⟨rfl | rfl, hne', ⟨x, hx1, hx0⟩, _⟩
    · exact hne' rfl
    · simp only [SetLike.mem_coe, euclidPointOne, euclidPointZero,
        AffineHyperplane.mem_mkOfDual_iff, euclidLineCoord_apply] at hx1 hx0
      linarith
  have hdim : finrank ℝ ↥euclidPointOne.direction = 0 := by
    have := euclidPointOne.finrank_direction_add_one
    rw [finrank_euclideanSpace_fin] at this
    omega
  rw [Finset.erase_insert hnot, hrest, charPolySet_singleton, charPolySet_empty,
    finrank_euclideanSpace_fin, hdim] at hsub
  rw [hsub]
  ring

/-- Positive benchmark witness: `{x₀ = 0, x₀ = 1}` in `EuclideanSpace ℝ (Fin 1)` has `1` bounded
region (the open unit interval `(0, 1)`). -/
theorem boundedRegionCount_euclidIntervalArr :
    boundedRegionCount euclidIntervalArr = 1 := by
  have h := boundedRegionCount_cast_eq_neg_one_pow_mul_eval_one
    euclidIntervalArr isEssentialAffine_euclidIntervalArr
  rw [charPolySet_euclidIntervalArr, finrank_euclideanSpace_fin] at h
  norm_num at h
  exact_mod_cast h

end EuclideanLineBenchmarks

end HyperplaneArrangement
