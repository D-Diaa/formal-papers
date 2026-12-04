module

public import PaperLib.Analysis.OperatorTheory.EquivariantOperator.Operators
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Permutants, Generalized Permutants, and Averaging Operators

Conjugation-invariant finite sets of permutations (*permutants*), twisted-conjugation-invariant
finite sets of maps (*generalized permutants*), their orbit and equivalence-class characterizations,
and the associated averaging group equivariant non-expansive operators (GENEOs).

## Main declarations

- Ordinary permutants (`IsPermutant`, `permutantAvgOp`):
  `IsPermutant`, `isPermutant_def`, `IsPermutant.conj_mem`, `IsPermutant.image_conj_eq`,
  `IsPermutant.conjOrbit_finite`, `isPermutant_iff_biUnion_orbit`,
  `isPermutant_iff_exists_finset_biUnion_orbit`, `isPermutant_empty`,
  `isPermutant_singleton_one`, `isPermutant_singleton_iff`,
  `isPermutant_of_subset_centralizer`, `IsPermutant.union`, `IsPermutant.inter`,
  `IsPermutant.sdiff`, `IsPermutant.inv`, `permutantAvgOp`, `permutantAvgOp_apply`,
  `permutantAvgOp_eval`, `permutantAvgOp_const_one`, `permutantAvgOp_isGEO`,
  `norm_permutantAvgOp_le`, `permutantAvgOp_isGENEO`, `permutantAvgOp_mapsTo_of_convex`,
  `permutantAvgOp_restrict_isGENEO`.
- Generalized permutants (`twistConj`, `GenPermutantRel`, `IsGenPermutant`, `genPermutantAvgOp`):
  `twistConj`, `twistConj_one`, `twistConj_mul`, `twistConj_T_inv_apply`, `twistConj_comp_T`,
  `twistConjEquiv`, `twistConj_bijOn_iff_image_subset`,
  `twistConj_image_subset_iff_forall_rel_mem`, `twistConj_image_subset_iff_biUnion_orbit`,
  `GenPermutantRel`, `genPermutantRel_def`, `genPermutantRel_equivalence`,
  `IsGenPermutant`, `isGenPermutant_def`, `IsGenPermutant.twistConj_mem`,
  `IsGenPermutant.image_twistConj_eq`, `isGenPermutant_empty`,
  `IsGenPermutant.union`, `IsGenPermutant.inter`, `IsGenPermutant.sdiff`,
  `isGenPermutant_iff_forall_rel_mem`, `isGenPermutant_iff_biUnion_orbit`,
  `genPermutantAvgOp`, `genPermutantAvgOp_apply`, `genPermutantAvgOp_eval`,
  `genPermutantAvgOp_isGEO`, `norm_genPermutantAvgOp_le`, `genPermutantAvgOp_isGENEO`,
  `genPermutantAvgOp_restrict_isGENEO`.
- Sharpness examples:
  `fin3Swap01_not_isPermutant`, `fin3Swap01_not_isGEO`, `isGEO_permutantAvgOp_singleton_iff`,
  `fin4Cycle4PermSet`, `fin4Cycle4_not_isPermutant`, `fin4Cycle4_avgOp_eq_const`,
  `fin4Cycle4_avgOp_isGENEO`, `infinite_twistConj_orbit_not_finite`.
-/

public section

namespace PaperLib.EquivariantOperator

/-! ### Ordinary Permutants and Permutant-Averaging Operators -/

section Permutants

/-- A finite set `H : Finset (Equiv.Perm X)` is a *permutant* for a subgroup
`G ≤ Equiv.Perm X` if `g * h * g⁻¹ ∈ H` for every `g : G` and `h ∈ H`. -/
@[expose]
def IsPermutant {X : Type*} (G : Subgroup (Equiv.Perm X)) (H : Finset (Equiv.Perm X)) : Prop :=
  ∀ (g : G) (h : Equiv.Perm X), h ∈ H → g.1 * h * g.1⁻¹ ∈ H

theorem isPermutant_def {X : Type*} (G : Subgroup (Equiv.Perm X)) (H : Finset (Equiv.Perm X)) :
    IsPermutant G H = ∀ (g : G) (h : Equiv.Perm X), h ∈ H → g.1 * h * g.1⁻¹ ∈ H :=
  rfl

theorem IsPermutant.conj_mem {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} (hH : IsPermutant G H) (g : G) {h : Equiv.Perm X}
    (hh : h ∈ H) :
    g.1 * h * g.1⁻¹ ∈ H :=
  hH g h hh

/-- Conjugation by any `g : G` maps a `G`-permutant `H` onto `H`. -/
theorem IsPermutant.image_conj_eq {X : Type*} [DecidableEq (Equiv.Perm X)]
    {G : Subgroup (Equiv.Perm X)} {H : Finset (Equiv.Perm X)} (hH : IsPermutant G H) (g : G) :
    H.image (fun h ↦ g.1 * h * g.1⁻¹) = H := by
  ext f
  simp only [Finset.mem_image]
  refine ⟨?_, fun hf ↦ ⟨g⁻¹.1 * f * g⁻¹.1⁻¹, hH g⁻¹ f hf, ?_⟩⟩
  · rintro ⟨h, hh, rfl⟩
    exact hH g h hh
  · simp [mul_assoc]

/-- Every `G`-conjugacy orbit of an element of a `G`-permutant `H` is contained in `H`, and hence
is finite. -/
theorem IsPermutant.conjOrbit_finite {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} (hH : IsPermutant G H) {h : Equiv.Perm X} (hh : h ∈ H) :
    (Set.range fun g : G ↦ g.1 * h * g.1⁻¹).Finite :=
  H.finite_toSet.subset (by rintro _ ⟨g, rfl⟩; exact hH g h hh)

/-- A finite set `H : Finset (Equiv.Perm X)` is a `G`-permutant if and only if
`(H : Set (Equiv.Perm X))` equals the union of the `G`-conjugacy orbits of its elements. -/
theorem isPermutant_iff_biUnion_orbit {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} :
    IsPermutant G H ↔
      (H : Set (Equiv.Perm X)) = ⋃ h ∈ H, Set.range fun g : G ↦ g.1 * h * g.1⁻¹ := by
  refine ⟨fun hH ↦ ?_, fun heq g h₁ hh₁ ↦ ?_⟩
  · ext f
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_range, exists_prop]
    refine ⟨fun hf ↦ ⟨f, hf, 1, by simp⟩, ?_⟩
    rintro ⟨h, hh, g, rfl⟩
    exact hH g h hh
  · have hmem : g.1 * h₁ * g.1⁻¹ ∈ (H : Set (Equiv.Perm X)) := by
      rw [heq]
      have h1 : h₁ ∈ (H : Set (Equiv.Perm X)) := Finset.mem_coe.mpr hh₁
      rw [heq] at h1
      rcases Set.mem_iUnion₂.mp h1 with ⟨h₀, hh₀, g₀, hg₀⟩
      exact Set.mem_iUnion₂.mpr
        ⟨h₀, hh₀, g * g₀, by rw [← hg₀]; simp [Subgroup.coe_mul, mul_assoc]⟩
    exact Finset.mem_coe.mp hmem

/-- A finite set `H : Finset (Equiv.Perm X)` is a `G`-permutant if and only if `H` is a finite
union of finite `G`-conjugacy orbits. -/
theorem isPermutant_iff_exists_finset_biUnion_orbit {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} :
    IsPermutant G H ↔
      ∃ S : Finset (Equiv.Perm X),
        (∀ h ∈ S, (Set.range fun g : G ↦ g.1 * h * g.1⁻¹).Finite) ∧
          (H : Set (Equiv.Perm X)) = ⋃ h ∈ S, Set.range fun g : G ↦ g.1 * h * g.1⁻¹ := by
  refine ⟨fun hH ↦ ⟨H, fun _ hh ↦ hH.conjOrbit_finite hh, isPermutant_iff_biUnion_orbit.mp hH⟩,
    ?_⟩
  rintro ⟨S, _, heq⟩ g h hh
  have h1 : h ∈ (H : Set (Equiv.Perm X)) := Finset.mem_coe.mpr hh
  rw [heq] at h1
  rcases Set.mem_iUnion₂.mp h1 with ⟨h₀, hh₀, g₀, hg₀⟩
  have h2 : g.1 * h * g.1⁻¹ ∈ (H : Set (Equiv.Perm X)) := by
    rw [heq]
    exact Set.mem_iUnion₂.mpr
      ⟨h₀, hh₀, g * g₀, by rw [← hg₀]; simp [Subgroup.coe_mul, mul_assoc]⟩
  exact Finset.mem_coe.mp h2

@[simp]
theorem isPermutant_empty {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsPermutant G ∅ := by
  intro _ _ hh
  exact absurd hh (Finset.notMem_empty _)

@[simp]
theorem isPermutant_singleton_one {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsPermutant G {1} := by
  intro g h hh
  rw [Finset.mem_singleton] at hh ⊢
  subst hh
  simp

/-- Every finite subset of the centralizer of `G` in `Equiv.Perm X` is a permutant for `G`. -/
theorem isPermutant_of_subset_centralizer {X : Type*} (G : Subgroup (Equiv.Perm X))
    {H : Finset (Equiv.Perm X)}
    (hZ : ∀ h ∈ H, ∀ g : G, g.1 * h = h * g.1) :
    IsPermutant G H := by
  intro g h hh
  have hcomm : g.1 * h * g.1⁻¹ = h := by
    rw [hZ h hh g, mul_assoc, mul_inv_cancel, mul_one]
  simpa [hcomm] using hh

theorem IsPermutant.union {X : Type*} [DecidableEq (Equiv.Perm X)]
    {G : Subgroup (Equiv.Perm X)} {H₁ H₂ : Finset (Equiv.Perm X)}
    (h₁ : IsPermutant G H₁) (h₂ : IsPermutant G H₂) :
    IsPermutant G (H₁ ∪ H₂) := by
  intro g h hh
  rcases Finset.mem_union.mp hh with hh₁ | hh₂
  · exact Finset.mem_union_left _ (h₁ g h hh₁)
  · exact Finset.mem_union_right _ (h₂ g h hh₂)

theorem IsPermutant.inter {X : Type*} [DecidableEq (Equiv.Perm X)]
    {G : Subgroup (Equiv.Perm X)} {H₁ H₂ : Finset (Equiv.Perm X)}
    (h₁ : IsPermutant G H₁) (h₂ : IsPermutant G H₂) :
    IsPermutant G (H₁ ∩ H₂) := by
  intro g h hh
  rcases Finset.mem_inter.mp hh with ⟨hh₁, hh₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ g h hh₁, h₂ g h hh₂⟩

theorem IsPermutant.sdiff {X : Type*} [DecidableEq (Equiv.Perm X)]
    {G : Subgroup (Equiv.Perm X)} {H₁ H₂ : Finset (Equiv.Perm X)}
    (h₁ : IsPermutant G H₁) (h₂ : IsPermutant G H₂) :
    IsPermutant G (H₁ \ H₂) := by
  intro g h hh
  rcases Finset.mem_sdiff.mp hh with ⟨hh₁, hh₂⟩
  refine Finset.mem_sdiff.mpr ⟨h₁ g h hh₁, fun hmem ↦ hh₂ ?_⟩
  have hback := h₂ g⁻¹ (g.1 * h * g.1⁻¹) hmem
  simpa [mul_assoc] using hback

theorem IsPermutant.inv {X : Type*} [DecidableEq (Equiv.Perm X)]
    {G : Subgroup (Equiv.Perm X)} {H : Finset (Equiv.Perm X)}
    (hH : IsPermutant G H) :
    IsPermutant G (H.image Inv.inv) := by
  intro g f hf
  rcases Finset.mem_image.mp hf with ⟨h, hh, rfl⟩
  refine Finset.mem_image.mpr ⟨g.1 * h * g.1⁻¹, hH g h hh, ?_⟩
  simp [mul_assoc]

/-- The linear permutant-averaging operator `F_H(φ) = (1 / |H|) ∑ h ∈ H, φ ∘ h`. -/
@[expose] noncomputable def permutantAvgOp {X : Type*} (H : Finset (Equiv.Perm X)) :
    BoundedFunction X →ₗ[ℝ] BoundedFunction X where
  toFun φ := ((H.card : ℝ)⁻¹) • ∑ h ∈ H, BoundedFunction.precomp h φ
  map_add' φ ψ := by
    simp only [BoundedFunction.precomp_add, Finset.sum_add_distrib, smul_add]
  map_smul' c φ := by
    simp only [BoundedFunction.precomp_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c]

@[simp]
theorem permutantAvgOp_apply {X : Type*} (H : Finset (Equiv.Perm X)) (φ : BoundedFunction X) :
    permutantAvgOp H φ = ((H.card : ℝ)⁻¹) • ∑ h ∈ H, BoundedFunction.precomp h φ :=
  rfl

/-- Pointwise evaluation of `permutantAvgOp H φ` at `x : X`. -/
theorem permutantAvgOp_eval {X : Type*} (H : Finset (Equiv.Perm X))
    (φ : BoundedFunction X) (x : X) :
    permutantAvgOp H φ x = ((H.card : ℝ)⁻¹) * ∑ h ∈ H, φ (h x) := by
  simp only [permutantAvgOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum,
    Finset.sum_apply, BoundedFunction.precomp_apply]

/-- For a nonempty `H`, `permutantAvgOp H` sends the constant `1` observable to `1`. -/
theorem permutantAvgOp_const_one {X : Type*} {H : Finset (Equiv.Perm X)} (hH : H.Nonempty) :
    permutantAvgOp H (BoundedFunction.const 1) = BoundedFunction.const 1 := by
  have hne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hH)
  ext x
  simp [inv_mul_cancel₀ hne]

/-- Every `G`-permutant `H` defines an `ℝ`-linear GEO on `PerceptionPair.ofSubgroup X G`. -/
theorem permutantAvgOp_isGEO {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} (hH : IsPermutant G H) :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (permutantAvgOp H)) := by
  classical
  rw [isGEO_restrictFullOp_iff]
  intro φ g
  simp only [permutantAvgOp_apply, MonoidHom.id_apply]
  rw [← BoundedFunction.precompLinearMap_apply g.1
    (((H.card : ℝ)⁻¹) • ∑ h ∈ H, BoundedFunction.precomp h φ), map_smul, map_sum]
  congr 1
  simp only [BoundedFunction.precompLinearMap_apply]
  calc
    ∑ h ∈ H, BoundedFunction.precomp h (BoundedFunction.precomp g.1 φ)
      = ∑ h ∈ H, BoundedFunction.precomp g.1 (BoundedFunction.precomp (g.1 * h * g.1⁻¹) φ) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          ext x
          simp [BoundedFunction.precomp_apply, mul_assoc]
    _ = ∑ h ∈ H.image (fun h ↦ g.1 * h * g.1⁻¹),
          BoundedFunction.precomp g.1 (BoundedFunction.precomp h φ) := by
          rw [Finset.sum_image]
          intro h₁ _ h₂ _ heq
          simpa [mul_assoc] using congrArg (fun x ↦ g.1⁻¹ * x * g.1) heq
    _ = ∑ h ∈ H, BoundedFunction.precomp g.1 (BoundedFunction.precomp h φ) := by
          rw [hH.image_conj_eq g]

/-- For any nonempty finite `H`, `‖permutantAvgOp H φ‖ ≤ ‖φ‖`. -/
theorem norm_permutantAvgOp_le {X : Type*} {H : Finset (Equiv.Perm X)} (hH : H.Nonempty)
    (φ : BoundedFunction X) :
    ‖permutantAvgOp H φ‖ ≤ ‖φ‖ := by
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  rw [permutantAvgOp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (H.card : ℝ)⁻¹ * ‖∑ h ∈ H, BoundedFunction.precomp h φ‖
      ≤ (H.card : ℝ)⁻¹ * ∑ h ∈ H, ‖BoundedFunction.precomp h φ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ = (H.card : ℝ)⁻¹ * ∑ _h ∈ H, ‖φ‖ := by
          simp only [BoundedFunction.norm_precomp_equiv]
    _ = (H.card : ℝ)⁻¹ * ((H.card : ℝ) * ‖φ‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ‖φ‖ := inv_mul_cancel_left₀ hpos.ne' _

/-- Every nonempty `G`-permutant `H` induces a linear GENEO on `PerceptionPair.ofSubgroup X G`. -/
theorem permutantAvgOp_isGENEO {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Finset (Equiv.Perm X)} (hH : IsPermutant G H) (hHne : H.Nonempty) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (permutantAvgOp H)) := by
  rw [isGENEO_restrictFullOp_iff]
  refine ⟨isGEO_restrictFullOp_iff.mp (permutantAvgOp_isGEO hH), ?_⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_permutantAvgOp_le hHne (φ₁ - φ₂)

/-- If `Φ` is convex and closed under precomposition by each `h ∈ H`, then `permutantAvgOp H`
maps `Φ` into `Φ` whenever `H` is nonempty. -/
theorem permutantAvgOp_mapsTo_of_convex {X : Type*} {Φ : Set (BoundedFunction X)}
    (hconv : Convex ℝ Φ) {H : Finset (Equiv.Perm X)} (hHne : H.Nonempty)
    (hmem : ∀ h ∈ H, ∀ φ ∈ Φ, BoundedFunction.precomp h φ ∈ Φ) :
    Set.MapsTo (permutantAvgOp H) Φ Φ := by
  intro φ hφ
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hHne)
  rw [permutantAvgOp_apply, Finset.smul_sum]
  exact Convex.sum_mem hconv (fun _ _ ↦ inv_nonneg.mpr hpos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
    (fun h hh ↦ hmem h hh φ hφ)

/-- Restriction of `permutantAvgOp H` to an invariant perception pair `P` is a GENEO on `P`. -/
theorem permutantAvgOp_restrict_isGENEO {X : Type*} (P : PerceptionPair X)
    {H : Finset (Equiv.Perm X)} (hH : IsPermutant P.group H) (hHne : H.Nonempty)
    (hmaps : Set.MapsTo (permutantAvgOp H) P.obs P.obs) :
    IsGENEO P P (MonoidHom.id _) (P.restrictOp P (permutantAvgOp H) hmaps) := by
  rw [isGENEO_restrictOp_iff]
  refine ⟨?_, ?_⟩
  · intro φ hφ g
    exact (isGEO_restrictFullOp_iff.mp (permutantAvgOp_isGEO hH)) φ g
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun φ₁ _ φ₂ _ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_permutantAvgOp_le hHne (φ₁ - φ₂)

end Permutants

/-! ### Generalized Permutants and Twisted Conjugation -/

section GeneralizedPermutants

/-- The twisted conjugation action `β_T(g, h) = g ∘ h ∘ T(g⁻¹)` of `G` on `Y → X` along a group
homomorphism `T : G →* K`. -/
@[expose] def twistConj {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g : G) (h : Y → X) : Y → X :=
  g.1 ∘ h ∘ (T g⁻¹).1

theorem twistConj_def {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g : G) (h : Y → X) :
    twistConj T g h = g.1 ∘ h ∘ (T g⁻¹).1 :=
  rfl

@[simp]
theorem twistConj_apply {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g : G) (h : Y → X) (y : Y) :
    twistConj T g h y = g.1 (h ((T g⁻¹).1 y)) :=
  rfl

@[simp]
theorem twistConj_one {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (h : Y → X) :
    twistConj T 1 h = h := by
  ext y
  simp [twistConj]

theorem twistConj_mul {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g₁ g₂ : G) (h : Y → X) :
    twistConj T (g₁ * g₂) h = twistConj T g₁ (twistConj T g₂ h) := by
  ext y
  simp [twistConj, mul_inv_rev]

theorem twistConj_T_inv_apply {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (g : G) (y : Y) :
    (T g⁻¹).1 ((T g).1 y) = y := by
  rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
    OneMemClass.coe_one, Equiv.Perm.one_apply]

theorem twistConj_comp_T {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g : G) (h : Y → X) :
    twistConj T g h ∘ (T g).1 = g.1 ∘ h := by
  ext y
  simp [twistConj]

/-- Twisted conjugation by `g : G` as an equivalence `(Y → X) ≃ (Y → X)`. -/
@[expose]
def twistConjEquiv {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (g : G) : (Y → X) ≃ (Y → X) where
  toFun := twistConj T g
  invFun := twistConj T g⁻¹
  left_inv h := by rw [← twistConj_mul, inv_mul_cancel, twistConj_one]
  right_inv h := by rw [← twistConj_mul, mul_inv_cancel, twistConj_one]

/-- The `T`-equivalence relation `h₁ ~_T h₂` on `Y → X`: `∃ g : G, h₂ = twistConj T g h₁`. -/
@[expose]
def GenPermutantRel {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (h₁ h₂ : Y → X) : Prop :=
  ∃ g : G, h₂ = twistConj T g h₁

theorem genPermutantRel_def {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (h₁ h₂ : Y → X) :
    GenPermutantRel T h₁ h₂ = ∃ g : G, h₂ = twistConj T g h₁ :=
  rfl

/-- `GenPermutantRel T` is an equivalence relation on `Y → X`. -/
theorem genPermutantRel_equivalence {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) :
    Equivalence (GenPermutantRel T) where
  refl h := ⟨1, (twistConj_one T h).symm⟩
  symm := by
    rintro h₁ h₂ ⟨g, rfl⟩
    exact ⟨g⁻¹, by rw [← twistConj_mul, inv_mul_cancel, twistConj_one]⟩
  trans := by
    rintro h₁ h₂ h₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁, (twistConj_mul T g₂ g₁ h₁).symm⟩

/-- For any subset `H : Set (Y → X)`, twisted conjugation `twistConj T g` restricts to a bijection
`H → H` for every `g : G` if and only if `twistConj T g '' H ⊆ H` for every `g : G`. -/
theorem twistConj_bijOn_iff_image_subset {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Set (Y → X)} :
    (∀ g : G, Set.BijOn (twistConj T g) H H) ↔ ∀ g : G, twistConj T g '' H ⊆ H := by
  refine ⟨fun hbij g ↦ (hbij g).image_eq.subset, fun himg g ↦ ?_⟩
  refine ⟨fun h hh ↦ himg g ⟨h, hh, rfl⟩,
    fun h₁ _ h₂ _ heq ↦ (twistConjEquiv T g).injective heq, fun h hh ↦ ?_⟩
  refine ⟨twistConj T g⁻¹ h, himg g⁻¹ ⟨h, hh, rfl⟩, ?_⟩
  rw [← twistConj_mul, mul_inv_cancel, twistConj_one]

/-- An arbitrary subset `H : Set (Y → X)` is `twistConj T`-invariant if and only if it is closed
under `GenPermutantRel T`. -/
theorem twistConj_image_subset_iff_forall_rel_mem {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Set (Y → X)} :
    (∀ g : G, twistConj T g '' H ⊆ H) ↔
      ∀ h₁ ∈ H, ∀ h₂ : Y → X, GenPermutantRel T h₁ h₂ → h₂ ∈ H := by
  refine ⟨?_, ?_⟩
  · rintro himg h₁ hh₁ h₂ ⟨g, rfl⟩
    exact himg g ⟨h₁, hh₁, rfl⟩
  · rintro hrel g _ ⟨h₁, hh₁, rfl⟩
    exact hrel h₁ hh₁ (twistConj T g h₁) ⟨g, rfl⟩

/-- An arbitrary subset `H : Set (Y → X)` is `twistConj T`-invariant if and only if `H` is a
union of `twistConj T`-orbits. -/
theorem twistConj_image_subset_iff_biUnion_orbit {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Set (Y → X)} :
    (∀ g : G, twistConj T g '' H ⊆ H) ↔
      H = ⋃ h ∈ H, Set.range fun g : G ↦ twistConj T g h := by
  rw [twistConj_image_subset_iff_forall_rel_mem]
  refine ⟨fun hrel ↦ ?_, fun heq h₁ hh₁ h₂ ⟨g, hg⟩ ↦ ?_⟩
  · ext f
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
    refine ⟨fun hf ↦ ⟨f, hf, 1, twistConj_one T f⟩, ?_⟩
    rintro ⟨h, hh, g, rfl⟩
    exact hrel h hh (twistConj T g h) ⟨g, rfl⟩
  · rw [heq]
    exact Set.mem_iUnion₂.mpr ⟨h₁, hh₁, g, hg.symm⟩

/-- A finite set `H : Finset (Y → X)` is a *generalized permutant* for `T : G →* K` if
`twistConj T g h ∈ H` for every `g : G` and `h ∈ H`. -/
@[expose]
def IsGenPermutant {X Y : Type*} (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y))
    (T : G →* K) (H : Finset (Y → X)) : Prop :=
  ∀ (g : G) (h : Y → X), h ∈ H → twistConj T g h ∈ H

theorem isGenPermutant_def {X Y : Type*} (G : Subgroup (Equiv.Perm X))
    (K : Subgroup (Equiv.Perm Y)) (T : G →* K) (H : Finset (Y → X)) :
    IsGenPermutant G K T H = ∀ (g : G) (h : Y → X), h ∈ H → twistConj T g h ∈ H :=
  rfl

theorem IsGenPermutant.twistConj_mem {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} {T : G →* K} {H : Finset (Y → X)}
    (hH : IsGenPermutant G K T H) (g : G) {h : Y → X} (hh : h ∈ H) :
    twistConj T g h ∈ H :=
  hH g h hh

/-- Twisted conjugation by any `g : G` maps a generalized permutant `H` onto `H`. -/
theorem IsGenPermutant.image_twistConj_eq {X Y : Type*} [DecidableEq (Y → X)]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Finset (Y → X)} (hH : IsGenPermutant G K T H) (g : G) :
    H.image (twistConj T g) = H := by
  ext f
  simp only [Finset.mem_image]
  refine ⟨?_, fun hf ↦ ⟨twistConj T g⁻¹ f, hH g⁻¹ f hf, ?_⟩⟩
  · rintro ⟨h, hh, rfl⟩
    exact hH g h hh
  · rw [← twistConj_mul, mul_inv_cancel, twistConj_one]

@[simp]
theorem isGenPermutant_empty {X Y : Type*} (G : Subgroup (Equiv.Perm X))
    (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    IsGenPermutant G K T ∅ := by
  intro _ _ hh
  exact absurd hh (Finset.notMem_empty _)

theorem IsGenPermutant.union {X Y : Type*} [DecidableEq (Y → X)]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H₁ H₂ : Finset (Y → X)}
    (h₁ : IsGenPermutant G K T H₁) (h₂ : IsGenPermutant G K T H₂) :
    IsGenPermutant G K T (H₁ ∪ H₂) := by
  intro g h hh
  rcases Finset.mem_union.mp hh with hh₁ | hh₂
  · exact Finset.mem_union_left _ (h₁ g h hh₁)
  · exact Finset.mem_union_right _ (h₂ g h hh₂)

theorem IsGenPermutant.inter {X Y : Type*} [DecidableEq (Y → X)]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H₁ H₂ : Finset (Y → X)}
    (h₁ : IsGenPermutant G K T H₁) (h₂ : IsGenPermutant G K T H₂) :
    IsGenPermutant G K T (H₁ ∩ H₂) := by
  intro g h hh
  rcases Finset.mem_inter.mp hh with ⟨hh₁, hh₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ g h hh₁, h₂ g h hh₂⟩

theorem IsGenPermutant.sdiff {X Y : Type*} [DecidableEq (Y → X)]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H₁ H₂ : Finset (Y → X)}
    (h₁ : IsGenPermutant G K T H₁) (h₂ : IsGenPermutant G K T H₂) :
    IsGenPermutant G K T (H₁ \ H₂) := by
  intro g h hh
  rcases Finset.mem_sdiff.mp hh with ⟨hh₁, hh₂⟩
  refine Finset.mem_sdiff.mpr ⟨h₁ g h hh₁, fun hmem ↦ hh₂ ?_⟩
  have hback := h₂ g⁻¹ (twistConj T g h) hmem
  rwa [← twistConj_mul, inv_mul_cancel, twistConj_one] at hback

/-- Equivalence-class characterization of finite generalized permutants: a finite set `H` is a
generalized permutant for `T` iff `H` is closed under `GenPermutantRel T` (i.e., is a union of
`~_T`-equivalence classes). -/
theorem isGenPermutant_iff_forall_rel_mem {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Finset (Y → X)} :
    IsGenPermutant G K T H ↔
      ∀ h₁ ∈ H, ∀ h₂ : Y → X, GenPermutantRel T h₁ h₂ → h₂ ∈ H := by
  refine ⟨?_, ?_⟩
  · rintro hH h₁ hh₁ h₂ ⟨g, rfl⟩
    exact hH g h₁ hh₁
  · intro hrel g h hh
    exact hrel h hh (twistConj T g h) ⟨g, rfl⟩

/-- Orbit characterization of finite generalized permutants: a finite set `H` is a generalized
permutant for `T` iff `H` is a union of `G`-orbits `{twistConj T g h | g : G}`. -/
theorem isGenPermutant_iff_biUnion_orbit {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Finset (Y → X)} :
    IsGenPermutant G K T H ↔
      (H : Set (Y → X)) = ⋃ h ∈ H, Set.range fun g : G ↦ twistConj T g h := by
  rw [isGenPermutant_iff_forall_rel_mem]
  refine ⟨fun hrel ↦ ?_, fun heq h₁ hh₁ h₂ ⟨g, hg⟩ ↦ ?_⟩
  · ext f
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_range, exists_prop]
    refine ⟨fun hf ↦ ⟨f, hf, 1, twistConj_one T f⟩, ?_⟩
    rintro ⟨h, hh, g, rfl⟩
    exact hrel h hh (twistConj T g h) ⟨g, rfl⟩
  · have hmem : h₂ ∈ (H : Set (Y → X)) := by
      rw [heq]
      exact Set.mem_iUnion₂.mpr ⟨h₁, hh₁, g, hg.symm⟩
    exact Finset.mem_coe.mp hmem

/-- The linear generalized-permutant averaging operator
`F_H(φ) = (1 / |H|) ∑ h ∈ H, φ ∘ h : BoundedFunction X →ₗ[ℝ] BoundedFunction Y`. -/
@[expose] noncomputable def genPermutantAvgOp {X Y : Type*} (H : Finset (Y → X)) :
    BoundedFunction X →ₗ[ℝ] BoundedFunction Y where
  toFun φ := ((H.card : ℝ)⁻¹) • ∑ h ∈ H, BoundedFunction.precomp h φ
  map_add' φ ψ := by
    simp only [BoundedFunction.precomp_add, Finset.sum_add_distrib, smul_add]
  map_smul' c φ := by
    simp only [BoundedFunction.precomp_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c]

@[simp]
theorem genPermutantAvgOp_apply {X Y : Type*} (H : Finset (Y → X)) (φ : BoundedFunction X) :
    genPermutantAvgOp H φ = ((H.card : ℝ)⁻¹) • ∑ h ∈ H, BoundedFunction.precomp h φ :=
  rfl

/-- Pointwise evaluation of `genPermutantAvgOp H φ` at `y : Y`. -/
theorem genPermutantAvgOp_eval {X Y : Type*} (H : Finset (Y → X))
    (φ : BoundedFunction X) (y : Y) :
    genPermutantAvgOp H φ y = ((H.card : ℝ)⁻¹) * ∑ h ∈ H, φ (h y) := by
  simp only [genPermutantAvgOp_apply, lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, BoundedFunction.precomp_apply]

/-- Every generalized permutant `H` defines an `ℝ`-linear GEO from
`PerceptionPair.ofSubgroup X G` to `PerceptionPair.ofSubgroup Y K` with respect to `T`. -/
theorem genPermutantAvgOp_isGEO {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Finset (Y → X)} (hH : IsGenPermutant G K T H) :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
      (PerceptionPair.restrictFullOp G K (genPermutantAvgOp H)) := by
  classical
  rw [isGEO_restrictFullOp_iff (T := T)]
  intro φ g
  ext y
  simp only [genPermutantAvgOp_eval, BoundedFunction.precomp_apply]
  congr 1
  calc
    ∑ h ∈ H, φ (g.1 (h y))
      = ∑ h ∈ H, φ (twistConj T g h ((T g).1 y)) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          dsimp only [twistConj, Function.comp_apply]
          rw [twistConj_T_inv_apply T g y]
    _ = ∑ h ∈ H.image (twistConj T g), φ (h ((T g).1 y)) := by
          rw [Finset.sum_image]
          intro h₁ _ h₂ _ heq
          exact (twistConjEquiv T g).injective heq
    _ = ∑ h ∈ H, φ (h ((T g).1 y)) := by
          rw [hH.image_twistConj_eq g]

/-- For any nonempty finite `H : Finset (Y → X)`, `‖genPermutantAvgOp H φ‖ ≤ ‖φ‖`. -/
theorem norm_genPermutantAvgOp_le {X Y : Type*} {H : Finset (Y → X)} (hH : H.Nonempty)
    (φ : BoundedFunction X) :
    ‖genPermutantAvgOp H φ‖ ≤ ‖φ‖ := by
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  rw [genPermutantAvgOp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (H.card : ℝ)⁻¹ * ‖∑ h ∈ H, BoundedFunction.precomp h φ‖
      ≤ (H.card : ℝ)⁻¹ * ∑ h ∈ H, ‖BoundedFunction.precomp h φ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (H.card : ℝ)⁻¹ * ∑ _h ∈ H, ‖φ‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
          exact Finset.sum_le_sum fun h _ ↦ BoundedFunction.norm_precomp_le h φ
    _ = (H.card : ℝ)⁻¹ * ((H.card : ℝ) * ‖φ‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ‖φ‖ := inv_mul_cancel_left₀ hpos.ne' _

/-- Every nonempty generalized permutant `H` induces a linear GENEO from
`PerceptionPair.ofSubgroup X G` to `PerceptionPair.ofSubgroup Y K` with respect to `T`. -/
theorem genPermutantAvgOp_isGENEO {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {H : Finset (Y → X)} (hH : IsGenPermutant G K T H) (hHne : H.Nonempty) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
      (PerceptionPair.restrictFullOp G K (genPermutantAvgOp H)) := by
  rw [isGENEO_restrictFullOp_iff (T := T)]
  refine ⟨isGEO_restrictFullOp_iff (T := T) |>.mp (genPermutantAvgOp_isGEO hH), ?_⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_genPermutantAvgOp_le hHne (φ₁ - φ₂)

/-- Restriction of `genPermutantAvgOp H` to perception pairs `P` and `Q` satisfying
`Set.MapsTo (genPermutantAvgOp H) P.obs Q.obs` is a GENEO from `P` to `Q` wrt `T`. -/
theorem genPermutantAvgOp_restrict_isGENEO {X Y : Type*}
    (P : PerceptionPair X) (Q : PerceptionPair Y) (T : P.group →* Q.group)
    {H : Finset (Y → X)} (hH : IsGenPermutant P.group Q.group T H) (hHne : H.Nonempty)
    (hmaps : Set.MapsTo (genPermutantAvgOp H) P.obs Q.obs) :
    IsGENEO P Q T (P.restrictOp Q (genPermutantAvgOp H) hmaps) := by
  rw [isGENEO_restrictOp_iff]
  refine ⟨?_, ?_⟩
  · intro φ hφ g
    exact (isGEO_restrictFullOp_iff (T := T) |>.mp (genPermutantAvgOp_isGEO hH)) φ g
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun φ₁ _ φ₂ _ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_genPermutantAvgOp_le hHne (φ₁ - φ₂)

end GeneralizedPermutants

/-! ### Sharpness Examples -/

section Examples

/-- On `Fin 3`, the singleton `{Equiv.swap 0 1}` is not a permutant for
`⊤ : Subgroup (Equiv.Perm (Fin 3))` because conjugating `(0 1)` by `(0 1 2)` yields
`(1 2) ∉ {(0 1)}`. -/
theorem fin3Swap01_not_isPermutant :
    ¬ IsPermutant (⊤ : Subgroup (Equiv.Perm (Fin 3))) {Equiv.swap (0 : Fin 3) 1} := by
  intro hH
  let g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2, Subgroup.mem_top _⟩
  have hmem := hH g (Equiv.swap (0 : Fin 3) 1) (Finset.mem_singleton_self _)
  rw [Finset.mem_singleton] at hmem
  have h1 := Equiv.Perm.congr_fun hmem 1
  revert h1
  decide

/-- On `Fin 3`, the singleton averaging operator `permutantAvgOp {Equiv.swap 0 1}` fails to be a
GEO with respect to `⊤ : Subgroup (Equiv.Perm (Fin 3))`. -/
theorem fin3Swap01_not_isGEO :
    ¬ IsGEO (PerceptionPair.ofSubgroup (Fin 3) ⊤) (PerceptionPair.ofSubgroup (Fin 3) ⊤)
        (MonoidHom.id _)
        (PerceptionPair.restrictFullOp (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤
          (permutantAvgOp {Equiv.swap (0 : Fin 3) 1})) := by
  intro hgeo
  rw [isGEO_restrictFullOp_iff] at hgeo
  let g : (PerceptionPair.ofSubgroup (Fin 3) ⊤).group :=
    ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2, Subgroup.mem_top _⟩
  let φ : BoundedFunction (Fin 3) := BoundedFunction.indicator {0} 1
  have hg2 : g.1 2 = 0 := by decide
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h2 := congrArg (fun ψ : BoundedFunction (Fin 3) ↦ ψ 2) (hgeo φ g)
  simp only [permutantAvgOp_eval, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton, BoundedFunction.precomp_apply, MonoidHom.id_apply, φ,
    BoundedFunction.indicator_apply, hsw2, hg2, hsw0] at h2
  simp only [Set.indicator_of_mem (Set.mem_singleton (0 : Fin 3)),
    Set.indicator_of_notMem (show (1 : Fin 3) ∉ ({0} : Set (Fin 3)) by decide)] at h2
  norm_num at h2

/-- A singleton `{h}` is a `G`-permutant if and only if `h` commutes with every `g ∈ G`. -/
theorem isPermutant_singleton_iff {X : Type*}
    (G : Subgroup (Equiv.Perm X)) (h : Equiv.Perm X) :
    IsPermutant G {h} ↔ ∀ g : G, g.1 * h = h * g.1 := by
  refine ⟨fun hH g ↦ ?_, fun hcomm ↦ isPermutant_of_subset_centralizer G
    fun _ hf ↦ (Finset.mem_singleton.mp hf) ▸ hcomm⟩
  have hmem := hH g h (Finset.mem_singleton_self h)
  rw [Finset.mem_singleton] at hmem
  calc
    g.1 * h = g.1 * h * g.1⁻¹ * g.1 := by simp [mul_assoc]
    _ = h * g.1 := by rw [hmem]

/-- For a singleton `{h}`, `permutantAvgOp {h}` is a `G`-equivariant operator on `(ℝ_b^X, G)` if
and only if `h` commutes with every `g ∈ G`. -/
theorem isGEO_permutantAvgOp_singleton_iff {X : Type*}
    (G : Subgroup (Equiv.Perm X)) (h : Equiv.Perm X) :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
        (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (permutantAvgOp {h})) ↔
      ∀ g : G, g.1 * h = h * g.1 := by
  refine ⟨fun hgeo g ↦ ?_, fun hcomm ↦
    permutantAvgOp_isGEO ((isPermutant_singleton_iff G h).mpr hcomm)⟩
  rw [isGEO_restrictFullOp_iff] at hgeo
  ext x
  classical
  let g' : (PerceptionPair.ofSubgroup X G).group := ⟨g.1, g.2⟩
  let φ : BoundedFunction X := BoundedFunction.indicator {g.1 (h x)} 1
  have hx := congrArg (fun ψ : BoundedFunction X ↦ ψ x) (hgeo φ g')
  simp only [permutantAvgOp_eval, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton, BoundedFunction.precomp_apply, MonoidHom.id_apply, φ,
    BoundedFunction.indicator_apply] at hx
  change ({g.1 (h x)} : Set X).indicator (fun _ ↦ (1 : ℝ)) (g.1 (h x)) =
      ({g.1 (h x)} : Set X).indicator (fun _ ↦ (1 : ℝ)) (h (g.1 x)) at hx
  have hlhs : ({g.1 (h x)} : Set X).indicator (fun _ ↦ (1 : ℝ)) (g.1 (h x)) = 1 :=
    Set.indicator_of_mem (Set.mem_singleton _) _
  rw [hlhs] at hx
  by_cases heq : h (g.1 x) = g.1 (h x)
  · exact heq.symm
  · have hrhs : ({g.1 (h x)} : Set X).indicator (fun _ ↦ (1 : ℝ)) (h (g.1 x)) = 0 :=
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr heq) _
    rw [hrhs] at hx
    exact absurd hx one_ne_zero

/-- The cyclic subgroup `{1, σ, σ², σ³}` generated by `σ = (0 1 2 3)` in `Equiv.Perm (Fin 4)`. -/
def fin4Cycle4PermSet : Finset (Equiv.Perm (Fin 4)) :=
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  {1, σ, σ ^ 2, σ ^ 3}

/-- `fin4Cycle4PermSet` is not conjugation-invariant under `S₄` (`⊤`), hence not a permutant for
`S₄`. -/
theorem fin4Cycle4_not_isPermutant :
    ¬ IsPermutant (⊤ : Subgroup (Equiv.Perm (Fin 4))) fin4Cycle4PermSet := by
  intro hH
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hmem := hH ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ (σ ^ 2)
    (by simp [fin4Cycle4PermSet, σ])
  revert hmem
  decide

/-- Averaging over `fin4Cycle4PermSet` equals constant averaging `(1 / 4) * ∑ y, φ y`. -/
theorem fin4Cycle4_avgOp_eq_const (φ : BoundedFunction (Fin 4)) (x : Fin 4) :
    permutantAvgOp fin4Cycle4PermSet φ x = (1 / 4 : ℝ) * ∑ y : Fin 4, φ y := by
  have hcard : fin4Cycle4PermSet.card = 4 := by decide
  rw [permutantAvgOp_eval, hcard, one_div]
  congr 1
  have hinj : ∀ h ∈ fin4Cycle4PermSet, ∀ h' ∈ fin4Cycle4PermSet,
      h x = h' x → h = h' := by
    revert x
    decide
  have himg : fin4Cycle4PermSet.image (fun h : Equiv.Perm (Fin 4) ↦ h x) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro y
    revert x y
    decide
  calc
    ∑ h ∈ fin4Cycle4PermSet, φ (h x)
      = ∑ y ∈ fin4Cycle4PermSet.image (fun h : Equiv.Perm (Fin 4) ↦ h x), φ y :=
          (Finset.sum_image (fun h₁ hh₁ h₂ hh₂ h ↦ hinj h₁ hh₁ h₂ hh₂ h)).symm
    _ = ∑ y : Fin 4, φ y := by rw [himg]

/-- Even though `fin4Cycle4PermSet` is not a permutant for `S₄`, its averaging operator is
constant-averaging and therefore an `S₄`-equivariant GENEO. -/
theorem fin4Cycle4_avgOp_isGENEO :
    IsGENEO (PerceptionPair.ofSubgroup (Fin 4) ⊤) (PerceptionPair.ofSubgroup (Fin 4) ⊤)
      (MonoidHom.id _)
      (PerceptionPair.restrictFullOp (⊤ : Subgroup (Equiv.Perm (Fin 4))) ⊤
        (permutantAvgOp fin4Cycle4PermSet)) := by
  rw [isGENEO_restrictFullOp_iff]
  refine ⟨fun φ g ↦ ?_, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
  · ext x
    simp only [MonoidHom.id_apply, BoundedFunction.precomp_apply, fin4Cycle4_avgOp_eq_const]
    congr 1
    exact Fintype.sum_equiv g.1 _ _ fun _ ↦ rfl
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_permutantAvgOp_le ⟨1, by simp [fin4Cycle4PermSet]⟩ (φ₁ - φ₂)

/-- Without finiteness of `H`, a union of twisted-conjugation equivalence classes (even a single
orbit on `Unit → ℤ` under the translation action of `ℤ`) need not be finite. -/
theorem infinite_twistConj_orbit_not_finite :
    let G : Subgroup (Equiv.Perm ℤ) :=
      { carrier := Set.range (fun n : ℤ ↦ Equiv.addRight n)
        mul_mem' := by
          rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
          refine ⟨n + m, ?_⟩
          ext x
          simp [Equiv.Perm.mul_apply, add_assoc]
        one_mem' := ⟨0, by ext x; simp⟩
        inv_mem' := by
          rintro _ ⟨n, rfl⟩
          refine ⟨-n, ?_⟩
          ext x
          simp }
    let T : G →* (⊥ : Subgroup (Equiv.Perm Unit)) := 1
    let h₀ : Unit → ℤ := fun _ ↦ 0
    (Set.range fun g : G ↦ twistConj T g h₀).Infinite := by
  intro G T h₀
  have hinj : Function.Injective (fun n : ℤ ↦ (fun _ : Unit ↦ n)) := by
    intro m n h
    exact congrFun h ()
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨Equiv.addRight n, ⟨n, rfl⟩⟩, ?_⟩
  ext ⟨⟩
  simp [twistConj, h₀]

end Examples

end PaperLib.EquivariantOperator
