/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.AnosovExpansivity
public import PaperLib.Dynamics.Hyperbolic.AnosovLocalProduct
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Canonical Coordinates, Bowen–Walters Shadowing, and Topological Anosov Property

This module proves under standard Lean axioms that every Anosov diffeomorphism on a compact
finite-dimensional $C^1$ boundaryless Riemannian manifold has canonical coordinates, satisfies the
two-sided Bowen–Walters shadowing property, and is therefore a topological Anosov homeomorphism.
Moreover, any homeomorphism with the two-sided shadowing property shadows arbitrary finite,
one-sided, or bi-infinite `Set.OrdConnected` integer-interval $\delta$-pseudo-orbits. Specializing
to Euclidean hyperbolic integer matrices $A \in \mathrm{GL}_d(\mathbb{Z})$ and Arnold's cat matrix
`UnitAddTorus.catMapGL` provides explicit `[Nontrivial]` Riemannian manifold topological Anosov
witnesses on `UnitAddTorus (Fin 2)`, contrasted with the non-topological-Anosov identity
homeomorphism on any nontrivial connected metric space.

## Main declarations

* `Dynamics.IsAnosovDiffeoWith.hasCanonicalCoordinates`,
  `Dynamics.IsAnosovDiffeo.hasCanonicalCoordinates`: canonical coordinates for Anosov
  diffeomorphisms deduced from local product intersections.
* `Dynamics.IsAnosovDiffeoWith.hasTwoSidedShadowing`,
  `Dynamics.IsAnosovDiffeo.hasTwoSidedShadowing`: Bowen–Walters two-sided shadowing for Anosov
  diffeomorphisms on compact Riemannian manifolds.
* `Dynamics.IsAnosovDiffeoWith.isTopologicalAnosov`,
  `Dynamics.IsAnosovDiffeo.isTopologicalAnosov`: every Anosov diffeomorphism on a compact
  finite-dimensional $C^1$ boundaryless Riemannian manifold is a topological Anosov homeomorphism.
* `Dynamics.IsOrdConnectedPseudoOrbit`, `Dynamics.isOrdConnectedPseudoOrbit_def`,
  `Dynamics.isOrdConnectedPseudoOrbit_iff`,
  `Dynamics.HasTwoSidedShadowing.exists_shadows_ordConnected`,
  `Dynamics.IsAnosovDiffeo.exists_shadows_ordConnected`: shadowing of finite, one-sided, and
  general `Set.OrdConnected` integer-interval pseudo-orbits.
* `Dynamics.IsEuclideanHyperbolicMatrix.hasTwoSidedShadowing_matrixAutomorphism`,
  `Dynamics.IsEuclideanHyperbolicMatrix.isTopologicalAnosov_matrixAutomorphism`,
  `Dynamics.hasTwoSidedShadowing_catMapGL`, `Dynamics.isTopologicalAnosov_catMapGL`,
  `Dynamics.exists_nontrivial_isTopologicalAnosov_manifold`,
  `Dynamics.not_isTopologicalAnosov_refl_manifold`: hyperbolic toral automorphism specializations
  and `[Nontrivial]` positive and negative manifold witnesses.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section AnosovShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Every Anosov diffeomorphism on a compact finite-dimensional $C^1$ boundaryless Riemannian
manifold has canonical coordinates. -/
theorem IsAnosovDiffeoWith.hasCanonicalCoordinates
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    HasCanonicalCoordinates f := by
  rw [hasCanonicalCoordinates_iff]
  intro ε hε
  obtain ⟨δ₀, C₀, μ, hδ₀, hC₀, hlamμ, hμ1, hprod⟩ := exists_localProduct_of_isAnosovDiffeoWith h
  have hμ0 : 0 < μ := h.rate_pos.trans hlamμ
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨min δ₀ (ε / (2 * C₀)), lt_min hδ₀ (by positivity), fun x y hxy ↦ ?_⟩
  obtain ⟨w, hfwd, hbwd⟩ := hprod x y (hxy.trans_le (min_le_left _ _))
  have hCw_lt : C₀ * dist x y < ε := by
    have h1 : dist x y < ε / (2 * C₀) := hxy.trans_le (min_le_right _ _)
    calc C₀ * dist x y < C₀ * (ε / (2 * C₀)) := mul_lt_mul_of_pos_left h1 hC₀_pos
      _ = ε / 2 := by field_simp [hC₀_pos.ne']
      _ < ε := half_lt_self hε
  refine ⟨w, mem_localStableSet_iff.mpr fun n ↦ ?_, mem_localUnstableSet_iff.mpr fun n ↦ ?_⟩
  · rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate, dist_comm]
    have hbound : dist (f^[n] w) (f^[n] x) ≤ C₀ * dist x y := by
      calc dist (f^[n] w) (f^[n] x) ≤ C₀ * μ ^ n * dist x y := hfwd n
        _ ≤ C₀ * 1 * dist x y := by gcongr; exact pow_le_one₀ hμ0.le hμ1.le
        _ = C₀ * dist x y := by ring
    exact (hbound.trans_lt hCw_lt).le
  · rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate, dist_comm]
    have hbound : dist (f.symm^[n] w) (f.symm^[n] y) ≤ C₀ * dist x y := by
      calc dist (f.symm^[n] w) (f.symm^[n] y) ≤ C₀ * μ ^ n * dist x y := hbwd n
        _ ≤ C₀ * 1 * dist x y := by gcongr; exact pow_le_one₀ hμ0.le hμ1.le
        _ = C₀ * dist x y := by ring
    exact (hbound.trans_lt hCw_lt).le

/-- Existential form of `Dynamics.IsAnosovDiffeoWith.hasCanonicalCoordinates`. -/
theorem IsAnosovDiffeo.hasCanonicalCoordinates
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) : HasCanonicalCoordinates f := by
  rcases h with ⟨C, lam, hC⟩; exact hC.hasCanonicalCoordinates

/-- Every Anosov diffeomorphism on a compact finite-dimensional $C^1$ boundaryless Riemannian
manifold has the two-sided shadowing property. -/
theorem IsAnosovDiffeoWith.hasTwoSidedShadowing
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    HasTwoSidedShadowing f :=
  (h.isTwoSidedExpansive.hasTwoSidedShadowing_iff_hasCanonicalCoordinates).mpr
    h.hasCanonicalCoordinates

/-- Existential form of `Dynamics.IsAnosovDiffeoWith.hasTwoSidedShadowing`. -/
theorem IsAnosovDiffeo.hasTwoSidedShadowing
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) : HasTwoSidedShadowing f := by
  rcases h with ⟨C, lam, hC⟩; exact hC.hasTwoSidedShadowing

/-- Every Anosov diffeomorphism on a compact finite-dimensional $C^1$ boundaryless Riemannian
manifold is a topological Anosov homeomorphism. -/
theorem IsAnosovDiffeoWith.isTopologicalAnosov
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    IsTopologicalAnosov f :=
  isTopologicalAnosov_iff.mpr ⟨h.isTwoSidedExpansive, h.hasTwoSidedShadowing⟩

/-- Existential form of `Dynamics.IsAnosovDiffeoWith.isTopologicalAnosov`. -/
theorem IsAnosovDiffeo.isTopologicalAnosov
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) : IsTopologicalAnosov f :=
  isTopologicalAnosov_iff.mpr ⟨h.isTwoSidedExpansive, h.hasTwoSidedShadowing⟩

end AnosovShadowing

section OrdConnectedShadowing

/-- A sequence `ξ : ℤ → X` is an `OrdConnected` $\delta$-pseudo-orbit of `f : X ≃ₜ X` on a
nonempty `Set.OrdConnected` integer interval `J : Set ℤ` if `0 < δ` and
`dist (f (ξ k)) (ξ (k + 1)) < δ` whenever `k ∈ J` and `k + 1 ∈ J`. -/
def IsOrdConnectedPseudoOrbit {X : Type*} [PseudoMetricSpace X]
    (f : X ≃ₜ X) (δ : ℝ) (J : Set ℤ) (ξ : ℤ → X) : Prop :=
  0 < δ ∧ J.OrdConnected ∧ J.Nonempty ∧
    ∀ k ∈ J, k + 1 ∈ J → dist (f (ξ k)) (ξ (k + 1)) < δ

/-- Definitional unfolding of `Dynamics.IsOrdConnectedPseudoOrbit`. -/
lemma isOrdConnectedPseudoOrbit_def {X : Type*} [PseudoMetricSpace X]
    (f : X ≃ₜ X) (δ : ℝ) (J : Set ℤ) (ξ : ℤ → X) :
    IsOrdConnectedPseudoOrbit f δ J ξ =
      (0 < δ ∧ J.OrdConnected ∧ J.Nonempty ∧
        ∀ k ∈ J, k + 1 ∈ J → dist (f (ξ k)) (ξ (k + 1)) < δ) := by rfl

/-- Characterization of `Dynamics.IsOrdConnectedPseudoOrbit`. -/
@[simp, grind =] lemma isOrdConnectedPseudoOrbit_iff {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {δ : ℝ} {J : Set ℤ} {ξ : ℤ → X} :
    IsOrdConnectedPseudoOrbit f δ J ξ ↔
      0 < δ ∧ J.OrdConnected ∧ J.Nonempty ∧
        ∀ k ∈ J, k + 1 ∈ J → dist (f (ξ k)) (ξ (k + 1)) < δ := by rfl

private lemma mem_or_isLeast_or_isGreatest_of_ordConnected {J : Set ℤ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) (k : ℤ) :
    k ∈ J ∨ (∃ a, IsLeast J a ∧ k < a) ∨ (∃ b, IsGreatest J b ∧ b < k) := by
  classical
  by_cases hk : k ∈ J
  · exact Or.inl hk
  · obtain ⟨k₀, hk₀⟩ := hJne
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · right; left
      have hbdd : ∀ m ∈ J, k < m := fun m hm ↦ by
        by_contra! hle
        exact hk (hJ.out hm hk₀ ⟨hle, hlt.le⟩)
      obtain ⟨a, ha_mem, ha_le⟩ := Int.exists_least_of_bdd ⟨k, fun m hm ↦ (hbdd m hm).le⟩ ⟨k₀, hk₀⟩
      exact ⟨a, ⟨ha_mem, ha_le⟩, hbdd a ha_mem⟩
    · exact absurd hk₀ hk
    · right; right
      have hbdd : ∀ m ∈ J, m < k := fun m hm ↦ by
        by_contra! hle
        exact hk (hJ.out hk₀ hm ⟨hgt.le, hle⟩)
      obtain ⟨b, hb_mem, hb_le⟩ :=
        Int.exists_greatest_of_bdd ⟨k, fun m hm ↦ (hbdd m hm).le⟩ ⟨k₀, hk₀⟩
      exact ⟨b, ⟨hb_mem, hb_le⟩, hbdd b hb_mem⟩

/-- Any homeomorphism with `Dynamics.HasTwoSidedShadowing` shadows every finite, one-sided, or
arbitrary `Set.OrdConnected` integer-interval $\delta$-pseudo-orbit. -/
theorem HasTwoSidedShadowing.exists_shadows_ordConnected {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hf : HasTwoSidedShadowing f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → X), IsOrdConnectedPseudoOrbit f δ J ξ →
      ∃ z : X, ∀ k ∈ J, dist ((f ^ k) z) (ξ k) < ε := by
  classical
  obtain ⟨δ, hδ, hshad⟩ := hasTwoSidedShadowing_iff.mp hf ε hε
  refine ⟨δ, hδ, fun J ξ hJξ ↦ ?_⟩
  obtain ⟨-, hJord, hJne, hJstep⟩ := isOrdConnectedPseudoOrbit_iff.mp hJξ
  let ξ' : ℤ → X := fun k ↦
    if hk : k ∈ J then ξ k
    else if hlo : ∃ a, IsLeast J a ∧ k < a then (f ^ (k - hlo.choose)) (ξ hlo.choose)
    else if hhi : ∃ b, IsGreatest J b then (f ^ (k - hhi.choose)) (ξ hhi.choose)
    else ξ k
  have hξ'_mem : ∀ {k : ℤ}, k ∈ J → ξ' k = ξ k := fun hk ↦ by simp only [ξ', hk, ↓reduceDIte]
  have hξ'_lo : ∀ {k a : ℤ}, IsLeast J a → k < a → ξ' k = (f ^ (k - a)) (ξ a) := by
    intro k a ha hka
    have hknot : k ∉ J := fun hk ↦ (ha.2 hk).not_gt hka
    have hex : ∃ a', IsLeast J a' ∧ k < a' := ⟨a, ha, hka⟩
    have ha_eq : hex.choose = a := (ha.unique hex.choose_spec.1).symm
    simp only [ξ', hknot, ↓reduceDIte, hex, ha_eq]
  have hξ'_hi : ∀ {k b : ℤ}, IsGreatest J b → b < k → ξ' k = (f ^ (k - b)) (ξ b) := by
    intro k b hb hbk
    have hknot : k ∉ J := fun hk ↦ (hb.2 hk).not_gt hbk
    have hno_lo : ¬ ∃ a, IsLeast J a ∧ k < a := fun ⟨a, ha, hka⟩ ↦
      (ha.2 hb.1).not_gt (hbk.trans hka)
    have hex : ∃ b', IsGreatest J b' := ⟨b, hb⟩
    have hb_eq : hex.choose = b := (hb.unique hex.choose_spec).symm
    simp only [ξ', hknot, ↓reduceDIte, hno_lo, hex, hb_eq]
  have hstep_zpow : ∀ (m : ℤ) (u : X), f ((f ^ m) u) = (f ^ (m + 1)) u := fun m u ↦ by
    rw [add_comm m 1, homeomorph_zpow_add_apply, zpow_one]
  have hξ' : IsTwoSidedPseudoOrbit f δ ξ' := isTwoSidedPseudoOrbit_iff.mpr ⟨hδ, fun k ↦ by
    rcases mem_or_isLeast_or_isGreatest_of_ordConnected hJord hJne k with hk | ⟨a, ha, hka⟩ |
        ⟨b, hb, hbk⟩
    · rcases mem_or_isLeast_or_isGreatest_of_ordConnected hJord hJne (k + 1) with
          hk1 | ⟨a, ha, hka1⟩ | ⟨b, hb, hbk1⟩
      · rw [hξ'_mem hk, hξ'_mem hk1]; exact hJstep k hk hk1
      · exact absurd (ha.2 hk) (by omega)
      · have hkb : k = b := le_antisymm (hb.2 hk) (by omega)
        rw [hkb] at hk hbk1 ⊢
        rw [hξ'_mem hk, hξ'_hi hb hbk1, show b + 1 - b = 1 by omega, zpow_one, dist_self]
        exact hδ
    · rw [hξ'_lo ha hka]
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hka) with hk1 | hk1
      · rw [hξ'_lo ha hk1, hstep_zpow, show k - a + 1 = k + 1 - a by omega, dist_self]
        exact hδ
      · have hka' : k - a = -1 := by omega
        rw [hk1, hξ'_mem ha.1, hka', show (f ^ (-1 : ℤ)) (ξ a) = f.symm (ξ a) by
          rw [← homeomorph_symm_zpow_apply, zpow_one], f.apply_symm_apply, dist_self]
        exact hδ
    · have hbk1 : b < k + 1 := by omega
      rw [hξ'_hi hb hbk, hξ'_hi hb hbk1, hstep_zpow, show k - b + 1 = k + 1 - b by omega, dist_self]
      exact hδ⟩
  obtain ⟨z, hz_shad⟩ := hshad ξ' hξ'
  have hz := (twoSidedShadows_iff.mp hz_shad).2
  exact ⟨z, fun k hk ↦ by simpa only [hξ'_mem hk] using hz k⟩

/-- Every Anosov diffeomorphism on a compact finite-dimensional $C^1$ boundaryless Riemannian
manifold shadows arbitrary finite, one-sided, or `Set.OrdConnected` integer-interval
$\delta$-pseudo-orbits. -/
theorem IsAnosovDiffeo.exists_shadows_ordConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} (hf : IsAnosovDiffeo I f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), IsOrdConnectedPseudoOrbit f δ J ξ →
      ∃ z : M, ∀ k ∈ J, dist ((f ^ k) z) (ξ k) < ε :=
  hf.hasTwoSidedShadowing.exists_shadows_ordConnected hε

end OrdConnectedShadowing

section HyperbolicTorusShadowing

open Matrix UnitAddTorus
open scoped FlatTorus

/-- Every Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ induces a toral
automorphism `(UnitAddTorus.matrixAutomorphism A).toHomeomorph` with the two-sided shadowing
property on `UnitAddTorus (Fin d)`. -/
theorem IsEuclideanHyperbolicMatrix.hasTwoSidedShadowing_matrixAutomorphism {d : ℕ}
    {A : GL (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A.val) :
    HasTwoSidedShadowing (UnitAddTorus.matrixAutomorphism A).toHomeomorph := by
  let I_d := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let instMet : MetricSpace (UnitAddTorus (Fin d)) :=
    TauCeti.MetricSpace.ofRiemannianMetric I_d (UnitAddTorus (Fin d))
  have hshad_riem : @HasTwoSidedShadowing (UnitAddTorus (Fin d)) instMet.toPseudoMetricSpace
      (UnitAddTorus.matrixAutomorphism A).toHomeomorph :=
    @IsAnosovDiffeo.hasTwoSidedShadowing (Fin d → ℝ) _ _ _ _ _ I_d _ (UnitAddTorus (Fin d))
      instMet _ _ _ _ _ _ _ h.isAnosovDiffeo_matrixAutomorphism
  exact (@hasTwoSidedShadowing_iff_of_homeomorph_compactSpace
    (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) inferInstance _ instMet.toPseudoMetricSpace _
    (Homeomorph.refl (UnitAddTorus (Fin d))) (UnitAddTorus.matrixAutomorphism A).toHomeomorph
    (UnitAddTorus.matrixAutomorphism A).toHomeomorph (fun _ ↦ rfl)).mpr hshad_riem

/-- Every Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ induces a
topological Anosov toral automorphism `(UnitAddTorus.matrixAutomorphism A).toHomeomorph` on
`UnitAddTorus (Fin d)`. -/
theorem IsEuclideanHyperbolicMatrix.isTopologicalAnosov_matrixAutomorphism {d : ℕ}
    {A : GL (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A.val) :
    IsTopologicalAnosov (UnitAddTorus.matrixAutomorphism A).toHomeomorph :=
  isTopologicalAnosov_iff.mpr
    ⟨h.isTwoSidedExpansive_matrixAutomorphism, h.hasTwoSidedShadowing_matrixAutomorphism⟩

/-- Arnold's cat map `(UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph` has the
two-sided shadowing property on `UnitAddTorus (Fin 2)`. -/
theorem hasTwoSidedShadowing_catMapGL :
    HasTwoSidedShadowing (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph := by
  have hcat : IsEuclideanHyperbolicMatrix (UnitAddTorus.catMapGL : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [UnitAddTorus.catMapGL_val]; exact isEuclideanHyperbolicMatrix_catMap
  exact hcat.hasTwoSidedShadowing_matrixAutomorphism

/-- Arnold's cat map `(UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph` is a
topological Anosov homeomorphism on `UnitAddTorus (Fin 2)`. -/
theorem isTopologicalAnosov_catMapGL :
    IsTopologicalAnosov (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph :=
  isTopologicalAnosov_iff.mpr ⟨isTwoSidedExpansive_catMapGL, hasTwoSidedShadowing_catMapGL⟩

private lemma nontrivial_unitAddTorus_two_shad : Nontrivial (UnitAddTorus (Fin 2)) := by
  refine ⟨⟨0, fun _ ↦ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩⟩
  have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (congrFun h 0).symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linarith)
  omega

/-- `[Nontrivial]` Riemannian manifold positive witness: there exists a nontrivial compact smooth
boundaryless Riemannian manifold carrying a non-identity Anosov diffeomorphism that is a
topological Anosov homeomorphism, realized on `UnitAddTorus (Fin 2)` by Arnold's cat map
`UnitAddTorus.catMapGL`. -/
theorem exists_nontrivial_isTopologicalAnosov_manifold :
    ∃ (E : Type) (instNormE : NormedAddCommGroup E) (instSpaceE : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (H : Type) (instTopH : TopologicalSpace H)
      (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless) (M : Type) (instMetricM : MetricSpace M)
      (instChartM : ChartedSpace H M) (instManM : IsManifold I 1 M)
      (instR : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (f : M ≃ₜ M),
      CompactSpace M ∧ Nonempty M ∧ Nontrivial M ∧ Nontrivial E ∧ f ≠ Homeomorph.refl M ∧
        @IsAnosovDiffeo E instNormE instSpaceE H instTopH I M
          instMetricM.toUniformSpace.toTopologicalSpace instChartM instManM instR f ∧
        @IsTopologicalAnosov M instMetricM f := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let instMet : MetricSpace (UnitAddTorus (Fin 2)) :=
    TauCeti.MetricSpace.ofRiemannianMetric I₂ (UnitAddTorus (Fin 2))
  let f := (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, inferInstance,
    ModelPi fun _ : Fin 2 ↦ ℝ, inferInstance, I₂, inferInstance, UnitAddTorus (Fin 2),
    instMet, inferInstance, inferInstance, UnitAddTorus.flatRiemannianBundle 2,
    UnitAddTorus.flatIsContinuousRiemannianBundle 2, inferInstance, f,
    inferInstance, inferInstance, nontrivial_unitAddTorus_two_shad, inferInstance, ?_,
    isAnosovDiffeo_catMapGL,
    @IsAnosovDiffeo.isTopologicalAnosov (Fin 2 → ℝ) _ _ _ _ _ I₂ _ (UnitAddTorus (Fin 2))
      instMet _ _ _ _ _ _ _ isAnosovDiffeo_catMapGL⟩
  intro hEq; have hcat : IsAnosovDiffeo I₂ f := isAnosovDiffeo_catMapGL
  rw [hEq] at hcat; exact not_isAnosovDiffeo_refl I₂ hcat

/-- `[Nontrivial]` negative witness: on any nontrivial connected metric space,
`Homeomorph.refl M` is not a topological Anosov homeomorphism. -/
theorem not_isTopologicalAnosov_refl_manifold
    {M : Type*} [MetricSpace M] [ConnectedSpace M] [Nontrivial M] :
    ¬ IsTopologicalAnosov (Homeomorph.refl M) :=
  not_isTopologicalAnosov_refl

end HyperbolicTorusShadowing

end Dynamics
