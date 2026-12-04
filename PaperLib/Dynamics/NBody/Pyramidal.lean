/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# Single Pyramidal and Bi-Pyramidal Newtonian Central Configurations

Coordinate-free definitions, structural dimension bounds, symmetry invariances, and explicit
spatial realization and separation theorems for single pyramidal, bi-pyramidal, opposite-side
bi-pyramidal, and same-side bi-pyramidal central configurations of the Newtonian $N$-body problem,
building on `Dynamics.IsCentralConfig` from `PaperLib.Dynamics.NBody.Basic`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`: positive-mass single pyramidal central
  configurations with a $2$-dimensional affine base plane spanned by the non-apex bodies and one
  off-plane apex.
- `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`: positive-mass bi-pyramidal central
  configurations with a $2$-dimensional affine base plane spanned by the non-apex bodies and two
  distinct off-plane apices.
- `PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`: positive-mass coordinate-free
  opposite-side and same-side bi-pyramidal central configurations inside a $3$-dimensional affine
  subspace $H$ containing the base plane $P$ and both apices.

## Main results

- `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig.three_le`,
  `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig.finrank_affineSpan_eq_three`,
  `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig.three_le`,
  `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig.three_le_finrank_affineSpan`: minimum body
  counts ($4$ for single pyramidal, $5$ for bi-pyramidal) and $3$-dimensional span bounds.
- `PaperLib.Dynamics.NBody.inner_sub_mul_inner_sub_congr`,
  `PaperLib.Dynamics.NBody.inner_sub_mul_inner_sub_eq_of_subspace`,
  `PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig.isBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig.isBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.isOppositeSideBiPyramidalCentralConfig_iff_of_finrank_eq_three`,
  `PaperLib.Dynamics.NBody.isSameSideBiPyramidalCentralConfig_iff_of_finrank_eq_three`:
  basepoint and unit-normal invariance, bi-pyramidal inclusions, and $3$-dimensional ambient
  characterizations.
- `PaperLib.Dynamics.NBody.isSinglePyramidalCentralConfig_comp_equiv_iff`,
  `PaperLib.Dynamics.NBody.isSinglePyramidalCentralConfig_add_const_iff`,
  `PaperLib.Dynamics.NBody.isSinglePyramidalCentralConfig_smul_iff`,
  `PaperLib.Dynamics.NBody.isSinglePyramidalCentralConfig_smul_mass_iff`,
  `PaperLib.Dynamics.NBody.isSinglePyramidalCentralConfig_comp_linearIsometry_iff`,
  `PaperLib.Dynamics.NBody.isBiPyramidalCentralConfig_comp_equiv_iff`,
  `PaperLib.Dynamics.NBody.isOppositeSideBiPyramidalCentralConfig_comp_equiv_iff`,
  `PaperLib.Dynamics.NBody.isSameSideBiPyramidalCentralConfig_comp_equiv_iff`: physical symmetry
  invariances under permutations, translations, nonzero dilations, positive mass rescalings, and
  linear isometries.
- `PaperLib.Dynamics.NBody.exists_isCentralConfig_not_isSinglePyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.exists_isCentralConfig_not_isBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.exists_isCentralConfig_not_isOppositeSideBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.exists_isCentralConfig_not_isSameSideBiPyramidalCentralConfig`,
  `PaperLib.Dynamics.NBody.exists_isCentralConfig_not_isPyramidal_fin_five`,
  `PaperLib.Dynamics.NBody.exists_isSinglePyramidalCentralConfig_fin_four`,
  `PaperLib.Dynamics.NBody.exists_isSinglePyramidal_not_isBiPyramidal_fin_four`,
  `PaperLib.Dynamics.NBody.exists_isOppositeSideBiPyramidalCentralConfig_fin_six`,
  `PaperLib.Dynamics.NBody.exists_isBiPyramidalCentralConfig_fin_six`,
  `PaperLib.Dynamics.NBody.exists_isOppositeSide_not_isSingle_not_isSameSide_fin_six`,
  `PaperLib.Dynamics.NBody.exists_isSameSideBiPyramidalCentralConfig_fin_five`:
  general separations from central configurations, $5$-body centered square, regular tetrahedron,
  regular octahedron, and $5$-body triangular same-side bipyramid witnesses in $\mathbb{R}^3$.

## References

- N. Fayçal, *On the classification of pyramidal central configurations*, Proc. Amer. Math. Soc.
  **124** (1996), no. 1, 249–258, doi:10.1090/s0002-9939-96-03135-8.
- S. Zhang and Q. Zhou, *Double pyramidal central configurations*, Phys. Lett. A **281** (2001),
  no. 4, 240–248, doi:10.1016/s0375-9601(01)00140-2.
- R. A. Battye, G. W. Gibbons, and P. M. Sutcliffe, *Central configurations in three dimensions*,
  Proc. R. Soc. Lond. Ser. A **459** (2003), no. 2032, 911–943, doi:10.1098/rspa.2002.1061.
- D. Saari, *Collisions, Rings, and Other Newtonian N-Body Problems*, CBMS Regional Conference
  Series in Mathematics **104**, American Mathematical Society, Providence, RI, 2005,
  doi:10.1090/cbms/104.
- J. Llibre, R. Moeckel, and C. Simó, *Central Configurations, Periodic Orbits, and Hamiltonian
  Systems*, Advanced Courses in Mathematics - CRM Barcelona, Birkhäuser / Springer Basel, 2015,
  doi:10.1007/978-3-0348-0933-7.
-/

public section

namespace PaperLib.Dynamics.NBody

open _root_.Dynamics

open scoped InnerProductSpace

/-! ### Affine-span dimension and transport helpers -/

section AffineHelpers

private lemma nonempty_set_of_finrank_affineSpan_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E}
    (hS : 0 < Module.finrank ℝ (affineSpan ℝ S).direction) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, direction_affineSpan, vectorSpan_empty, finrank_bot] at hS
  omega

private lemma finrank_affineSpan_image_le_one_of_card_le_two {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ι → E) (S : Finset ι) (hS : S.card ≤ 2) :
    Module.finrank ℝ (affineSpan ℝ (q '' (S : Set ι))).direction ≤ 1 := by
  classical
  rw [direction_affineSpan]
  obtain h0 | h1 | h2 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, Set.image_empty, vectorSpan_empty,
      finrank_bot]; exact zero_le_one
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha, Finset.coe_singleton, Set.image_singleton, vectorSpan_singleton, finrank_bot]
    exact zero_le_one
  · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
    rw [hab, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      vectorSpan_pair, vsub_eq_sub]
    by_cases h0 : q a - q b = 0
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton h0).le

private lemma direction_affineSpan_insert_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {p₀ x : E} (hp₀ : p₀ ∈ S) :
    (affineSpan ℝ (insert x S)).direction =
      (affineSpan ℝ S).direction ⊔ Submodule.span ℝ {x -ᵥ p₀} := by
  rw [direction_affineSpan, direction_affineSpan,
    vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_insert_of_mem x hp₀),
    vectorSpan_eq_span_vsub_set_left ℝ hp₀, Set.image_insert_eq, Submodule.span_insert]
  have hsing : Submodule.span ℝ {p₀ -ᵥ x} = Submodule.span ℝ {x -ᵥ p₀} := by
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · exact neg_vsub_eq_vsub_rev x p₀ ▸ Submodule.neg_mem _ (Submodule.subset_span rfl)
    · exact neg_vsub_eq_vsub_rev p₀ x ▸ Submodule.neg_mem _ (Submodule.subset_span rfl)
  rw [hsing, sup_comm]

private lemma finrank_sup_span_singleton_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Submodule ℝ E} (hV : 0 < Module.finrank ℝ V) {w : E} (hw : w ∉ V) :
    Module.finrank ℝ (V ⊔ Submodule.span ℝ {w} : Submodule ℝ E) = Module.finrank ℝ V + 1 := by
  have hfinV : FiniteDimensional ℝ V := Module.finite_of_finrank_pos hV
  have hw0 : w ≠ 0 := fun h ↦ hw (h ▸ V.zero_mem)
  have h1 : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 := finrank_span_singleton hw0
  have hfinw : FiniteDimensional ℝ (Submodule.span ℝ {w}) :=
    Module.finite_of_finrank_pos (by omega)
  have hinf : V ⊓ Submodule.span ℝ {w} = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hzV, hzw⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzw; obtain ⟨r, rfl⟩ := hzw
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · exfalso; apply hw; simpa [hr] using V.smul_mem r⁻¹ hzV
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {w})
  rw [hinf, finrank_bot, add_zero, h1] at hsup; exact hsup

private lemma finiteDimensional_affineSpan_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : S.Finite) :
    FiniteDimensional ℝ (affineSpan ℝ S).direction := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [AffineSubspace.span_empty, AffineSubspace.direction_bot]; infer_instance
  · rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_left ℝ hp₀]
    exact FiniteDimensional.span_of_finite ℝ (hS.image _)

private lemma affineSubspace_eq_of_le_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : AffineSubspace ℝ E} (hAB : A ≤ B)
    (hA : (A : Set E).Nonempty) [FiniteDimensional ℝ B.direction]
    (hfin : Module.finrank ℝ B.direction ≤ Module.finrank ℝ A.direction) : A = B := by
  obtain ⟨p, hp⟩ := hA
  rw [AffineSubspace.eq_iff_direction_eq_of_mem hp (hAB hp)]
  exact Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hAB) hfin

private lemma finrank_map_affineMap_of_injective {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : F →ᵃ[ℝ] E)
    (hT : Function.Injective T) (P : AffineSubspace ℝ F) :
    Module.finrank ℝ (P.map T).direction = Module.finrank ℝ P.direction := by
  rw [AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective T.linear ((AffineMap.linear_injective_iff T).mpr hT)
    P.direction).finrank_eq.symm

private lemma exists_planarSpan_map_affineMap_iff {ι F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : F →ᵃ[ℝ] E)
    (hT : Function.Injective T) (S A : Set ι) (q : ι → F) :
    (∃ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ ((T ∘ q) '' S) = P ∧ ∀ a ∈ A, (T ∘ q) a ∉ P) ↔
      (∃ P : AffineSubspace ℝ F, Module.finrank ℝ P.direction = 2 ∧
          affineSpan ℝ (q '' S) = P ∧ ∀ a ∈ A, q a ∉ P) := by
  constructor
  · rintro ⟨P', hd, hspan, hA⟩
    let P := affineSpan ℝ (q '' S)
    have hmap : P.map T = P' := by
      rw [← hspan, AffineSubspace.map_span]; congr 1; ext x; simp [Function.comp_apply]
    refine ⟨P, ?_, rfl, fun a ha hk ↦ hA a ha (hmap ▸ AffineSubspace.mem_map.mpr ⟨q a, hk, rfl⟩)⟩
    rw [← finrank_map_affineMap_of_injective T hT P, hmap, hd]
  · rintro ⟨P, hd, hspan, hA⟩
    refine ⟨P.map T, ?_, ?_, fun a ha hmem ↦ ?_⟩
    · rw [finrank_map_affineMap_of_injective T hT P, hd]
    · rw [← hspan, AffineSubspace.map_span]; congr 1; ext x; simp [Function.comp_apply]
    · obtain ⟨y, hyP, hy⟩ := AffineSubspace.mem_map.mp hmem
      exact hA a ha (hT (by simpa [Function.comp_apply] using hy) ▸ hyP)

private lemma image_comp_equiv_ne {α β : Type*} (σ : α ≃ α) (q : α → β) (k : α) :
    (q ∘ σ) '' {j | j ≠ k} = q '' {j | j ≠ σ k} := by
  ext x; simp only [Set.mem_image, Function.comp_apply]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨σ j, fun e ↦ hj (σ.injective e), h⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨σ.symm j, fun e ↦ hj (by rw [← e, σ.apply_symm_apply]), by simpa using h⟩⟩

private lemma image_comp_equiv_ne_two {α β : Type*} (σ : α ≃ α) (q : α → β) (k₁ k₂ : α) :
    (q ∘ σ) '' {j | j ≠ k₁ ∧ j ≠ k₂} = q '' {j | j ≠ σ k₁ ∧ j ≠ σ k₂} := by
  ext x; simp only [Set.mem_image, Function.comp_apply]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨σ j, ⟨fun e ↦ hj.1 (σ.injective e), fun e ↦ hj.2 (σ.injective e)⟩, h⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨σ.symm j, ⟨fun e ↦ hj.1 (by rw [← e, σ.apply_symm_apply]),
      fun e ↦ hj.2 (by rw [← e, σ.apply_symm_apply])⟩, by simpa using h⟩⟩

private noncomputable def smulAffineEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv

end AffineHelpers

/-! ### Single pyramidal and bi-pyramidal central configurations -/

section PyramidalCentralConfig

private lemma forall_pos_comp_equiv_iff {M : ℕ} (σ : Fin M ≃ Fin M) (m : Fin M → ℝ) :
    (∀ k, 0 < (m ∘ σ) k) ↔ ∀ k, 0 < m k :=
  ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

private lemma forall_pos_smul_iff {M : ℕ} {c : ℝ} (hc : 0 < c) (m : Fin M → ℝ) :
    (∀ k, 0 < (c • m) k) ↔ ∀ k, 0 < m k :=
  forall_congr' fun _ ↦ mul_pos_iff_of_pos_left hc

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An $(N + 1)$-body configuration $(m, q)$ in a real normed space $E$ is a **single pyramidal
central configuration** if all masses are strictly positive ($m_j > 0$), it is a central
configuration, and there exist a $2$-dimensional affine plane $P \subseteq E$ and an apex index
$k \in \mathrm{Fin}\,(N + 1)$ such that the remaining bodies $\{q_j \mid j \ne k\}$ affinely span
$P$ while $q_k \notin P$. -/
def IsSinglePyramidalCentralConfig (m : Fin (N + 1) → ℝ) (q : Fin (N + 1) → E) : Prop :=
  (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
    ∃ (P : AffineSubspace ℝ E) (k : Fin (N + 1)),
      Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ (q '' {j | j ≠ k}) = P ∧ q k ∉ P

/-- Characterization of `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
@[grind =]
lemma isSinglePyramidalCentralConfig_iff {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E} :
    IsSinglePyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P : AffineSubspace ℝ E) (k : Fin (N + 1)),
          Module.finrank ℝ P.direction = 2 ∧
            affineSpan ℝ (q '' {j | j ≠ k}) = P ∧ q k ∉ P := by rfl

/-- Every single pyramidal central configuration is a central configuration. -/
lemma IsSinglePyramidalCentralConfig.isCentralConfig {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E}
    (hq : IsSinglePyramidalCentralConfig m q) : IsCentralConfig m q := hq.2.1

/-- Every single pyramidal central configuration is collision-free. -/
lemma IsSinglePyramidalCentralConfig.isCollisionFree {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E}
    (hq : IsSinglePyramidalCentralConfig m q) : IsCollisionFree q := hq.2.1.isCollisionFree

/-- Existence of the $2$-dimensional base plane and off-plane apex for a single pyramidal
central configuration. -/
lemma IsSinglePyramidalCentralConfig.exists_basePlane {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E}
    (hq : IsSinglePyramidalCentralConfig m q) :
    ∃ (P : AffineSubspace ℝ E) (k : Fin (N + 1)),
      Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ (q '' {j | j ≠ k}) = P ∧ (∀ j, j ≠ k → q j ∈ P) ∧ q k ∉ P := by
  obtain ⟨P, k, hd, hspan, ha⟩ := hq.2.2
  exact ⟨P, k, hd, hspan, fun j hj ↦ hspan ▸ subset_affineSpan ℝ _ ⟨j, hj, rfl⟩, ha⟩

/-- Every single pyramidal central configuration has at least four bodies ($N \ge 3$). -/
theorem IsSinglePyramidalCentralConfig.three_le {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E}
    (hq : IsSinglePyramidalCentralConfig m q) : 3 ≤ N := by
  obtain ⟨P, k, hd, hspan, _⟩ := hq.2.2
  by_contra hlt
  let S : Finset (Fin (N + 1)) := Finset.univ.erase k
  have hS : (S : Set (Fin (N + 1))) = {j | j ≠ k} := by ext j; simp [S]
  have hScard : S.card ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
  have hle1 := finrank_affineSpan_image_le_one_of_card_le_two q S hScard
  rw [hS, hspan, hd] at hle1; omega

/-- The total affine span of a single pyramidal central configuration has $3$-dimensional
direction. -/
theorem IsSinglePyramidalCentralConfig.finrank_affineSpan_eq_three {m : Fin (N + 1) → ℝ}
    {q : Fin (N + 1) → E} (hq : IsSinglePyramidalCentralConfig m q) :
    Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction = 3 := by
  obtain ⟨P, k, hd, hspan, ha⟩ := hq.2.2
  obtain ⟨p₀, hp₀⟩ := nonempty_set_of_finrank_affineSpan_pos (by rw [hspan, hd]; norm_num)
  have hp₀P : p₀ ∈ P := hspan ▸ subset_affineSpan ℝ _ hp₀
  have hrange : Set.range q = insert (q k) (q '' {j | j ≠ k}) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ (eq_or_ne j k).elim (fun h ↦ Or.inl (by rw [← hj, h]))
      (fun h ↦ Or.inr ⟨j, h, hj⟩), fun h ↦ h.elim (fun h' ↦ ⟨k, h'.symm⟩)
      fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [hrange, direction_affineSpan_insert_eq hp₀, hspan]
  have hw : q k -ᵥ p₀ ∉ P.direction := fun hmem ↦ ha <| by
    simpa [vsub_vadd] using (AffineSubspace.vadd_mem_iff_mem_direction (q k -ᵥ p₀) hp₀P).mpr hmem
  rw [finrank_sup_span_singleton_eq (by rw [hd]; norm_num) hw, hd]

private lemma exists_singlePlane_map_affineMap_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : F →ᵃ[ℝ] E) (hT : Function.Injective T) (q : Fin (N + 1) → F) :
    (∃ (P : AffineSubspace ℝ E) (k : Fin (N + 1)), Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ ((T ∘ q) '' {j | j ≠ k}) = P ∧ (T ∘ q) k ∉ P) ↔
      (∃ (P : AffineSubspace ℝ F) (k : Fin (N + 1)), Module.finrank ℝ P.direction = 2 ∧
          affineSpan ℝ (q '' {j | j ≠ k}) = P ∧ q k ∉ P) := by
  rw [exists_comm]; conv_rhs => rw [exists_comm]
  exact exists_congr fun k ↦ by
    simpa [Set.mem_singleton_iff] using exists_planarSpan_map_affineMap_iff T hT {j | j ≠ k} {k} q

private lemma exists_biPlane_map_affineMap_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : F →ᵃ[ℝ] E) (hT : Function.Injective T) (q : Fin (N + 2) → F) :
    (∃ (P : AffineSubspace ℝ E) (k₁ k₂ : Fin (N + 2)), k₁ ≠ k₂ ∧
        Module.finrank ℝ P.direction = 2 ∧ affineSpan ℝ ((T ∘ q) '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
        (T ∘ q) k₁ ∉ P ∧ (T ∘ q) k₂ ∉ P) ↔
      (∃ (P : AffineSubspace ℝ F) (k₁ k₂ : Fin (N + 2)), k₁ ≠ k₂ ∧
          Module.finrank ℝ P.direction = 2 ∧ affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
          q k₁ ∉ P ∧ q k₂ ∉ P) := by
  rw [exists_comm]; conv_rhs => rw [exists_comm]
  refine exists_congr fun k₁ ↦ ?_; rw [exists_comm]; conv_rhs => rw [exists_comm]
  refine exists_congr fun k₂ ↦ ?_
  rw [exists_and_left]; conv_rhs => rw [exists_and_left]
  refine and_congr_right fun _ ↦ ?_
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff, and_assoc] using
    exists_planarSpan_map_affineMap_iff T hT {j | j ≠ k₁ ∧ j ≠ k₂} {k₁, k₂} q

/-- Permutation invariance of `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
theorem isSinglePyramidalCentralConfig_comp_equiv_iff (σ : Fin (N + 1) ≃ Fin (N + 1))
    {m : Fin (N + 1) → ℝ} {q : Fin (N + 1) → E} :
    IsSinglePyramidalCentralConfig (m ∘ σ) (q ∘ σ) ↔ IsSinglePyramidalCentralConfig m q := by
  rw [isSinglePyramidalCentralConfig_iff, isSinglePyramidalCentralConfig_iff,
    forall_pos_comp_equiv_iff, isCentralConfig_comp_equiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨P, k, hd, hspan, ha⟩ ↦ ?_, fun ⟨P, k, hd, hspan, ha⟩ ↦ ?_⟩
  · exact ⟨P, σ k, hd, by rw [← image_comp_equiv_ne σ q k, hspan], ha⟩
  · exact ⟨P, σ.symm k, hd, by rw [image_comp_equiv_ne, σ.apply_symm_apply, hspan],
      by simpa [Function.comp_apply] using ha⟩

/-- Translation invariance of `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
theorem isSinglePyramidalCentralConfig_add_const_iff {m : Fin (N + 1) → ℝ}
    {q : Fin (N + 1) → E} (c : E) :
    IsSinglePyramidalCentralConfig m (fun j ↦ q j + c) ↔
      IsSinglePyramidalCentralConfig m q := by
  rw [isSinglePyramidalCentralConfig_iff, isSinglePyramidalCentralConfig_iff]
  refine and_congr_right fun hm ↦ ?_
  rw [isCentralConfig_add_const_iff (totalMass_ne_zero (Nat.succ_pos N) hm)]
  refine and_congr_right fun _ ↦ ?_
  rw [show (fun j ↦ q j + c) = (AffineEquiv.vaddConst ℝ c).toAffineMap ∘ q by
    ext j; simp [vadd_eq_add, add_comm]]
  exact exists_singlePlane_map_affineMap_iff _ (AffineEquiv.vaddConst ℝ c).injective q

/-- Nonzero spatial dilation invariance of
`PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
theorem isSinglePyramidalCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin (N + 1) → ℝ}
    {q : Fin (N + 1) → E} :
    IsSinglePyramidalCentralConfig m (r • q) ↔ IsSinglePyramidalCentralConfig m q := by
  rw [isSinglePyramidalCentralConfig_iff, isSinglePyramidalCentralConfig_iff,
    isCentralConfig_smul_iff hr]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_singlePlane_map_affineMap_iff
    (smulAffineEquiv r hr : E ≃ᵃ[ℝ] E).toAffineMap (smulAffineEquiv r hr : E ≃ᵃ[ℝ] E).injective q

/-- Positive mass-rescaling invariance of
`PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
theorem isSinglePyramidalCentralConfig_smul_mass_iff {c : ℝ} (hc : 0 < c) {m : Fin (N + 1) → ℝ}
    {q : Fin (N + 1) → E} :
    IsSinglePyramidalCentralConfig (c • m) q ↔ IsSinglePyramidalCentralConfig m q := by
  simp only [isSinglePyramidalCentralConfig_iff, forall_pos_smul_iff hc,
    isCentralConfig_smul_mass_iff hc.ne']

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`. -/
theorem isSinglePyramidalCentralConfig_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin (N + 1) → ℝ}
    {q : Fin (N + 1) → F} :
    IsSinglePyramidalCentralConfig m (ι ∘ q) ↔ IsSinglePyramidalCentralConfig m q := by
  rw [isSinglePyramidalCentralConfig_iff, isSinglePyramidalCentralConfig_iff,
    isCentralConfig_comp_linearIsometry_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_singlePlane_map_affineMap_iff ι.toLinearMap.toAffineMap ι.injective q

/-- An $(N + 2)$-body configuration $(m, q)$ in a real normed space $E$ is a **bi-pyramidal
central configuration** if all masses are strictly positive ($m_j > 0$), it is a central
configuration, and there exist a $2$-dimensional affine plane $P \subseteq E$ and two distinct
apex indices $k_1 \ne k_2$ in $\mathrm{Fin}\,(N + 2)$ such that the remaining bodies
$\{q_j \mid j \ne k_1, j \ne k_2\}$ affinely span $P$ while $q_{k_1}, q_{k_2} \notin P$. -/
def IsBiPyramidalCentralConfig (m : Fin (N + 2) → ℝ) (q : Fin (N + 2) → E) : Prop :=
  (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
    ∃ (P : AffineSubspace ℝ E) (k₁ k₂ : Fin (N + 2)),
      k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧ q k₁ ∉ P ∧ q k₂ ∉ P

/-- Characterization of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
@[grind =]
lemma isBiPyramidalCentralConfig_iff {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P : AffineSubspace ℝ E) (k₁ k₂ : Fin (N + 2)),
          k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
            affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧ q k₁ ∉ P ∧ q k₂ ∉ P := by rfl

/-- Every bi-pyramidal central configuration is a central configuration. -/
lemma IsBiPyramidalCentralConfig.isCentralConfig {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E}
    (hq : IsBiPyramidalCentralConfig m q) : IsCentralConfig m q := hq.2.1

/-- Every bi-pyramidal central configuration is collision-free. -/
lemma IsBiPyramidalCentralConfig.isCollisionFree {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E}
    (hq : IsBiPyramidalCentralConfig m q) : IsCollisionFree q := hq.2.1.isCollisionFree

/-- Existence of the $2$-dimensional base plane and two distinct off-plane apices for a
bi-pyramidal central configuration. -/
lemma IsBiPyramidalCentralConfig.exists_basePlane {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E}
    (hq : IsBiPyramidalCentralConfig m q) :
    ∃ (P : AffineSubspace ℝ E) (k₁ k₂ : Fin (N + 2)),
      k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
        affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
        (∀ j, j ≠ k₁ → j ≠ k₂ → q j ∈ P) ∧ q k₁ ∉ P ∧ q k₂ ∉ P := by
  obtain ⟨P, k₁, k₂, hne, hd, hspan, ha₁, ha₂⟩ := hq.2.2
  exact ⟨P, k₁, k₂, hne, hd, hspan, fun j hj₁ hj₂ ↦
    hspan ▸ subset_affineSpan ℝ _ ⟨j, ⟨hj₁, hj₂⟩, rfl⟩, ha₁, ha₂⟩

/-- Every bi-pyramidal central configuration has at least five bodies ($N \ge 3$). -/
theorem IsBiPyramidalCentralConfig.three_le {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E}
    (hq : IsBiPyramidalCentralConfig m q) : 3 ≤ N := by
  obtain ⟨P, k₁, k₂, hne, hd, hspan, _⟩ := hq.2.2
  by_contra hlt
  let S : Finset (Fin (N + 2)) := (Finset.univ.erase k₁).erase k₂
  have hS : (S : Set (Fin (N + 2))) = {j | j ≠ k₁ ∧ j ≠ k₂} := by ext j; simp [S]
  have hk₂ : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  have hScard : S.card ≤ 2 := by
    rw [Finset.card_erase_of_mem hk₂, Finset.card_erase_of_mem (Finset.mem_univ k₁),
      Finset.card_fin]; omega
  have hle1 := finrank_affineSpan_image_le_one_of_card_le_two q S hScard
  rw [hS, hspan, hd] at hle1; omega

/-- The total affine span of a bi-pyramidal central configuration has direction of dimension at
least $3$. -/
theorem IsBiPyramidalCentralConfig.three_le_finrank_affineSpan {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsBiPyramidalCentralConfig m q) :
    3 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction := by
  obtain ⟨P, k₁, k₂, _, hd, hspan, ha₁, _⟩ := hq.2.2
  obtain ⟨p₀, hp₀⟩ := nonempty_set_of_finrank_affineSpan_pos (by rw [hspan, hd]; norm_num)
  have hp₀P : p₀ ∈ P := hspan ▸ subset_affineSpan ℝ _ hp₀
  have hleA : affineSpan ℝ (insert (q k₁) (q '' {j | j ≠ k₁ ∧ j ≠ k₂})) ≤
      affineSpan ℝ (Set.range q) :=
    affineSpan_mono ℝ (by rintro x (rfl | ⟨j, _, rfl⟩) <;> exact ⟨_, rfl⟩)
  have hw : q k₁ -ᵥ p₀ ∉ P.direction := fun hmem ↦ ha₁ <| by
    simpa [vsub_vadd] using (AffineSubspace.vadd_mem_iff_mem_direction (q k₁ -ᵥ p₀) hp₀P).mpr hmem
  have hfin3 : Module.finrank ℝ
      (affineSpan ℝ (insert (q k₁) (q '' {j | j ≠ k₁ ∧ j ≠ k₂}))).direction = 3 := by
    rw [direction_affineSpan_insert_eq hp₀, hspan,
      finrank_sup_span_singleton_eq (by rw [hd]; norm_num) hw, hd]
  have hfin_all : FiniteDimensional ℝ (affineSpan ℝ (Set.range q)).direction :=
    finiteDimensional_affineSpan_of_finite (Set.finite_range q)
  rw [← hfin3]; exact Submodule.finrank_mono (AffineSubspace.direction_le hleA)

/-- Permutation invariance of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
theorem isBiPyramidalCentralConfig_comp_equiv_iff (σ : Fin (N + 2) ≃ Fin (N + 2))
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsBiPyramidalCentralConfig (m ∘ σ) (q ∘ σ) ↔ IsBiPyramidalCentralConfig m q := by
  rw [isBiPyramidalCentralConfig_iff, isBiPyramidalCentralConfig_iff,
    forall_pos_comp_equiv_iff, isCentralConfig_comp_equiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨P, k₁, k₂, hne, hd, hspan, ha₁, ha₂⟩ ↦ ?_,
      fun ⟨P, k₁, k₂, hne, hd, hspan, ha₁, ha₂⟩ ↦ ?_⟩
  · exact ⟨P, σ k₁, σ k₂, σ.injective.ne hne, hd,
      by rw [← image_comp_equiv_ne_two σ q k₁ k₂, hspan], ha₁, ha₂⟩
  · exact ⟨P, σ.symm k₁, σ.symm k₂, σ.symm.injective.ne hne, hd,
      by rw [image_comp_equiv_ne_two, σ.apply_symm_apply, σ.apply_symm_apply, hspan],
      by simpa [Function.comp_apply] using ha₁, by simpa [Function.comp_apply] using ha₂⟩

/-- Translation invariance of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
theorem isBiPyramidalCentralConfig_add_const_iff {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (c : E) :
    IsBiPyramidalCentralConfig m (fun j ↦ q j + c) ↔ IsBiPyramidalCentralConfig m q := by
  rw [isBiPyramidalCentralConfig_iff, isBiPyramidalCentralConfig_iff]
  refine and_congr_right fun hm ↦ ?_
  rw [isCentralConfig_add_const_iff (totalMass_ne_zero (Nat.succ_pos (N + 1)) hm)]
  refine and_congr_right fun _ ↦ ?_
  rw [show (fun j ↦ q j + c) = (AffineEquiv.vaddConst ℝ c).toAffineMap ∘ q by
    ext j; simp [vadd_eq_add, add_comm]]
  exact exists_biPlane_map_affineMap_iff _ (AffineEquiv.vaddConst ℝ c).injective q

/-- Nonzero spatial dilation invariance of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
theorem isBiPyramidalCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} :
    IsBiPyramidalCentralConfig m (r • q) ↔ IsBiPyramidalCentralConfig m q := by
  rw [isBiPyramidalCentralConfig_iff, isBiPyramidalCentralConfig_iff, isCentralConfig_smul_iff hr]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_biPlane_map_affineMap_iff
    (smulAffineEquiv r hr : E ≃ᵃ[ℝ] E).toAffineMap (smulAffineEquiv r hr : E ≃ᵃ[ℝ] E).injective q

/-- Positive mass-rescaling invariance of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
theorem isBiPyramidalCentralConfig_smul_mass_iff {c : ℝ} (hc : 0 < c) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} :
    IsBiPyramidalCentralConfig (c • m) q ↔ IsBiPyramidalCentralConfig m q := by
  simp only [isBiPyramidalCentralConfig_iff, forall_pos_smul_iff hc,
    isCentralConfig_smul_mass_iff hc.ne']

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`. -/
theorem isBiPyramidalCentralConfig_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → F} :
    IsBiPyramidalCentralConfig m (ι ∘ q) ↔ IsBiPyramidalCentralConfig m q := by
  rw [isBiPyramidalCentralConfig_iff, isBiPyramidalCentralConfig_iff,
    isCentralConfig_comp_linearIsometry_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_biPlane_map_affineMap_iff ι.toLinearMap.toAffineMap ι.injective q

end PyramidalCentralConfig

/-! ### Opposite-side and same-side bi-pyramidal central configurations -/

section SidedBiPyramidalCentralConfig

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Independence of the signed-height product
$\langle x - p_0, u \rangle \langle y - p_0, u \rangle$ from the choice of basepoint $p_1 \in P$
and orientation $\pm u$ when $P \subseteq \{z \in E \mid \langle z - p_0, u \rangle = 0\}$. -/
theorem inner_sub_mul_inner_sub_congr {P : AffineSubspace ℝ E} {p₀ p₁ u : E}
    (hP : ∀ x ∈ P, ⟪x - p₀, u⟫_ℝ = 0) (hp₁ : p₁ ∈ P) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x y : E) :
    ⟪x - p₁, s • u⟫_ℝ * ⟪y - p₁, s • u⟫_ℝ = ⟪x - p₀, u⟫_ℝ * ⟪y - p₀, u⟫_ℝ := by
  have hp : ⟪p₁ - p₀, u⟫_ℝ = 0 := hP p₁ hp₁
  have hsub : ∀ z : E, ⟪z - p₁, u⟫_ℝ = ⟪z - p₀, u⟫_ℝ := fun z ↦ by
    rw [show z - p₁ = (z - p₀) - (p₁ - p₀) by abel, inner_sub_left, hp, sub_zero]
  rw [real_inner_smul_right, real_inner_smul_right, hsub x, hsub y]
  rcases hs with rfl | rfl <;> ring

/-- Uniqueness up to sign of the unit normal and invariance of the signed-height product for any
two presentations $(p_0, u_0)$ and $(p_1, u_1)$ of an affine plane $P$ inside a $3$-dimensional
affine subspace $H \supseteq P$. -/
theorem inner_sub_mul_inner_sub_eq_of_subspace {P H : AffineSubspace ℝ E} (hPH : P ≤ H)
    {p₀ p₁ u₀ u₁ : E} (hp₀ : p₀ ∈ P) (hp₁ : p₁ ∈ P) (hu₀H : u₀ ∈ H.direction)
    (hu₁H : u₁ ∈ H.direction) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hP₀ : ∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u₀⟫_ℝ = 0)
    (hP₁ : ∀ x ∈ H, x ∈ P ↔ ⟪x - p₁, u₁⟫_ℝ = 0) :
    (u₁ = u₀ ∨ u₁ = -u₀) ∧
      ∀ x y : E, ⟪x - p₁, u₁⟫_ℝ * ⟪y - p₁, u₁⟫_ℝ = ⟪x - p₀, u₀⟫_ℝ * ⟪y - p₀, u₀⟫_ℝ := by
  let w : E := u₁ - ⟪u₁, u₀⟫_ℝ • u₀
  have hw_u₀ : ⟪w, u₀⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
      sub_self]
  have hwH : w ∈ H.direction := H.direction.sub_mem hu₁H (H.direction.smul_mem _ hu₀H)
  have hmemP : w +ᵥ p₀ ∈ P := (hP₀ (w +ᵥ p₀)
    ((AffineSubspace.vadd_mem_iff_mem_direction w (hPH hp₀)).mpr hwH)).mpr
      (by simpa [vadd_eq_add, add_sub_cancel_right] using hw_u₀)
  have hw_u₁ : ⟪w, u₁⟫_ℝ = 0 := by
    have hwP : w ∈ P.direction := by
      simpa [vsub_vadd] using AffineSubspace.vsub_mem_direction hmemP hp₀
    simpa [vadd_eq_add, add_sub_cancel_right] using
      (hP₁ (w +ᵥ p₁) ((AffineSubspace.vadd_mem_iff_mem_direction w (hPH hp₁)).mpr hwH)).mp
        ((AffineSubspace.vadd_mem_iff_mem_direction w hp₁).mpr hwP)
  have hw0 : w = 0 := inner_self_eq_zero.mp <| by
    calc ⟪w, w⟫_ℝ = ⟪w, u₁ - ⟪u₁, u₀⟫_ℝ • u₀⟫_ℝ := rfl
      _ = ⟪w, u₁⟫_ℝ - ⟪u₁, u₀⟫_ℝ * ⟪w, u₀⟫_ℝ := by rw [inner_sub_right, real_inner_smul_right]
      _ = 0 := by rw [hw_u₁, hw_u₀, mul_zero, sub_zero]
  have hu₁_eq : u₁ = ⟪u₁, u₀⟫_ℝ • u₀ := sub_eq_zero.mp hw0
  have habs : |⟪u₁, u₀⟫_ℝ| = 1 := by
    have hn := (congrArg norm hu₁_eq).symm
    rwa [norm_smul, Real.norm_eq_abs, hu₀, hu₁, mul_one] at hn
  rcases abs_eq zero_le_one |>.mp habs with hc | hc
  · refine ⟨Or.inl (by rw [hu₁_eq, hc, one_smul]), fun x y ↦ by
      rw [hu₁_eq, hc]
      exact inner_sub_mul_inner_sub_congr (fun z hz ↦ (hP₀ z (hPH hz)).mp hz) hp₁ (Or.inl rfl) x y⟩
  · refine ⟨Or.inr (by rw [hu₁_eq, hc, neg_one_smul]), fun x y ↦ by
      rw [hu₁_eq, hc]
      exact inner_sub_mul_inner_sub_congr (fun z hz ↦ (hP₀ z (hPH hz)).mp hz) hp₁ (Or.inr rfl) x y⟩

private def IsSidedBiPyramidalGeom (opp : Bool) (q : Fin (N + 2) → E) : Prop :=
  ∃ (P H : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
    k₁ ≠ k₂ ∧ P ≤ H ∧ Module.finrank ℝ P.direction = 2 ∧ Module.finrank ℝ H.direction = 3 ∧
      affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
      q k₁ ∈ H ∧ q k₂ ∈ H ∧ p₀ ∈ P ∧ u ∈ H.direction ∧ ‖u‖ = 1 ∧
      (∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
      if opp then ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ < 0
      else 0 < ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ

private lemma isSidedBiPyramidalGeom_isBiPyramidal {opp : Bool} {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hm : ∀ k, 0 < m k) (hcc : IsCentralConfig m q)
    (hs : IsSidedBiPyramidalGeom opp q) : IsBiPyramidalCentralConfig m q := by
  rcases hs with ⟨P, _, p₀, u, k₁, k₂, hne, _, hdP, _, hspan, hk₁H, hk₂H, _, _, _, hmem, hprod⟩
  refine ⟨hm, hcc, P, k₁, k₂, hne, hdP, hspan, fun hk₁ ↦ ?_, fun hk₂ ↦ ?_⟩
  · rw [(hmem (q k₁) hk₁H).mp hk₁, zero_mul] at hprod; cases opp <;> simp at hprod
  · rw [(hmem (q k₂) hk₂H).mp hk₂, mul_zero] at hprod; cases opp <;> simp at hprod

private lemma isSidedBiPyramidalGeom_finrank_eq_three {opp : Bool} {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hm : ∀ k, 0 < m k) (hcc : IsCentralConfig m q)
    (hs : IsSidedBiPyramidalGeom opp q) :
    Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction = 3 := by
  have hge3 := (isSidedBiPyramidalGeom_isBiPyramidal hm hcc hs).three_le_finrank_affineSpan
  rcases hs with ⟨_, H, _, _, k₁, k₂, _, hPH, _, hdH, hspan, hk₁H, hk₂H, _⟩
  have hsub : Set.range q ⊆ (H : Set E) := by
    rintro _ ⟨j, rfl⟩
    by_cases hj₁ : j = k₁; · simpa [hj₁] using hk₁H
    · by_cases hj₂ : j = k₂; · simpa [hj₂] using hk₂H
      · exact hPH (hspan ▸ subset_affineSpan ℝ _ ⟨j, ⟨hj₁, hj₂⟩, rfl⟩)
  have hfinH : FiniteDimensional ℝ H.direction :=
    Module.finite_of_finrank_pos (by rw [hdH]; norm_num)
  have hle3 : Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction ≤ 3 := by
    rw [← hdH]; exact Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_le.mpr hsub))
  omega

private lemma isSidedBiPyramidalGeom_iff_of_finrank_eq_three {opp : Bool}
    (hE : Module.finrank ℝ E = 3) {q : Fin (N + 2) → E} :
    IsSidedBiPyramidalGeom opp q ↔
      ∃ (P : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
        k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
          affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧ p₀ ∈ P ∧ ‖u‖ = 1 ∧
          (∀ x, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
          if opp then ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ < 0
          else 0 < ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ := by
  constructor
  · rintro ⟨P, H, p₀, u, k₁, k₂, hne, hPH, hdP, hdH, hspan, _, _, hp₀, _, hu, hmem, hprod⟩
    have hfinTop : FiniteDimensional ℝ (⊤ : AffineSubspace ℝ E).direction :=
      Module.finite_of_finrank_pos (by rw [AffineSubspace.direction_top, finrank_top, hE]; norm_num)
    have hHtop : H = ⊤ := affineSubspace_eq_of_le_of_finrank_eq le_top ⟨p₀, hPH hp₀⟩ (by
      rw [AffineSubspace.direction_top, finrank_top, hE, hdH])
    exact ⟨P, p₀, u, k₁, k₂, hne, hdP, hspan, hp₀, hu, fun x ↦ hmem x (by simp [hHtop]), hprod⟩
  · rintro ⟨P, p₀, u, k₁, k₂, hne, hdP, hspan, hp₀, hu, hmem, hprod⟩
    refine ⟨P, ⊤, p₀, u, k₁, k₂, hne, le_top, hdP,
      by rw [AffineSubspace.direction_top, finrank_top, hE], hspan,
      AffineSubspace.mem_top ℝ E (q k₁), AffineSubspace.mem_top ℝ E (q k₂), hp₀,
      by rw [AffineSubspace.direction_top]; exact Submodule.mem_top, hu, fun x _ ↦ hmem x, hprod⟩

private lemma isSidedBiPyramidalGeom_comp_equiv_iff {opp : Bool}
    (σ : Fin (N + 2) ≃ Fin (N + 2)) {q : Fin (N + 2) → E} :
    IsSidedBiPyramidalGeom opp (q ∘ σ) ↔ IsSidedBiPyramidalGeom opp q := by
  constructor
  · rintro ⟨P, H, p₀, u, k₁, k₂, hne, hPH, hdP, hdH, hspan, hk₁H, hk₂H, hp₀, huH, hu,
      hmem, hprod⟩
    exact ⟨P, H, p₀, u, σ k₁, σ k₂, σ.injective.ne hne, hPH, hdP, hdH,
      by rw [← image_comp_equiv_ne_two σ q k₁ k₂, hspan], hk₁H, hk₂H, hp₀, huH, hu, hmem, hprod⟩
  · rintro ⟨P, H, p₀, u, k₁, k₂, hne, hPH, hdP, hdH, hspan, hk₁H, hk₂H, hp₀, huH, hu,
      hmem, hprod⟩
    exact ⟨P, H, p₀, u, σ.symm k₁, σ.symm k₂, σ.symm.injective.ne hne, hPH, hdP, hdH,
      by rw [image_comp_equiv_ne_two, σ.apply_symm_apply, σ.apply_symm_apply, hspan],
      by simpa [Function.comp_apply] using hk₁H, by simpa [Function.comp_apply] using hk₂H,
      hp₀, huH, hu, hmem, by simpa [Function.comp_apply] using hprod⟩

private lemma isSidedBiPyramidalGeom_map_scaled {opp : Bool} (T : E ≃ᵃ[ℝ] E) {r : ℝ}
    (hr : r ≠ 0) (hlin : ∀ v : E, T.linear v = r • v) {q : Fin (N + 2) → E} :
    IsSidedBiPyramidalGeom opp q → IsSidedBiPyramidalGeom opp (T ∘ q) := by
  rintro ⟨P, H, p₀, u, k₁, k₂, hne, hPH, hdP, hdH, hspan, hk₁H, hk₂H, hp₀, huH, hu, hmem, hprod⟩
  have hsub : ∀ a b : E, T a - T b = r • (a - b) := fun a b ↦
    (AffineMap.linear_apply_vsub T.toAffineMap a b).symm.trans (hlin (a -ᵥ b))
  refine ⟨P.map T.toAffineMap, H.map T.toAffineMap, T p₀, u, k₁, k₂, hne,
    AffineSubspace.map_mono T.toAffineMap hPH, ?_, ?_, ?_,
    AffineSubspace.mem_map.mpr ⟨q k₁, hk₁H, rfl⟩, AffineSubspace.mem_map.mpr ⟨q k₂, hk₂H, rfl⟩,
    AffineSubspace.mem_map.mpr ⟨p₀, hp₀, rfl⟩, ?_, hu, fun x hx ↦ ?_, ?_⟩
  · rw [finrank_map_affineMap_of_injective _ T.injective, hdP]
  · rw [finrank_map_affineMap_of_injective _ T.injective, hdH]
  · rw [← hspan, AffineSubspace.map_span]; congr 1; ext x; simp [Function.comp_apply]
  · rw [AffineSubspace.map_direction]
    exact ⟨r⁻¹ • u, H.direction.smul_mem r⁻¹ huH, by simp [hlin, smul_smul, hr]⟩
  · obtain ⟨y, hyH, rfl⟩ := AffineSubspace.mem_map.mp hx
    change (T.toAffineMap y ∈ P.map T.toAffineMap ↔ ⟪T y - T p₀, u⟫_ℝ = 0)
    rw [AffineSubspace.mem_map, hsub y p₀, real_inner_smul_left]
    refine ⟨fun ⟨z, hzP, hzy⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · have hyz : y = z := T.injective hzy.symm
      rw [← hyz] at hzP; rw [(hmem y hyH).mp hzP, mul_zero]
    · rw [mul_eq_zero, or_iff_right hr] at h0; exact ⟨y, (hmem y hyH).mpr h0, rfl⟩
  · have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    cases opp <;> simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte] at hprod ⊢ <;>
      rw [hsub (q k₁) p₀, hsub (q k₂) p₀, real_inner_smul_left, real_inner_smul_left] <;> nlinarith

private lemma isSidedBiPyramidalGeom_add_const_iff {opp : Bool} {q : Fin (N + 2) → E} (c : E) :
    IsSidedBiPyramidalGeom opp (fun j ↦ q j + c) ↔ IsSidedBiPyramidalGeom opp q := by
  have heq : (fun j ↦ q j + c) = (AffineEquiv.vaddConst ℝ c : E → E) ∘ q := by
    ext j; simp [vadd_eq_add, add_comm]
  refine ⟨fun h ↦ ?_, fun h ↦
    heq ▸ isSidedBiPyramidalGeom_map_scaled (AffineEquiv.vaddConst ℝ c) one_ne_zero (by simp) h⟩
  have hinv : (AffineEquiv.vaddConst ℝ (-c) : E → E) ∘ (fun j ↦ q j + c) = q := by
    ext j; simp [vadd_eq_add]
  exact hinv ▸ isSidedBiPyramidalGeom_map_scaled (AffineEquiv.vaddConst ℝ (-c)) one_ne_zero
    (by simp) h

private lemma isSidedBiPyramidalGeom_smul_iff {opp : Bool} {r : ℝ} (hr : r ≠ 0)
    {q : Fin (N + 2) → E} :
    IsSidedBiPyramidalGeom opp (r • q) ↔ IsSidedBiPyramidalGeom opp q := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isSidedBiPyramidalGeom_map_scaled (smulAffineEquiv r hr) hr (fun _ ↦ rfl) h⟩
  have hinv : (smulAffineEquiv r⁻¹ (inv_ne_zero hr) : E → E) ∘ (r • q) = q := by
    ext j; simp [smulAffineEquiv, hr]
  exact hinv ▸ isSidedBiPyramidalGeom_map_scaled (smulAffineEquiv r⁻¹ (inv_ne_zero hr))
    (inv_ne_zero hr) (fun _ ↦ rfl) h

private lemma isSidedBiPyramidalGeom_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {opp : Bool} (ι : F →ₗᵢ[ℝ] E)
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → F} (hm : ∀ k, 0 < m k)
    (hcc : IsCentralConfig m q) :
    IsSidedBiPyramidalGeom opp (ι ∘ q) ↔ IsSidedBiPyramidalGeom opp q := by
  have hmem_map : ∀ (A : AffineSubspace ℝ F) (x : F),
      ι x ∈ A.map ι.toLinearMap.toAffineMap ↔ x ∈ A := fun A x ↦ by
    simp [AffineSubspace.mem_map, ι.injective.eq_iff]
  constructor
  · intro hs
    have hfin3 : Module.finrank ℝ (affineSpan ℝ (Set.range (ι ∘ q))).direction = 3 :=
      isSidedBiPyramidalGeom_finrank_eq_three hm
        ((isCentralConfig_comp_linearIsometry_iff ι).mpr hcc) hs
    rcases hs with ⟨P', H', p₀', u', k₁, k₂, hne, hPH', hdP', hdH', hspan', hk₁H', hk₂H',
      hp₀', huH', hu', hmem', hprod'⟩
    let P := affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂})
    let H := affineSpan ℝ (Set.range q)
    have hmapP : P.map ι.toLinearMap.toAffineMap = P' := by
      rw [← hspan', AffineSubspace.map_span]; congr 1; ext x; simp [Function.comp_apply]
    have hmapH : H.map ι.toLinearMap.toAffineMap = H' := by
      have hfinH' : FiniteDimensional ℝ H'.direction :=
        Module.finite_of_finrank_pos (by rw [hdH']; norm_num)
      refine affineSubspace_eq_of_le_of_finrank_eq (by
        rw [AffineSubspace.map_span]; refine affineSpan_le.mpr ?_; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        by_cases hj₁ : j = k₁; · simpa [hj₁] using hk₁H'
        · by_cases hj₂ : j = k₂; · simpa [hj₂] using hk₂H'
          · exact hPH' (hspan' ▸ subset_affineSpan ℝ _ ⟨j, ⟨hj₁, hj₂⟩, rfl⟩))
        (by rw [AffineSubspace.map_span]
            exact ⟨ι (q 0), subset_affineSpan ℝ _ ⟨q 0, ⟨0, rfl⟩, rfl⟩⟩)
        (by rw [AffineSubspace.map_span, show (ι.toLinearMap.toAffineMap '' Set.range q) =
          Set.range (ι ∘ q) by ext x; simp, hdH', hfin3])
    obtain ⟨p₀, hp₀, rfl⟩ := AffineSubspace.mem_map.mp (hmapP ▸ hp₀')
    have hu_mem : u' ∈ (H.map ι.toLinearMap.toAffineMap).direction := hmapH ▸ huH'
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear, Submodule.mem_map] at hu_mem
    obtain ⟨u, huH, rfl⟩ := hu_mem
    refine ⟨P, H, p₀, u, k₁, k₂, hne, affineSpan_mono ℝ (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩),
      ?_, ?_, rfl, subset_affineSpan ℝ _ ⟨k₁, rfl⟩, subset_affineSpan ℝ _ ⟨k₂, rfl⟩, hp₀, huH,
      by simpa using hu', fun x hxH ↦ ?_, ?_⟩
    · rw [← finrank_map_affineMap_of_injective ι.toLinearMap.toAffineMap ι.injective P, hmapP, hdP']
    · rw [← finrank_map_affineMap_of_injective ι.toLinearMap.toAffineMap ι.injective H, hmapH, hdH']
    · have hx_iff := hmem' (ι x) (hmapH ▸ (hmem_map H x).mpr hxH)
      change ι x ∈ P' ↔ _ at hx_iff; rw [← hmapP, hmem_map P x] at hx_iff
      simpa [← map_sub, ι.inner_map_map] using hx_iff
    · cases opp <;> simpa [← map_sub, ι.inner_map_map] using hprod'
  · rintro ⟨P, H, p₀, u, k₁, k₂, hne, hPH, hdP, hdH, hspan, hk₁H, hk₂H, hp₀, huH, hu,
      hmem, hprod⟩
    refine ⟨P.map ι.toLinearMap.toAffineMap, H.map ι.toLinearMap.toAffineMap, ι p₀, ι u, k₁, k₂,
      hne, AffineSubspace.map_mono _ hPH,
      by rw [finrank_map_affineMap_of_injective _ ι.injective P, hdP],
      by rw [finrank_map_affineMap_of_injective _ ι.injective H, hdH],
      by rw [← hspan, AffineSubspace.map_span]; congr 1; ext x; simp [Function.comp_apply],
      (hmem_map H (q k₁)).mpr hk₁H, (hmem_map H (q k₂)).mpr hk₂H, (hmem_map P p₀).mpr hp₀,
      by rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]
         exact Submodule.mem_map_of_mem huH,
      by simpa using hu, fun x hx ↦ by
        obtain ⟨y, hyH, rfl⟩ := AffineSubspace.mem_map.mp hx
        simpa [← map_sub, ι.inner_map_map, hmem_map P y] using hmem y hyH,
      by cases opp <;> simpa [Function.comp_apply, ← map_sub, ι.inner_map_map] using hprod⟩

/-- An $(N + 2)$-body configuration $(m, q)$ on a real inner-product space $E$ is an
**opposite-side bi-pyramidal central configuration** if all masses are strictly positive
($m_j > 0$), it is a central configuration, and there exist a $2$-dimensional affine base plane $P$,
a $3$-dimensional affine subspace $H \supseteq P$, a basepoint $p_0 \in P$, a unit normal
$u \in \mathrm{dir}(H)$ ($\|u\| = 1$), and two distinct apices $k_1 \ne k_2$ such that the remaining
bodies span $P$, $q_{k_1}, q_{k_2} \in H$, $P = \{x \in H \mid \langle x - p_0, u \rangle = 0\}$,
and $\langle q_{k_1} - p_0, u \rangle \langle q_{k_2} - p_0, u \rangle < 0$. -/
def IsOppositeSideBiPyramidalCentralConfig (m : Fin (N + 2) → ℝ) (q : Fin (N + 2) → E) : Prop :=
  (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
    ∃ (P H : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
      k₁ ≠ k₂ ∧ P ≤ H ∧ Module.finrank ℝ P.direction = 2 ∧ Module.finrank ℝ H.direction = 3 ∧
        affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
        q k₁ ∈ H ∧ q k₂ ∈ H ∧ p₀ ∈ P ∧ u ∈ H.direction ∧ ‖u‖ = 1 ∧
        (∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
        ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ < 0

private lemma isOppositeSide_iff_sidedGeom {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧ IsSidedBiPyramidalGeom true q := by rfl

/-- Characterization of `PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
@[grind =]
lemma isOppositeSideBiPyramidalCentralConfig_iff {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P H : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
          k₁ ≠ k₂ ∧ P ≤ H ∧ Module.finrank ℝ P.direction = 2 ∧ Module.finrank ℝ H.direction = 3 ∧
            affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
            q k₁ ∈ H ∧ q k₂ ∈ H ∧ p₀ ∈ P ∧ u ∈ H.direction ∧ ‖u‖ = 1 ∧
            (∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
            ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ < 0 := by rfl

/-- Every opposite-side bi-pyramidal central configuration is a central configuration. -/
lemma IsOppositeSideBiPyramidalCentralConfig.isCentralConfig {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsOppositeSideBiPyramidalCentralConfig m q) :
    IsCentralConfig m q := hq.2.1

/-- Every opposite-side bi-pyramidal central configuration is collision-free. -/
lemma IsOppositeSideBiPyramidalCentralConfig.isCollisionFree {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsOppositeSideBiPyramidalCentralConfig m q) :
    IsCollisionFree q := hq.2.1.isCollisionFree

/-- Every opposite-side bi-pyramidal central configuration is a bi-pyramidal central
configuration. -/
theorem IsOppositeSideBiPyramidalCentralConfig.isBiPyramidalCentralConfig {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsOppositeSideBiPyramidalCentralConfig m q) :
    IsBiPyramidalCentralConfig m q :=
  isSidedBiPyramidalGeom_isBiPyramidal hq.1 hq.2.1 (isOppositeSide_iff_sidedGeom.mp hq).2.2

/-- The total affine span of an opposite-side bi-pyramidal central configuration has
$3$-dimensional direction. -/
theorem IsOppositeSideBiPyramidalCentralConfig.finrank_affineSpan_eq_three {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsOppositeSideBiPyramidalCentralConfig m q) :
    Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction = 3 :=
  isSidedBiPyramidalGeom_finrank_eq_three hq.1 hq.2.1 (isOppositeSide_iff_sidedGeom.mp hq).2.2

/-- When `Module.finrank ℝ E = 3`, opposite-side bi-pyramidal central configurations are
characterized directly by an ambient hyperplane equation
$P = \{x \in E \mid \langle x - p_0, u \rangle = 0\}$. -/
theorem isOppositeSideBiPyramidalCentralConfig_iff_of_finrank_eq_three
    (hE : Module.finrank ℝ E = 3) {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
          k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
            affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧ p₀ ∈ P ∧ ‖u‖ = 1 ∧
            (∀ x, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
            ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ < 0 := by
  rw [isOppositeSide_iff_sidedGeom]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    isSidedBiPyramidalGeom_iff_of_finrank_eq_three hE

/-- Permutation invariance of
`PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
theorem isOppositeSideBiPyramidalCentralConfig_comp_equiv_iff (σ : Fin (N + 2) ≃ Fin (N + 2))
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig (m ∘ σ) (q ∘ σ) ↔
      IsOppositeSideBiPyramidalCentralConfig m q := by
  rw [isOppositeSide_iff_sidedGeom, isOppositeSide_iff_sidedGeom,
    forall_pos_comp_equiv_iff, isCentralConfig_comp_equiv_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ isSidedBiPyramidalGeom_comp_equiv_iff σ

/-- Translation invariance of `PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
theorem isOppositeSideBiPyramidalCentralConfig_add_const_iff {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (c : E) :
    IsOppositeSideBiPyramidalCentralConfig m (fun j ↦ q j + c) ↔
      IsOppositeSideBiPyramidalCentralConfig m q := by
  rw [isOppositeSide_iff_sidedGeom, isOppositeSide_iff_sidedGeom]
  refine and_congr_right fun hm ↦ ?_
  rw [isCentralConfig_add_const_iff (totalMass_ne_zero (Nat.succ_pos (N + 1)) hm)]
  exact and_congr_right fun _ ↦ isSidedBiPyramidalGeom_add_const_iff c

/-- Nonzero spatial dilation invariance of
`PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
theorem isOppositeSideBiPyramidalCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig m (r • q) ↔
      IsOppositeSideBiPyramidalCentralConfig m q := by
  rw [isOppositeSide_iff_sidedGeom, isOppositeSide_iff_sidedGeom, isCentralConfig_smul_iff hr]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ isSidedBiPyramidalGeom_smul_iff hr

/-- Positive mass-rescaling invariance of
`PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
theorem isOppositeSideBiPyramidalCentralConfig_smul_mass_iff {c : ℝ} (hc : 0 < c)
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsOppositeSideBiPyramidalCentralConfig (c • m) q ↔
      IsOppositeSideBiPyramidalCentralConfig m q := by
  simp only [isOppositeSideBiPyramidalCentralConfig_iff, forall_pos_smul_iff hc,
    isCentralConfig_smul_mass_iff hc.ne']

/-- Linear-isometry invariance of
`PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`. -/
theorem isOppositeSideBiPyramidalCentralConfig_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → F} :
    IsOppositeSideBiPyramidalCentralConfig m (ι ∘ q) ↔
      IsOppositeSideBiPyramidalCentralConfig m q := by
  rw [isOppositeSide_iff_sidedGeom, isOppositeSide_iff_sidedGeom,
    isCentralConfig_comp_linearIsometry_iff]
  exact and_congr_right fun hm ↦
    and_congr_right fun hcc ↦ isSidedBiPyramidalGeom_comp_linearIsometry_iff ι hm hcc

/-- An $(N + 2)$-body configuration $(m, q)$ on a real inner-product space $E$ is a
**same-side bi-pyramidal central configuration** if all masses are strictly positive ($m_j > 0$),
it is a central configuration, and there exist a $2$-dimensional affine base plane $P$, a
$3$-dimensional affine subspace $H \supseteq P$, a basepoint $p_0 \in P$, a unit normal
$u \in \mathrm{dir}(H)$ ($\|u\| = 1$), and two distinct apices $k_1 \ne k_2$ such that the remaining
bodies span $P$, $q_{k_1}, q_{k_2} \in H$, $P = \{x \in H \mid \langle x - p_0, u \rangle = 0\}$,
and $\langle q_{k_1} - p_0, u \rangle \langle q_{k_2} - p_0, u \rangle > 0$. -/
def IsSameSideBiPyramidalCentralConfig (m : Fin (N + 2) → ℝ) (q : Fin (N + 2) → E) : Prop :=
  (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
    ∃ (P H : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
      k₁ ≠ k₂ ∧ P ≤ H ∧ Module.finrank ℝ P.direction = 2 ∧ Module.finrank ℝ H.direction = 3 ∧
        affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
        q k₁ ∈ H ∧ q k₂ ∈ H ∧ p₀ ∈ P ∧ u ∈ H.direction ∧ ‖u‖ = 1 ∧
        (∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
        0 < ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ

private lemma isSameSide_iff_sidedGeom {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧ IsSidedBiPyramidalGeom false q := by rfl

/-- Characterization of `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
@[grind =]
lemma isSameSideBiPyramidalCentralConfig_iff {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P H : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
          k₁ ≠ k₂ ∧ P ≤ H ∧ Module.finrank ℝ P.direction = 2 ∧ Module.finrank ℝ H.direction = 3 ∧
            affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧
            q k₁ ∈ H ∧ q k₂ ∈ H ∧ p₀ ∈ P ∧ u ∈ H.direction ∧ ‖u‖ = 1 ∧
            (∀ x ∈ H, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
            0 < ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ := by rfl

/-- Every same-side bi-pyramidal central configuration is a central configuration. -/
lemma IsSameSideBiPyramidalCentralConfig.isCentralConfig {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsSameSideBiPyramidalCentralConfig m q) :
    IsCentralConfig m q := hq.2.1

/-- Every same-side bi-pyramidal central configuration is collision-free. -/
lemma IsSameSideBiPyramidalCentralConfig.isCollisionFree {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsSameSideBiPyramidalCentralConfig m q) :
    IsCollisionFree q := hq.2.1.isCollisionFree

/-- Every same-side bi-pyramidal central configuration is a bi-pyramidal central configuration. -/
theorem IsSameSideBiPyramidalCentralConfig.isBiPyramidalCentralConfig {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsSameSideBiPyramidalCentralConfig m q) :
    IsBiPyramidalCentralConfig m q :=
  isSidedBiPyramidalGeom_isBiPyramidal hq.1 hq.2.1 (isSameSide_iff_sidedGeom.mp hq).2.2

/-- The total affine span of a same-side bi-pyramidal central configuration has $3$-dimensional
direction. -/
theorem IsSameSideBiPyramidalCentralConfig.finrank_affineSpan_eq_three {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (hq : IsSameSideBiPyramidalCentralConfig m q) :
    Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction = 3 :=
  isSidedBiPyramidalGeom_finrank_eq_three hq.1 hq.2.1 (isSameSide_iff_sidedGeom.mp hq).2.2

/-- When `Module.finrank ℝ E = 3`, same-side bi-pyramidal central configurations are
characterized directly by an ambient hyperplane equation
$P = \{x \in E \mid \langle x - p_0, u \rangle = 0\}$. -/
theorem isSameSideBiPyramidalCentralConfig_iff_of_finrank_eq_three
    (hE : Module.finrank ℝ E = 3) {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig m q ↔
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ∃ (P : AffineSubspace ℝ E) (p₀ u : E) (k₁ k₂ : Fin (N + 2)),
          k₁ ≠ k₂ ∧ Module.finrank ℝ P.direction = 2 ∧
            affineSpan ℝ (q '' {j | j ≠ k₁ ∧ j ≠ k₂}) = P ∧ p₀ ∈ P ∧ ‖u‖ = 1 ∧
            (∀ x, x ∈ P ↔ ⟪x - p₀, u⟫_ℝ = 0) ∧
            0 < ⟪q k₁ - p₀, u⟫_ℝ * ⟪q k₂ - p₀, u⟫_ℝ := by
  rw [isSameSide_iff_sidedGeom]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    isSidedBiPyramidalGeom_iff_of_finrank_eq_three hE

/-- Permutation invariance of `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
theorem isSameSideBiPyramidalCentralConfig_comp_equiv_iff (σ : Fin (N + 2) ≃ Fin (N + 2))
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig (m ∘ σ) (q ∘ σ) ↔
      IsSameSideBiPyramidalCentralConfig m q := by
  rw [isSameSide_iff_sidedGeom, isSameSide_iff_sidedGeom,
    forall_pos_comp_equiv_iff, isCentralConfig_comp_equiv_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ isSidedBiPyramidalGeom_comp_equiv_iff σ

/-- Translation invariance of `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
theorem isSameSideBiPyramidalCentralConfig_add_const_iff {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} (c : E) :
    IsSameSideBiPyramidalCentralConfig m (fun j ↦ q j + c) ↔
      IsSameSideBiPyramidalCentralConfig m q := by
  rw [isSameSide_iff_sidedGeom, isSameSide_iff_sidedGeom]
  refine and_congr_right fun hm ↦ ?_
  rw [isCentralConfig_add_const_iff (totalMass_ne_zero (Nat.succ_pos (N + 1)) hm)]
  exact and_congr_right fun _ ↦ isSidedBiPyramidalGeom_add_const_iff c

/-- Nonzero spatial dilation invariance of
`PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
theorem isSameSideBiPyramidalCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig m (r • q) ↔
      IsSameSideBiPyramidalCentralConfig m q := by
  rw [isSameSide_iff_sidedGeom, isSameSide_iff_sidedGeom, isCentralConfig_smul_iff hr]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ isSidedBiPyramidalGeom_smul_iff hr

/-- Positive mass-rescaling invariance of
`PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
theorem isSameSideBiPyramidalCentralConfig_smul_mass_iff {c : ℝ} (hc : 0 < c)
    {m : Fin (N + 2) → ℝ} {q : Fin (N + 2) → E} :
    IsSameSideBiPyramidalCentralConfig (c • m) q ↔ IsSameSideBiPyramidalCentralConfig m q := by
  simp only [isSameSideBiPyramidalCentralConfig_iff, forall_pos_smul_iff hc,
    isCentralConfig_smul_mass_iff hc.ne']

/-- Linear-isometry invariance of
`PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`. -/
theorem isSameSideBiPyramidalCentralConfig_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin (N + 2) → ℝ}
    {q : Fin (N + 2) → F} :
    IsSameSideBiPyramidalCentralConfig m (ι ∘ q) ↔ IsSameSideBiPyramidalCentralConfig m q := by
  rw [isSameSide_iff_sidedGeom, isSameSide_iff_sidedGeom, isCentralConfig_comp_linearIsometry_iff]
  exact and_congr_right fun hm ↦
    and_congr_right fun hcc ↦ isSidedBiPyramidalGeom_comp_linearIsometry_iff ι hm hcc

end SidedBiPyramidalCentralConfig

/-! ### Separation and non-vacuity witnesses -/

section PyramidalSeparationWitnesses

/-- Separation witness in any nontrivial real normed space: every nontrivial real normed space
admits a positive-mass $2$-body central configuration that is not a single pyramidal central
configuration. -/
theorem exists_isCentralConfig_not_isSinglePyramidalCentralConfig {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧ ¬ IsSinglePyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, hcc⟩ := exists_isCentralConfig_fin_two (E := E)
  exact ⟨m, q, hm, hcc, fun h ↦ by have := h.three_le; omega⟩

/-- Separation witness in any nontrivial real normed space: every nontrivial real normed space
admits a positive-mass $2$-body central configuration that is not a bi-pyramidal central
configuration. -/
theorem exists_isCentralConfig_not_isBiPyramidalCentralConfig {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧ ¬ IsBiPyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, hcc⟩ := exists_isCentralConfig_fin_two (E := E)
  exact ⟨m, q, hm, hcc, fun h ↦ by have := h.three_le; omega⟩

/-- Separation witness in any nontrivial real inner-product space: every nontrivial real
inner-product space admits a positive-mass $2$-body central configuration that is not an
opposite-side bi-pyramidal central configuration. -/
theorem exists_isCentralConfig_not_isOppositeSideBiPyramidalCentralConfig {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ¬ IsOppositeSideBiPyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, hcc⟩ := exists_isCentralConfig_fin_two (E := E)
  exact ⟨m, q, hm, hcc, fun h ↦ by have := h.isBiPyramidalCentralConfig.three_le; omega⟩

/-- Separation witness in any nontrivial real inner-product space: every nontrivial real
inner-product space admits a positive-mass $2$-body central configuration that is not a
same-side bi-pyramidal central configuration. -/
theorem exists_isCentralConfig_not_isSameSideBiPyramidalCentralConfig {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧ ¬ IsSameSideBiPyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, hcc⟩ := exists_isCentralConfig_fin_two (E := E)
  exact ⟨m, q, hm, hcc, fun h ↦ by have := h.isBiPyramidalCentralConfig.three_le; omega⟩

private lemma finrank_ker_eq_two_of_ne_zero (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (hf : ∃ x, f x ≠ 0) : Module.finrank ℝ (LinearMap.ker f) = 2 := by
  obtain ⟨x, hx⟩ := hf
  have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun y _ ↦
    ⟨(y / f x) • x, by simp [map_smul, div_mul_cancel₀ _ hx]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn; omega

private noncomputable def xyPlane : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap)

private lemma xyPlane_finrank : Module.finrank ℝ xyPlane.direction = 2 := by
  rw [xyPlane, AffineSubspace.direction_mk']
  exact finrank_ker_eq_two_of_ne_zero _ ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩

private lemma mem_xyPlane_iff (x : EuclideanSpace ℝ (Fin 3)) : x ∈ xyPlane ↔ x 2 = 0 := by
  simp [xyPlane]

private lemma mem_xyPlane_iff_inner (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ xyPlane ↔ ⟪x - 0, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ = 0 := by
  rw [mem_xyPlane_iff, sub_zero, EuclideanSpace.inner_single_right]; simp

private lemma linearIndependent_pair_of_det_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (a b : Fin 3) (hdet : u a * v b - u b * v a ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have ha := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hg
  have hb := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x b) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at ha hb
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
    linear_combination v b * ha - v a * hb : (u a * v b - u b * v a) * g 0 = 0)).resolve_left hdet
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
    linear_combination u a * hb - u b * ha : (u a * v b - u b * v a) * g 1 = 0)).resolve_left hdet
  fin_cases i <;> first | exact hg0 | exact hg1

private lemma affineSpan_image_eq_of_linearIndependent {M : ℕ}
    {q : Fin M → EuclideanSpace ℝ (Fin 3)} {S : Set (Fin M)}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hPdim : Module.finrank ℝ P.direction = 2) (hmem : ∀ j ∈ S, q j ∈ P)
    {j₀ j₁ j₂ : Fin M} (hj₀ : j₀ ∈ S) (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (hli : LinearIndependent ℝ ![q j₁ - q j₀, q j₂ - q j₀]) :
    affineSpan ℝ (q '' S) = P := by
  have hle : affineSpan ℝ (q '' S) ≤ P :=
    affineSpan_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hmem j hj)
  have hfinP : FiniteDimensional ℝ P.direction :=
    Module.finite_of_finrank_pos (by rw [hPdim]; norm_num)
  have hsub : Submodule.span ℝ (Set.range ![q j₁ - q j₀, q j₂ - q j₀]) ≤
      (affineSpan ℝ (q '' S)).direction := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨j₁, hj₁, rfl⟩)
        (subset_affineSpan ℝ _ ⟨j₀, hj₀, rfl⟩)
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨j₂, hj₂, rfl⟩)
        (subset_affineSpan ℝ _ ⟨j₀, hj₀, rfl⟩)
  have hfinA : FiniteDimensional ℝ (affineSpan ℝ (q '' S)).direction :=
    Module.Finite.of_injective (Submodule.inclusion (AffineSubspace.direction_le hle))
      (Submodule.inclusion_injective _)
  have hc := finrank_span_eq_card hli; have hm := Submodule.finrank_mono hsub
  simp only [Fintype.card_fin] at hc
  exact affineSubspace_eq_of_le_of_finrank_eq hle ⟨q j₀, subset_affineSpan ℝ _ ⟨j₀, hj₀, rfl⟩⟩
    (by omega)

/-- Separation witness at admissible particle count $N = 5$: the equal-mass planar centered
square $(e_0, e_1, -e_0, -e_1, 0)$ in $\mathbb{R}^3$ is a positive-mass central configuration
that fails all four pyramidal classes solely by coplanarity. -/
theorem exists_isCentralConfig_not_isPyramidal_fin_five :
    ∃ (m : Fin 5 → ℝ) (q : Fin 5 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsCentralConfig m q ∧
        ¬ IsSinglePyramidalCentralConfig m q ∧ ¬ IsBiPyramidalCentralConfig m q ∧
        ¬ IsOppositeSideBiPyramidalCentralConfig m q ∧
        ¬ IsSameSideBiPyramidalCentralConfig m q := by
  let m : Fin 5 → ℝ := fun _ ↦ 1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let q : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁, 0]
  have hnorm : ∀ i j : Fin 5, ‖q i - q j‖ = if i = j then 0 else if i = 4 ∨ j = 4 then 1
      else if (i.1 + j.1) % 2 = 0 then 2 else Real.sqrt 2 := by
    intro i j
    have hsq : ‖q i - q j‖ ^ 2 = if i = j then 0 else if i = 4 ∨ j = 4 then 1
        else if (i.1 + j.1) % 2 = 0 then 4 else 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> fin_cases j <;> simp [q, e₀, e₁, Fin.sum_univ_three] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    split_ifs <;> first | exact Real.sqrt_zero | exact Real.sqrt_one | exact (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]) | rfl
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun i j hij heq ↦
    (by rw [hnorm i j]; split_ifs with h; · exact absurd h hij
        all_goals positivity : 0 < ‖q i - q j‖).ne' (by rw [heq, sub_self, norm_zero])
  have hbary : barycenter m q = 0 := by
    rw [barycenter_def, show (∑ j : Fin 5, m j • q j) = 0 by
      rw [Fin.sum_univ_five]; dsimp [m, q]; module, smul_zero]
  let c : ℝ := -(1 / 4) - 2 * (Real.sqrt 2)⁻¹ ^ 3 - 1 + (5 / 4 + 1 / Real.sqrt 2)
  have hcoef : c = 0 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ ^ 3 = 1 / Real.sqrt 2 := by
      field_simp [hne]; rw [Real.sq_sqrt zero_le_two]
    dsimp [c]; linarith
  have hcc : IsCentralConfig m q := by
    refine isCentralConfig_iff.mpr ⟨5 / 4 + 1 / Real.sqrt 2, isCentralConfigWith_iff.mpr ⟨hcf, ?_⟩⟩
    intro k; rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_five, hbary, sub_zero]
    match k with
    | 0 | 1 | 2 | 3 =>
      simp only [Fin.isValue, hnorm]; dsimp [m, q]; norm_num; first
      | exact (show _ = c • e₀ by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • e₁ by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • -e₀ by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • -e₁ by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
    | 4 => simp only [Fin.isValue, hnorm]; dsimp [m, q]; norm_num
  have hle2 : Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction ≤ 2 := by
    have hfinP : FiniteDimensional ℝ xyPlane.direction :=
      Module.finite_of_finrank_pos (by rw [xyPlane_finrank]; norm_num)
    rw [← xyPlane_finrank]
    exact Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_le.mpr (by
      rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, mem_xyPlane_iff]; fin_cases j <;> simp [q, e₀, e₁])))
  exact ⟨m, q, fun _ ↦ zero_lt_one, hcc,
    fun h ↦ by have := h.finrank_affineSpan_eq_three; omega,
    fun h ↦ by have := h.three_le_finrank_affineSpan; omega,
    fun h ↦ by have := h.isBiPyramidalCentralConfig.three_le_finrank_affineSpan; omega,
    fun h ↦ by have := h.isBiPyramidalCentralConfig.three_le_finrank_affineSpan; omega⟩

end PyramidalSeparationWitnesses

section PyramidalPositiveWitnesses

/-- Non-vacuity witness for `PaperLib.Dynamics.NBody.IsSinglePyramidalCentralConfig`: the
equal-mass regular tetrahedron in $\mathbb{R}^3$ is a $4$-body single pyramidal central
configuration. -/
theorem exists_isSinglePyramidalCentralConfig_fin_four :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsSinglePyramidalCentralConfig m q := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
      WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]]
  have hdist : ∀ i j : Fin 4, i ≠ j → ‖q i - q j‖ = Real.sqrt 8 := fun i j hij ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij | (simp [q, Fin.sum_univ_three]; norm_num)
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun i j hij heq ↦
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
      (by rw [← hdist i j hij, heq, sub_self, norm_zero])
  have hM : totalMass m = 4 := by simp [totalMass_def, m]
  have hcc : IsCentralConfig m q := by
    refine isCentralConfig_iff.mpr ⟨4 / Real.sqrt 8 ^ 3,
      (isCentralConfigWith_iff_pairwise (by rw [hM]; norm_num)).mpr
        ⟨hcf, fun k ↦ Finset.sum_eq_zero fun j hj ↦ ?_⟩⟩
    rw [hdist k j (Finset.mem_erase.mp hj).1.symm, hM]
    rw [show (1 : ℝ) / Real.sqrt 8 ^ 3 - 4 / Real.sqrt 8 ^ 3 / 4 = 0 by ring, mul_zero, zero_smul]
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2, map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' (q 1) (LinearMap.ker f)
  have hPdim : Module.finrank ℝ P.direction = 2 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_ker_eq_two_of_ne_zero f ⟨q 0, by simp [f, q]; norm_num⟩
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ P ↔ f x = -1 := fun x ↦ by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero,
      show f (q 1) = -1 by simp [f, q]]
  have hli : LinearIndependent ℝ ![q 2 - q 1, q 3 - q 1] :=
    linearIndependent_pair_of_det_ne_zero 0 1 (by simp [q]; norm_num)
  have hspan : affineSpan ℝ (q '' {j : Fin 4 | j ≠ 0}) = P := by
    refine affineSpan_image_eq_of_linearIndependent hPdim (fun j hj ↦ ?_)
      (by decide : (1 : Fin 4) ∈ _) (by decide : (2 : Fin 4) ∈ _) (by decide : (3 : Fin 4) ∈ _) hli
    rw [hmem]; fin_cases j <;> first | exact absurd rfl hj | simp [f, q]
  refine ⟨m, q, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hcc, P, 0, hPdim, hspan,
    by rw [hmem]; simp [f, q]; norm_num⟩

/-- Separation witness: the equal-mass regular tetrahedron in $\mathbb{R}^3$ is a single
pyramidal central configuration that is not bi-pyramidal. -/
theorem exists_isSinglePyramidal_not_isBiPyramidal_fin_four :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsSinglePyramidalCentralConfig m q ∧
        ¬ IsBiPyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, hsingle⟩ := exists_isSinglePyramidalCentralConfig_fin_four
  exact ⟨m, q, hm, hsingle, fun hbi ↦ by have := hbi.three_le; omega⟩

private noncomputable def octaConfig : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 (1 : ℝ), -(EuclideanSpace.single 0 (1 : ℝ)),
    EuclideanSpace.single 1 (1 : ℝ), -(EuclideanSpace.single 1 (1 : ℝ)),
    EuclideanSpace.single 2 (1 : ℝ), -(EuclideanSpace.single 2 (1 : ℝ))]

private lemma isOppositeSide_regularOctahedron :
    IsOppositeSideBiPyramidalCentralConfig (fun _ : Fin 6 ↦ (1 : ℝ)) octaConfig := by
  let m : Fin 6 → ℝ := fun _ ↦ 1
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have hq : octaConfig 0 = e 0 ∧ octaConfig 1 = -e 0 ∧ octaConfig 2 = e 1 ∧
      octaConfig 3 = -e 1 ∧ octaConfig 4 = e 2 ∧ octaConfig 5 = -e 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnorm : ∀ i j : Fin 6, ‖octaConfig i - octaConfig j‖ =
      if i = j then 0 else if i.1 / 2 = j.1 / 2 then 2 else Real.sqrt 2 := by
    intro i j
    have hsq : ‖octaConfig i - octaConfig j‖ ^ 2 =
        if i = j then 0 else if i.1 / 2 = j.1 / 2 then 4 else 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> fin_cases j <;> simp [octaConfig, Fin.sum_univ_three] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]; split_ifs <;> first
      | exact Real.sqrt_zero
      | exact (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]) | rfl
  have hcf : IsCollisionFree octaConfig := isCollisionFree_iff.mpr fun i j hij heq ↦
    (by rw [hnorm i j]; split_ifs with h; · exact absurd h hij
        all_goals positivity : 0 < ‖octaConfig i - octaConfig j‖).ne'
      (by rw [heq, sub_self, norm_zero])
  have hbary : barycenter m octaConfig = 0 := by
    rw [barycenter_def, show (∑ j : Fin 6, m j • octaConfig j) = 0 by
      rw [Fin.sum_univ_six, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]
      dsimp [m]; module, smul_zero]
  let c : ℝ := -(1 / 4) - 4 * (Real.sqrt 2)⁻¹ ^ 3 + (1 / 4 + Real.sqrt 2)
  have hcoef : c = 0 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h4 : (4 : ℝ) * (Real.sqrt 2)⁻¹ ^ 3 = Real.sqrt 2 := by
      field_simp [hne]; nlinarith [Real.sq_sqrt zero_le_two]
    dsimp [c]; linarith
  have hcc : IsCentralConfig m octaConfig := by
    refine isCentralConfig_iff.mpr ⟨1 / 4 + Real.sqrt 2, isCentralConfigWith_iff.mpr ⟨hcf, ?_⟩⟩
    intro k; rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_six, hbary, sub_zero]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [Fin.isValue, hnorm]
      simp only [Fin.isValue, m, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]
      norm_num; first
      | exact (show _ = c • e 0 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • -e 0 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • e 1 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • -e 1 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • e 2 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
      | exact (show _ = c • -e 2 by dsimp [c]; module).trans (by rw [hcoef, zero_smul])
  have hli : LinearIndependent ℝ ![octaConfig 1 - octaConfig 0, octaConfig 2 - octaConfig 0] :=
    linearIndependent_pair_of_det_ne_zero 0 1 (by simp [octaConfig]; norm_num)
  have hspan : affineSpan ℝ (octaConfig '' {j : Fin 6 | j ≠ 4 ∧ j ≠ 5}) = xyPlane := by
    refine affineSpan_image_eq_of_linearIndependent xyPlane_finrank (fun j hj ↦ ?_)
      (by decide : (0 : Fin 6) ∈ _) (by decide : (1 : Fin 6) ∈ _) (by decide : (2 : Fin 6) ∈ _) hli
    rw [mem_xyPlane_iff]
    fin_cases j <;> first | exact absurd rfl hj.1 | exact absurd rfl hj.2 | simp [octaConfig]
  rw [isOppositeSideBiPyramidalCentralConfig_iff_of_finrank_eq_three
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
  refine ⟨fun _ ↦ zero_lt_one, hcc, xyPlane, 0, e 2, 4, 5, by decide, xyPlane_finrank, hspan,
    (mem_xyPlane_iff _).mpr rfl, by simp [e], mem_xyPlane_iff_inner, ?_⟩
  rw [hq.2.2.2.2.1, hq.2.2.2.2.2]; simp [e]

/-- Non-vacuity witness for `PaperLib.Dynamics.NBody.IsOppositeSideBiPyramidalCentralConfig`:
the equal-mass regular octahedron in $\mathbb{R}^3$ is a $6$-body opposite-side bi-pyramidal
central configuration. -/
theorem exists_isOppositeSideBiPyramidalCentralConfig_fin_six :
    ∃ (m : Fin 6 → ℝ) (q : Fin 6 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsOppositeSideBiPyramidalCentralConfig m q :=
  ⟨_, _, fun _ ↦ zero_lt_one, isOppositeSide_regularOctahedron⟩

/-- Non-vacuity witness for `PaperLib.Dynamics.NBody.IsBiPyramidalCentralConfig`: the equal-mass
regular octahedron in $\mathbb{R}^3$ is a $6$-body bi-pyramidal central configuration. -/
theorem exists_isBiPyramidalCentralConfig_fin_six :
    ∃ (m : Fin 6 → ℝ) (q : Fin 6 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsBiPyramidalCentralConfig m q := by
  obtain ⟨m, q, hm, h⟩ := exists_isOppositeSideBiPyramidalCentralConfig_fin_six
  exact ⟨m, q, hm, h.isBiPyramidalCentralConfig⟩

private lemma finrank_octahedron_top_of_mem {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (h0 : EuclideanSpace.single 0 (1 : ℝ) ∈ P ∨ -(EuclideanSpace.single 0 (1 : ℝ)) ∈ P)
    (h1 : EuclideanSpace.single 1 (1 : ℝ) ∈ P ∨ -(EuclideanSpace.single 1 (1 : ℝ)) ∈ P)
    (h2 : EuclideanSpace.single 2 (1 : ℝ) ∈ P ∨ -(EuclideanSpace.single 2 (1 : ℝ)) ∈ P)
    (hz : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P) : P = ⊤ := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have he : ∀ i : Fin 3, e i ∈ P.direction := fun i ↦ by
    rcases (by fin_cases i <;> assumption : e i ∈ P ∨ -(e i) ∈ P) with hpos | hneg
    · simpa [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction hpos hz
    · simpa [vsub_eq_sub, sub_zero] using
        P.direction.neg_mem (AffineSubspace.vsub_mem_direction hneg hz)
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hgi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hg
    fin_cases i <;> simpa [e, Fin.sum_univ_three] using hgi
  have hfinTop :
      FiniteDimensional ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))).direction := by
    rw [AffineSubspace.direction_top]; infer_instance
  refine affineSubspace_eq_of_le_of_finrank_eq le_top ⟨0, hz⟩ ?_
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have h3 := finrank_span_eq_card hli
  have hm := Submodule.finrank_mono
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i) :
      Submodule.span ℝ (Set.range e) ≤ P.direction)
  simp only [Fintype.card_fin] at h3; omega

private lemma zero_mem_octaPlane_of_avoid_two
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {k₁ k₂ : Fin 6} (hne : k₁ ≠ k₂)
    (hmem : ∀ j, j ≠ k₁ → j ≠ k₂ → octaConfig j ∈ P) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ P := by
  have hzp : ∀ a b : Fin 6, octaConfig a ∈ P → octaConfig b ∈ P →
      octaConfig b = -octaConfig a → (0 : EuclideanSpace ℝ (Fin 3)) ∈ P := fun a b ha hb hneg ↦ by
    have hm := AffineMap.lineMap_mem (1 / 2 : ℝ) ha hb
    rwa [AffineMap.lineMap_apply_module, hneg, show (1 - (1 / 2 : ℝ)) • octaConfig a +
      (1 / 2 : ℝ) • -octaConfig a = 0 by module] at hm
  have hpair : ((0 : Fin 6) ≠ k₁ ∧ (0 : Fin 6) ≠ k₂ ∧ (1 : Fin 6) ≠ k₁ ∧ (1 : Fin 6) ≠ k₂) ∨
      ((2 : Fin 6) ≠ k₁ ∧ (2 : Fin 6) ≠ k₂ ∧ (3 : Fin 6) ≠ k₁ ∧ (3 : Fin 6) ≠ k₂) ∨
      ((4 : Fin 6) ≠ k₁ ∧ (4 : Fin 6) ≠ k₂ ∧ (5 : Fin 6) ≠ k₁ ∧ (5 : Fin 6) ≠ k₂) := by
    fin_cases k₁ <;> fin_cases k₂ <;> try exact absurd rfl hne
    all_goals decide
  rcases hpair with h | h | h
  · exact hzp 0 1 (hmem 0 h.1 h.2.1) (hmem 1 h.2.2.1 h.2.2.2) (by simp [octaConfig])
  · exact hzp 2 3 (hmem 2 h.1 h.2.1) (hmem 3 h.2.2.1 h.2.2.2) (by simp [octaConfig])
  · exact hzp 4 5 (hmem 4 h.1 h.2.1) (hmem 5 h.2.2.1 h.2.2.2) (by simp [octaConfig])

/-- Separation witness: the equal-mass regular octahedron in $\mathbb{R}^3$ is an opposite-side
bi-pyramidal central configuration that is neither single pyramidal nor same-side bi-pyramidal. -/
theorem exists_isOppositeSide_not_isSingle_not_isSameSide_fin_six :
    ∃ (m : Fin 6 → ℝ) (q : Fin 6 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsOppositeSideBiPyramidalCentralConfig m q ∧
        ¬ IsSinglePyramidalCentralConfig m q ∧
        ¬ IsSameSideBiPyramidalCentralConfig m q := by
  let m : Fin 6 → ℝ := fun _ ↦ 1
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have hnot_single : ¬ IsSinglePyramidalCentralConfig m octaConfig := by
    rintro ⟨_, _, P, k, hd, hspan, _⟩
    have hmem : ∀ j, j ≠ k → octaConfig j ∈ P := fun j hj ↦
      hspan ▸ subset_affineSpan ℝ _ ⟨j, hj, rfl⟩
    let k₂ : Fin 6 := if k = 0 then 1 else 0
    have hk₂ : k ≠ k₂ := by fin_cases k <;> decide
    have hz := zero_mem_octaPlane_of_avoid_two hk₂ (fun j hj₁ _ ↦ hmem j hj₁)
    have pair : ∀ (a b : Fin 6) (i : Fin 3), a ≠ b → octaConfig a = e i → octaConfig b = -e i →
        e i ∈ P ∨ -(e i) ∈ P := fun a b i hab ha hb ↦ by
      by_cases h : a ≠ k; · exact Or.inl (ha ▸ hmem a h)
      · exact Or.inr (hb ▸ hmem b (fun hk ↦ h (hk ▸ hab)))
    rw [finrank_octahedron_top_of_mem (pair 0 1 0 (by decide) rfl rfl)
        (pair 2 3 1 (by decide) rfl rfl) (pair 4 5 2 (by decide) rfl rfl) hz,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hd; omega
  have hnot_same : ¬ IsSameSideBiPyramidalCentralConfig m octaConfig := by
    rw [isSameSideBiPyramidalCentralConfig_iff_of_finrank_eq_three
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    rintro ⟨_, _, P, p₀, u, k₁, k₂, hne, hd, hspan, _, _, hP, hprod⟩
    have hmem : ∀ j, j ≠ k₁ → j ≠ k₂ → octaConfig j ∈ P := fun j hj₁ hj₂ ↦
      hspan ▸ subset_affineSpan ℝ _ ⟨j, ⟨hj₁, hj₂⟩, rfl⟩
    have hz := zero_mem_octaPlane_of_avoid_two hne hmem
    by_cases hant : k₁.1 / 2 = k₂.1 / 2
    · have hneg : octaConfig k₂ = -octaConfig k₁ := by
        fin_cases k₁ <;> fin_cases k₂
        all_goals first | exact absurd rfl hne | exact absurd hant (by decide) | simp [octaConfig]
      have hcongr := inner_sub_mul_inner_sub_congr (fun x hx ↦ (hP x).mp hx) hz (Or.inl rfl)
        (octaConfig k₁) (octaConfig k₂)
      rw [one_smul, sub_zero, sub_zero, hneg, inner_neg_left] at hcongr
      rw [hneg] at hprod; nlinarith [sq_nonneg ⟪octaConfig k₁, u⟫_ℝ, hcongr, hprod]
    · have pair : ∀ (a b : Fin 6) (i : Fin 3), a.1 / 2 = b.1 / 2 → a ≠ b →
          octaConfig a = e i → octaConfig b = -e i → e i ∈ P ∨ -(e i) ∈ P :=
        fun a b i hdab hab ha hb ↦ by
          by_cases h : a ≠ k₁ ∧ a ≠ k₂; · exact Or.inl (ha ▸ hmem a h.1 h.2)
          · exact Or.inr (hb ▸ hmem b
              (fun e1 ↦ h ⟨fun ea ↦ hab (ea.trans e1.symm),
                fun ea ↦ hant (by rw [← ea, ← e1, hdab])⟩)
              (fun e2 ↦ h ⟨fun ea ↦ hant (by rw [← ea, ← e2, hdab]),
                fun ea ↦ hab (ea.trans e2.symm)⟩))
      rw [finrank_octahedron_top_of_mem (pair 0 1 0 rfl (by decide) rfl rfl)
          (pair 2 3 1 rfl (by decide) rfl rfl) (pair 4 5 2 rfl (by decide) rfl rfl) hz,
        AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hd; omega
  exact ⟨m, octaConfig, fun _ ↦ zero_lt_one,
    isOppositeSide_regularOctahedron, hnot_single, hnot_same⟩

private noncomputable def sameSideFin5Config : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2, 0],
    WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2), 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, 2]]

private lemma sameSideFin5Config_norm (i j : Fin 5) :
    ‖sameSideFin5Config i - sameSideFin5Config j‖ =
      if i = j then 0 else if i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3 then 1
      else if i = 3 ∨ j = 3 then Real.sqrt 2
      else if i = 4 ∨ j = 4 then Real.sqrt 5 else Real.sqrt 3 := by
  have hsq : ‖sameSideFin5Config i - sameSideFin5Config j‖ ^ 2 =
      if i = j then 0 else if i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3 then 1
      else if i = 3 ∨ j = 3 then 2 else if i = 4 ∨ j = 4 then 5 else 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> simp [sameSideFin5Config, Fin.sum_univ_three]
    all_goals ring_nf
    all_goals norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  split_ifs <;> first | exact Real.sqrt_zero | exact Real.sqrt_one | rfl

/-- Non-vacuity witness for `PaperLib.Dynamics.NBody.IsSameSideBiPyramidalCentralConfig`: a
$5$-body regular-triangle-base configuration in $\mathbb{R}^3$ with two distinct axial apices
$(0, 0, 1)$ and $(0, 0, 2)$ on the same side of the base plane $\{x_2 = 0\}$ is a positive-mass
same-side bi-pyramidal central configuration. -/
theorem exists_isSameSideBiPyramidalCentralConfig_fin_five :
    ∃ (m : Fin 5 → ℝ) (q : Fin 5 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsSameSideBiPyramidalCentralConfig m q := by
  let A₁ : ℝ := 1 / Real.sqrt 2 ^ 3; let A₂ : ℝ := 1 / Real.sqrt 5 ^ 3
  let B : ℝ := 1; let C : ℝ := 1 / Real.sqrt 3 ^ 3
  have hA2C : A₂ < C := one_div_lt_one_div_of_lt (by positivity)
    (by have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 5); gcongr)
  have hCA1 : C < A₁ := one_div_lt_one_div_of_lt (by positivity)
    (by have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3); gcongr)
  have hA1B : A₁ < B := by
    dsimp [A₁, B]; rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)) (by decide)
  let D : ℝ := (B - A₁) + (C - A₂); have hD_pos : 0 < D := by dsimp [D]; linarith
  let sig : ℝ := (B * C - A₁ * A₂) / D
  have hsig_gt_C : C < sig := sub_pos.mp <| by
    rw [show sig - C = (A₁ - C) * (C - A₂) / D by dsimp [sig, D]; field_simp [hD_pos.ne']; ring]
    exact div_pos (mul_pos (sub_pos.mpr hCA1) (sub_pos.mpr hA2C)) hD_pos
  have hsig_lt_A1 : sig < A₁ := sub_pos.mp <| by
    rw [show A₁ - sig = (B - A₁) * (A₁ - C) / D by dsimp [sig, D]; field_simp [hD_pos.ne']; ring]
    exact div_pos (mul_pos (sub_pos.mpr hA1B) (sub_pos.mpr hCA1)) hD_pos
  have hB_sig : 0 < B - sig := by linarith
  have hrel : (A₁ - sig) * (A₂ - sig) = (B - sig) * (C - sig) := by
    dsimp [sig, D]; field_simp [hD_pos.ne']; ring
  let m₃ : ℝ := 6 * (sig - A₂) / (B - sig); let m₄ : ℝ := 3 * (A₁ - sig) / (B - sig)
  have hm₃_pos : 0 < m₃ := div_pos (by linarith) hB_sig
  have hm₄_pos : 0 < m₄ := div_pos (by linarith) hB_sig
  let m : Fin 5 → ℝ := ![1, 1, 1, m₃, m₄]
  have hm_pos : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> simp [m, zero_lt_one, hm₃_pos, hm₄_pos]
  have hM_ne : totalMass m ≠ 0 := (totalMass_pos (by decide) hm_pos).ne'
  have hcf : IsCollisionFree sameSideFin5Config := isCollisionFree_iff.mpr fun i j hij heq ↦
    (by rw [sameSideFin5Config_norm i j]; split_ifs with h; · exact absurd h hij
        all_goals positivity : 0 < ‖sameSideFin5Config i - sameSideFin5Config j‖).ne'
      (by rw [heq, sub_self, norm_zero])
  let lam : ℝ := sig * totalMass m
  have hcc : IsCentralConfig m sameSideFin5Config := by
    refine isCentralConfig_iff.mpr ⟨lam, (isCentralConfigWith_iff_pairwise hM_ne).mpr ⟨hcf, ?_⟩⟩
    intro k; rw [show lam / totalMass m = sig from mul_div_cancel_right₀ sig hM_ne]
    have hv_eq : m₃ * (A₁ - sig) + 2 * (m₄ * (A₂ - sig)) = 0 := by
      dsimp [m₃, m₄]; field_simp [hB_sig.ne']; ring
    have hr_eq : 3 * (C - sig) + m₃ * (A₁ - sig) + m₄ * (A₂ - sig) = 0 := by
      have h1 : m₃ * (A₁ - sig) + m₄ * (A₂ - sig) =
          -(3 * ((A₁ - sig) * (A₂ - sig))) / (B - sig) := by
        dsimp [m₃, m₄]; field_simp [hB_sig.ne']; ring
      rw [add_assoc, h1, hrel]; field_simp [hB_sig.ne']; ring
    have hz₃_eq : -(3 * (A₁ - sig)) + m₄ * (B - sig) = 0 := by
      dsimp [m₄]; field_simp [hB_sig.ne']; ring
    have hz₄_eq : -(6 * (A₂ - sig)) - m₃ * (B - sig) = 0 := by
      dsimp [m₃]; field_simp [hB_sig.ne']; ring
    have hc : (Real.sqrt 3 ^ 3)⁻¹ = C ∧ (Real.sqrt 2 ^ 3)⁻¹ = A₁ ∧
        (Real.sqrt 5 ^ 3)⁻¹ = A₂ := by simp [A₁, A₂, C]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), sub_self, smul_zero, sub_zero,
      Fin.sum_univ_five]
    fin_cases k <;> dsimp [m] <;> simp only [Fin.isValue, sameSideFin5Config_norm] <;> norm_num
    all_goals ((try rw [hc.1]); (try rw [hc.2.1]); (try rw [hc.2.2]))
    all_goals dsimp [B] at hz₃_eq hz₄_eq
    all_goals (apply PiLp.ext; intro idx; fin_cases idx <;> simp only [sameSideFin5Config,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val])
    all_goals first
      | linear_combination | linear_combination -1 * hr_eq | linear_combination 1 / 2 * hr_eq
      | linear_combination -(Real.sqrt 3 / 2) * hr_eq
      | linear_combination (Real.sqrt 3 / 2) * hr_eq
      | linear_combination hv_eq | linear_combination hz₃_eq | linear_combination hz₄_eq
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hli : LinearIndependent ℝ ![sameSideFin5Config 1 - sameSideFin5Config 0,
      sameSideFin5Config 2 - sameSideFin5Config 0] :=
    linearIndependent_pair_of_det_ne_zero 0 1 (ne_of_gt (by
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
      simp [sameSideFin5Config]; norm_num; linarith))
  have hspan : affineSpan ℝ (sameSideFin5Config '' {j : Fin 5 | j ≠ 3 ∧ j ≠ 4}) = xyPlane := by
    refine affineSpan_image_eq_of_linearIndependent xyPlane_finrank (fun j hj ↦ ?_)
      (by decide : (0 : Fin 5) ∈ _) (by decide : (1 : Fin 5) ∈ _) (by decide : (2 : Fin 5) ∈ _) hli
    rw [mem_xyPlane_iff]; fin_cases j <;>
      first | exact absurd rfl hj.1 | exact absurd rfl hj.2 | simp [sameSideFin5Config]
  refine ⟨m, sameSideFin5Config, hm_pos,
    (isSameSideBiPyramidalCentralConfig_iff_of_finrank_eq_three
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).mpr ⟨hm_pos, hcc, xyPlane, 0, e₂, 3, 4,
      by decide, xyPlane_finrank, hspan, (mem_xyPlane_iff _).mpr rfl, by simp [e₂],
      mem_xyPlane_iff_inner, by
        rw [sub_zero, sub_zero, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]; simp [sameSideFin5Config]⟩⟩

end PyramidalPositiveWitnesses

end PaperLib.Dynamics.NBody
