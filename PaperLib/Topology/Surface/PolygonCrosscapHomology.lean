module

public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonMoebius
import PaperLib.Topology.SurfaceMappingClass.PolygonNormalization
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import PaperLib.Topology.SurfaceMappingClass.RadoTriangulation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.AddCircle
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Circle.AddCircle

/-!
# Rational Homology and Distinctness of Non-Orientable Polygonal Surface Quotients

Computes `H_n(PolygonQuotient (crosscapWord k); ℚ)` (`n = 0, 1, 2`) for `k ≥ 1`, proving
`dim_ℚ H₁ = k - 1`, `H₂ = 0`, and rational Euler characteristic `b₀ - b₁ + b₂ = 2 - k`, and
deduces pairwise non-homeomorphism and uniqueness of closed polygonal surface normal forms
(`sphereWord`, `orientableWord g` for `g ≥ 1`, `crosscapWord k` for `k ≥ 1`) under standard Lean
axioms.

## Main declarations

- `PaperLib.rationalBetti`, `PaperLib.rationalEulerChar`, `PaperLib.crosscapBoundary`.
- `PaperLib.Homeomorph.rationalBetti_eq`, `PaperLib.Homeomorph.rationalEulerChar_eq`.
- `PaperLib.finrank_singularHomology_one_crosscapBoundary`,
  `PaperLib.finrank_singularHomology_one_crosscapWord`,
  `PaperLib.isZero_singularHomology_two_crosscapWord`, `PaperLib.rationalEulerChar_crosscapWord`.
- `PaperLib.crosscapWord_homeomorph_iff`,
  `PaperLib.not_nonempty_homeomorph_sphereWord_crosscapWord`,
  `PaperLib.not_nonempty_homeomorph_orientableWord_crosscapWord`,
  `PaperLib.normalForm_homeomorph_unique`.

## References

- W. S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer, 1991,
  DOI: 10.1007/978-1-4939-9063-4.
- J. Stillwell, *Classical Topology and Combinatorial Group Theory*, 2nd ed., GTM 72, Springer,
  1993, DOI: 10.1007/978-1-4612-4372-4.
- I. Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106 (1963),
  259–269, DOI: 10.1090/s0002-9947-1963-0143186-0.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology
open scoped OnePoint unitInterval TensorProduct

namespace PaperLib

/-! ### 1. Rational Betti Numbers and Rational Euler Characteristic -/

section RationalInvariants

/-- The `n`-th rational Betti number `dim_ℚ H_n(X; ℚ)` of a topological space `X`. -/
def rationalBetti (n : ℕ) (X : Type) [TopologicalSpace X] : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))

/-- Definitional unfolding of `PaperLib.rationalBetti`. -/
theorem rationalBetti_def (n : ℕ) (X : Type) [TopologicalSpace X] :
    rationalBetti n X = Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  by rfl

/-- The surface rational Euler characteristic `b₀(X) - b₁(X) + b₂(X)` in `ℤ`. -/
def rationalEulerChar (X : Type) [TopologicalSpace X] : ℤ :=
  (rationalBetti 0 X : ℤ) - (rationalBetti 1 X : ℤ) + (rationalBetti 2 X : ℤ)

/-- Definitional unfolding of `PaperLib.rationalEulerChar`. -/
theorem rationalEulerChar_def (X : Type) [TopologicalSpace X] :
    rationalEulerChar X =
      (rationalBetti 0 X : ℤ) - (rationalBetti 1 X : ℤ) + (rationalBetti 2 X : ℤ) := by rfl

namespace Homeomorph

/-- Homeomorphic spaces have equal rational Betti numbers in every degree. -/
theorem rationalBetti_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) : rationalBetti n X = rationalBetti n Y := by
  rw [rationalBetti_def, rationalBetti_def]
  exact (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℚ ℚ) n).toLinearEquiv.finrank_eq

/-- Homeomorphic spaces have equal rational Euler characteristic `b₀ - b₁ + b₂`. -/
theorem rationalEulerChar_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : rationalEulerChar X = rationalEulerChar Y := by
  rw [rationalEulerChar_def, rationalEulerChar_def,
    rationalBetti_eq e 0, rationalBetti_eq e 1, rationalBetti_eq e 2]

end Homeomorph

/-- Every contractible space has `rationalBetti 0 X = 1` and `rationalBetti n X = 0` for `n ≠ 0`. -/
@[simp]
theorem rationalBetti_of_contractibleSpace (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : rationalBetti n X = if n = 0 then 1 else 0 := by
  rw [rationalBetti_def, ModuleCat.finrank_singularHomology_of_contractibleSpace]; simp

/-- Every contractible space has rational Euler characteristic `1`. -/
@[simp]
theorem rationalEulerChar_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : rationalEulerChar X = 1 := by simp [rationalEulerChar_def]

end RationalInvariants

/-! ### 2. Private Homology and Quotient-Map Helpers -/

section PrivateHelpers

private abbrev QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private abbrev SingH (n : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of Y)

private lemma finite_of_isZero_mod {M : ModuleCat.{0} ℚ} (hM : IsZero M) : Module.Finite ℚ M :=
  ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
    rw [(ModuleCat.subsingleton_of_isZero hM).elim x 0]; exact zero_mem _⟩⟩

private lemma finrank_singularHomology_zero_of_pathConnected (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] : Module.Finite ℚ (SingH 0 Y) ∧ Module.finrank ℚ (SingH 0 Y) = 1 := by
  have hpi : Unique (ZerothHomotopy (TopCat.of Y)) :=
    { default := ZerothHomotopy.mk (Nonempty.some inferInstance)
      uniq := fun c ↦ by
        obtain ⟨y, hy⟩ := Quotient.exists_rep c
        rw [← hy]; exact Quotient.sound (PathConnectedSpace.joined y _) }
  let leq := ((TopCat.of Y).singularHomology₀Iso QMod ≪≫
    Limits.coproductUniqueIso (fun _ : ZerothHomotopy (TopCat.of Y) ↦ QMod)).toLinearEquiv
  exact ⟨Module.Finite.equiv leq.symm, leq.finrank_eq.trans (Module.finrank_self ℚ)⟩

private lemma homology_contractible_summary (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y]
    (n : ℕ) : Module.Finite ℚ (SingH n Y) ∧ (n = 0 → Module.finrank ℚ (SingH n Y) = 1) ∧
      (1 ≤ n → IsZero (SingH n Y)) := by
  by_cases h0 : n = 0
  · subst h0
    exact ⟨ModuleCat.finite_singularHomology_of_contractibleSpace QMod (TopCat.of Y) 0,
      fun _ ↦ by rw [← rationalBetti_def]; exact rationalBetti_of_contractibleSpace Y 0,
      fun h ↦ absurd h (by omega)⟩
  · have hz := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace QMod (TopCat.of Y) h0
    exact ⟨finite_of_isZero_mod hz, fun h ↦ absurd h h0, fun _ ↦ hz⟩

private lemma injective_mayerVietorisδ_of_isZero {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {m q : ℕ} (hmq : q + 1 = m)
    (hUm : IsZero (SingH m ↥U)) (hVm : IsZero (SingH m ↥V)) :
    Function.Injective (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU hV hUV m q hmq).hom := by
  have hex3 := TopCat.mayerVietoris_exact₃ (X := TopCat.of X) QMod hU hV hUV m q hmq
  have : Subsingleton (SingH m ↥U) := ModuleCat.subsingleton_of_isZero hUm
  have : Subsingleton (SingH m ↥V) := ModuleCat.subsingleton_of_isZero hVm
  have hbip_sub : Subsingleton ↥(SingH m ↥U ⊞ SingH m ↥V : ModuleCat.{0} ℚ) :=
    (ModuleCat.biprodIsoProd (SingH m ↥U) (SingH m ↥V)).toLinearEquiv.injective.subsingleton
  rw [← LinearMap.ker_eq_bot, ← hex3.moduleCat_range_eq_ker]; ext x
  simp only [LinearMap.mem_range, Submodule.mem_bot]
  exact ⟨fun ⟨z, hz⟩ ↦ by have hz0 : z = 0 := hbip_sub.elim z 0; rw [← hz, hz0, map_zero],
    fun hx ↦ ⟨0, by rw [hx, map_zero]⟩⟩

private lemma continuous_homotopy_of_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (H : unitInterval × Y → Z) (hH : Continuous fun p : unitInterval × X ↦ H (p.1, q p.2)) :
    Continuous H := by
  let G : C(X × unitInterval, Z) := ⟨fun p ↦ H (p.2, q p.1), hH.comp continuous_swap⟩
  let F : Y → C(unitInterval, Z) := fun y ↦ ⟨fun s ↦ H (s, y), by
    obtain ⟨x, rfl⟩ := hq.surjective y; exact hH.comp (continuous_id.prodMk continuous_const)⟩
  have hF : Continuous F := hq.continuous_iff.mpr <| by
    rw [show F ∘ q = G.curry by ext x s; rfl]; exact G.curry.continuous
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap

private lemma isQuotientMap_isOpen_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsQuotientMap q) (s : Set Y) : IsOpen s ↔ IsOpen (q ⁻¹' s) := by
  rw [← isClosed_compl_iff, ← isClosed_compl_iff, ← Set.preimage_compl]
  exact (isQuotientMap_iff_isClosed.mp hq).2 sᶜ

private lemma preimage_subtypeVal_image {X Y : Type*} (q : X → Y) (A : Set Y) (s : Set A) :
    q ⁻¹' ((Subtype.val : A → Y) '' s) =
      (Subtype.val : ↥(q ⁻¹' A) → X) '' ((fun x : ↥(q ⁻¹' A) ↦ (⟨q x.1, x.2⟩ : A)) ⁻¹' s) := by
  ext x; simp only [mem_preimage, mem_image, Subtype.exists]
  exact ⟨fun ⟨y, hy, hys, hqx⟩ ↦ ⟨x, hqx.symm ▸ hy, by simpa [hqx] using hys, rfl⟩,
    fun ⟨x', hx', hmem, hEq⟩ ↦ ⟨q x', hx', hmem, congrArg q hEq⟩⟩

private lemma isQuotientMap_restrict_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsQuotientMap q) {A : Set Y} (hA : IsClosed (q ⁻¹' A)) :
    IsQuotientMap (fun x : ↥(q ⁻¹' A) ↦ (⟨q x.1, x.2⟩ : A)) :=
  let hA_c : IsClosed A := ((isQuotientMap_iff_isClosed.mp hq).2 A).mpr hA
  isQuotientMap_iff_isClosed.mpr ⟨fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y; exact ⟨⟨x, hy⟩, rfl⟩, fun s ↦ by
    rw [hA_c.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
      (isQuotientMap_iff_isClosed.mp hq).2, preimage_subtypeVal_image,
      ← hA.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]⟩

private lemma isQuotientMap_restrict_of_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsQuotientMap q) {U : Set Y} (hU : IsOpen (q ⁻¹' U)) :
    IsQuotientMap (fun x : ↥(q ⁻¹' U) ↦ (⟨q x.1, x.2⟩ : U)) :=
  let hU_o : IsOpen U := (isQuotientMap_isOpen_iff hq U).mpr hU
  isQuotientMap_iff_isClosed.mpr ⟨fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y; exact ⟨⟨x, hy⟩, rfl⟩, fun s ↦ by
    rw [← isOpen_compl_iff, ← isOpen_compl_iff, ← Set.preimage_compl,
      hU_o.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isQuotientMap_isOpen_iff hq,
      preimage_subtypeVal_image, ← hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]⟩

private def homeomorphOfBijectiveQuotientMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsQuotientMap q) (hinj : Function.Injective q) : X ≃ₜ Y :=
  let e : X ≃ Y := Equiv.ofBijective q ⟨hinj, hq.surjective⟩
  { toEquiv := e, continuous_toFun := hq.continuous
    continuous_invFun := hq.continuous_iff.mpr <| by
      change Continuous (e.symm ∘ q)
      rw [show e.symm ∘ q = id from funext fun x ↦ e.symm_apply_apply x]; exact continuous_id }

private lemma pathConnectedSpace_addCircle_one : PathConnectedSpace (AddCircle (1 : ℝ)) :=
  pathConnectedSpace_iff_univ.mpr <| by
    rw [← QuotientAddGroup.mk_surjective.range_eq, ← Set.image_univ]
    exact (pathConnectedSpace_iff_univ.mp inferInstance).image QuotientAddGroup.continuous_mk

private lemma norm_inv_smul_self {w : ℂ} (hw : w ≠ 0) : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

end PrivateHelpers

/-! ### 3. Exact Equivalence Relation of `crosscapWord k` -/

section CrosscapEquivalence

open Homeomorph.MappingClassGroup

/-- The boundary `1`-skeleton `B_k = q(∂ B̄(0, 1)) ⊆ PolygonQuotient (crosscapWord k)`. -/
def crosscapBoundary (k : ℕ) : Set (PolygonQuotient (crosscapWord k)) :=
  polygonQuotientMk (crosscapWord k) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}

/-- Definitional unfolding of `PaperLib.crosscapBoundary`. -/
theorem crosscapBoundary_def (k : ℕ) :
    crosscapBoundary k =
      polygonQuotientMk (crosscapWord k) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by rfl

private lemma crosscapWord_getElem (k : ℕ) (j : Fin (2 * k)) :
    (crosscapWord k)[j.1]'(by rw [crosscapWord_length]; exact j.2) = (j.1 / 2, true) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hsplit : crosscapWord (k + 1) = crosscapWord k ++ [(k, true), (k, true)] := by
      simp [crosscapWord_def, List.range_succ, List.flatMap_append]
    have hget : (crosscapWord (k + 1))[j.1]'(by rw [crosscapWord_length]; exact j.2) =
        (crosscapWord k ++ [(k, true), (k, true)])[j.1]'(by
          rw [← hsplit, crosscapWord_length]; exact j.2) := by simp [hsplit]
    rw [hget]; by_cases hj : j.1 < 2 * k
    · rw [List.getElem_append_left (by rw [crosscapWord_length]; exact hj)]; exact ih ⟨j.1, hj⟩
    · rw [List.getElem_append_right (by rw [crosscapWord_length]; omega)]
      rcases (show j.1 - (crosscapWord k).length = 0 ∨ j.1 - (crosscapWord k).length = 1 by
          rw [crosscapWord_length]; omega) with h0 | h1'
      · simp only [h0, List.getElem_cons_zero]
        ext <;> simp [show j.1 = 2 * k by rw [crosscapWord_length] at h0; omega]
      · simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
        ext <;> simp [show j.1 = 2 * k + 1 by rw [crosscapWord_length] at h1'; omega]; omega

private def acToDisk (x : AddCircle (1 : ℝ)) : closedBall (0 : ℂ) 1 :=
  ⟨(AddCircle.homeomorphCircle one_ne_zero x : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

private lemma continuous_acToDisk : Continuous acToDisk :=
  (continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous).subtype_mk _

private lemma norm_acToDisk (x : AddCircle (1 : ℝ)) : ‖(acToDisk x : ℂ)‖ = 1 := Circle.norm_coe _

private lemma acToDisk_coe (θ : ℝ) : acToDisk (θ : AddCircle (1 : ℝ)) = polygonCirclePt θ := by
  apply Subtype.ext
  have h1 : AddCircle.homeomorphCircle one_ne_zero (θ : AddCircle (1 : ℝ)) =
      Circle.exp (2 * Real.pi * θ) := by
    have hsymm := AddCircle.homeomorphCircle_symm_exp one_ne_zero θ; rw [div_one] at hsymm
    exact (AddCircle.homeomorphCircle one_ne_zero).symm.injective
      (by rw [Homeomorph.symm_apply_apply, hsymm])
  change (AddCircle.homeomorphCircle one_ne_zero (θ : AddCircle (1 : ℝ)) : ℂ) = _
  rw [h1, polygonCirclePt_val]; rfl

private lemma polygonCirclePt_eq_iff (θ₁ θ₂ : ℝ) :
    polygonCirclePt θ₁ = polygonCirclePt θ₂ ↔ ∃ m : ℤ, θ₂ = θ₁ + (m : ℝ) := by
  have hinj : Function.Injective acToDisk := fun _ _ h ↦
    (AddCircle.homeomorphCircle one_ne_zero).injective
      (Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ)) h))
  rw [← acToDisk_coe, ← acToDisk_coe, hinj.eq_iff, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by push_cast; linarith⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by push_cast; linarith⟩⟩

private lemma norm_polygonArc (n : ℕ) (j : Fin n) (t : Icc (0 : ℝ) 1) :
    ‖(polygonArc n j t : ℂ)‖ = 1 := by rw [polygonArc_eq_circlePt, ← acToDisk_coe, norm_acToDisk]

private lemma polygonArc_eq_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : Fin n}
    {t₁ t₂ : Icc (0 : ℝ) 1} (ht₁ : 0 < t₁.1 ∧ t₁.1 < 1)
    (heq : polygonArc n j₁ t₁ = polygonArc n j₂ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt, polygonCirclePt_eq_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (j₁.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j₁.2
  have hj2 : (j₂.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j₂.2
  have h1_pos : 0 < ((j₁.1 : ℝ) + t₁.1) / (n : ℝ) :=
    div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j₁.1, ht₁.1]) hn_pos
  have h1_lt : ((j₁.1 : ℝ) + t₁.1) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith [ht₁.2])
  have h2_0 : 0 ≤ ((j₂.1 : ℝ) + t₂.1) / (n : ℝ) :=
    div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j₂.1, t₂.2.1]) hn_pos.le
  have h2_1 : ((j₂.1 : ℝ) + t₂.1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith [t₂.2.2])
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
    omega
  subst hm0; simp only [Int.cast_zero, add_zero] at hm
  have hsum : (j₂.1 : ℝ) + t₂.1 = (j₁.1 : ℝ) + t₁.1 := (div_left_inj₀ hn_pos.ne').mp hm
  have hj_eq : j₁ = j₂ := by
    ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
      linarith [ht₁.2, t₂.2.1]
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
      linarith [ht₁.1, t₂.2.2]
  subst hj_eq; exact ⟨rfl, Subtype.ext (by linarith)⟩

private def isCrosscapVertex (k : ℕ) (z : closedBall (0 : ℂ) 1) : Prop :=
  ∃ j : Fin (2 * k), z = polygonArc (2 * k) j ⟨0, by norm_num⟩

private lemma polygonArc_one_isCrosscapVertex {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    isCrosscapVertex k (polygonArc (2 * k) j ⟨1, by norm_num⟩) := by
  refine ⟨⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt, polygonCirclePt_eq_iff]
  by_cases hlast : j.1 + 1 = 2 * k
  · refine ⟨-1, ?_⟩
    have h2k : (2 * k : ℝ) ≠ 0 := by positivity
    have hlastR : (j.1 : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hlast
    simp only [show (j.1 + 1) % (2 * k) = 0 by rw [hlast, Nat.mod_self], Nat.cast_zero, add_zero,
      Int.cast_neg, Int.cast_one]
    rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; rfl, hlastR, div_self h2k]; ring
  · exact ⟨0, by simp [Nat.mod_eq_of_lt (show j.1 + 1 < 2 * k by omega)]⟩

private lemma not_isCrosscapVertex_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k))
    {t : Icc (0 : ℝ) 1} (ht : 0 < t.1 ∧ t.1 < 1) :
    ¬ isCrosscapVertex k (polygonArc (2 * k) j t) := fun ⟨_, hj'⟩ ↦ by
  linarith [ht.1, congrArg Subtype.val (polygonArc_eq_of_mem_Ioo (by omega : 1 ≤ 2 * k) ht hj').2]

private def crosscapEqv (k : ℕ) (x y : closedBall (0 : ℂ) 1) : Prop :=
  x = y ∨ (isCrosscapVertex k x ∧ isCrosscapVertex k y) ∨
  (∃ (i : Fin k) (t : Ioo (0 : ℝ) 1) (b₁ b₂ : Fin 2),
    x = polygonArc (2 * k) ⟨2 * i.1 + b₁.1, by omega⟩ ⟨t.1, t.2.1.le, t.2.2.le⟩ ∧
    y = polygonArc (2 * k) ⟨2 * i.1 + b₂.1, by omega⟩ ⟨t.1, t.2.1.le, t.2.2.le⟩)

private lemma crosscapEqv_trans {k : ℕ} (hk : 1 ≤ k) {x y z : closedBall (0 : ℂ) 1}
    (h₁ : crosscapEqv k x y) (h₂ : crosscapEqv k y z) : crosscapEqv k x z := by
  rcases h₁ with rfl | ⟨hx, hy⟩ | ⟨i₁, t₁, b₁, b₂, hx, hy⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨_, hz⟩ | ⟨_, t₂, _, _, hy', _⟩
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · exact absurd (hy' ▸ hy)
        (not_isCrosscapVertex_of_mem_Ioo hk _ (t := ⟨t₂.1, t₂.2.1.le, t₂.2.2.le⟩) ⟨t₂.2.1, t₂.2.2⟩)
  · rcases h₂ with rfl | ⟨hy', _⟩ | ⟨i₂, t₂, c₁, c₂, hy', hz⟩
    · exact Or.inr (Or.inr ⟨i₁, t₁, b₁, b₂, hx, hy⟩)
    · exact absurd (hy ▸ hy')
        (not_isCrosscapVertex_of_mem_Ioo hk _ (t := ⟨t₁.1, t₁.2.1.le, t₁.2.2.le⟩) ⟨t₁.2.1, t₁.2.2⟩)
    · have ⟨hj, ht⟩ := polygonArc_eq_of_mem_Ioo (by omega : 1 ≤ 2 * k)
        (t₁ := ⟨t₁.1, t₁.2.1.le, t₁.2.2.le⟩) ⟨t₁.2.1, t₁.2.2⟩ (hy.symm.trans hy')
      have hjv : 2 * i₁.1 + b₂.1 = 2 * i₂.1 + c₁.1 := congrArg Fin.val hj
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have ht' : t₁ = t₂ := Subtype.ext (congrArg (fun s : Icc (0 : ℝ) 1 ↦ s.1) ht)
      subst hi; subst ht'; exact Or.inr (Or.inr ⟨i₁, t₁, b₁, c₂, hx, hz⟩)

private lemma polygonRel_crosscapWord_step {k : ℕ} (i : Fin k) (t : Icc (0 : ℝ) 1) :
    polygonRel (crosscapWord k) (polygonArc (2 * k) ⟨2 * i.1, by omega⟩ t)
      (polygonArc (2 * k) ⟨2 * i.1 + 1, by omega⟩ t) := by
  have hlen : (crosscapWord k).length = 2 * k := crosscapWord_length k
  let k₁ : Fin (crosscapWord k).length := ⟨2 * i.1, by omega⟩
  let k₂ : Fin (crosscapWord k).length := ⟨2 * i.1 + 1, by omega⟩
  have he1 : (crosscapWord k)[k₁.1] = (i.1, true) := by
    simpa [k₁, show 2 * i.1 / 2 = i.1 by omega] using crosscapWord_getElem k ⟨2 * i.1, by omega⟩
  have he2 : (crosscapWord k)[k₂.1] = (i.1, true) := by
    simpa [k₂, show (2 * i.1 + 1) / 2 = i.1 by omega] using
      crosscapWord_getElem k ⟨2 * i.1 + 1, by omega⟩
  rw [polygonRel_def]
  exact ⟨k₁, k₂, t, fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega,
    by rw [he1, he2], by rw [polygonArc_cast hlen]; rfl,
    by simp only [he1, he2, ↓reduceIte]; rw [polygonArc_cast hlen]; rfl⟩

private lemma eqvGen_crosscapWord_vertices {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    Relation.EqvGen (polygonRel (crosscapWord k))
      (polygonArc (2 * k) ⟨0, by omega⟩ ⟨0, by norm_num⟩)
      (polygonArc (2 * k) j ⟨0, by norm_num⟩) := by
  obtain ⟨m, hm⟩ := j; induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih =>
    refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
    let i : Fin k := ⟨m / 2, by omega⟩
    by_cases heven : m % 2 = 0
    · have h2i : 2 * i.1 = m := by dsimp [i]; omega
      exact Relation.EqvGen.rel _ _ (by
        convert polygonRel_crosscapWord_step i ⟨0, by norm_num⟩ using 2 <;> ext <;> simp [h2i])
    · have h2i : 2 * i.1 + 1 = m := by dsimp [i]; omega
      have hrel := polygonRel_crosscapWord_step i ⟨1, by norm_num⟩
      rw [show polygonArc (2 * k) ⟨2 * i.1, by omega⟩ ⟨1, by norm_num⟩ =
          polygonArc (2 * k) ⟨m, by omega⟩ ⟨0, by norm_num⟩ by
            rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt]; congr 1; push_cast [← h2i]; ring,
        show polygonArc (2 * k) ⟨2 * i.1 + 1, by omega⟩ ⟨1, by norm_num⟩ =
          polygonArc (2 * k) ⟨m + 1, hm⟩ ⟨0, by norm_num⟩ by
            rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt]; congr 1; push_cast [h2i]; ring]
        at hrel
      exact Relation.EqvGen.rel _ _ hrel

private lemma polygonQuotientMk_crosscapWord_eq_iff {k : ℕ} (hk : 1 ≤ k)
    (x y : closedBall (0 : ℂ) 1) :
    polygonQuotientMk (crosscapWord k) x = polygonQuotientMk (crosscapWord k) y ↔
      crosscapEqv k x y := by
  rw [polygonQuotientMk_eq_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨hx, hy⟩ | ⟨i, t, b₁, b₂, hx, hy⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
      · exact Or.inr (Or.inr ⟨i, t, b₂, b₁, hy, hx⟩)
    | trans _ _ _ _ _ ih₁ ih₂ => exact crosscapEqv_trans hk ih₁ ih₂
    | rel _ _ hab =>
      rw [polygonRel_def] at hab; obtain ⟨k₁, k₂, t, _, hlab, ha, hb⟩ := hab
      have hlen : (crosscapWord k).length = 2 * k := crosscapWord_length k
      let j₁ : Fin (2 * k) := k₁.cast hlen; let j₂ : Fin (2 * k) := k₂.cast hlen
      have hj1v : j₁.1 = k₁.1 := rfl; have hj2v : j₂.1 = k₂.1 := rfl
      have h1 : (crosscapWord k)[k₁.1] = (j₁.1 / 2, true) := crosscapWord_getElem k j₁
      have h2 : (crosscapWord k)[k₂.1] = (j₂.1 / 2, true) := crosscapWord_getElem k j₂
      have hj_div : j₁.1 / 2 = j₂.1 / 2 := by rw [h1, h2] at hlab; exact hlab
      simp only [h1, h2, ↓reduceIte] at hb; rw [polygonArc_cast hlen] at ha hb
      by_cases ht0 : t.1 = 0
      · rw [show t = ⟨0, by norm_num⟩ from Subtype.ext ht0] at ha hb
        exact Or.inr (Or.inl ⟨⟨j₁, ha⟩, ⟨j₂, hb⟩⟩)
      · by_cases ht1 : t.1 = 1
        · rw [show t = ⟨1, by norm_num⟩ from Subtype.ext ht1] at ha hb
          exact Or.inr (Or.inl ⟨ha ▸ polygonArc_one_isCrosscapVertex hk j₁,
            hb ▸ polygonArc_one_isCrosscapVertex hk j₂⟩)
        · refine Or.inr (Or.inr ⟨⟨j₁.1 / 2, by omega⟩,
            ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩,
            ⟨j₁.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨j₂.1 % 2, Nat.mod_lt _ two_pos⟩, ?_, ?_⟩)
          · rw [ha]; congr 1; ext; dsimp; omega
          · rw [hb]; congr 1; ext; dsimp; omega
  · rintro (rfl | ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩ | ⟨i, t, b₁, b₂, rfl, rfl⟩)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (eqvGen_crosscapWord_vertices hk j₁))
        (eqvGen_crosscapWord_vertices hk j₂)
    · fin_cases b₁ <;> fin_cases b₂
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (polygonRel_crosscapWord_step i _)
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (polygonRel_crosscapWord_step i _))
      · exact Relation.EqvGen.refl _

private lemma crosscapEqv_norm_lt_one {k : ℕ} {x y : closedBall (0 : ℂ) 1}
    (hx : ‖(x : ℂ)‖ < 1) (h : crosscapEqv k x y) : x = y := by
  rcases h with rfl | ⟨⟨_, rfl⟩, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · rfl
  · exfalso; rw [norm_polygonArc] at hx; linarith
  · exfalso; rw [norm_polygonArc] at hx; linarith

private lemma crosscapEqv_norm_eq_one_iff {k : ℕ} (hk : 1 ≤ k) {x y : closedBall (0 : ℂ) 1}
    (h : polygonQuotientMk (crosscapWord k) x = polygonQuotientMk (crosscapWord k) y) :
    x = y ∨ (‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1) := by
  by_cases hlt : ‖(x : ℂ)‖ < 1
  · exact Or.inl (crosscapEqv_norm_lt_one hlt ((polygonQuotientMk_crosscapWord_eq_iff hk _ _).mp h))
  · have hx1 : ‖(x : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hlt)
    by_cases hlt2 : ‖(y : ℂ)‖ < 1
    · exact Or.inl (crosscapEqv_norm_lt_one hlt2
        ((polygonQuotientMk_crosscapWord_eq_iff hk _ _).mp h.symm)).symm
    · exact Or.inr ⟨hx1, le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hlt2)⟩

end CrosscapEquivalence

/-! ### 4. Rational Homology of the Boundary Bouquet `crosscapBoundary k` -/

section BoundaryBouquetHomology

open Homeomorph.MappingClassGroup

private def qB (k : ℕ) (x : AddCircle (1 : ℝ)) : ↥(crosscapBoundary k) :=
  ⟨polygonQuotientMk (crosscapWord k) (acToDisk x), ⟨acToDisk x, norm_acToDisk x, rfl⟩⟩

private lemma isQuotientMap_qB {k : ℕ} (hk : 1 ≤ k) : IsQuotientMap (qB k) := by
  have hpre : polygonQuotientMk (crosscapWord k) ⁻¹' crosscapBoundary k =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z; simp only [mem_preimage, crosscapBoundary_def, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
    rcases crosscapEqv_norm_eq_one_iff hk heq.symm with rfl | ⟨hz1, _⟩ <;> assumption
  have hclosed : IsClosed (polygonQuotientMk (crosscapWord k) ⁻¹' crosscapBoundary k) := by
    rw [hpre]; exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  let e : AddCircle (1 : ℝ) ≃ₜ ↥{z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    { toFun := fun x ↦ ⟨acToDisk x, norm_acToDisk x⟩
      invFun := fun z ↦ (AddCircle.homeomorphCircle one_ne_zero).symm
        ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.2 z.2⟩
      left_inv := fun x ↦ (AddCircle.homeomorphCircle one_ne_zero).injective <|
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply
          ⟨(acToDisk x : ℂ), mem_sphere_zero_iff_norm.2 (norm_acToDisk x)⟩
      right_inv := fun z ↦ Subtype.ext <| Subtype.ext <| congrArg (fun u : Circle ↦ (u : ℂ))
        ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply
          ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.2 z.2⟩)
      continuous_toFun := continuous_acToDisk.subtype_mk _
      continuous_invFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  exact (isQuotientMap_restrict_of_isClosed (isQuotientMap_polygonQuotientMk (crosscapWord k))
    hclosed).comp (e.trans (Homeomorph.setCongr hpre.symm)).isQuotientMap

private def bouquetMk (k : ℕ) (p : Fin k × Icc (0 : ℝ) 1) : ↥(crosscapBoundary k) :=
  ⟨polygonQuotientMk (crosscapWord k) (polygonArc (2 * k) ⟨2 * p.1.1, by omega⟩ p.2),
    ⟨_, norm_polygonArc _ _ _, rfl⟩⟩

private lemma continuous_bouquetMk (k : ℕ) : Continuous (bouquetMk k) :=
  continuous_prod_of_discrete_left.mpr fun i ↦ Continuous.subtype_mk
    ((isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous.comp (Continuous.subtype_mk (by
      rw [show (fun t : Icc (0 : ℝ) 1 ↦ (polygonArc (2 * k) ⟨2 * i.1, by omega⟩ t : ℂ)) =
        fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (((2 * i.1 : ℝ) : ℂ) + (t.1 : ℂ)) /
          ((2 * k : ℕ) : ℂ)) by funext t; rw [polygonArc_val]; push_cast; rfl]; fun_prop) _)) _

private lemma qB_eq_bouquetMk_of_arc {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) (t : Icc (0 : ℝ) 1) :
    qB k ((((j.1 : ℝ) + t.1) / (2 * (k : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      bouquetMk k (⟨j.1 / 2, by omega⟩, t) := by
  apply Subtype.ext
  change polygonQuotientMk (crosscapWord k) (acToDisk _) =
    polygonQuotientMk (crosscapWord k) (polygonArc (2 * k) ⟨2 * (j.1 / 2), by omega⟩ t)
  rw [show acToDisk ((((j.1 : ℝ) + t.1) / (2 * (k : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      polygonArc (2 * k) j t by
    rw [acToDisk_coe, polygonArc_eq_circlePt]; congr 1; push_cast; ring,
    polygonQuotientMk_crosscapWord_eq_iff hk]
  by_cases heven : j.1 % 2 = 0
  · left; congr 1; ext; dsimp; omega
  · by_cases ht0 : t.1 = 0
    · rw [show t = ⟨0, by norm_num⟩ from Subtype.ext ht0]
      exact Or.inr (Or.inl ⟨⟨j, rfl⟩, ⟨_, rfl⟩⟩)
    · by_cases ht1 : t.1 = 1
      · rw [show t = ⟨1, by norm_num⟩ from Subtype.ext ht1]
        exact Or.inr (Or.inl ⟨polygonArc_one_isCrosscapVertex hk j,
          polygonArc_one_isCrosscapVertex hk _⟩)
      · exact Or.inr (Or.inr ⟨⟨j.1 / 2, by omega⟩,
          ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩,
          ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by congr 1; ext; dsimp; omega, rfl⟩)

private lemma isQuotientMap_bouquetMk {k : ℕ} (hk : 1 ≤ k) : IsQuotientMap (bouquetMk k) := by
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  let g : Fin (2 * k) × Icc (0 : ℝ) 1 → AddCircle (1 : ℝ) :=
    fun p ↦ ((((p.1.1 : ℝ) + p.2.1) / (2 * (k : ℝ)) : ℝ) : AddCircle (1 : ℝ))
  have hg_cont : Continuous g := continuous_prod_of_discrete_left.mpr fun _ ↦
    QuotientAddGroup.continuous_mk.comp (by fun_prop)
  have hg_surj : Function.Surjective g := fun x ↦ by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    set u := Int.fract θ; set v := (2 * (k : ℝ)) * u
    have hv0 : 0 ≤ v := mul_nonneg h2k_pos.le (Int.fract_nonneg θ)
    have hj_lt : ⌊v⌋₊ < 2 * k := by
      have : (⌊v⌋₊ : ℝ) < 2 * (k : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le hv0) (by nlinarith [Int.fract_lt_one θ])
      exact_mod_cast this
    refine ⟨(⟨⌊v⌋₊, hj_lt⟩, ⟨v - (⌊v⌋₊ : ℝ), sub_nonneg.mpr (Nat.floor_le hv0),
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one v)).le⟩), ?_⟩
    dsimp only [g]
    rw [show ((⌊v⌋₊ : ℝ) + (v - (⌊v⌋₊ : ℝ))) / (2 * (k : ℝ)) = u by
      rw [add_sub_cancel]; exact mul_div_cancel_left₀ u h2k_pos.ne',
      QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-⌊θ⌋, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, u, Int.fract]; ring⟩
  let p : Fin (2 * k) × Icc (0 : ℝ) 1 → Fin k × Icc (0 : ℝ) 1 :=
    fun q ↦ (⟨q.1.1 / 2, by omega⟩, q.2)
  have hp_cont : Continuous p := continuous_prod_of_discrete_left.mpr fun j ↦
    (continuous_const : Continuous fun _ : Icc (0 : ℝ) 1 ↦ (⟨j.1 / 2, by omega⟩ : Fin k)).prodMk
      continuous_id
  have hcomp : bouquetMk k ∘ p = qB k ∘ g :=
    funext fun ⟨j, t⟩ ↦ (qB_eq_bouquetMk_of_arc hk j t).symm
  exact (hcomp.symm ▸ (isQuotientMap_qB hk).comp
    (hg_cont.isClosedMap.isQuotientMap hg_cont hg_surj)).of_comp hp_cont (continuous_bouquetMk k)

private lemma bouquetMk_eq_iff {k : ℕ} (hk : 1 ≤ k) (p₁ p₂ : Fin k × Icc (0 : ℝ) 1) :
    bouquetMk k p₁ = bouquetMk k p₂ ↔
      p₁ = p₂ ∨ ((p₁.2.1 = 0 ∨ p₁.2.1 = 1) ∧ (p₂.2.1 = 0 ∨ p₂.2.1 = 1)) := by
  rw [Subtype.ext_iff]
  change polygonQuotientMk (crosscapWord k) (polygonArc (2 * k) ⟨2 * p₁.1.1, by omega⟩ p₁.2) =
    polygonQuotientMk (crosscapWord k) (polygonArc (2 * k) ⟨2 * p₂.1.1, by omega⟩ p₂.2) ↔ _
  rw [polygonQuotientMk_crosscapWord_eq_iff hk]
  have hbd : ∀ (i : Fin k) (t : Icc (0 : ℝ) 1),
      isCrosscapVertex k (polygonArc (2 * k) ⟨2 * i.1, by omega⟩ t) ↔ t.1 = 0 ∨ t.1 = 1 :=
    fun i t ↦ ⟨fun hv ↦ by
      by_contra hne; push Not at hne
      exact not_isCrosscapVertex_of_mem_Ioo hk _
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm hne.1), lt_of_le_of_ne t.2.2 hne.2⟩ hv,
     fun h ↦ h.elim (fun h0 ↦ by rw [show t = ⟨0, by norm_num⟩ from Subtype.ext h0]; exact ⟨_, rfl⟩)
       (fun h1 ↦ by rw [show t = ⟨1, by norm_num⟩ from Subtype.ext h1]
                    exact polygonArc_one_isCrosscapVertex hk _)⟩
  constructor
  · rintro (hsame | ⟨hv1, hv2⟩ | ⟨i, t, b₁, b₂, h1, h2⟩)
    · by_cases ht1 : p₁.2.1 = 0 ∨ p₁.2.1 = 1
      · exact Or.inr ⟨ht1, (hbd p₂.1 p₂.2).mp (hsame ▸ (hbd p₁.1 p₁.2).mpr ht1)⟩
      · push Not at ht1
        have ⟨hj, ht⟩ := polygonArc_eq_of_mem_Ioo (by omega : 1 ≤ 2 * k)
          ⟨lt_of_le_of_ne p₁.2.2.1 (Ne.symm ht1.1), lt_of_le_of_ne p₁.2.2.2 ht1.2⟩ hsame
        exact Or.inl (Prod.ext (Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega)) ht)
    · exact Or.inr ⟨(hbd p₁.1 p₁.2).mp hv1, (hbd p₂.1 p₂.2).mp hv2⟩
    · have ⟨hj1, ht1⟩ := polygonArc_eq_of_mem_Ioo (by omega : 1 ≤ 2 * k)
        (t₁ := ⟨t.1, t.2.1.le, t.2.2.le⟩) t.2 h1.symm
      have ⟨hj2, ht2⟩ := polygonArc_eq_of_mem_Ioo (by omega : 1 ≤ 2 * k)
        (t₁ := ⟨t.1, t.2.1.le, t.2.2.le⟩) t.2 h2.symm
      have h1v : 2 * i.1 + b₁.1 = 2 * p₁.1.1 := congrArg Fin.val hj1
      have h2v : 2 * i.1 + b₂.1 = 2 * p₂.1.1 := congrArg Fin.val hj2
      exact Or.inl (Prod.ext (Fin.ext (by omega)) (ht1.symm.trans ht2))
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨(hbd p₁.1 p₁.2).mpr h1, (hbd p₂.1 p₂.2).mpr h2⟩)

private def crosscapBoundaryHomeomorphSphereBouquet {k : ℕ} (hk : 1 ≤ k) :
    ↥(crosscapBoundary k) ≃ₜ TopCat.sphereWedge.{0} (fun _ : Fin k ↦ 1) := by
  let bC : C(Fin k × Icc (0 : ℝ) 1, ↥(crosscapBoundary k)) := ⟨bouquetMk k, continuous_bouquetMk k⟩
  have hbC : IsQuotientMap bC := isQuotientMap_bouquetMk hk
  let eS0 : AddCircle (1 : ℝ) ≃ₜ TopCat.sphere.{0} 1 :=
    (AddCircle.homeomorphCircle one_ne_zero).trans TauCeti.circleHomeomorphTopCatSphereOne
  let eS1 : AddCircle (1 : ℝ) ≃ₜ TopCat.sphere.{0} 1 :=
    (Homeomorph.addRight (eS0.symm (TopCat.sphereBasepoint.{0} 1))).trans eS0
  have heS1_zero : eS1 0 = TopCat.sphereBasepoint.{0} 1 := by simp [eS1]
  have heS1_eq_iff : ∀ t₁ t₂ : Icc (0 : ℝ) 1,
      eS1 (t₁.1 : AddCircle (1 : ℝ)) = eS1 (t₂.1 : AddCircle (1 : ℝ)) ↔
        t₁ = t₂ ∨ ((t₁.1 = 0 ∨ t₁.1 = 1) ∧ (t₂.1 = 0 ∨ t₂.1 = 1)) := fun t₁ t₂ ↦ by
    rw [eS1.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, mul_one]; constructor
    · rintro ⟨m, hm⟩
      have hm1 : m = -1 ∨ m = 0 ∨ m = 1 := by
        have h1 : (m : ℝ) < 2 := by linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
        have h2 : (-2 : ℝ) < m := by linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
        have : m < 2 := by exact_mod_cast h1
        have : -2 < m := by exact_mod_cast h2
        omega
      rcases hm1 with rfl | rfl | rfl
      · right; exact ⟨Or.inl (by push_cast at hm; linarith [t₁.2.1, t₂.2.2]),
          Or.inr (by push_cast at hm; linarith [t₁.2.1, t₂.2.2])⟩
      · left; exact Subtype.ext (by push_cast at hm; linarith)
      · right; exact ⟨Or.inr (by push_cast at hm; linarith [t₁.2.2, t₂.2.1]),
          Or.inl (by push_cast at hm; linarith [t₁.2.2, t₂.2.1])⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨0, by simp⟩
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact ⟨0, by rw [h1, h2]; norm_num⟩
        · exact ⟨-1, by rw [h1, h2]; norm_num⟩
        · exact ⟨1, by rw [h1, h2]; norm_num⟩
        · exact ⟨0, by rw [h1, h2]; norm_num⟩
  let qA : C(Icc (0 : ℝ) 1, AddCircle (1 : ℝ)) :=
    ⟨fun t ↦ (t.1 : AddCircle (1 : ℝ)), QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hqA : IsQuotientMap qA := qA.continuous.isClosedMap.isQuotientMap qA.continuous fun x ↦ by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨⟨Int.fract θ, Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, ?_⟩
    change ((Int.fract θ : ℝ) : AddCircle (1 : ℝ)) = (θ : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-⌊θ⌋, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]; ring⟩
  let qS : C(Icc (0 : ℝ) 1, TopCat.sphere.{0} 1) := ⟨eS1 ∘ qA, eS1.continuous.comp qA.continuous⟩
  have hqS : IsQuotientMap qS := eS1.isQuotientMap.comp hqA
  let bp : ∀ _ : Fin k, TopCat.sphere.{0} 1 := fun _ ↦ TopCat.sphereBasepoint.{0} 1
  let fwdRaw : C(Fin k × Icc (0 : ℝ) 1, TauCeti.WedgeSum bp) :=
    ⟨fun p ↦ TauCeti.WedgeSum.incl bp p.1 (qS p.2), continuous_prod_of_discrete_left.mpr fun i ↦
      (TauCeti.WedgeSum.incl bp i).continuous.comp qS.continuous⟩
  have hfwd_fac : Function.FactorsThrough fwdRaw bC := fun p₁ p₂ heq ↦ by
    rcases (bouquetMk_eq_iff hk p₁ p₂).mp heq with rfl | ⟨h1, h2⟩
    · rfl
    · have hbp : ∀ t : Icc (0 : ℝ) 1, (t.1 = 0 ∨ t.1 = 1) → qS t = TopCat.sphereBasepoint.{0} 1 :=
        fun t ht ↦ by
          change eS1 (t.1 : AddCircle (1 : ℝ)) = TopCat.sphereBasepoint.{0} 1
          rcases ht with h0 | h1'
          · rw [h0]; exact heS1_zero
          · rw [h1', show ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 from AddCircle.coe_period 1]
            exact heS1_zero
      change TauCeti.WedgeSum.incl bp p₁.1 (qS p₁.2) = TauCeti.WedgeSum.incl bp p₂.1 (qS p₂.2)
      rw [hbp p₁.2 h1, hbp p₂.2 h2, TauCeti.WedgeSum.incl_eq_base_iff.mpr rfl,
        TauCeti.WedgeSum.incl_eq_base_iff.mpr rfl]
  let fwd : C(↥(crosscapBoundary k), TauCeti.WedgeSum bp) := hbC.lift fwdRaw hfwd_fac
  have hfwd_eval : ∀ p, fwd (bouquetMk k p) = fwdRaw p := fun p ↦
    DFunLike.congr_fun (hbC.lift_comp fwdRaw hfwd_fac) p
  let v₀ : ↥(crosscapBoundary k) := bouquetMk k (⟨0, hk⟩, ⟨0, by norm_num⟩)
  let branchRaw : ∀ i : Fin k, C(Icc (0 : ℝ) 1, ↥(crosscapBoundary k)) := fun i ↦
    ⟨fun t ↦ bouquetMk k (i, t),
      (continuous_bouquetMk k).comp (continuous_const.prodMk continuous_id)⟩
  have hbranch_fac : ∀ i : Fin k, Function.FactorsThrough (branchRaw i) qS := fun i t₁ t₂ ht ↦ by
    change bouquetMk k (i, t₁) = bouquetMk k (i, t₂); rw [bouquetMk_eq_iff hk]
    exact ((heS1_eq_iff t₁ t₂).mp ht).imp (fun h ↦ by subst h; rfl) id
  let branch : ∀ i : Fin k, C(TopCat.sphere.{0} 1, ↥(crosscapBoundary k)) := fun i ↦
    hqS.lift (branchRaw i) (hbranch_fac i)
  have hbranch_eval : ∀ i t, branch i (qS t) = bouquetMk k (i, t) := fun i t ↦
    DFunLike.congr_fun (hqS.lift_comp (branchRaw i) (hbranch_fac i)) t
  have hbranch_bp : ∀ i : Fin k, branch i (bp i) = v₀ := fun i ↦ by
    change branch i (TopCat.sphereBasepoint.{0} 1) = v₀
    rw [← heS1_zero, show eS1 0 = qS ⟨0, by norm_num⟩ from rfl, hbranch_eval, bouquetMk_eq_iff hk]
    exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  let inv : C(TauCeti.WedgeSum bp, ↥(crosscapBoundary k)) :=
    TauCeti.WedgeSum.lift branch v₀ hbranch_bp
  exact
    { toFun := fwd, invFun := inv, continuous_toFun := fwd.continuous
      continuous_invFun := inv.continuous
      left_inv := fun y ↦ by
        obtain ⟨p, rfl⟩ := hbC.surjective y; change inv (fwd (bouquetMk k p)) = bouquetMk k p
        rw [hfwd_eval]; exact (TauCeti.WedgeSum.lift_incl branch v₀ hbranch_bp p.1 (qS p.2)).trans
          (hbranch_eval p.1 p.2)
      right_inv := fun w ↦ by
        refine TauCeti.WedgeSum.ind ?_ (fun i z ↦ ?_) w
        · change fwd (inv (TauCeti.WedgeSum.base bp)) = TauCeti.WedgeSum.base bp
          rw [show TauCeti.WedgeSum.base bp = TauCeti.WedgeSum.incl bp ⟨0, hk⟩ (bp ⟨0, hk⟩) from
              (TauCeti.WedgeSum.incl_eq_base_iff.mpr rfl).symm,
            TauCeti.WedgeSum.lift_incl, hbranch_bp]
          exact (hfwd_eval (⟨0, hk⟩, ⟨0, by norm_num⟩)).trans (by
            change TauCeti.WedgeSum.incl bp ⟨0, hk⟩ (eS1 0) = _; rw [heS1_zero])
        · obtain ⟨t, rfl⟩ := hqS.surjective z
          rw [TauCeti.WedgeSum.lift_incl, hbranch_eval, hfwd_eval]; rfl }

private lemma homology_crosscapBoundary {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Module.Finite ℚ (SingH n ↥(crosscapBoundary k)) ∧
      (n = 0 → Module.finrank ℚ (SingH n ↥(crosscapBoundary k)) = 1) ∧
      (n = 1 → Module.finrank ℚ (SingH n ↥(crosscapBoundary k)) = k) ∧
      (2 ≤ n → IsZero (SingH n ↥(crosscapBoundary k))) := by
  let B := ↥(crosscapBoundary k)
  match n with
  | 0 =>
    have : PathConnectedSpace B := pathConnectedSpace_iff_univ.mpr <| by
      rw [← (isQuotientMap_qB hk).surjective.range_eq, ← Set.image_univ]
      exact (pathConnectedSpace_iff_univ.mp pathConnectedSpace_addCircle_one).image
        (isQuotientMap_qB hk).continuous
    have h0 := finrank_singularHomology_zero_of_pathConnected B
    exact ⟨h0.1, fun _ ↦ h0.2, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  | m + 1 =>
    let iso : SingH (m + 1) B ≅
        (TauCeti.reducedSingularHomologyFunctor QMod (m + 1)).obj (TopCat.sphereBouquet k 1) :=
      ((crosscapBoundaryHomeomorphSphereBouquet hk).toHomotopyEquiv.singularHomologyIso QMod
        (m + 1)) ≪≫ ((TauCeti.reducedSingularHomologySuccIso QMod m).app _).symm ≪≫
        (TauCeti.reducedSingularHomologyFunctor QMod (m + 1)).mapIso
          (eqToIso (TopCat.sphereBouquet_def k 1).symm)
    have : Module.Finite ℚ
        ((TauCeti.reducedSingularHomologyFunctor QMod (m + 1)).obj (TopCat.sphereBouquet k 1)) :=
      TopCat.finite_reducedSingularHomology_sphereBouquet ℚ k 1 (m + 1)
    refine ⟨Module.Finite.equiv iso.toLinearEquiv.symm, fun h ↦ absurd h (by omega), fun hm ↦ ?_,
      fun hm ↦ (TopCat.isZero_reducedSingularHomology_sphereBouquet_of_ne ℚ k 1 (m + 1)
        (by omega)).of_iso iso⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact iso.toLinearEquiv.finrank_eq.trans
      (by simp [TopCat.finrank_reducedSingularHomology_sphereBouquet])

/-- **First rational Betti number of the crosscap `2k`-gon boundary bouquet**:
for every `k ≥ 1`, `dim_ℚ H₁(crosscapBoundary k; ℚ) = k`. -/
theorem finrank_singularHomology_one_crosscapBoundary {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(crosscapBoundary k))) = k :=
  (homology_crosscapBoundary hk 1).2.2.1 rfl

end BoundaryBouquetHomology

/-! ### 5. Rational Homology of `PolygonQuotient (crosscapWord k)` -/

section CrosscapSurfaceHomology

open Homeomorph.MappingClassGroup

private lemma addCircle_fundamentalClass_ne_zero : AddCircle.fundamentalClass (1 : ℝ) ≠ 0 := by
  intro h0
  have : PathConnectedSpace (AddCircle (1 : ℝ)) := pathConnectedSpace_addCircle_one
  let γ : Path (0 : AddCircle (1 : ℝ)) 0 := AddCircle.zsmulLoop 1 0 1
  let e := AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero
  have h1 : TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (AddCircle (1 : ℝ)))
      (x := (0 : AddCircle (1 : ℝ))) (Additive.ofMul (Group.Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = 0 := by
    rw [TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk,
      ← AddCircle.fundamentalClass_def]; exact h0
  have h2 : Group.Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ)) = 1 := Additive.ofMul.injective
    ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (AddCircle (1 : ℝ)))
      (x := (0 : AddCircle (1 : ℝ)))).injective (h1.trans (map_zero _).symm))
  have h3 : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
    have := congrArg (Group.Abelianization.lift e.toMonoidHom) h2
    rw [Group.Abelianization.lift_apply_of, map_one] at this; exact this
  have hmon := (AddCircle.fundamentalGroupMulEquivZero_eq_one_iff 1 one_ne_zero _).mp h3
  have hcov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let g₁ := hcov.liftPath γ.toContinuousMap 0 (by simp [γ, AddCircle.zsmulLoop])
  have hcomp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ (Subtype.val : unitInterval → ℝ) := by
    funext t; have hl := congrFun (hcov.liftPath_lifts γ.toContinuousMap 0
      (by simp [γ, AddCircle.zsmulLoop])) t
    dsimp only [Function.comp_apply] at hl ⊢; rw [hl]; simp [γ, AddCircle.zsmulLoop]
  have hgeq : (g₁ : unitInterval → ℝ) = Subtype.val :=
    hcov.eq_of_comp_eq g₁.continuous continuous_subtype_val hcomp 0
      (hcov.liftPath_zero γ.toContinuousMap 0 (by simp [γ, AddCircle.zsmulLoop]))
  have hg1 : g₁ 1 = 1 := congrFun hgeq 1
  have hmon_val : g₁ 1 = 0 := congrArg Subtype.val hmon
  linarith

private lemma injective_singularHomologyMap_rat_mulTwo :
    Function.Injective (ContinuousMap.singularHomologyMap ℚ 1
      (⟨fun x : AddCircle (1 : ℝ) ↦ (2 : ℤ) • x, continuous_zsmul 2⟩ :
        C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)))) := by
  let f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := ⟨fun x ↦ (2 : ℤ) • x, continuous_zsmul 2⟩
  let H1Z := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (AddCircle (1 : ℝ)))
  let fZ : ↥H1Z →ₗ[ℤ] ↥H1Z := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom
  let c : ↥H1Z := AddCircle.fundamentalClass (1 : ℝ)
  have hfZc : fZ c = (2 : ℤ) • c := AddCircle.singularHomologyMap_zsmul_fundamentalClass (p := 1) 2
  let eZ : ↥H1Z ≃ₗ[ℤ] ℤ :=
    (((AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) 1) ≪≫ Circle.singularHomologyOneIso (ModuleCat.of ℤ ℤ)).toLinearEquiv
  have hfZ_all : ∀ x, fZ x = (2 : ℤ) • x := fun x ↦ by
    have hc_ne : eZ c ≠ 0 := fun h ↦
      addCircle_fundamentalClass_ne_zero (eZ.injective (h.trans (map_zero eZ).symm))
    have hcomm : eZ c • x = eZ x • c := eZ.injective (by simp [mul_comm])
    have hmul : eZ c * eZ (fZ x) = eZ c * (2 * eZ x) := by
      calc eZ c * eZ (fZ x) = eZ (eZ c • fZ x) := by rw [map_zsmul, smul_eq_mul]
        _ = eZ (fZ (eZ c • x)) := congrArg eZ (map_zsmul fZ (eZ c) x).symm
        _ = eZ (fZ (eZ x • c)) := by rw [hcomm]
        _ = eZ (eZ x • fZ c) := congrArg eZ (map_zsmul fZ (eZ x) c)
        _ = eZ x * eZ ((2 : ℤ) • c) := by rw [hfZc, map_zsmul, smul_eq_mul]
        _ = eZ c * (2 * eZ x) := by rw [map_zsmul, smul_eq_mul]; ring
    exact eZ.injective (by rw [mul_left_cancel₀ hc_ne hmul, map_zsmul, smul_eq_mul])
  have hfQ_all : ∀ y : SingH 1 (AddCircle (1 : ℝ)),
      (ContinuousMap.singularHomologyMap ℚ 1 f) y = (2 : ℚ) • y := fun y ↦ by
    have hbase : LinearMap.baseChange ℚ fZ = (2 : ℚ) • LinearMap.id := by
      ext x; change (TensorProduct.mk ℤ ℚ _ (1 : ℚ)) (fZ x) = (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x)
      rw [hfZ_all x, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ 2]; norm_cast
    have hnat := TopCat.ratTensorSingularHomologyEquiv_naturality (TopCat.ofHom f) 1
      ((TopCat.ratTensorSingularHomologyEquiv (TopCat.of (AddCircle (1 : ℝ))) 1).symm y)
    rw [LinearEquiv.apply_symm_apply] at hnat
    change (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj QMod).map
      (TopCat.ofHom f)).hom y = (2 : ℚ) • y
    rw [hnat, show LinearMap.baseChange ℚ _ = (2 : ℚ) • LinearMap.id from hbase,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply]
  intro x y hxy; rw [hfQ_all x, hfQ_all y] at hxy
  exact smul_right_injective _ (by norm_num : (2 : ℚ) ≠ 0) hxy

private def crosscapU (k : ℕ) : Set (PolygonQuotient (crosscapWord k)) :=
  polygonQuotientMk (crosscapWord k) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1}

private def crosscapV (k : ℕ) : Set (PolygonQuotient (crosscapWord k)) :=
  polygonQuotientMk (crosscapWord k) '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ 0}

private lemma preimage_crosscapU {k : ℕ} (hk : 1 ≤ k) :
    polygonQuotientMk (crosscapWord k) ⁻¹' crosscapU k =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
  ext z; simp only [mem_preimage, crosscapU, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ (crosscapEqv_norm_lt_one hw
    ((polygonQuotientMk_crosscapWord_eq_iff hk w z).mp heq)) ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma preimage_crosscapV {k : ℕ} (hk : 1 ≤ k) :
    polygonQuotientMk (crosscapWord k) ⁻¹' crosscapV k =
      {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ 0} := by
  ext z; simp only [mem_preimage, crosscapV, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, heq⟩ hz0 ↦ hw ((crosscapEqv_norm_lt_one
    (by rw [hz0, norm_zero]; exact zero_lt_one)
    ((polygonQuotientMk_crosscapWord_eq_iff hk z w).mp heq.symm)) ▸ hz0), fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma isOpen_crosscapU {k : ℕ} (hk : 1 ≤ k) : IsOpen (crosscapU k) := by
  rw [isQuotientMap_isOpen_iff (isQuotientMap_polygonQuotientMk (crosscapWord k)),
    preimage_crosscapU hk]
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

private lemma isOpen_crosscapV {k : ℕ} (hk : 1 ≤ k) : IsOpen (crosscapV k) := by
  rw [isQuotientMap_isOpen_iff (isQuotientMap_polygonQuotientMk (crosscapWord k)),
    preimage_crosscapV hk]
  exact isOpen_ne_fun continuous_subtype_val continuous_const

private def crosscapUHomeomorphBall {k : ℕ} (hk : 1 ≤ k) :
    { e : ↥(crosscapU k) ≃ₜ ball (0 : ℂ) 1 //
      ∀ (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ < 1),
        e.symm ⟨(z : ℂ), mem_ball_zero_iff.2 hz⟩ =
          ⟨polygonQuotientMk (crosscapWord k) z, ⟨z, hz, rfl⟩⟩ } := by
  let WU := polygonQuotientMk (crosscapWord k) ⁻¹' crosscapU k; have hpre := preimage_crosscapU hk
  have hqU := isQuotientMap_restrict_of_isOpen (isQuotientMap_polygonQuotientMk (crosscapWord k))
    ((isOpen_crosscapU hk).preimage (isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous)
  have hinj : Function.Injective (fun z : ↥WU ↦
      (⟨polygonQuotientMk (crosscapWord k) z.1, z.2⟩ : ↥(crosscapU k))) := fun z₁ z₂ h ↦
    Subtype.ext <| crosscapEqv_norm_lt_one (by simpa [WU, hpre] using z₁.2)
      ((polygonQuotientMk_crosscapWord_eq_iff hk z₁.1 z₂.1).mp (congrArg Subtype.val h))
  let e2 : ↥WU ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨(z.1 : ℂ), by rw [mem_ball_zero_iff]; simpa [WU, hpre] using z.2⟩
      invFun := fun w ↦ ⟨⟨w.1, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.mp w.2).le⟩, by
        dsimp only [WU]; rw [hpre]; exact mem_ball_zero_iff.mp w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z ↦ by rw [mem_ball_zero_iff]; simpa [WU, hpre] using z.2
      continuous_invFun := (continuous_subtype_val.subtype_mk
        fun w ↦ mem_closedBall_zero_iff.2 (mem_ball_zero_iff.mp w.2).le).subtype_mk
        fun w ↦ by dsimp only [WU]; rw [hpre]; exact mem_ball_zero_iff.mp w.2 }
  exact ⟨(homeomorphOfBijectiveQuotientMap hqU hinj).symm.trans e2, fun _ _ ↦ rfl⟩

private def crosscapUVHomeomorphProd {k : ℕ} (hk : 1 ≤ k) :
    { e : ↥(crosscapU k ∩ crosscapV k) ≃ₜ AddCircle (1 : ℝ) × Ioo (0 : ℝ) 1 //
      ∀ (x : AddCircle (1 : ℝ)) (t : Ioo (0 : ℝ) 1),
        (e.symm (x, t)).1 = polygonQuotientMk (crosscapWord k)
          ⟨t.1 • (acToDisk x : ℂ), mem_closedBall_zero_iff.2 (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos t.2.1, norm_acToDisk, mul_one]
            exact t.2.2.le)⟩ } := by
  let eU := (crosscapUHomeomorphBall hk).1
  have hUV_ne : ∀ y : ↥(crosscapU k ∩ crosscapV k), (eU ⟨y.1, y.2.1⟩ : ℂ) ≠ 0 := by
    rintro ⟨y, hyU, ⟨z, hzV, rfl⟩⟩ h0
    have hz_lt : ‖(z : ℂ)‖ < 1 := by
      have : z ∈ polygonQuotientMk (crosscapWord k) ⁻¹' crosscapU k := hyU
      rwa [preimage_crosscapU hk] at this
    exact hzV ((by rw [← (crosscapUHomeomorphBall hk).2 z hz_lt, Homeomorph.apply_symm_apply] :
      (eU ⟨polygonQuotientMk (crosscapWord k) z, hyU⟩ : ℂ) = (z : ℂ)).symm.trans h0)
  let e1 : ↥(crosscapU k ∩ crosscapV k) ≃ₜ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1} :=
    { toFun := fun y ↦ ⟨(eU ⟨y.1, y.2.1⟩ : ℂ), norm_pos_iff.mpr (hUV_ne y),
        mem_ball_zero_iff.mp (eU ⟨y.1, y.2.1⟩).2⟩
      invFun := fun w ↦ let z : closedBall (0 : ℂ) 1 := ⟨w.1, mem_closedBall_zero_iff.2 w.2.2.le⟩
        ⟨polygonQuotientMk (crosscapWord k) z, ⟨z, w.2.2, rfl⟩, ⟨z, norm_pos_iff.mp w.2.1, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (by
        dsimp only
        have hlt : ‖(eU ⟨y.1, y.2.1⟩ : ℂ)‖ < 1 := mem_ball_zero_iff.mp (eU ⟨y.1, y.2.1⟩).2
        have hsymm := (crosscapUHomeomorphBall hk).2
          ⟨(eU ⟨y.1, y.2.1⟩ : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩ hlt
        exact (congrArg Subtype.val hsymm).symm.trans
          (congrArg Subtype.val (eU.symm_apply_apply ⟨y.1, y.2.1⟩)))
      right_inv := fun w ↦ Subtype.ext <| by
        change (eU ⟨polygonQuotientMk (crosscapWord k) _, _⟩ : ℂ) = w.1
        rw [← (crosscapUHomeomorphBall hk).2
          ⟨w.1, mem_closedBall_zero_iff.2 w.2.2.le⟩ w.2.2, Homeomorph.apply_symm_apply]
      continuous_toFun := (continuous_subtype_val.comp (eU.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := ((isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  have hnorm_smul : ∀ (u : Circle) (t : Ioo (0 : ℝ) 1), ‖t.1 • (u : ℂ)‖ = t.1 := fun u t ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos t.2.1, Circle.norm_coe, mul_one]
  let e2 : {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1} ≃ₜ Circle × Ioo (0 : ℝ) 1 :=
    { toFun := fun w ↦ (⟨(‖w.1‖⁻¹ : ℝ) • w.1, mem_sphere_zero_iff_norm.2
        (norm_inv_smul_self (norm_pos_iff.mp w.2.1))⟩, ⟨‖w.1‖, w.2⟩)
      invFun := fun p ↦ ⟨p.2.1 • (p.1 : ℂ), by
        change 0 < ‖p.2.1 • (p.1 : ℂ)‖ ∧ ‖p.2.1 • (p.1 : ℂ)‖ < 1
        rw [hnorm_smul p.1 p.2]; exact p.2.2⟩
      left_inv := fun w ↦ Subtype.ext <| by
        change ‖w.1‖ • ((‖w.1‖⁻¹ : ℝ) • w.1) = w.1
        rw [smul_smul, mul_inv_cancel₀ w.2.1.ne', one_smul]
      right_inv := fun p ↦ Prod.ext (Subtype.ext <| by
        change (‖p.2.1 • (p.1 : ℂ)‖⁻¹ : ℝ) • (p.2.1 • (p.1 : ℂ)) = (p.1 : ℂ)
        rw [hnorm_smul p.1 p.2, smul_smul, inv_mul_cancel₀ p.2.2.1.ne', one_smul])
        (Subtype.ext (hnorm_smul p.1 p.2))
      continuous_toFun :=
        (Continuous.subtype_mk (((continuous_norm.comp continuous_subtype_val).inv₀ fun w ↦
          w.2.1.ne').smul continuous_subtype_val) _).prodMk
        ((continuous_norm.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)) fun p ↦ by
          change 0 < ‖p.2.1 • (p.1 : ℂ)‖ ∧ ‖p.2.1 • (p.1 : ℂ)‖ < 1
          rw [hnorm_smul p.1 p.2]; exact p.2.2 }
  exact ⟨(e1.trans e2).trans
    ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr (Homeomorph.refl _)), fun _ _ ↦ rfl⟩

private def crosscapUVHomotopyEquivAddCircle {k : ℕ} (hk : 1 ≤ k) :
    ContinuousMap.HomotopyEquiv (AddCircle (1 : ℝ)) ↥(crosscapU k ∩ crosscapV k) :=
  let heProd :
      ContinuousMap.HomotopyEquiv (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ) × Ioo (0 : ℝ) 1) :=
    { toFun := ⟨fun x ↦ (x, ⟨1 / 2, by norm_num⟩), continuous_id.prodMk continuous_const⟩
      invFun := ContinuousMap.fst, left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
      right_inv := ⟨{
        toFun := fun ⟨s, x, t⟩ ↦ (x, ⟨(1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * t.1,
          ⟨lt_of_lt_of_le (lt_min (by norm_num : (0 : ℝ) < 1 / 2) t.2.1) (by
            nlinarith [s.2.1, s.2.2, min_le_left (1 / 2 : ℝ) t.1, min_le_right (1 / 2 : ℝ) t.1]),
           lt_of_le_of_lt (by
            nlinarith [s.2.1, s.2.2, le_max_left (1 / 2 : ℝ) t.1, le_max_right (1 / 2 : ℝ) t.1])
            (max_lt (by norm_num : (1 / 2 : ℝ) < 1) t.2.2)⟩⟩)
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk <|
          Continuous.subtype_mk (by
            have h1 : Continuous fun p : unitInterval × (AddCircle (1 : ℝ) × Ioo (0 : ℝ) 1) ↦
                (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
            have h2 : Continuous fun p : unitInterval × (AddCircle (1 : ℝ) × Ioo (0 : ℝ) 1) ↦
                p.2.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
            fun_prop) _
        map_zero_left := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext (by simp))
        map_one_left := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext (by simp)) }⟩ }
  heProd.trans (crosscapUVHomeomorphProd hk).1.symm.toHomotopyEquiv

private def crosscapVDeformRetractPair {k : ℕ} (hk : 1 ≤ k) :
    { he : ContinuousMap.HomotopyEquiv ↥(crosscapBoundary k) ↥(crosscapV k) //
      ∀ (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ≠ 0),
        (he.invFun ⟨polygonQuotientMk (crosscapWord k) z, ⟨z, hz, rfl⟩⟩).1 =
          polygonQuotientMk (crosscapWord k) ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ),
            mem_closedBall_zero_iff.2 (norm_inv_smul_self hz).le⟩ } := by
  let WV := polygonQuotientMk (crosscapWord k) ⁻¹' crosscapV k
  have hpreV := preimage_crosscapV hk
  let qVC : C(↥WV, ↥(crosscapV k)) := ⟨fun z ↦ ⟨polygonQuotientMk (crosscapWord k) z.1, z.2⟩,
    ((isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous.comp
      continuous_subtype_val).subtype_mk _⟩
  have hqV : IsQuotientMap qVC := isQuotientMap_restrict_of_isOpen
    (isQuotientMap_polygonQuotientMk (crosscapWord k))
    ((isOpen_crosscapV hk).preimage (isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous)
  let radZ : ↥WV → closedBall (0 : ℂ) 1 := fun z ↦ ⟨(‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ),
    mem_closedBall_zero_iff.2 (norm_inv_smul_self (by simpa [WV, hpreV] using z.2)).le⟩
  have hradZ_cont : Continuous radZ := Continuous.subtype_mk
    (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ fun z ↦
      norm_ne_zero_iff.mpr (by simpa [WV, hpreV] using z.2)).smul
      (continuous_subtype_val.comp continuous_subtype_val)) _
  let retRaw : C(↥WV, ↥(crosscapBoundary k)) :=
    ⟨fun z ↦ ⟨polygonQuotientMk (crosscapWord k) (radZ z),
        ⟨radZ z, norm_inv_smul_self (by simpa [WV, hpreV] using z.2), rfl⟩⟩,
      ((isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous.comp hradZ_cont).subtype_mk _⟩
  have hfac : Function.FactorsThrough retRaw qVC := fun z₁ z₂ heq ↦ by
    have hqeq : polygonQuotientMk (crosscapWord k) z₁.1 = polygonQuotientMk (crosscapWord k) z₂.1 :=
      congrArg Subtype.val heq
    rcases crosscapEqv_norm_eq_one_iff hk hqeq with hsame | ⟨hn1, hn2⟩
    · exact congrArg retRaw (Subtype.ext hsame)
    · apply Subtype.ext; change polygonQuotientMk (crosscapWord k) (radZ z₁) =
        polygonQuotientMk (crosscapWord k) (radZ z₂)
      rw [show radZ z₁ = z₁.1 from Subtype.ext (by simp [radZ, hn1]),
        show radZ z₂ = z₂.1 from Subtype.ext (by simp [radZ, hn2]), hqeq]
  let retVB := hqV.lift retRaw hfac
  have hret_eval : ∀ (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ≠ 0),
      (retVB ⟨polygonQuotientMk (crosscapWord k) z, ⟨z, hz, rfl⟩⟩).1 =
        polygonQuotientMk (crosscapWord k) ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ),
          mem_closedBall_zero_iff.2 (norm_inv_smul_self hz).le⟩ := fun z hz ↦ by
    have hz_mem : z ∈ WV := by change z ∈ polygonQuotientMk (crosscapWord k) ⁻¹' crosscapV k
                               rw [hpreV]; exact hz
    exact congrArg Subtype.val (DFunLike.congr_fun (hqV.lift_comp retRaw hfac) ⟨z, hz_mem⟩)
  have hBV : ∀ b : ↥(crosscapBoundary k), b.1 ∈ crosscapV k := fun b ↦ by
    obtain ⟨z, hz1, hzb⟩ := b.2
    exact ⟨z, fun hz0 ↦ by
      change ‖(z : ℂ)‖ = 1 at hz1; rw [hz0, norm_zero] at hz1; norm_num at hz1, hzb⟩
  let inclBV : C(↥(crosscapBoundary k), ↥(crosscapV k)) :=
    ⟨fun b ↦ ⟨b.1, hBV b⟩, continuous_subtype_val.subtype_mk hBV⟩
  have hleft : retVB.comp inclBV = ContinuousMap.id _ := by
    ext ⟨_, z, hz1, rfl⟩; change ‖(z : ℂ)‖ = 1 at hz1
    have hz0 : (z : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; norm_num at hz1
    change (retVB ⟨polygonQuotientMk (crosscapWord k) z, _⟩).1 = _
    rw [hret_eval z hz0]; congr 1; apply Subtype.ext; simp [hz1]
  have hright : (inclBV.comp retVB).Homotopic (ContinuousMap.id _) := by
    let Hraw : unitInterval × ↥WV → ↥(crosscapV k) := fun ⟨s, z⟩ ↦
      have hz : (z.1 : ℂ) ≠ 0 := by simpa [WV, hpreV] using z.2
      have hnz_pos : 0 < ‖(z.1 : ℂ)‖ := norm_pos_iff.mpr hz
      let r : ℝ := (1 - (s : ℝ)) + (s : ℝ) * ‖(z.1 : ℂ)‖
      have hr1 : ‖(z.1 : ℂ)‖ ≤ r := by
        dsimp only [r]; nlinarith [s.2.1, s.2.2, mem_closedBall_zero_iff.mp z.1.2]
      have hr2 : r ≤ 1 := by
        dsimp only [r]; nlinarith [s.2.1, s.2.2, mem_closedBall_zero_iff.mp z.1.2]
      have hnorm_w : ‖(r * ‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (lt_of_lt_of_le hnz_pos hr1)
          (inv_pos.mpr hnz_pos)), mul_assoc, inv_mul_cancel₀ hnz_pos.ne', mul_one]
      let w : closedBall (0 : ℂ) 1 := ⟨(r * ‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ),
        mem_closedBall_zero_iff.2 (hnorm_w.le.trans hr2)⟩
      ⟨polygonQuotientMk (crosscapWord k) w, ⟨w,
        smul_ne_zero (mul_ne_zero (lt_of_lt_of_le hnz_pos hr1).ne' (inv_ne_zero hnz_pos.ne')) hz,
        rfl⟩⟩
    have hHraw_cont : Continuous Hraw := by
      refine Continuous.subtype_mk ((isQuotientMap_polygonQuotientMk
        (crosscapWord k)).continuous.comp (Continuous.subtype_mk ?_ _)) _
      have hs_c : Continuous fun p : unitInterval × ↥WV ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hz_c : Continuous fun p : unitInterval × ↥WV ↦ (p.2.1 : ℂ) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((((continuous_const.sub hs_c).add (hs_c.mul (continuous_norm.comp hz_c))).mul
        ((continuous_norm.comp hz_c).inv₀ fun p ↦
          norm_ne_zero_iff.mpr (by simpa [WV, hpreV] using p.2.2)))).smul hz_c
    have hHraw_resp : ∀ (s : unitInterval) (z₁ z₂ : ↥WV),
        qVC z₁ = qVC z₂ → Hraw (s, z₁) = Hraw (s, z₂) := fun s z₁ z₂ heq ↦ by
      have hqeq :
          polygonQuotientMk (crosscapWord k) z₁.1 = polygonQuotientMk (crosscapWord k) z₂.1 :=
        congrArg Subtype.val heq
      rcases crosscapEqv_norm_eq_one_iff hk hqeq with hsame | ⟨hn1, hn2⟩
      · exact congrArg (fun z ↦ Hraw (s, z)) (Subtype.ext hsame)
      · apply Subtype.ext
        change polygonQuotientMk (crosscapWord k) ⟨_, _⟩ = polygonQuotientMk (crosscapWord k) ⟨_, _⟩
        rw [show (⟨_, _⟩ : closedBall (0 : ℂ) 1) = z₁.1 from Subtype.ext (by simp [hn1]),
          show (⟨_, _⟩ : closedBall (0 : ℂ) 1) = z₂.1 from Subtype.ext (by simp [hn2]), hqeq]
    let H : unitInterval × ↥(crosscapV k) → ↥(crosscapV k) :=
      fun p ↦ Hraw (p.1, (hqV.surjective p.2).choose)
    have hH_eval : ∀ s z, H (s, qVC z) = Hraw (s, z) := fun s z ↦
      hHraw_resp s _ z (hqV.surjective (qVC z)).choose_spec
    refine ⟨{
      toFun := H
      continuous_toFun := continuous_homotopy_of_isQuotientMap hqV H
        (hHraw_cont.congr fun ⟨s, z⟩ ↦ (hH_eval s z).symm)
      map_zero_left := fun y ↦ by
        obtain ⟨z, rfl⟩ := hqV.surjective y; rw [hH_eval]; apply Subtype.ext
        have hz : (z.1 : ℂ) ≠ 0 := by simpa [WV, hpreV] using z.2
        change polygonQuotientMk (crosscapWord k) ⟨_, _⟩ =
          (retVB ⟨polygonQuotientMk (crosscapWord k) z.1, ⟨z.1, hz, rfl⟩⟩).1
        rw [hret_eval z.1 hz]; congr 1; apply Subtype.ext; simp
      map_one_left := fun y ↦ by
        obtain ⟨z, rfl⟩ := hqV.surjective y; rw [hH_eval]; apply Subtype.ext
        have hz : (z.1 : ℂ) ≠ 0 := by simpa [WV, hpreV] using z.2
        change polygonQuotientMk (crosscapWord k) ⟨_, _⟩ = polygonQuotientMk (crosscapWord k) z.1
        congr 1; apply Subtype.ext; simp [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)] }⟩
  exact ⟨{ toFun := inclBV, invFun := retVB, left_inv := by rw [hleft], right_inv := hright },
    hret_eval⟩

private lemma injective_incl_crosscapUV_crosscapV {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj QMod).map
        (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right (s := crosscapU k) (t := crosscapV k))))).hom) := by
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  let bC : C(Fin k × Icc (0 : ℝ) 1, ↥(crosscapBoundary k)) := ⟨bouquetMk k, continuous_bouquetMk k⟩
  have hbC : IsQuotientMap bC := isQuotientMap_bouquetMk hk
  let πRaw : Fin k × Icc (0 : ℝ) 1 → AddCircle (1 : ℝ) :=
    fun p ↦ if p.1.1 = 0 then (p.2.1 : AddCircle (1 : ℝ)) else 0
  have hπRaw_cont : Continuous πRaw := continuous_prod_of_discrete_left.mpr fun i ↦ by
    dsimp only [πRaw]; split_ifs
    · exact QuotientAddGroup.continuous_mk.comp continuous_subtype_val
    · exact continuous_const
  have hπRaw_factors : Function.FactorsThrough (⟨πRaw, hπRaw_cont⟩ : C(_, _)) bC := fun p₁ p₂ heq ↦
    by
      rcases (bouquetMk_eq_iff hk p₁ p₂).mp heq with rfl | ⟨h1, h2⟩
      · rfl
      · have hzero : ∀ p : Fin k × Icc (0 : ℝ) 1, (p.2.1 = 0 ∨ p.2.1 = 1) → πRaw p = 0 := by
          intro p hp; dsimp only [πRaw]; split_ifs
          · rcases hp with h0 | h1'
            · rw [h0]; rfl
            · rw [h1']; exact AddCircle.coe_period (1 : ℝ)
          · rfl
        exact (hzero p₁ h1).trans (hzero p₂ h2).symm
  let π₀ : C(↥(crosscapBoundary k), AddCircle (1 : ℝ)) := hbC.lift ⟨πRaw, hπRaw_cont⟩ hπRaw_factors
  have hπ₀_eval : ∀ p, π₀ (bouquetMk k p) = πRaw p := fun p ↦
    DFunLike.congr_fun (hbC.lift_comp ⟨πRaw, hπRaw_cont⟩ hπRaw_factors) p
  have hπ_qB_Ico : ∀ θ ∈ Ico (0 : ℝ) 1,
      π₀ (qB k (θ : AddCircle (1 : ℝ))) =
        ((min ((2 * (k : ℝ)) * θ) 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro θ hθ; set v := (2 * (k : ℝ)) * θ
    have hv0 : 0 ≤ v := mul_nonneg h2k_pos.le hθ.1
    have hvlt : v < 2 * (k : ℝ) := by nlinarith [hθ.2]
    have hq_arc : ∀ (j : Fin (2 * k)) (t : Icc (0 : ℝ) 1), (j.1 : ℝ) + t.1 = v →
        qB k (θ : AddCircle (1 : ℝ)) = bouquetMk k (⟨j.1 / 2, by omega⟩, t) := fun j t hj ↦ by
      rw [← qB_eq_bouquetMk_of_arc hk j t, hj]; congr 1
      dsimp only [v]; rw [mul_div_cancel_left₀ _ h2k_pos.ne']
    by_cases hv1 : v < 1
    · rw [hq_arc ⟨0, by omega⟩ ⟨v, hv0, hv1.le⟩ (by simp), hπ₀_eval,
        min_eq_left (by linarith : v ≤ 2)]; dsimp only [πRaw]; simp
    · by_cases hv2 : v < 2
      · rw [hq_arc ⟨1, by omega⟩ ⟨v - 1, by linarith, by linarith⟩ (by simp), hπ₀_eval,
          min_eq_left (by linarith : v ≤ 2)]
        dsimp only [πRaw]; simp only [show (1 : ℕ) / 2 = 0 by omega, ↓reduceIte]
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by simp only [zsmul_eq_mul, mul_one]; push_cast; ring⟩
      · have hj_lt : ⌊v⌋₊ < 2 * k := by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hv0) hvlt
        have hj_ge2 : 2 ≤ ⌊v⌋₊ := (Nat.le_floor_iff hv0).mpr (by exact_mod_cast not_lt.mp hv2)
        rw [hq_arc ⟨⌊v⌋₊, hj_lt⟩ ⟨v - (⌊v⌋₊ : ℝ), sub_nonneg.mpr (Nat.floor_le hv0),
            (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one v)).le⟩ (by simp), hπ₀_eval,
          min_eq_right (not_lt.mp hv2)]
        dsimp only [πRaw]; rw [ite_eq_right_iff.2 fun h ↦ by omega]; symm
        rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, QuotientAddGroup.mk_nsmul,
          AddCircle.coe_period, smul_zero]
  let heUV := crosscapUVHomotopyEquivAddCircle hk
  let inclUVV : C(↥(crosscapU k ∩ crosscapV k), ↥(crosscapV k)) :=
    ContinuousMap.inclusion (Set.inter_subset_right (s := crosscapU k) (t := crosscapV k))
  let compMap : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    π₀.comp ((crosscapVDeformRetractPair hk).1.invFun.comp (inclUVV.comp heUV.toFun))
  have hcomp_eq : ∀ x : AddCircle (1 : ℝ), compMap x = π₀ (qB k x) := fun x ↦ by
    change π₀ ((crosscapVDeformRetractPair hk).1.invFun (inclUVV (heUV.toFun x))) = π₀ (qB k x)
    congr 1; apply Subtype.ext
    let z : closedBall (0 : ℂ) 1 := ⟨(1 / 2 : ℝ) • (acToDisk x : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_acToDisk, mul_one]; norm_num⟩
    have hz0 : (z : ℂ) ≠ 0 :=
      smul_ne_zero (by norm_num) (norm_pos_iff.mp (by rw [norm_acToDisk]; exact zero_lt_one))
    have hval : inclUVV (heUV.toFun x) = ⟨polygonQuotientMk (crosscapWord k) z, ⟨z, hz0, rfl⟩⟩ :=
      Subtype.ext ((crosscapUVHomeomorphProd hk).2 x ⟨1 / 2, by norm_num⟩)
    rw [hval, (crosscapVDeformRetractPair hk).2 z hz0]; congr 1; apply Subtype.ext
    change (‖(1 / 2 : ℝ) • (acToDisk x : ℂ)‖⁻¹ : ℝ) • ((1 / 2 : ℝ) • (acToDisk x : ℂ)) =
      (acToDisk x : ℂ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_acToDisk, mul_one,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  let mulTwo : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun x ↦ (2 : ℤ) • x, continuous_zsmul 2⟩
  have hhom : compMap.Homotopic mulTwo := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let G : C(ℝ × unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun p ↦ (((1 - (p.2 : ℝ)) * min ((2 * (k : ℝ)) * p.1) 2 +
          (p.2 : ℝ) * (2 * p.1) : ℝ) : AddCircle (1 : ℝ)),
        QuotientAddGroup.continuous_mk.comp (by
          have h1 : Continuous fun p : ℝ × unitInterval ↦ (p.2 : ℝ) :=
            continuous_subtype_val.comp continuous_snd
          fun_prop)⟩
    have hG01 : G.curry 0 = G.curry (0 + 1) := by
      ext s; dsimp only [G, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
      have h2k_ge : 2 ≤ 2 * (k : ℝ) * (0 + 1) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [show (1 - (s : ℝ)) * min (2 * (k : ℝ) * 0) 2 + (s : ℝ) * (2 * 0) = 0 by simp,
        show (1 - (s : ℝ)) * min (2 * (k : ℝ) * (0 + 1)) 2 + (s : ℝ) * (2 * (0 + 1)) = 2 by
          rw [min_eq_right h2k_ge]; ring,
        show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, QuotientAddGroup.mk_nsmul,
        AddCircle.coe_period, smul_zero]; rfl
    let F : C(AddCircle (1 : ℝ), C(unitInterval, AddCircle (1 : ℝ))) :=
      ⟨AddCircle.liftIco (1 : ℝ) 0 G.curry,
        AddCircle.liftIco_continuous hG01 G.curry.continuous.continuousOn⟩
    refine ⟨{
      toFun := fun p ↦ F p.2 p.1
      continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous F).comp continuous_swap
      map_zero_left := fun x ↦ by
        let θ := AddCircle.equivIco (1 : ℝ) 0 x
        rw [← (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x]
        change (AddCircle.liftIco (1 : ℝ) 0 G.curry ↑θ.1) 0 = compMap ↑θ.1
        rw [AddCircle.liftIco_coe_apply θ.2, hcomp_eq, hπ_qB_Ico θ.1 (by simpa using θ.2)]
        dsimp only [G, ContinuousMap.curry_apply, ContinuousMap.coe_mk]; simp
      map_one_left := fun x ↦ by
        let θ := AddCircle.equivIco (1 : ℝ) 0 x
        rw [← (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x]
        change (AddCircle.liftIco (1 : ℝ) 0 G.curry ↑θ.1) 1 = mulTwo ↑θ.1
        rw [AddCircle.liftIco_coe_apply θ.2]
        dsimp only [G, mulTwo, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_mul, one_mul, zero_add,
          show (2 : ℤ) • (θ.1 : AddCircle (1 : ℝ)) = ((2 * θ.1 : ℝ) : AddCircle (1 : ℝ)) by
            rw [← QuotientAddGroup.mk_zsmul]; congr 1; simp [zsmul_eq_mul]] }⟩
  have hcomp_inj : Function.Injective (ContinuousMap.singularHomologyMap ℚ 1 compMap) := by
    rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℚ 1 hhom]
    exact injective_singularHomologyMap_rat_mulTwo
  intro x y hxy
  obtain ⟨a, rfl⟩ := (heUV.bijective_singularHomologyMap ℚ 1).2 x
  obtain ⟨b, rfl⟩ := (heUV.bijective_singularHomologyMap ℚ 1).2 y
  have h1 : (ContinuousMap.singularHomologyMap ℚ 1 compMap) a =
      (ContinuousMap.singularHomologyMap ℚ 1 compMap) b := by
    change (ContinuousMap.singularHomologyMap ℚ 1
      (π₀.comp ((crosscapVDeformRetractPair hk).1.invFun.comp (inclUVV.comp heUV.toFun)))) a = _
    rw [ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp]
    exact congrArg (ContinuousMap.singularHomologyMap ℚ 1 π₀) (congrArg
      (ContinuousMap.singularHomologyMap ℚ 1 (crosscapVDeformRetractPair hk).1.invFun) hxy)
  exact congrArg (ContinuousMap.singularHomologyMap ℚ 1 heUV.toFun) (hcomp_inj h1)

private lemma homology_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    PathConnectedSpace (PolygonQuotient (crosscapWord k)) ∧
      Module.finrank ℚ (SingH 1 (PolygonQuotient (crosscapWord k))) = k - 1 ∧
      IsZero (SingH 2 (PolygonQuotient (crosscapWord k))) := by
  let X := PolygonQuotient (crosscapWord k)
  have hU_open : IsOpen (crosscapU k) := isOpen_crosscapU hk
  have hV_open : IsOpen (crosscapV k) := isOpen_crosscapV hk
  have hUV : crosscapU k ∪ crosscapV k = Set.univ := by
    ext y; obtain ⟨z, rfl⟩ := (isQuotientMap_polygonQuotientMk (crosscapWord k)).surjective y
    simp only [mem_union, mem_univ, iff_true, crosscapU, crosscapV, mem_image, mem_ofPred_eq]
    by_cases hz : (z : ℂ) = 0
    · exact Or.inl ⟨z, by rw [hz, norm_zero]; exact zero_lt_one, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  have hX_pc : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr <| by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    rw [← (isQuotientMap_polygonQuotientMk (crosscapWord k)).surjective.range_eq, ← Set.image_univ]
    exact (pathConnectedSpace_iff_univ.mp inferInstance).image
      (isQuotientMap_polygonQuotientMk (crosscapWord k)).continuous
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have : ContractibleSpace ↥(crosscapU k) := (crosscapUHomeomorphBall hk).1.contractibleSpace
  have : PathConnectedSpace (AddCircle (1 : ℝ)) := pathConnectedSpace_addCircle_one
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have : PathConnectedSpace ↥(crosscapU k ∩ crosscapV k) :=
    (crosscapUVHomeomorphProd hk).1.symm.surjective.pathConnectedSpace
      (crosscapUVHomeomorphProd hk).1.symm.continuous
  have hU1 : IsZero (SingH 1 ↥(crosscapU k)) := (homology_contractible_summary _ 1).2.2 le_rfl
  have hU2 : IsZero (SingH 2 ↥(crosscapU k)) := (homology_contractible_summary _ 2).2.2 (by omega)
  let heBV := (crosscapVDeformRetractPair hk).1
  have : Module.Finite ℚ (SingH 1 ↥(crosscapBoundary k)) := (homology_crosscapBoundary hk 1).1
  have : Module.Finite ℚ (SingH 1 ↥(crosscapV k)) :=
    Module.Finite.equiv (heBV.singularHomologyIso QMod 1).toLinearEquiv
  have hV_rk1 : Module.finrank ℚ (SingH 1 ↥(crosscapV k)) = k :=
    ((heBV.singularHomologyIso QMod 1).symm.toLinearEquiv.finrank_eq).trans
      ((homology_crosscapBoundary hk 1).2.2.1 rfl)
  have hV2 : IsZero (SingH 2 ↥(crosscapV k)) :=
    ((homology_crosscapBoundary hk 2).2.2.2 le_rfl).of_iso (heBV.singularHomologyIso QMod 2).symm
  let isoUVS : SingH 1 ↥(crosscapU k ∩ crosscapV k) ≅ SingH 1 (TopCat.sphere.{0} 1) :=
    ((crosscapUVHomotopyEquivAddCircle hk).singularHomologyIso QMod 1).symm ≪≫
      ((AddCircle.homeomorphCircle one_ne_zero).trans
        TauCeti.circleHomeomorphTopCatSphereOne).toHomotopyEquiv.singularHomologyIso QMod 1
  have hUV_rk1 : Module.finrank ℚ (SingH 1 ↥(crosscapU k ∩ crosscapV k)) = 1 := by
    rw [isoUVS.toLinearEquiv.finrank_eq, ModuleCat.finrank_singularHomology_sphere QMod 1 1]; simp
  let iU := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := crosscapU k) (t := crosscapV k))))
  let iV := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := crosscapU k) (t := crosscapV k))))
  let fTo1 := SSet.mayerVietorisToBiprod QMod iU iV 1
  let fFrom1 := SSet.mayerVietorisFromBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (crosscapU k))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (crosscapV k)))) 1
  have hfTo1_inj : Function.Injective fTo1.hom := by
    have hcomp : Function.Injective ((fTo1 ≫ biprod.snd).hom) := by
      rw [SSet.mayerVietorisToBiprod_snd QMod iU iV 1]
      have hinj := injective_incl_crosscapUV_crosscapV hk
      rw [TauCeti.singularHomologyFunctor_obj_map] at hinj
      exact fun _ _ hxy ↦ hinj (neg_injective hxy)
    exact Function.Injective.of_comp (f := (biprod.snd : _ ⟶ SingH 1 ↥(crosscapV k)).hom) hcomp
  have hX2 : IsZero (SingH 2 X) := by
    have hex1 := TopCat.mayerVietoris_exact₁ (X := TopCat.of X) QMod hU_open hV_open hUV 2 1
    have hδ2_inj := injective_mayerVietorisδ_of_isZero hU_open hV_open hUV (q := 1) rfl hU2 hV2
    have hδ2_zero : ∀ x, (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV
        2 1).hom x = 0 := fun x ↦ by
      have hmem : (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV 2 1).hom x ∈
          LinearMap.ker fTo1.hom := by rw [← hex1.moduleCat_range_eq_ker]; exact ⟨x, rfl⟩
      exact hfTo1_inj (hmem.trans (map_zero fTo1.hom).symm)
    have : Subsingleton (SingH 2 X) := ⟨fun x y ↦ hδ2_inj ((hδ2_zero x).trans (hδ2_zero y).symm)⟩
    exact ModuleCat.isZero_of_subsingleton _
  have hX1 : Module.finrank ℚ (SingH 1 X) = k - 1 := by
    have hδ1 : TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV 1 0 = 0 := by
      rw [← TopCat.reducedMayerVietorisδ_comp_ι (X := TopCat.of X) QMod hU_open hV_open hUV 0]
      have h0 : TopCat.reducedMayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV 0 = 0 :=
        (TauCeti.isZero_reducedSingularHomologyFunctor_zero QMod
          (TopCat.of ↥(crosscapU k ∩ crosscapV k))).eq_of_tgt _ 0
      rw [h0, Limits.zero_comp]; rfl
    have hex2 := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) QMod hU_open hV_open hUV 1
    have hex3 := TopCat.mayerVietoris_exact₃ (X := TopCat.of X) QMod hU_open hV_open hUV 1 0
    have hker_δ1 : LinearMap.ker
        (TopCat.mayerVietorisδ (X := TopCat.of X) QMod hU_open hV_open hUV 1 0).hom = ⊤ := by
      rw [hδ1]; exact LinearMap.ker_zero
    have hsurj : Function.Surjective fFrom1.hom := by
      rw [← LinearMap.range_eq_top, hex3.moduleCat_range_eq_ker]; exact hker_δ1
    have hU1_sub : Subsingleton (SingH 1 ↥(crosscapU k)) := ModuleCat.subsingleton_of_isZero hU1
    let eBip : ↥(SingH 1 ↥(crosscapU k) ⊞ SingH 1 ↥(crosscapV k) : ModuleCat.{0} ℚ) ≃ₗ[ℚ]
        ↥(SingH 1 ↥(crosscapV k)) :=
      (ModuleCat.biprodIsoProd (SingH 1 ↥(crosscapU k))
        (SingH 1 ↥(crosscapV k))).toLinearEquiv.trans
        { toFun := Prod.snd, invFun := fun v ↦ (0, v), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl, left_inv := fun p ↦ Prod.ext (hU1_sub.elim 0 p.1) rfl,
          right_inv := fun _ ↦ rfl }
    let g₁ : ↥(SingH 1 ↥(crosscapU k ∩ crosscapV k)) →ₗ[ℚ] ↥(SingH 1 ↥(crosscapV k)) :=
      eBip.toLinearMap.comp fTo1.hom
    let g₂ : ↥(SingH 1 ↥(crosscapV k)) →ₗ[ℚ] ↥(SingH 1 X) := fFrom1.hom.comp eBip.symm.toLinearMap
    have hker : LinearMap.ker g₂ = LinearMap.range g₁ := by
      ext v; refine ⟨fun hv ↦ ?_, ?_⟩
      · have hm : eBip.symm v ∈ LinearMap.ker fFrom1.hom := hv
        rw [← hex2.moduleCat_range_eq_ker] at hm; obtain ⟨y, hy⟩ := hm
        exact ⟨y, (congrArg eBip hy).trans (eBip.apply_symm_apply v)⟩
      · rintro ⟨y, rfl⟩
        have hmem : fTo1.hom y ∈ LinearMap.range fTo1.hom := ⟨y, rfl⟩
        rw [hex2.moduleCat_range_eq_ker] at hmem
        have hy : eBip.symm (eBip (fTo1.hom y)) = fTo1.hom y := eBip.symm_apply_apply (fTo1.hom y)
        change fFrom1.hom (eBip.symm (eBip (fTo1.hom y))) = 0; rw [hy]; exact hmem
    have hrk := (LinearMap.ker g₂).finrank_quotient_add_finrank
    rw [(g₂.quotKerEquivOfSurjective (hsurj.comp eBip.symm.surjective)).finrank_eq, hker,
      (LinearEquiv.ofInjective g₁ (eBip.injective.comp hfTo1_inj)).finrank_eq.symm,
      hV_rk1, hUV_rk1] at hrk; omega
  exact ⟨hX_pc, hX1, hX2⟩

/-- **First rational Betti number of `PolygonQuotient (crosscapWord k)`**:
for every `k ≥ 1`, `dim_ℚ H₁(PolygonQuotient (crosscapWord k); ℚ) = k - 1`. -/
theorem finrank_singularHomology_one_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (PolygonQuotient (crosscapWord k)))) = k - 1 := (homology_crosscapWord hk).2.1

/-- **Vanishing of top rational homology for non-orientable crosscap quotients**:
for every `k ≥ 1`, `H₂(PolygonQuotient (crosscapWord k); ℚ) = 0`. -/
theorem isZero_singularHomology_two_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (PolygonQuotient (crosscapWord k)))) := (homology_crosscapWord hk).2.2

/-- **Rational Euler characteristic of `PolygonQuotient (crosscapWord k)`**:
for every `k ≥ 1`, `b₀ - b₁ + b₂ = 2 - k`. -/
theorem rationalEulerChar_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    rationalEulerChar (PolygonQuotient (crosscapWord k)) = 2 - (k : ℤ) := by
  have ⟨_, h1, h2⟩ := homology_crosscapWord hk
  have hb0 : rationalBetti 0 (PolygonQuotient (crosscapWord k)) = 1 :=
    (finrank_singularHomology_zero_of_pathConnected _).2
  have hb2 : rationalBetti 2 (PolygonQuotient (crosscapWord k)) = 0 :=
    ModuleCat.finrank_eq_zero_of_isZero h2
  rw [rationalEulerChar_def, hb0, rationalBetti_def, h1, hb2]; omega

end CrosscapSurfaceHomology

/-! ### 6. Pairwise Non-Homeomorphism and Uniqueness of Closed Surface Normal Forms -/

section NormalFormSeparation

open Homeomorph.MappingClassGroup

/-- **Pairwise non-homeomorphism of non-orientable normal forms**:
for `k₁, k₂ ≥ 1`, `PolygonQuotient (crosscapWord k₁) ≃ₜ PolygonQuotient (crosscapWord k₂)` iff
`k₁ = k₂`. -/
theorem crosscapWord_homeomorph_iff {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    Nonempty (PolygonQuotient (crosscapWord k₁) ≃ₜ PolygonQuotient (crosscapWord k₂)) ↔
      k₁ = k₂ := by
  constructor
  · rintro ⟨e⟩; have h := Homeomorph.rationalBetti_eq e 1
    rw [rationalBetti_def, rationalBetti_def, finrank_singularHomology_one_crosscapWord hk₁,
      finrank_singularHomology_one_crosscapWord hk₂] at h; omega
  · rintro rfl; exact ⟨_root_.Homeomorph.refl _⟩

/-- No non-orientable crosscap surface `PolygonQuotient (crosscapWord k)` (`k ≥ 1`) is homeomorphic
to the sphere quotient `PolygonQuotient sphereWord`. -/
theorem not_nonempty_homeomorph_sphereWord_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty (PolygonQuotient sphereWord ≃ₜ PolygonQuotient (crosscapWord k)) := by
  rintro ⟨e⟩; obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
  have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    rw [Complex.finrank_real_complex]; rfl
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 3))) := by simp
  let eS2 : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
    ((onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).trans
      (TauCeti.sphereHomeomorphOfFinrankEq hfin)).trans (TauCeti.diskBoundaryHomeomorph.{0} 3).symm
  have h2 := Homeomorph.rationalBetti_eq (eS2.symm.trans (eS.symm.trans e)) 2
  rw [rationalBetti_def, rationalBetti_def, ModuleCat.finrank_singularHomology_sphere QMod 2 2,
    ModuleCat.finrank_eq_zero_of_isZero (isZero_singularHomology_two_crosscapWord hk)] at h2
  simp at h2

/-- No non-orientable crosscap surface `PolygonQuotient (crosscapWord k)` (`k ≥ 1`) is homeomorphic
to an orientable genus-`g` surface `PolygonQuotient (orientableWord g)` (`g ≥ 1`). -/
theorem not_nonempty_homeomorph_orientableWord_crosscapWord {g k : ℕ} (hg : 1 ≤ g) (hk : 1 ≤ k) :
    ¬ Nonempty (PolygonQuotient (orientableWord g) ≃ₜ PolygonQuotient (crosscapWord k)) := by
  rintro ⟨e⟩
  by_cases hg1 : g = 1
  · subst hg1; obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
    let eS1 : Circle ≃ₜ TopCat.sphere.{0} 1 := TauCeti.circleHomeomorphTopCatSphereOne
    let eT2 : (Fin 2 → TopCat.sphere.{0} 1) ≃ₜ Circle × Circle :=
      (_root_.Homeomorph.piFinTwo fun _ ↦ TopCat.sphere.{0} 1).trans
        (eS1.symm.prodCongr eS1.symm)
    have h2 := Homeomorph.rationalBetti_eq (eT2.trans (eT.symm.trans e)) 2
    rw [rationalBetti_def, rationalBetti_def,
      ModuleCat.finrank_singularHomology_torus QMod (Fin 2) 2,
      ModuleCat.finrank_eq_zero_of_isZero (isZero_singularHomology_two_crosscapWord hk)] at h2
    simp at h2
  · have hg2 : 2 ≤ g := by omega
    have : NeZero g := ⟨by omega⟩
    let eH := TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
    exact not_nonempty_homologicalOrientation_of_homeomorph_crosscapWord
      Complex.finrank_real_complex hk (eH.symm.trans e)
      (TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2)

private lemma surfaceGenus_polygonQuotient_sphereWord :
    TauCeti.surfaceGenus (PolygonQuotient sphereWord) = 0 := by
  obtain ⟨e⟩ := polygonQuotient_sphereWord_homeomorph
  rw [e.surfaceGenus_eq, TauCeti.surfaceGenus_onePoint_complex]

private lemma surfaceGenus_polygonQuotient_orientableWord {g : ℕ} (hg : 1 ≤ g) :
    TauCeti.surfaceGenus (PolygonQuotient (orientableWord g)) = g := by
  by_cases hg1 : g = 1
  · subst hg1; obtain ⟨e⟩ := polygonQuotient_orientableWord_one_homeomorph
    rw [e.surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
  · have hg2 : 2 ≤ g := by omega
    have : NeZero g := ⟨by omega⟩
    let eH := TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
    rw [eH.surfaceGenus_eq, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]

/-- **Classification and uniqueness of closed polygonal surface normal forms**:
every compact connected topological surface without boundary is homeomorphic to a unique polygonal
normal form among `sphereWord`, `orientableWord g` (`g ≥ 1`), and `crosscapWord k` (`k ≥ 1`). -/
theorem normalForm_homeomorph_unique
    {S : Type} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    [IsTopologicalSurface S] :
    (Nonempty (S ≃ₜ PolygonQuotient sphereWord) ∧
      (∀ g ≥ 1, ¬ Nonempty (S ≃ₜ PolygonQuotient (orientableWord g))) ∧
      (∀ k ≥ 1, ¬ Nonempty (S ≃ₜ PolygonQuotient (crosscapWord k)))) ∨
    ((∃! g, 1 ≤ g ∧ Nonempty (S ≃ₜ PolygonQuotient (orientableWord g))) ∧
      ¬ Nonempty (S ≃ₜ PolygonQuotient sphereWord) ∧
      (∀ k ≥ 1, ¬ Nonempty (S ≃ₜ PolygonQuotient (crosscapWord k)))) ∨
    ((∃! k, 1 ≤ k ∧ Nonempty (S ≃ₜ PolygonQuotient (crosscapWord k))) ∧
      ¬ Nonempty (S ≃ₜ PolygonQuotient sphereWord) ∧
      (∀ g ≥ 1, ¬ Nonempty (S ≃ₜ PolygonQuotient (orientableWord g)))) := by
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : ChartedSpace (ℝ × ℝ) S :=
    { atlas := Set.univ
      chartAt := fun x ↦ (IsTopologicalSurface.exists_openPartialHomeomorph x).choose
      mem_chart_source := fun x ↦ (IsTopologicalSurface.exists_openPartialHomeomorph x).choose_spec
      chart_mem_atlas := fun _ ↦ Set.mem_univ _ }
  obtain ⟨w, hw, ⟨ew⟩⟩ := exists_surfaceWord_homeomorph_of_closed_surface (S := S) (E := ℝ × ℝ)
    (by simp)
  rcases polygonQuotient_normalForm hw with h0 | ⟨g, hg, ⟨eg⟩⟩ | ⟨k, hk, ⟨ek⟩⟩
  · obtain ⟨e0⟩ := h0; left; let eS := ew.trans e0
    refine ⟨⟨eS⟩, fun g hg ⟨eg⟩ ↦ ?_, fun k hk ⟨ek⟩ ↦
      not_nonempty_homeomorph_sphereWord_crosscapWord hk ⟨eS.symm.trans ek⟩⟩
    have hgen := (eS.symm.trans eg).surfaceGenus_eq
    rw [surfaceGenus_polygonQuotient_sphereWord,
      surfaceGenus_polygonQuotient_orientableWord hg] at hgen; omega
  · right; left; let eS := ew.trans eg
    refine ⟨⟨g, ⟨hg, ⟨eS⟩⟩, fun g' ⟨hg', ⟨eg'⟩⟩ ↦ ?_⟩, fun ⟨e0⟩ ↦ ?_, fun k hk ⟨ek⟩ ↦
      not_nonempty_homeomorph_orientableWord_crosscapWord hg hk ⟨eS.symm.trans ek⟩⟩
    · have hgen := (eg'.symm.trans eS).surfaceGenus_eq
      rw [surfaceGenus_polygonQuotient_orientableWord hg',
        surfaceGenus_polygonQuotient_orientableWord hg] at hgen; exact hgen
    · have hgen := (e0.symm.trans eS).surfaceGenus_eq
      rw [surfaceGenus_polygonQuotient_sphereWord,
        surfaceGenus_polygonQuotient_orientableWord hg] at hgen; omega
  · right; right; let eS := ew.trans ek
    refine ⟨⟨k, ⟨hk, ⟨eS⟩⟩, fun k' ⟨hk', ⟨ek'⟩⟩ ↦
        (crosscapWord_homeomorph_iff hk' hk).mp ⟨ek'.symm.trans eS⟩⟩,
      fun ⟨e0⟩ ↦ not_nonempty_homeomorph_sphereWord_crosscapWord hk ⟨e0.symm.trans eS⟩,
      fun g hg ⟨eg⟩ ↦ not_nonempty_homeomorph_orientableWord_crosscapWord hg hk ⟨eg.symm.trans eS⟩⟩

-- Private non-vacuity and sharpness checks on concrete normal forms (`k = 1, 2`).
example : rationalBetti 1 (PolygonQuotient (crosscapWord 1)) = 0 ∧
    rationalEulerChar (PolygonQuotient (crosscapWord 1)) = 1 ∧
    rationalBetti 1 (PolygonQuotient (crosscapWord 2)) = 1 ∧
    rationalEulerChar (PolygonQuotient (crosscapWord 2)) = 0 ∧
    ¬ Nonempty (PolygonQuotient (crosscapWord 1) ≃ₜ PolygonQuotient (crosscapWord 2)) :=
  ⟨finrank_singularHomology_one_crosscapWord le_rfl, rationalEulerChar_crosscapWord le_rfl,
   finrank_singularHomology_one_crosscapWord (by decide),
   rationalEulerChar_crosscapWord (by decide),
   by rw [crosscapWord_homeomorph_iff le_rfl (by decide)]; decide⟩

end NormalFormSeparation

end PaperLib
