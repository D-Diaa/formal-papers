/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjectiveHaarMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticReduction
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticSiegel
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SchubertSphericalCosets
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

import PaperLib.NumberTheory.Automorphic.AdelicSatake
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Adelic Maximal Compact Subgroup, Global Iwasawa Decomposition, and Siegel Reduction

Over an arbitrary number field $F$, this module constructs the standard maximal compact subgroup
$K = \prod_{w \mid \infty} K_w \times \prod_{v < \infty} \mathrm{GL}_n(\mathcal{O}_{F_v}) \le
\mathrm{GL}_n(\mathbb{A}_F)$, proves its compactness and the global adelic Iwasawa decomposition,
establishes cocompactness of the maximal unipotent quotient $U_n(F) \backslash U_n(\mathbb{A}_F)$,
and proves the Godement--Minkowski adelic Siegel reduction theorem for every $n \ge 1$.

## Main declarations

- `diagonalGL_one`, `diagonalGL_mul`, `diagonalGL_inv`, `continuous_diagonalGL`,
  `upperUnitriangularGroup_eq_maxUnipotentSubgroup`, `adelicArchProj`, `adelicFinProj`,
  `AdelicMaximalCompact`, `isCompact_adelicMaximalCompact`, `exists_adelic_iwasawa_decomposition`.
- `exists_compact_maxUnipotent_reps`, `exists_adelic_siegel_reduction`.
- `adelicGLProdEquiv`, `embedMixedGL`, `embedFinGL`, `embedMixedGL_comm_embedFinGL`,
  `embedMixedGL_mul_embedFinGL`, `eq_embedMixedGL_mul_embedFinGL`, `embedFinGL_mul_conj`,
  `continuous_adelicGLProdEquiv`, `continuous_embedMixedGL`, `continuous_embedFinGL`,
  `exists_liftedRightHaar`.

## Source clarifications
None.
-/
public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm

namespace PaperLib
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology
open scoped BigOperators ENNReal MatrixGroups NNReal _root_.NumberField Pointwise
open scoped RestrictedProduct WithZero nonZeroDivisors
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SiegelDecay

/-! ### 1. Adelic Maximal Compact Subgroup and Global Iwasawa Decomposition -/
section GlobalIwasawa
/-- `AutomorphicForm.diagonalGL` of the constant-one tuple is $1$. -/
@[simp, grind =] theorem diagonalGL_one {n : ℕ} {R : Type*} [CommRing R] :
    diagonalGL (fun _ : Fin n ↦ (1 : Rˣ)) = 1 :=
  Units.ext (by simp [coe_diagonalGL, Matrix.diagonal_one])

/-- `AutomorphicForm.diagonalGL` converts pointwise multiplication into group multiplication. -/
theorem diagonalGL_mul {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → Rˣ) :
    diagonalGL (fun i ↦ a i * b i) = diagonalGL a * diagonalGL b :=
  Units.ext (by simp [coe_diagonalGL, Matrix.diagonal_mul_diagonal])

/-- `AutomorphicForm.diagonalGL` commutes with pointwise inversion. -/
theorem diagonalGL_inv {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagonalGL d)⁻¹ = diagonalGL (fun i ↦ (d i)⁻¹) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [← diagonalGL_mul]
  simp [diagonalGL_one]

private lemma inv_mul_iwasawa_eq {G : Type*} [Group G] {g γ k d u : G}
    (h : g⁻¹ * γ = k * d * u) : (u⁻¹ * d⁻¹)⁻¹ * (γ⁻¹ * g) = k⁻¹ := by
  calc (u⁻¹ * d⁻¹)⁻¹ * (γ⁻¹ * g) = (u⁻¹ * d⁻¹)⁻¹ * (g⁻¹ * γ)⁻¹ := by group
    _ = (u⁻¹ * d⁻¹)⁻¹ * (k * d * u)⁻¹ := by rw [h]
    _ = k⁻¹ := by group

/-- Continuity of `AutomorphicForm.diagonalGL` over any topological commutative ring. -/
theorem continuous_diagonalGL {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) : Continuous (diagonalGL : (Fin n → Rˣ) → GL (Fin n) R) := by
  have hmat : Continuous (fun d : Fin n → Rˣ ↦ Matrix.diagonal fun i ↦ (d i : R)) :=
    continuous_matrix fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have heq : (fun d : Fin n → Rˣ ↦ Matrix.diagonal (fun k ↦ (d k : R)) i i) =
            Units.val ∘ (fun d : Fin n → Rˣ ↦ d i) :=
          funext fun d ↦ Matrix.diagonal_apply_eq (fun k ↦ (d k : R)) i
        exact heq ▸ Units.continuous_val.comp (continuous_apply i)
      · have heq : (fun d : Fin n → Rˣ ↦ Matrix.diagonal (fun k ↦ (d k : R)) i j) =
            fun _ ↦ 0 :=
          funext fun d ↦ Matrix.diagonal_apply_ne (fun k ↦ (d k : R)) hij
        exact heq ▸ continuous_const
  exact Units.continuous_iff.mpr
    ⟨hmat.congr fun d ↦ (coe_diagonalGL d).symm,
      (hmat.comp (continuous_pi fun i ↦ continuous_inv.comp (continuous_apply i))).congr fun d ↦ by
        change Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Rˣ).val) = ((diagonalGL d)⁻¹).val
        rw [diagonalGL_inv, coe_diagonalGL]⟩

/-- Identification of `TauCeti.upperUnitriangularGroup` with `AutomorphicForm.maxUnipotentSubgroup`
over any commutative ring. -/
theorem upperUnitriangularGroup_eq_maxUnipotentSubgroup (R : Type*) [CommRing R] (n : ℕ) :
    TauCeti.upperUnitriangularGroup (Fin n) R = AutomorphicForm.maxUnipotentSubgroup R n := by
  ext u
  refine ⟨fun hu ↦ ?_, fun ⟨hu1, hu2, _, _⟩ ↦ ?_⟩
  · have hu_t := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    have hi_t := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
    refine ⟨fun i j hij ↦ ?_, fun _ _ hij ↦ hu_t.isUpperTriangular hij,
      fun i j hij ↦ ?_, fun _ _ hij ↦ hi_t.isUpperTriangular hij⟩
    · cases (show i = j from hij)
      exact (hu_t.apply_diag i).trans (Matrix.one_apply_eq i).symm
    · cases (show i = j from hij)
      exact (hi_t.apply_diag i).trans (Matrix.one_apply_eq i).symm
  · rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ hu2 i j hij, fun i ↦ (hu1 i i rfl).trans (Matrix.one_apply_eq i)⟩

/-- Projection $\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{GL}_n(F_w)$ at an archimedean place $w$. -/
@[expose]
def adelicArchProj (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) w.Completion :=
  Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun w' : InfinitePlace F ↦ w'.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))

/-- Defining formula for `adelicArchProj`. -/
lemma adelicArchProj_def (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    adelicArchProj F n w = Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun w' : InfinitePlace F ↦ w'.Completion) w).comp
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) := rfl

/-- Entrywise evaluation of `adelicArchProj`. -/
@[simp, grind =] lemma adelicArchProj_val_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (adelicArchProj F n w g).val i j = (g.val i j).1 w := rfl

/-- Projection $\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{GL}_n(F_v)$ at a finite place $v$. -/
@[expose]
def adelicFinProj (F : Type*) [Field F] [NumberField F] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map
    { toFun := fun a : AdeleRing (𝓞 F) F ↦ a.2 v
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Defining formula for `adelicFinProj`. -/
lemma adelicFinProj_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) : adelicFinProj F n v = Matrix.GeneralLinearGroup.map
      { toFun := fun a : AdeleRing (𝓞 F) F ↦ a.2 v
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Entrywise evaluation of `adelicFinProj`. -/
@[simp, grind =] lemma adelicFinProj_val_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (adelicFinProj F n v g).val i j = (g.val i j).2 v := rfl

/-- Standard maximal compact subgroup $K = \prod_{w \mid \infty} K_w \times \prod_{v < \infty}
\mathrm{GL}_n(\mathcal{O}_{F_v}) \le \mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose]
def AdelicMaximalCompact (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
  (⨅ w : InfinitePlace F, (Dynamics.archUnitarySubgroup w n).comap (adelicArchProj F n w)) ⊓
    (⨅ v : HeightOneSpectrum (𝓞 F), (localHyperspecialSubgroup F n v).comap (adelicFinProj F n v))

/-- Defining formula for `AdelicMaximalCompact`. -/
lemma adelicMaximalCompact_def (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AdelicMaximalCompact F n =
      (⨅ w : InfinitePlace F, (Dynamics.archUnitarySubgroup w n).comap (adelicArchProj F n w)) ⊓
        (⨅ v : HeightOneSpectrum (𝓞 F),
          (localHyperspecialSubgroup F n v).comap (adelicFinProj F n v)) := rfl

/-- Placewise membership characterization for `AdelicMaximalCompact`. -/
@[grind =]
lemma mem_adelicMaximalCompact_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {k : GL (Fin n) (AdeleRing (𝓞 F) F)} : k ∈ AdelicMaximalCompact F n ↔
      (∀ w : InfinitePlace F, adelicArchProj F n w k ∈ Dynamics.archUnitarySubgroup w n) ∧
        (∀ v : HeightOneSpectrum (𝓞 F),
          adelicFinProj F n v k ∈ localHyperspecialSubgroup F n v) := by simp [AdelicMaximalCompact]

private lemma isCompact_archUnitarySubgroup {F : Type*} [Field F] (w : InfinitePlace F) (n : ℕ) :
    IsCompact (Dynamics.archUnitarySubgroup w n : Set (GL (Fin n) w.Completion)) := by
  have haux {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜) (hes : Continuous e.symm)
      (hmem : ∀ g, g ∈ Dynamics.archUnitarySubgroup w n ↔
        Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) g ∈ unitarySubgroup (GL (Fin n) 𝕜)) :
      IsCompact (Dynamics.archUnitarySubgroup w n : Set (GL (Fin n) w.Completion)) := by
    have himg : Matrix.GeneralLinearGroup.map (e.symm : 𝕜 →+* w.Completion) ''
        (unitarySubgroup (GL (Fin n) 𝕜) : Set (GL (Fin n) 𝕜)) =
        (Dynamics.archUnitarySubgroup w n : Set (GL (Fin n) w.Completion)) := Set.ext fun g ↦ by
      rw [Set.mem_image, SetLike.mem_coe, hmem]
      refine ⟨fun ⟨k, hk, hgk⟩ ↦ ?_, fun hg ↦ ⟨_, hg, Units.ext (Matrix.ext fun _ _ ↦ by simp)⟩⟩
      exact (show Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) g = k from
        hgk ▸ Units.ext (Matrix.ext fun _ _ ↦ by simp)) ▸ SetLike.mem_coe.mp hk
    exact himg ▸
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.image hes.generalLinearGroup_map
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · exact haux (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous
      fun _ ↦ Dynamics.mem_archUnitarySubgroup_of_isReal hw
  · exact haux (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous
      fun _ ↦ Dynamics.mem_archUnitarySubgroup_of_isComplex hw

/-- The standard maximal compact subgroup `AdelicMaximalCompact F n` is compact in
$\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isCompact_adelicMaximalCompact (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IsCompact (AdelicMaximalCompact F n : Set (GL (Fin n) (AdeleRing (𝓞 F) F))) := by
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) :=
    SphericalShintani.finite_quotient_asIdeal
  have hK_w (w : InfinitePlace F) := isCompact_archUnitarySubgroup w n
  have hT2_w (w : InfinitePlace F) : T2Space (GL (Fin n) w.Completion) := by
    have : T2Space (Matrix (Fin n) (Fin n) w.Completion) :=
      inferInstanceAs (T2Space (Fin n → Fin n → w.Completion))
    have : T2Space (Matrix (Fin n) (Fin n) w.Completion)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.t2Space
    exact Units.isEmbedding_embedProduct.t2Space
  let B_fin : Set (FiniteAdeleRing (𝓞 F) F) := FiniteAdeleRing.integralAdeles (𝓞 F) F
  let B_mat : Set (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin n ↦
      (Set.univ.pi fun w : InfinitePlace F ↦ (fun g : GL (Fin n) w.Completion ↦ g.val i j) ''
        (Dynamics.archUnitarySubgroup w n : Set _)) ×ˢ B_fin
  have hB_mat : IsCompact B_mat := isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦
    (isCompact_univ_pi fun w ↦ (hK_w w).image (Units.continuous_val.matrix_elem i j)).prod
      FiniteAdeleRing.isCompact_integralAdeles
  have hbox : IsCompact {g : GL (Fin n) (AdeleRing (𝓞 F) F) |
      g.val ∈ B_mat ∧ (g⁻¹ : GL (Fin n) (AdeleRing (𝓞 F) F)).val ∈ B_mat} :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hB_mat.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB_mat))
  have hcont_arch (w : InfinitePlace F) : Continuous (adelicArchProj F n w) :=
    (show Continuous ((Pi.evalRingHom (fun w' : InfinitePlace F ↦ w'.Completion) w).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) from
        (continuous_apply w).comp continuous_fst).generalLinearGroup_map
  have hB_fin_cl : IsClosed B_fin := FiniteAdeleRing.isCompact_integralAdeles.isClosed
  have hclosed_fin : IsClosed {g : GL (Fin n) (AdeleRing (𝓞 F) F) |
      ∀ v, adelicFinProj F n v g ∈ localHyperspecialSubgroup F n v} := by
    have heq : {g : GL (Fin n) (AdeleRing (𝓞 F) F) |
        ∀ v, adelicFinProj F n v g ∈ localHyperspecialSubgroup F n v} =
        ⋂ i : Fin n, ⋂ j : Fin n, {g : GL (Fin n) (AdeleRing (𝓞 F) F) | (g.val i j).2 ∈ B_fin} ∩
          {g | ((g⁻¹ : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).2 ∈ B_fin} := Set.ext fun g ↦ by
      simp only [SphericalShintani.mem_localHyperspecialSubgroup_iff_entries,
        adelicFinProj_val_apply, ← map_inv, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
        B_fin, SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
      exact ⟨fun h i j ↦ ⟨fun v ↦ (h v).1 i j, fun v ↦ (h v).2 i j⟩,
        fun h v ↦ ⟨fun i j ↦ (h i j).1 v, fun i j ↦ (h i j).2 v⟩⟩
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (hB_fin_cl.preimage (continuous_snd.comp (Units.continuous_val.matrix_elem i j))).inter
        (hB_fin_cl.preimage
          (continuous_snd.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j)))
  have hcl : IsClosed (AdelicMaximalCompact F n : Set (GL (Fin n) (AdeleRing (𝓞 F) F))) := by
    rw [show (AdelicMaximalCompact F n : Set _) =
        (⋂ w, adelicArchProj F n w ⁻¹' (Dynamics.archUnitarySubgroup w n : Set _)) ∩
        {g | ∀ v, adelicFinProj F n v g ∈ localHyperspecialSubgroup F n v} from
      Set.ext fun _ ↦ by simp [mem_adelicMaximalCompact_iff]]
    exact (isClosed_iInter fun w ↦ (hK_w w).isClosed.preimage (hcont_arch w)).inter hclosed_fin
  refine hbox.of_isClosed_subset hcl fun k hk ↦ ?_
  rw [SetLike.mem_coe, mem_adelicMaximalCompact_iff] at hk
  exact ⟨fun i _ j _ ↦ ⟨fun w _ ↦ ⟨adelicArchProj F n w k, hk.1 w, rfl⟩,
      FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦
        (SphericalShintani.mem_localHyperspecialSubgroup_iff_entries.mp (hk.2 v)).1 i j⟩,
    fun i _ j _ ↦ ⟨fun w _ ↦ ⟨adelicArchProj F n w k⁻¹,
      (map_inv (adelicArchProj F n w) k).symm ▸ inv_mem (hk.1 w), rfl⟩,
      FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
        simpa only [← map_inv, adelicFinProj_val_apply] using
          (SphericalShintani.mem_localHyperspecialSubgroup_iff_entries.mp (hk.2 v)).2 i j⟩⟩

private lemma eventually_adelicFinProj_mem_hyperspecial {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      adelicFinProj F n v g ∈ localHyperspecialSubgroup F n v := by
  filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦
      Filter.eventually_all.mpr fun j : Fin n ↦ (g.val i j).2.2,
    Filter.eventually_all.mpr fun i : Fin n ↦ Filter.eventually_all.mpr fun j : Fin n ↦
      ((g⁻¹ : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).2.2] with v hv1 hv2
  rw [SphericalShintani.mem_localHyperspecialSubgroup_iff_entries]
  exact ⟨fun i j ↦ SetLike.mem_coe.mp (hv1 i j), fun i j ↦ by
    rw [← map_inv, adelicFinProj_val_apply]
    exact SetLike.mem_coe.mp (hv2 i j)⟩

private lemma exists_glued_unipotent_diag {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S_fin : Finset (HeightOneSpectrum (𝓞 F)))
    (u_inf : ∀ w : InfinitePlace F, GL (Fin n) w.Completion)
    (hu_inf : ∀ w, u_inf w ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion)
    (u_fin : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (v.adicCompletion F))
    (hu_fin : ∀ v, u_fin v ∈ TauCeti.upperUnitriangularGroup (Fin n) (v.adicCompletion F))
    (hu_one : ∀ v ∉ S_fin, u_fin v = 1) (a_inf : ∀ w : InfinitePlace F, Fin n → w.Completionˣ)
    (a_fin : ∀ v : HeightOneSpectrum (𝓞 F), Fin n → (v.adicCompletion F)ˣ)
    (ha_one : ∀ v ∉ S_fin, ∀ i, a_fin v i = 1) :
    ∃ (u : GL (Fin n) (AdeleRing (𝓞 F) F)) (a : Fin n → IdeleGroup (𝓞 F) F),
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      (∀ w, adelicArchProj F n w u = u_inf w) ∧ (∀ v, adelicFinProj F n v u = u_fin v) ∧
      (∀ w, adelicArchProj F n w (diagonalGL a) = diagonalGL (a_inf w)) ∧
      (∀ v, adelicFinProj F n v (diagonalGL a) = diagonalGL (a_fin v)) ∧
      ∀ i, a i = (∏ w : InfinitePlace F, IdeleGroup.ofCompletion (𝓞 F) F w (a_inf w i)) *
        (∏ v ∈ S_fin, IdeleGroup.ofAdicCompletion (𝓞 F) F v (a_fin v i)) := by
  classical
  let M_u : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) := Matrix.of fun i j ↦
    (fun w ↦ (u_inf w).val i j, RestrictedProduct.mk (fun v ↦ (u_fin v).val i j) (by
      filter_upwards [S_fin.finite_toSet.compl_mem_cofinite] with v hv
      rw [hu_one v hv, Units.val_one]
      by_cases hij : i = j
      · exact hij ▸ by simp
      · simp [Matrix.one_apply_ne hij]))
  have hM_u : M_u.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ Prod.ext
        (funext fun w ↦
          (TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu_inf w)).isUpperTriangular hij)
        (FiniteAdeleRing.ext F fun v ↦
          (TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu_fin v)).isUpperTriangular hij),
      fun i ↦ Prod.ext
        (funext fun w ↦ (TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu_inf w)).apply_diag i)
        (FiniteAdeleRing.ext F fun v ↦
          (TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu_fin v)).apply_diag i)⟩
  let a : Fin n → IdeleGroup (𝓞 F) F := fun i ↦
    (∏ w : InfinitePlace F, IdeleGroup.ofCompletion (𝓞 F) F w (a_inf w i)) *
    (∏ v ∈ S_fin, IdeleGroup.ofAdicCompletion (𝓞 F) F v (a_fin v i))
  have ha_w (w : InfinitePlace F) (i : Fin n) : (a i : AdeleRing (𝓞 F) F).1 w = a_inf w i := by
    have hc := congrArg (fun z : w.Completionˣ ↦ (z : w.Completion))
      (show w.ideleInfiniteCoord (a i) = a_inf w i by
        dsimp only [a]
        rw [map_mul, w.ideleInfiniteCoord_prod_ofCompletion, map_prod]
        simp [InfinitePlace.ideleInfiniteCoord_ofAdicCompletion])
    rwa [InfinitePlace.coe_ideleInfiniteCoord] at hc
  have ha_v (v : HeightOneSpectrum (𝓞 F)) (i : Fin n) :
      (a i : AdeleRing (𝓞 F) F).2 v = a_fin v i := by
    have hc := congrArg (fun z : (v.adicCompletion F)ˣ ↦ (z : v.adicCompletion F))
      (show v.ideleFiniteCoord (a i) = a_fin v i by
        dsimp only [a]
        rw [map_mul, map_prod, v.ideleFiniteCoord_prod_ofAdicCompletion]
        simp only [HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Finset.prod_const_one, one_mul]
        split_ifs with hv
        · rfl
        · exact (ha_one v hv i).symm)
    rwa [HeightOneSpectrum.coe_ideleFiniteCoord] at hc
  refine ⟨hM_u.toGL, a, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM_u,
    fun w ↦ Units.ext (Matrix.ext fun _ _ ↦ by simp [M_u]),
    fun v ↦ Units.ext (Matrix.ext fun _ _ ↦ by
      rw [adelicFinProj_val_apply, Matrix.IsUpperUnitriangular.coe_toGL]
      rfl),
    fun w ↦ Units.ext (Matrix.ext fun i j ↦ ?_),
    fun v ↦ Units.ext (Matrix.ext fun i j ↦ ?_), fun _ ↦ rfl⟩
  · simp only [adelicArchProj_val_apply, coe_diagonalGL, Matrix.diagonal_apply]
    split_ifs with hij
    · exact hij ▸ ha_w w i
    · rfl
  · simp only [adelicFinProj_val_apply, coe_diagonalGL, Matrix.diagonal_apply]
    split_ifs with hij
    · exact hij ▸ ha_v v i
    · rfl

/-- **Global Adelic Iwasawa Decomposition**: every $g \in \mathrm{GL}_n(\mathbb{A}_F)$ factors as
$g = u \cdot \mathrm{diag}(a) \cdot k$ with $u \in U_n(\mathbb{A}_F)$,
$a \in (\mathbb{A}_F^\times)^n$, and $k \in K$. -/
theorem exists_adelic_iwasawa_decomposition {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ (u : GL (Fin n) (AdeleRing (𝓞 F) F)) (a : Fin n → IdeleGroup (𝓞 F) F)
      (k : GL (Fin n) (AdeleRing (𝓞 F) F)),
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      k ∈ AdelicMaximalCompact F n ∧ g = u * diagonalGL a * k := by
  classical
  have hcofin : {v : HeightOneSpectrum (𝓞 F) |
      adelicFinProj F n v g ∉ localHyperspecialSubgroup F n v}.Finite :=
    eventually_adelicFinProj_mem_hyperspecial g
  let S_bad : Finset (HeightOneSpectrum (𝓞 F)) := hcofin.toFinset
  choose k_inf' r_inf u_inf' hk_inf' hr_inf hu_inf' hfac_inf using
    fun w : InfinitePlace F ↦ Dynamics.exists_iwasawa_arch w (adelicArchProj F n w g)⁻¹
  let d_inf' (w : InfinitePlace F) (i : Fin n) : w.Completionˣ :=
    Units.mk0 (Dynamics.realScale w (r_inf w i)) (Dynamics.realScale_ne_zero w (hr_inf w i).ne')
  have hfin_loc (v : HeightOneSpectrum (𝓞 F)) :
      ∃ (u_v : GL (Fin n) (v.adicCompletion F)) (a_v : Fin n → (v.adicCompletion F)ˣ)
        (k_v : GL (Fin n) (v.adicCompletion F)),
        u_v ∈ TauCeti.upperUnitriangularGroup (Fin n) (v.adicCompletion F) ∧
        k_v ∈ localHyperspecialSubgroup F n v ∧ (v ∉ S_bad → u_v = 1 ∧ ∀ i, a_v i = 1) ∧
        adelicFinProj F n v g = u_v * diagonalGL a_v * k_v := by
    by_cases hv : v ∈ S_bad
    · have : Finite (𝓞 F ⧸ v.asIdeal) := SphericalShintani.finite_quotient_asIdeal v
      obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
      obtain ⟨u_v, lam_v, k_v, hfac_v⟩ :=
        SphericalShintani.exists_local_iwasawa_decomposition hϖ (adelicFinProj F n v g)
      have hu_mem : u_v.1 ∈ TauCeti.upperUnitriangularGroup (Fin n) (v.adicCompletion F) := by
        rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
        exact ⟨u_v.2.2, u_v.2.1⟩
      exact ⟨u_v.1, fun i ↦ ϖ ^ lam_v i, k_v.1, hu_mem, k_v.2, fun hnot ↦ (hnot hv).elim, hfac_v⟩
    · refine ⟨1, fun _ ↦ 1, adelicFinProj F n v g, one_mem _,
        not_not.mp (fun hnot ↦ hv (hcofin.mem_toFinset.mpr hnot)),
        fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩, by rw [diagonalGL_one, one_mul, one_mul]⟩
  choose u_fin a_fin k_fin hu_fin hk_fin hgood_fin hfac_fin using hfin_loc
  obtain ⟨u, a, hu_mem, hu_w, hu_v, ha_w, ha_v, _⟩ := exists_glued_unipotent_diag S_bad
    (fun w ↦ (u_inf' w)⁻¹) (fun w ↦ inv_mem (hu_inf' w)) u_fin hu_fin
    (fun v hv ↦ (hgood_fin v hv).1) (fun w i ↦ (d_inf' w i)⁻¹) a_fin
    (fun v hv ↦ (hgood_fin v hv).2)
  refine ⟨u, a, (u * diagonalGL a)⁻¹ * g, hu_mem, mem_adelicMaximalCompact_iff.mpr ⟨fun w ↦ ?_,
    fun v ↦ ?_⟩, (mul_inv_cancel_left (u * diagonalGL a) g).symm⟩
  · have hfw : (adelicArchProj F n w g)⁻¹ * 1 = k_inf' w * diagonalGL (d_inf' w) * u_inf' w := by
      rw [mul_one]
      exact Units.ext <| by
        rw [hfac_inf w, Units.val_mul, Units.val_mul, coe_diagonalGL]
        rfl
    have hk_eq : adelicArchProj F n w ((u * diagonalGL a)⁻¹ * g) = (k_inf' w)⁻¹ := by
      rw [map_mul, map_inv, map_mul, hu_w, ha_w, ← diagonalGL_inv]
      simpa using inv_mul_iwasawa_eq hfw
    exact hk_eq ▸ inv_mem (hk_inf' w)
  · have hk_eq : adelicFinProj F n v ((u * diagonalGL a)⁻¹ * g) = k_fin v := by
      rw [map_mul, map_inv, map_mul, hu_v, ha_v, hfac_fin v, inv_mul_cancel_left]
    exact hk_eq ▸ hk_fin v
end GlobalIwasawa

/-! ### 2. Godement--Minkowski Adelic Siegel Reduction -/

section SiegelReduction
private lemma exists_normOne_compact_idele_reps (F : Type*) [Field F] [NumberField F] :
    ∃ Ω₁ : Set (IdeleGroup (𝓞 F) F),
      IsCompact Ω₁ ∧ (∀ z ∈ Ω₁, TauCeti.GlobalNumberFields.ideleNorm z = 1) ∧
      ∀ a : IdeleGroup (𝓞 F) F, TauCeti.GlobalNumberFields.ideleNorm a = 1 →
        ∃ δ : Fˣ, ∃ c₁ ∈ Ω₁, a = IdeleGroup.unitEmbedding (𝓞 F) F δ * c₁ := by
  let q : IdeleGroup (𝓞 F) F →* IdeleClassGroup (𝓞 F) F := QuotientGroup.mk' _
  have hq_open : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  let N₁ : Set (IdeleClassGroup (𝓞 F) F) := TauCeti.GlobalNumberFields.IdeleClassGroup.normOne F
  have hN₁_comp : IsCompact N₁ := TauCeti.GlobalNumberFields.IdeleClassGroup.isCompact_normOne F
  have hcov : ∀ x ∈ N₁, ∃ C : Set (IdeleGroup (𝓞 F) F), IsCompact C ∧ x ∈ q '' interior C :=
    fun x _ ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds z
      exact ⟨C, hC_comp, ⟨z, mem_interior_iff_mem_nhds.mpr hC_nhds, rfl⟩⟩
  choose C hC_comp hC_mem using hcov
  obtain ⟨t, ht⟩ := hN₁_comp.elim_finite_subcover (fun x : N₁ ↦ q '' interior (C x.1 x.2))
    (fun x ↦ hq_open.isOpenMap _ isOpen_interior)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hC_mem x hx⟩)
  refine ⟨(⋃ x ∈ t, C x.1 x.2) ∩ {z | TauCeti.GlobalNumberFields.ideleNorm z = 1},
    (t.isCompact_biUnion fun x _ ↦ hC_comp x.1 x.2).inter_right
      (isClosed_eq TauCeti.GlobalNumberFields.continuous_ideleNorm continuous_const),
    fun _ hz ↦ hz.2, fun a ha ↦ ?_⟩
  obtain ⟨x, hxt, c₁, hc₁_int, hqc₁⟩ := Set.mem_iUnion₂.mp
    (ht (TauCeti.GlobalNumberFields.IdeleClassGroup.mk_mem_normOne_iff.mpr ha))
  obtain ⟨δ, hδ⟩ := QuotientGroup.eq.mp hqc₁
  have ha_eq : a = IdeleGroup.unitEmbedding (𝓞 F) F δ * c₁ := by
    calc a = c₁ * (c₁⁻¹ * a) := (mul_inv_cancel_left c₁ a).symm
      _ = IdeleGroup.unitEmbedding (𝓞 F) F δ * c₁ := by rw [← hδ, mul_comm]
  have hc₁_norm : TauCeti.GlobalNumberFields.ideleNorm c₁ = 1 := by
    have h1 := congrArg TauCeti.GlobalNumberFields.ideleNorm ha_eq
    rwa [ha, map_mul, TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding, one_mul, eq_comm] at h1
  exact ⟨δ, c₁, ⟨Set.mem_biUnion hxt (interior_subset hc₁_int), hc₁_norm⟩, ha_eq⟩

private lemma realToInfiniteAdele_apply_eq_realScale (F : Type*) [Field F]
    (w : InfinitePlace F) (t : ℝ) : realToInfiniteAdele F t w = Dynamics.realScale w t := by
  have hm : InfiniteAdeleRing.ringEquiv_mixedSpace F (realToInfiniteAdele F t) =
      algebraMap ℝ (NumberField.mixedEmbedding.mixedSpace F) t := RingEquiv.apply_symm_apply _ _
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [Dynamics.realScale_of_isReal hw]
    apply (InfinitePlace.Completion.ringEquivRealOfIsReal hw).injective
    rw [RingEquiv.apply_symm_apply]
    exact congrFun (congrArg Prod.fst hm) ⟨w, hw⟩
  · rw [Dynamics.realScale_of_isComplex hw]
    apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).injective
    rw [RingEquiv.apply_symm_apply]
    exact congrFun (congrArg Prod.snd hm) ⟨w, hw⟩

private lemma ideleNorm_realUnitsToIdele (F : Type*) [Field F] [NumberField F]
    {t : ℝ} (ht : 0 < t) : ((TauCeti.GlobalNumberFields.ideleNorm
      (realUnitsToIdele (𝓞 F) F (Units.mk0 t ht.ne')) : ℝ≥0) : ℝ) = t ^ Module.finrank ℚ F := by
  classical
  have hprod : realUnitsToIdele (𝓞 F) F (Units.mk0 t ht.ne') =
      ∏ w : InfinitePlace F, IdeleGroup.ofCompletion (𝓞 F) F w
        (Units.mk0 (Dynamics.realScale w t) (Dynamics.realScale_ne_zero w ht.ne')) := by
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · rw [w.ideleInfiniteCoord_prod_ofCompletion]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact Units.ext ((InfinitePlace.coe_ideleInfiniteCoord _ _).trans
        (realToInfiniteAdele_apply_eq_realScale F w t))
    · rw [map_prod]
      simp only [HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Finset.prod_const_one]
      exact Units.ext ((HeightOneSpectrum.coe_ideleFiniteCoord _ _).trans
        (congrFun (congrArg Subtype.val
          (realUnitsToIdele_val_snd (𝓞 F) F (Units.mk0 t ht.ne'))) v))
  rw [hprod, map_prod]
  push_cast
  have hterm (w : InfinitePlace F) :
      ((TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofCompletion (𝓞 F) F w
        (Units.mk0 (Dynamics.realScale w t) (Dynamics.realScale_ne_zero w ht.ne'))) : ℝ≥0) : ℝ) =
        t ^ w.mult := by
    rw [TauCeti.GlobalNumberFields.coe_ideleNorm_ofCompletion,
      InfinitePlace.completionNormalizedAbsValue_apply, Units.val_mk0,
      Dynamics.norm_realScale, abs_of_pos ht]
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

private lemma exists_idele_ray_normOne_split {F : Type*} [Field F] [NumberField F]
    {Ω₁ : Set (IdeleGroup (𝓞 F) F)}
    (hΩ₁ : ∀ a : IdeleGroup (𝓞 F) F, TauCeti.GlobalNumberFields.ideleNorm a = 1 →
      ∃ δ : Fˣ, ∃ c₁ ∈ Ω₁, a = IdeleGroup.unitEmbedding (𝓞 F) F δ * c₁)
    (a : IdeleGroup (𝓞 F) F) :
    ∃ (δ : Fˣ) (t : ℝ) (ht : 0 < t) (c₁ : IdeleGroup (𝓞 F) F),
      c₁ ∈ Ω₁ ∧ t ^ Module.finrank ℚ F = ((TauCeti.GlobalNumberFields.ideleNorm a : ℝ≥0) : ℝ) ∧
      a = IdeleGroup.unitEmbedding (𝓞 F) F δ *
        realUnitsToIdele (𝓞 F) F (Units.mk0 t ht.ne') * c₁ := by
  let dF : ℕ := Module.finrank ℚ F
  have hdF_pos : (0 : ℝ) < (dF : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have ha_pos : (0 : ℝ) < ((TauCeti.GlobalNumberFields.ideleNorm a : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (TauCeti.GlobalNumberFields.ideleNorm a).ne_zero)
  let t : ℝ := ((TauCeti.GlobalNumberFields.ideleNorm a : ℝ≥0) : ℝ) ^ ((dF : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos ha_pos _
  have ht_pow : t ^ dF = ((TauCeti.GlobalNumberFields.ideleNorm a : ℝ≥0) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, inv_mul_cancel₀ hdF_pos.ne', Real.rpow_one]
  let r_id : IdeleGroup (𝓞 F) F := realUnitsToIdele (𝓞 F) F (Units.mk0 t ht.ne')
  have hr_norm : TauCeti.GlobalNumberFields.ideleNorm r_id =
      TauCeti.GlobalNumberFields.ideleNorm a :=
    Units.ext (NNReal.eq ((ideleNorm_realUnitsToIdele F ht).trans ht_pow))
  obtain ⟨δ, c₁, hc₁, hfac⟩ := hΩ₁ (a * r_id⁻¹) (by rw [map_mul, map_inv, hr_norm, mul_inv_cancel])
  refine ⟨δ, t, ht, c₁, hc₁, ht_pow, ?_⟩
  calc a = a * r_id⁻¹ * r_id := (inv_mul_cancel_right a r_id).symm
    _ = IdeleGroup.unitEmbedding (𝓞 F) F δ * r_id * c₁ := by
          rw [hfac, mul_assoc, mul_comm c₁ r_id, ← mul_assoc]

private lemma elemTransvectionGL_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    {a b : Fin n} (hab : a < b) (r : R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((Dynamics.elemTransvectionGL hab r).val * M) i j =
      M i j + if i = a then r * M b j else 0 := by
  rw [Dynamics.coe_elemTransvectionGL, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.mul_apply]
  congr 1
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [hkb.symm])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
    simp
  · simp only [hia, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hia]

private lemma elemTransvectionGL_mem_upper {R : Type*} [CommRing R] {n : ℕ}
    {a b : Fin n} (hab : a < b) (r : R) :
    Dynamics.elemTransvectionGL hab r ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    Dynamics.coe_elemTransvectionGL]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [show ¬ (a = i ∧ b = i) from
    fun ⟨ha, hb⟩ ↦ hab.ne (ha.trans hb.symm)]⟩
  dsimp only [id_eq] at hij
  simp [Matrix.one_apply_ne hij.ne',
    show ¬ (a = i ∧ b = j) from fun ⟨ha, hb⟩ ↦ absurd hij (not_lt.mpr (ha ▸ hb ▸ hab.le))]

private lemma exists_rational_unipotent_sweep_aux {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {P_set : Set (AdeleRing (𝓞 F) F)}
    (happrox : ∀ x : AdeleRing (𝓞 F) F, ∃ q : F, x - algebraMap F (AdeleRing (𝓞 F) F) q ∈ P_set)
    {u : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F)) :
    ∀ m : ℕ, ∃ (γ : GL (Fin n) F) (u' : GL (Fin n) (AdeleRing (𝓞 F) F)),
      γ ∈ TauCeti.upperUnitriangularGroup (Fin n) F ∧
      u' ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      (∀ i j : Fin n, i < j → i.1 * n + j.1 < m → u'.val i j ∈ P_set) ∧
      rationalGLHom (𝓞 F) F n γ * u = u'
  | 0 => ⟨1, u, one_mem _, hu, fun _ _ _ hm ↦ (Nat.not_lt_zero _ hm).elim, by simp⟩
  | m + 1 => by
      obtain ⟨γ₀, u₀, hγ₀, hu₀, hprev, hfac₀⟩ :=
        exists_rational_unipotent_sweep_aux happrox hu m
      by_cases hpair : ∃ p : Fin n × Fin n, p.1 < p.2 ∧ p.1.1 * n + p.2.1 = m
      · obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := hpair
        dsimp only at hab hab_eq
        obtain ⟨q, hq⟩ := happrox (u₀.val a b)
        let qA : AdeleRing (𝓞 F) F := -algebraMap F (AdeleRing (𝓞 F) F) q
        let τF : GL (Fin n) F := Dynamics.elemTransvectionGL hab (-q)
        have hτA : rationalGLHom (𝓞 F) F n τF = Dynamics.elemTransvectionGL hab qA :=
          Units.ext (Matrix.ext fun i j ↦ by
            simp [τF, qA, rationalGLHom_val_apply, Dynamics.coe_elemTransvectionGL,
              Matrix.one_apply, Matrix.single_apply,
              apply_ite (algebraMap F (AdeleRing (𝓞 F) F))])
        let u₁ : GL (Fin n) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F n τF * u₀
        have hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) := by
          dsimp only [u₁]
          rw [hτA]
          exact mul_mem (elemTransvectionGL_mem_upper hab qA) hu₀
        have hu₀_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₀
        refine ⟨τF * γ₀, u₁, mul_mem (elemTransvectionGL_mem_upper hab (-q)) hγ₀, hu₁,
          fun i j hij hlt ↦ ?_, by simp [u₁, map_mul, mul_assoc, hfac₀]⟩
        have hentry : u₁.val i j = u₀.val i j + if i = a then qA * u₀.val b j else 0 := by
          change ((rationalGLHom (𝓞 F) F n τF).val * u₀.val) i j = _
          rw [hτA, elemTransvectionGL_mul_apply]
        rw [hentry]
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceIte]
          by_cases hjb : j = b
          · subst hjb
            rw [hu₀_tri.apply_diag j, mul_one]
            simpa only [qA, ← sub_eq_add_neg] using hq
          · have hjb_val : j.1 < b.1 :=
              have hne : j.1 ≠ b.1 := fun h ↦ hjb (Fin.ext h)
              by omega
            rw [hu₀_tri.isUpperTriangular (Fin.lt_def.mpr hjb_val), mul_zero, add_zero]
            exact hprev i j hij (by omega)
        · simp only [hia, ↓reduceIte, add_zero]
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
          have hne_m : i.1 * n + j.1 ≠ m := fun heq ↦ by
            have hdiv (x y : Fin n) : (x.1 * n + y.1) / n = x.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt y.2, zero_add]
            exact hia (Fin.ext (by rw [← hdiv i j, heq, ← hab_eq, hdiv a b]))
          exact hprev i j hij (by omega)
      · exact ⟨γ₀, u₀, hγ₀, hu₀, fun i j hij hlt ↦ hprev i j hij
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h ↦ hpair ⟨(i, j), hij, h⟩), hfac₀⟩

private lemma exists_rational_unipotent_sweep {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {P_set : Set (AdeleRing (𝓞 F) F)}
    (happrox : ∀ x : AdeleRing (𝓞 F) F, ∃ q : F, x - algebraMap F (AdeleRing (𝓞 F) F) q ∈ P_set)
    {u : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ (γ : GL (Fin n) F) (u' : GL (Fin n) (AdeleRing (𝓞 F) F)),
      γ ∈ TauCeti.upperUnitriangularGroup (Fin n) F ∧
      u' ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      (∀ i j : Fin n, i < j → u'.val i j ∈ P_set) ∧
      rationalGLHom (𝓞 F) F n γ * u = u' := by
  obtain ⟨γ, u', hγ, hu', hmem, hfac⟩ := exists_rational_unipotent_sweep_aux happrox hu (n * n)
  exact ⟨γ, u', hγ, hu', fun i j hij ↦ hmem i j hij
    ((Nat.add_lt_add_left j.2 (i.1 * n)).trans_le
      ((Nat.succ_mul i.1 n).symm ▸ Nat.mul_le_mul_right n i.2)), hfac⟩

private lemma continuous_sum_range {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {f : ℕ → X → A} (hf : ∀ k, Continuous (f k)) :
    ∀ m : ℕ, Continuous (fun x ↦ ∑ k ∈ Finset.range m, f k x)
  | 0 => by simpa using continuous_const
  | m + 1 => by
      simp only [Finset.sum_range_succ]
      exact (continuous_sum_range hf m).add (hf m)

private lemma isCompact_upperUnitriangular_box {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) {D : Set R} (hD : IsCompact D) :
    IsCompact {u : GL (Fin n) R | u ∈ TauCeti.upperUnitriangularGroup (Fin n) R ∧
      ∀ i j : Fin n, i < j → u.val i j ∈ D} := by
  let matOf (x : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if i < j then x (i, j) else 0
  have htri (x : Fin n × Fin n → R) : (matOf x).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [matOf]⟩
    dsimp only [id_eq] at hij
    simp [matOf, hij.ne', not_lt.mpr hij.le]
  let φ (x : Fin n × Fin n → R) : GL (Fin n) R :=
    let N : Matrix (Fin n) (Fin n) R := -(matOf x - 1)
    have hN_pow : N ^ n = 0 := by
      simpa only [Fintype.card_fin] using
        Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
          (((htri x).isUpperTriangular.sub Matrix.blockTriangular_one).neg)
          (fun i ↦ by simp [(htri x).apply_diag i])
    { val := matOf x, inv := ∑ k ∈ Finset.range n, N ^ k
      val_inv := by rw [show matOf x = 1 - N by simp [N], mul_neg_geom_sum, hN_pow, sub_zero]
      inv_val := by rw [show matOf x = 1 - N by simp [N], geom_sum_mul_neg, hN_pow, sub_zero] }
  have hcont_mat : Continuous matOf := continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · exact hij ▸ by simpa [matOf] using continuous_const
    · by_cases hlt : i < j
      · simpa [matOf, hij, hlt] using continuous_apply (i, j)
      · simpa [matOf, hij, hlt] using continuous_const
  have hcont_φ : Continuous φ := Units.continuous_iff.mpr ⟨hcont_mat, continuous_sum_range
    (f := fun k x ↦ (-(matOf x - 1)) ^ k) (fun k ↦ ((hcont_mat.sub continuous_const).neg).pow k) n⟩
  let K_prod : Set (Fin n × Fin n → R) :=
    Set.univ.pi fun p : Fin n × Fin n ↦ if p.1 < p.2 then D else {0}
  have hK_comp : IsCompact K_prod := isCompact_univ_pi fun _ ↦ by
    split_ifs
    · exact hD
    · exact isCompact_singleton
  have himg : φ '' K_prod = {u : GL (Fin n) R | u ∈ TauCeti.upperUnitriangularGroup (Fin n) R ∧
      ∀ i j : Fin n, i < j → u.val i j ∈ D} := Set.ext fun u ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mpr (htri x), fun i j hij ↦ ?_⟩
      simpa [φ, matOf, hij.ne, hij] using hx (i, j) (Set.mem_univ _)
    · rintro ⟨hu, hmem⟩
      let x : Fin n × Fin n → R := fun p ↦ if p.1 < p.2 then u.val p.1 p.2 else 0
      refine ⟨x, fun p _ ↦ ?_, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
      · dsimp only [x]
        split_ifs with hp
        · exact hmem p.1 p.2 hp
        · exact Set.mem_singleton 0
      · have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
        by_cases hij : i = j
        · exact hij ▸ by simp [φ, matOf, hu_tri.apply_diag i]
        · by_cases hlt : i < j
          · simp [φ, matOf, x, hij, hlt]
          · simp [φ, matOf, hij, hlt,
              hu_tri.isUpperTriangular (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))]
  exact himg ▸ hK_comp.image hcont_φ

/-- Existence of a compact fundamental subset $\Omega_U \subseteq U_n(\mathbb{A}_F)$ for left
translation by $U_n(F)$. -/
theorem exists_compact_maxUnipotent_reps (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ Ω_U : Set (GL (Fin n) (AdeleRing (𝓞 F) F)),
      IsCompact Ω_U ∧
      Ω_U ⊆ (TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) : Set _) ∧
      ∀ u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F),
        ∃ γ ∈ TauCeti.upperUnitriangularGroup (Fin n) F,
          rationalGLHom (𝓞 F) F n γ * u ∈ Ω_U := by
  obtain ⟨D_ad, hD_comp, hD_approx⟩ :=
    TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem F
  refine ⟨{u | u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      ∀ i j : Fin n, i < j → u.val i j ∈ D_ad},
    isCompact_upperUnitriangular_box n hD_comp, fun _ hu ↦ hu.1, fun u hu ↦ ?_⟩
  obtain ⟨γ, u', hγ, hu', hD, hfac⟩ := exists_rational_unipotent_sweep hD_approx hu
  exact ⟨γ, hγ, hfac.symm ▸ ⟨hu', hD⟩⟩

private lemma conj_diagonalGL_upperUnitriangular {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → Rˣ) {u : GL (Fin n) R} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    (diagonalGL d)⁻¹ * u * diagonalGL d ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hentry (i j : Fin n) :
      (((diagonalGL d)⁻¹ * u * diagonalGL d : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
        ((d i)⁻¹ : Rˣ) * u.val i j * (d j : Rˣ) := by
    rw [Units.val_mul, Units.val_mul, diagonalGL_inv, coe_diagonalGL, coe_diagonalGL,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [id_eq] at hij
    rw [hentry, hu_tri.isUpperTriangular hij, mul_zero, zero_mul]
  · rw [hentry, hu_tri.apply_diag i, mul_one]
    exact Units.inv_mul (d i)

private lemma mem_localHyperspecialSubgroup_of_upper_int {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {u : GL (Fin n) (v.adicCompletion F)}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) (v.adicCompletion F))
    (hint : ∀ i j : Fin n, i < j → u.val i j ∈ v.adicCompletionIntegers F) :
    u ∈ localHyperspecialSubgroup F n v := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hall (i j : Fin n) : u.val i j ∈ v.adicCompletionIntegers F := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hint i j hij
    · exact (hu_tri.apply_diag i).symm ▸ one_mem _
    · exact (hu_tri.isUpperTriangular hji).symm ▸ zero_mem _
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
    Matrix.of fun i j ↦ ⟨u.val i j, hall i j⟩
  have hM : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ Subtype.ext (hu_tri.isUpperTriangular hij),
      fun i ↦ Subtype.ext (hu_tri.apply_diag i)⟩
  have heq : u = Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype hM.toGL :=
    Units.ext (Matrix.ext fun _ _ ↦ by
      rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.IsUpperUnitriangular.coe_toGL]
      rfl)
  rw [SphericalShintani.mem_localHyperspecialSubgroup_iff_entries, heq]
  exact ⟨fun i j ↦ (hM.toGL.val i j).2, fun i j ↦ by
    rw [← map_inv]
    exact (((hM.toGL)⁻¹ : GL (Fin n) (v.adicCompletionIntegers F)).val i j).2⟩

private lemma exists_finset_sIntegral_of_isCompact {F : Type*} [Field F] [NumberField F]
    {C : Set (FiniteAdeleRing (𝓞 F) F)} (hC : IsCompact C) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ a ∈ C, ∀ v ∉ S, a v ∈ v.adicCompletionIntegers F := by
  classical
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun S : Finset (HeightOneSpectrum (𝓞 F)) ↦
      (FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set _) : Set (FiniteAdeleRing (𝓞 F) F)))
    (fun S ↦ FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F (S : Set _))
    (fun a _ ↦ Set.mem_iUnion.mpr (FiniteAdeleRing.exists_finset_mem_sIntegralAdeles a))
  refine ⟨t.biUnion id, fun a ha v hv ↦ ?_⟩
  obtain ⟨S, hSt, haS⟩ := Set.mem_iUnion₂.mp (ht ha)
  exact FiniteAdeleRing.mem_sIntegralAdeles.mp haS v
    (fun hmem ↦ hv (Finset.mem_biUnion.mpr ⟨S, hSt, hmem⟩))

private lemma exists_diag_unipotent_reduction {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Ω₁ : Set (IdeleGroup (𝓞 F) F)}
    (hΩ₁ : ∀ a : IdeleGroup (𝓞 F) F, TauCeti.GlobalNumberFields.ideleNorm a = 1 →
      ∃ δ : Fˣ, ∃ c₁ ∈ Ω₁, a = IdeleGroup.unitEmbedding (𝓞 F) F δ * c₁)
    {P_set : Set (AdeleRing (𝓞 F) F)}
    (happrox : ∀ x : AdeleRing (𝓞 F) F, ∃ q : F, x - algebraMap F (AdeleRing (𝓞 F) F) q ∈ P_set)
    {u : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F))
    (a : Fin n → IdeleGroup (𝓞 F) F) (k : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ (γ : GL (Fin n) F) (u' : GL (Fin n) (AdeleRing (𝓞 F) F))
      (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (c₁ : Fin n → IdeleGroup (𝓞 F) F),
      u' ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) ∧
      (∀ i j : Fin n, i < j → u'.val i j ∈ P_set) ∧ (∀ i, c₁ i ∈ Ω₁) ∧
      (∀ i, t i ^ Module.finrank ℚ F = ((TauCeti.GlobalNumberFields.ideleNorm (a i) : ℝ≥0) : ℝ)) ∧
      rationalGLHom (𝓞 F) F n γ * (u * diagonalGL a * k) =
        u' * diagonalGL (fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t i) (ht i).ne') * c₁ i) *
          k := by
  have hd_rat (ξ : Fin n → Fˣ) : rationalGLHom (𝓞 F) F n (diagonalGL ξ) =
      diagonalGL (fun i ↦ IdeleGroup.unitEmbedding (𝓞 F) F (ξ i)) :=
    Units.ext (Matrix.ext fun i j ↦ by
      simp only [rationalGLHom_val_apply, coe_diagonalGL, Matrix.diagonal_apply]
      split_ifs with hij
      · exact hij ▸ rfl
      · simp)
  choose δ t ht c₁ hc₁ ht_pow hsplit using fun i ↦ exists_idele_ray_normOne_split hΩ₁ (a i)
  let d_rat : GL (Fin n) F := diagonalGL δ
  let u₁ : GL (Fin n) (AdeleRing (𝓞 F) F) :=
    (rationalGLHom (𝓞 F) F n d_rat)⁻¹ * u * rationalGLHom (𝓞 F) F n d_rat
  have hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) := by
    dsimp only [u₁, d_rat]
    rw [hd_rat]
    exact conj_diagonalGL_upperUnitriangular _ hu
  obtain ⟨γ_sw, u', _, hu', hu'_P, hsw⟩ := exists_rational_unipotent_sweep happrox hu₁
  let a' : Fin n → IdeleGroup (𝓞 F) F :=
    fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t i) (ht i).ne') * c₁ i
  have ha_eq : diagonalGL a = rationalGLHom (𝓞 F) F n d_rat * diagonalGL a' := by
    dsimp only [d_rat]
    rw [hd_rat, ← diagonalGL_mul]
    exact congrArg diagonalGL (funext fun i ↦ by simpa only [a', mul_assoc] using hsplit i)
  refine ⟨γ_sw * d_rat⁻¹, u', t, ht, c₁, hu', hu'_P, hc₁, ht_pow, ?_⟩
  calc rationalGLHom (𝓞 F) F n (γ_sw * d_rat⁻¹) * (u * diagonalGL a * k)
      = (rationalGLHom (𝓞 F) F n γ_sw * u₁) * diagonalGL a' * k := by
          rw [ha_eq, map_mul, map_inv]
          dsimp only [u₁]
          group
    _ = u' * diagonalGL a' * k := by rw [hsw]

private lemma exists_s_reduction_step {F : Type*} [Field F] [NumberField F] (m : ℕ)
    {T_fin : Finset (HeightOneSpectrum (𝓞 F))}
    {S_place : Finset (Dynamics.NumberFieldPlace F)}
    (hS_inf : ∀ w : InfinitePlace F, (Sum.inl w : Dynamics.NumberFieldPlace F) ∈ S_place)
    (hS_fin_iff : ∀ p : HeightOneSpectrum (𝓞 F),
      (Sum.inr p : Dynamics.NumberFieldPlace F) ∈ S_place ↔ p ∈ T_fin)
    [hPID : IsPrincipalIdealRing
      ((Dynamics.finitePlacesOf (S_place : Set (Dynamics.NumberFieldPlace F))).integer F)] :
    ∃ C_hm : ℝ, 0 < C_hm ∧ ∀ (g₁ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)),
      (∀ p ∉ T_fin, adelicFinProj F (m + 1) p g₁ ∈ localHyperspecialSubgroup F (m + 1) p) →
      ∃ (γ_F : GL (Fin (m + 1)) F) (u₃ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F))
        (a₂ : Fin (m + 1) → IdeleGroup (𝓞 F) F) (k₁ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)),
        u₃ ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) (AdeleRing (𝓞 F) F) ∧
        k₁ ∈ AdelicMaximalCompact F (m + 1) ∧
        rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹ * g₁ = u₃ * diagonalGL a₂ * k₁ ∧
        ∀ (i : ℕ) (hi : i + 1 < m + 1),
          ((TauCeti.GlobalNumberFields.ideleNorm (a₂ ⟨i + 1, hi⟩) : ℝ≥0) : ℝ) ≤
            C_hm * ((TauCeti.GlobalNumberFields.ideleNorm
              (a₂ ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ≥0) : ℝ) := by
  classical
  obtain ⟨C_hm, hC_hm_pos, hHM⟩ :=
    @Dynamics.exists_hermite_minkowski_reduction F _ _ S_place hS_inf hPID m
  refine ⟨C_hm, hC_hm_pos, fun g₁ hg₁_out ↦ ?_⟩
  let R_S := (Dynamics.finitePlacesOf (S_place : Set (Dynamics.NumberFieldPlace F))).integer F
  let h_S : ∀ v : S_place, GL (Fin (m + 1)) (Dynamics.NumberFieldCompletion F v.1) := fun v ↦
    match v.1 with
    | .inl w => (adelicArchProj F (m + 1) w g₁)⁻¹
    | .inr p => (adelicFinProj F (m + 1) p g₁)⁻¹
  obtain ⟨γ_S, k_S, d_S, u_S, hk_S, _, hu_S, hfac_S, hratio_S⟩ := hHM h_S
  let γ_F : GL (Fin (m + 1)) F := Matrix.GeneralLinearGroup.map R_S.subtype γ_S
  let g₂ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹ * g₁
  have hγ_out : ∀ p ∉ T_fin,
      adelicFinProj F (m + 1) p (rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹) ∈
        localHyperspecialSubgroup F (m + 1) p := fun p hpT ↦ by
    have hentry (x : R_S) : algebraMap F (p.adicCompletion F) (x : F) ∈
        p.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, p.valuedAdicCompletion_eq_valuation']
      exact x.2 p fun hp ↦ hpT ((hS_fin_iff p).mp hp)
    have hval (g : GL (Fin (m + 1)) R_S) (i j : Fin (m + 1)) :
        (adelicFinProj F (m + 1) p
          (rationalGLHom (𝓞 F) F (m + 1) (Matrix.GeneralLinearGroup.map R_S.subtype g))).val i j =
          algebraMap F (p.adicCompletion F) ((g.val i j : R_S) : F) := by
      rw [adelicFinProj_val_apply, rationalGLHom_val_apply, AdeleRing.algebraMap_snd_apply]
      rfl
    rw [SphericalShintani.mem_localHyperspecialSubgroup_iff_entries]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have heq : (adelicFinProj F (m + 1) p (rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹)).val i j =
          algebraMap F (p.adicCompletion F) (((γ_S⁻¹ : GL (Fin (m + 1)) R_S).val i j : R_S) : F) :=
        by
          dsimp only [γ_F]
          rw [← map_inv (Matrix.GeneralLinearGroup.map R_S.subtype) γ_S]
          exact hval γ_S⁻¹ i j
      exact heq ▸ hentry ((γ_S⁻¹ : GL (Fin (m + 1)) R_S).val i j)
    · have heq : ((adelicFinProj F (m + 1) p (rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹))⁻¹).val i j =
          algebraMap F (p.adicCompletion F) ((γ_S.val i j : R_S) : F) := by
        rw [← map_inv, ← map_inv, inv_inv]
        exact hval γ_S i j
      exact heq ▸ hentry (γ_S.val i j)
  let k_w (w : InfinitePlace F) : GL (Fin (m + 1)) w.Completion := k_S ⟨.inl w, hS_inf w⟩
  let d_w (w : InfinitePlace F) : Fin (m + 1) → w.Completionˣ := d_S ⟨.inl w, hS_inf w⟩
  let u_w (w : InfinitePlace F) : GL (Fin (m + 1)) w.Completion := u_S ⟨.inl w, hS_inf w⟩
  let k_p (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ T_fin) : GL (Fin (m + 1)) (p.adicCompletion F) :=
    k_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩
  let d_p (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ T_fin) : Fin (m + 1) → (p.adicCompletion F)ˣ :=
    d_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩
  let u_p (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ T_fin) : GL (Fin (m + 1)) (p.adicCompletion F) :=
    u_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩
  let u_fin_S (p : HeightOneSpectrum (𝓞 F)) : GL (Fin (m + 1)) (p.adicCompletion F) :=
    if hp : p ∈ T_fin then (u_p p hp)⁻¹ else 1
  let a_fin_S (p : HeightOneSpectrum (𝓞 F)) (i : Fin (m + 1)) : (p.adicCompletion F)ˣ :=
    if hp : p ∈ T_fin then (d_p p hp i)⁻¹ else 1
  obtain ⟨u₃, a₂, hu₃, hu₃_w, hu₃_p, ha₂_w, ha₂_p, ha₂_prod⟩ :=
    exists_glued_unipotent_diag T_fin (fun w ↦ (u_w w)⁻¹)
      (fun w ↦ inv_mem (hu_S ⟨.inl w, hS_inf w⟩)) u_fin_S
      (fun p ↦ by
        dsimp only [u_fin_S]
        split_ifs with hp
        · exact inv_mem (hu_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩)
        · exact one_mem _)
      (fun p hp ↦ by simp [u_fin_S, hp]) (fun w i ↦ (d_w w i)⁻¹) a_fin_S
      (fun p hp _ ↦ by simp [a_fin_S, hp])
  have ha₂_norm (i : Fin (m + 1)) :
      ((TauCeti.GlobalNumberFields.ideleNorm (a₂ i) : ℝ≥0) : ℝ) =
        (Dynamics.sDiagNorm (fun v j ↦ (d_S v j : Dynamics.NumberFieldCompletion F v.1)) i)⁻¹ := by
    have hlhs : ((TauCeti.GlobalNumberFields.ideleNorm (a₂ i) : ℝ≥0) : ℝ) =
        (∏ w : InfinitePlace F, (‖(d_w w i : w.Completion)‖ ^ w.mult)⁻¹) *
        (∏ p ∈ T_fin.attach, ‖(d_p p.1 p.2 i : p.1.adicCompletion F)‖⁻¹) := by
      rw [ha₂_prod i, map_mul, Units.val_mul, NNReal.coe_mul, map_prod,
        ← Finset.prod_attach T_fin, map_prod]
      push_cast
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ ?_)
        (Finset.prod_congr rfl fun p _ ↦ ?_)
      · rw [TauCeti.GlobalNumberFields.coe_ideleNorm_ofCompletion,
          InfinitePlace.completionNormalizedAbsValue_apply, Units.val_inv_eq_inv_val, norm_inv,
          inv_pow]
      · rw [TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion]
        have hap : a_fin_S p.1 i = (d_p p.1 p.2 i)⁻¹ := by simp [a_fin_S, p.2]
        rw [hap, Units.val_inv_eq_inv_val, norm_inv]
    have hrhs : Dynamics.sDiagNorm
          (fun v j ↦ (d_S v j : Dynamics.NumberFieldCompletion F v.1)) i =
        (∏ w : InfinitePlace F, ‖(d_w w i : w.Completion)‖ ^ w.mult) *
        (∏ p : Dynamics.finitePlacesFinset S_place,
          ‖(d_p p.1 ((hS_fin_iff p.1).mp (Dynamics.mem_finitePlacesFinset.mp p.2)) i :
            p.1.adicCompletion F)‖) := by
      change (∏ v : S_place, Dynamics.localScalarNorm v.1 (d_S v i : _)) = _
      rw [← Fintype.prod_equiv (Dynamics.sPlaceEquiv hS_inf)
        (fun u ↦ Dynamics.localScalarNorm (Dynamics.sPlaceEquiv hS_inf u).1
          (d_S (Dynamics.sPlaceEquiv hS_inf u) i : _))
        (fun v ↦ Dynamics.localScalarNorm v.1 (d_S v i : _)) (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      rfl
    have hfin_eq : (∏ p ∈ T_fin.attach, ‖(d_p p.1 p.2 i : p.1.adicCompletion F)‖⁻¹) =
        (∏ p : Dynamics.finitePlacesFinset S_place,
          ‖(d_p p.1 ((hS_fin_iff p.1).mp (Dynamics.mem_finitePlacesFinset.mp p.2)) i :
            p.1.adicCompletion F)‖)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.univ_eq_attach]
      let eqv : {p // p ∈ T_fin} ≃ Dynamics.finitePlacesFinset S_place :=
        { toFun := fun p ↦ ⟨p.1, Dynamics.mem_finitePlacesFinset.mpr ((hS_fin_iff p.1).mpr p.2)⟩
          invFun := fun q ↦ ⟨q.1, (hS_fin_iff q.1).mp (Dynamics.mem_finitePlacesFinset.mp q.2)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl
    rw [hlhs, hrhs, mul_inv, hfin_eq, Finset.prod_inv_distrib]
  let k₁ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) := (u₃ * diagonalGL a₂)⁻¹ * g₂
  refine ⟨γ_F, u₃, a₂, k₁, hu₃, mem_adelicMaximalCompact_iff.mpr ⟨fun w ↦ ?_, fun p ↦ ?_⟩,
    (mul_inv_cancel_left (u₃ * diagonalGL a₂) g₂).symm, fun i hi ↦ ?_⟩
  · have hfac_raw : (adelicArchProj F (m + 1) w g₁)⁻¹ *
        Matrix.GeneralLinearGroup.map ((algebraMap F w.Completion).comp R_S.subtype) γ_S =
        k_w w * diagonalGL (d_w w) * u_w w :=
      Units.ext <| by
        conv_rhs => rw [Units.val_mul, Units.val_mul, coe_diagonalGL]
        exact hfac_S ⟨.inl w, hS_inf w⟩
    have hlhs : Matrix.GeneralLinearGroup.map ((algebraMap F w.Completion).comp R_S.subtype) γ_S =
        adelicArchProj F (m + 1) w (rationalGLHom (𝓞 F) F (m + 1) γ_F) :=
      Units.ext (Matrix.ext fun _ _ ↦ by
        rw [adelicArchProj_val_apply, rationalGLHom_val_apply, AdeleRing.algebraMap_fst_apply,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, RingHom.comp_apply,
          AbsoluteValue.Completion.algebraMap_def]
        rfl)
    rw [hlhs] at hfac_raw
    have hk₁_w : adelicArchProj F (m + 1) w k₁ = (k_w w)⁻¹ := by
      dsimp only [k₁, g₂]
      rw [map_inv (rationalGLHom (𝓞 F) F (m + 1)) γ_F, map_mul, map_inv, map_mul, map_mul,
        map_inv, hu₃_w, ha₂_w, ← diagonalGL_inv]
      exact inv_mul_iwasawa_eq hfac_raw
    exact hk₁_w ▸ inv_mem (hk_S ⟨.inl w, hS_inf w⟩)
  · by_cases hp : p ∈ T_fin
    · have hfac_raw : (adelicFinProj F (m + 1) p g₁)⁻¹ *
          Matrix.GeneralLinearGroup.map
            ((algebraMap F (p.adicCompletion F)).comp R_S.subtype) γ_S =
          k_p p hp * diagonalGL (d_p p hp) * u_p p hp :=
        Units.ext <| by
          conv_rhs => rw [Units.val_mul, Units.val_mul, coe_diagonalGL]
          exact hfac_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩
      have hlhs : Matrix.GeneralLinearGroup.map
          ((algebraMap F (p.adicCompletion F)).comp R_S.subtype) γ_S =
            adelicFinProj F (m + 1) p (rationalGLHom (𝓞 F) F (m + 1) γ_F) :=
        Units.ext (Matrix.ext fun _ _ ↦ by
          rw [adelicFinProj_val_apply, rationalGLHom_val_apply, AdeleRing.algebraMap_snd_apply]
          rfl)
      rw [hlhs] at hfac_raw
      have hu_eq : u_fin_S p = (u_p p hp)⁻¹ := by simp [u_fin_S, hp]
      have ha_eq : a_fin_S p = fun i ↦ (d_p p hp i)⁻¹ := funext fun _ ↦ by simp [a_fin_S, hp]
      have hk₁_p : adelicFinProj F (m + 1) p k₁ = (k_p p hp)⁻¹ := by
        dsimp only [k₁, g₂]
        rw [map_inv (rationalGLHom (𝓞 F) F (m + 1)) γ_F, map_mul, map_inv, map_mul, map_mul,
          map_inv, hu₃_p, ha₂_p, hu_eq, ha_eq, ← diagonalGL_inv]
        exact inv_mul_iwasawa_eq hfac_raw
      rw [hk₁_p, QuotientHaar.localHyperspecialSubgroup_eq_glIntSubgroup]
      exact inv_mem (hk_S ⟨.inr p, (hS_fin_iff p).mpr hp⟩)
    · have hu_eq : u_fin_S p = 1 := by simp [u_fin_S, hp]
      have ha_eq : a_fin_S p = fun _ ↦ 1 := funext fun _ ↦ by simp [a_fin_S, hp]
      have hk₁_p : adelicFinProj F (m + 1) p k₁ = adelicFinProj F (m + 1) p g₂ := by
        dsimp only [k₁]
        rw [map_mul, map_inv, map_mul, hu₃_p, ha₂_p, hu_eq, ha_eq,
          diagonalGL_one, one_mul, inv_one, one_mul]
      rw [hk₁_p]
      dsimp only [g₂]
      rw [map_mul]
      exact mul_mem (hγ_out p hp) (hg₁_out p hp)
  · let idx₀ : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
    let idx₁ : Fin (m + 1) := ⟨i + 1, hi⟩
    let D₀ := Dynamics.sDiagNorm (fun v j ↦ (d_S v j : Dynamics.NumberFieldCompletion F v.1)) idx₀
    let D₁ := Dynamics.sDiagNorm (fun v j ↦ (d_S v j : Dynamics.NumberFieldCompletion F v.1)) idx₁
    have hD₀_pos : 0 < D₀ :=
      Finset.prod_pos fun v _ ↦ Dynamics.localScalarNorm_pos (d_S v idx₀).ne_zero
    have hD₁_pos : 0 < D₁ :=
      Finset.prod_pos fun v _ ↦ Dynamics.localScalarNorm_pos (d_S v idx₁).ne_zero
    rw [ha₂_norm idx₁, ha₂_norm idx₀]
    change D₁⁻¹ ≤ C_hm * D₀⁻¹
    calc D₁⁻¹ = D₀ * (D₀⁻¹ * D₁⁻¹) := by field_simp [hD₀_pos.ne']
      _ ≤ (C_hm * D₁) * (D₀⁻¹ * D₁⁻¹) :=
            mul_le_mul_of_nonneg_right (hratio_S i hi) (by positivity)
      _ = C_hm * D₀⁻¹ := by field_simp [hD₁_pos.ne']

/-- **Godement--Minkowski Adelic Siegel Reduction**: for every number field $F$ and rank $n \ge 1$,
there exist a reduction constant $c_F > 0$, a compact subset $\Omega_U \subseteq U_n(\mathbb{A}_F)$,
and a compact subset $\Omega_1 \subseteq \mathbb{A}_F^1$ such that every
$g \in \mathrm{GL}_n(\mathbb{A}_F)$ factors as
$g = \gamma \cdot u \cdot \mathrm{diag}(\iota_\infty(t_i) c_{1,i}) \cdot k$ with
$\gamma \in \mathrm{GL}_n(F)$, $u \in \Omega_U$, $t_i > 0$ satisfying $c_F \, t_{i+1} \le t_i$ for
all $i + 1 < n$, $c_{1,i} \in \Omega_1$, and $k \in K$. -/
theorem exists_adelic_siegel_reduction (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ (c_F : ℝ) (Ω_U : Set (GL (Fin n) (AdeleRing (𝓞 F) F)))
      (Ω₁ : Set (IdeleGroup (𝓞 F) F)),
      0 < c_F ∧ IsCompact Ω_U ∧
      Ω_U ⊆ (TauCeti.upperUnitriangularGroup (Fin n) (AdeleRing (𝓞 F) F) : Set _) ∧
      IsCompact Ω₁ ∧ (∀ z ∈ Ω₁, TauCeti.GlobalNumberFields.ideleNorm z = 1) ∧
      ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
        ∃ (γ : GL (Fin n) F) (u : GL (Fin n) (AdeleRing (𝓞 F) F))
          (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (c₁ : Fin n → IdeleGroup (𝓞 F) F)
          (k : GL (Fin n) (AdeleRing (𝓞 F) F)),
          u ∈ Ω_U ∧ (∀ (i : ℕ) (hi : i + 1 < n),
            c_F * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
          (∀ i, c₁ i ∈ Ω₁) ∧ k ∈ AdelicMaximalCompact F n ∧
          g = rationalGLHom (𝓞 F) F n γ * u *
            diagonalGL (fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t i) (ht i).ne') * c₁ i) *
            k := by
  cases n with
  | zero => omega
  | succ m =>
    classical
    obtain ⟨Ω₁, hΩ₁_comp, hΩ₁_norm, hΩ₁_rep⟩ := exists_normOne_compact_idele_reps F
    obtain ⟨D_ad, hD_comp, hD_approx⟩ :=
      TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem F
    let Ω_U : Set (GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)) :=
      {u | u ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) (AdeleRing (𝓞 F) F) ∧
        ∀ i j : Fin (m + 1), i < j → u.val i j ∈ D_ad}
    have hΩ_U_comp : IsCompact Ω_U := isCompact_upperUnitriangular_box (m + 1) hD_comp
    obtain ⟨S_Ω, hS_Ω⟩ := exists_finset_sIntegral_of_isCompact
      ((hΩ₁_comp.image (continuous_snd.comp Units.continuous_val)).union
        (hΩ₁_comp.image (continuous_snd.comp (Units.continuous_val.comp continuous_inv))))
    obtain ⟨T_fin, hS_sub, _⟩ :=
      IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 F) F S_Ω
    let inlP : InfinitePlace F → Dynamics.NumberFieldPlace F := Sum.inl
    let inrP : HeightOneSpectrum (𝓞 F) → Dynamics.NumberFieldPlace F := Sum.inr
    let S_place : Finset (Dynamics.NumberFieldPlace F) :=
      (Finset.univ.image inlP) ∪ (T_fin.image inrP)
    have hS_inf (w : InfinitePlace F) : (Sum.inl w : Dynamics.NumberFieldPlace F) ∈ S_place :=
      show inlP w ∈ S_place from
        Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem inlP (Finset.mem_univ w)))
    have hS_fin_iff (p : HeightOneSpectrum (𝓞 F)) :
        (Sum.inr p : Dynamics.NumberFieldPlace F) ∈ S_place ↔ p ∈ T_fin := by
      change inrP p ∈ S_place ↔ p ∈ T_fin
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      refine ⟨?_, fun hp ↦ Or.inr ⟨p, hp, rfl⟩⟩
      rintro (⟨_, _, hw⟩ | ⟨q, hq, hqp⟩)
      · exact (Sum.inl_ne_inr hw).elim
      · exact Sum.inr.inj hqp ▸ hq
    have hfin_eq : Dynamics.finitePlacesOf (S_place : Set (Dynamics.NumberFieldPlace F)) =
        (T_fin : Set (HeightOneSpectrum (𝓞 F))) := Set.ext hS_fin_iff
    have hPID_RS : IsPrincipalIdealRing
        ((Dynamics.finitePlacesOf (S_place : Set (Dynamics.NumberFieldPlace F))).integer F) := by
      rwa [hfin_eq]
    obtain ⟨C_hm, hC_hm_pos, hStep⟩ :=
      @exists_s_reduction_step F _ _ m T_fin S_place hS_inf hS_fin_iff hPID_RS
    let dF : ℕ := Module.finrank ℚ F
    have hdF_pos : (0 : ℝ) < (dF : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    let c_F : ℝ := C_hm ^ (-(dF : ℝ)⁻¹)
    have hc_F_pos : 0 < c_F := Real.rpow_pos_of_pos hC_hm_pos _
    have hint_approx : ∀ x : AdeleRing (𝓞 F) F, ∃ q : F,
        x - algebraMap F (AdeleRing (𝓞 F) F) q ∈
          {z : AdeleRing (𝓞 F) F | z.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F} := fun x ↦ by
      obtain ⟨q, hq⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers x.2
      exact ⟨q, FiniteAdeleRing.mem_integralAdeles.mpr hq⟩
    refine ⟨c_F, Ω_U, Ω₁, hc_F_pos, hΩ_U_comp, fun _ hu ↦ hu.1, hΩ₁_comp, hΩ₁_norm, fun g ↦ ?_⟩
    obtain ⟨γ₁, g₁, hg₁_eq, hg₁_out⟩ : ∃ (γ₁ : GL (Fin (m + 1)) F)
        (g₁ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)),
        g₁ = rationalGLHom (𝓞 F) F (m + 1) γ₁ * g ∧
        ∀ v ∉ T_fin, adelicFinProj F (m + 1) v g₁ ∈ localHyperspecialSubgroup F (m + 1) v := by
      obtain ⟨u₀, a₀, k₀, hu₀, hk₀, hfac₀⟩ := exists_adelic_iwasawa_decomposition g
      obtain ⟨γ₁, u₂, t₀, ht₀, c₁₀, hu₂, hu₂_int, hc₁₀, _, hred₁⟩ :=
        exists_diag_unipotent_reduction hΩ₁_rep hint_approx hu₀ a₀ k₀
      let r₁ : Fin (m + 1) → IdeleGroup (𝓞 F) F :=
        fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t₀ i) (ht₀ i).ne')
      let a₁ : Fin (m + 1) → IdeleGroup (𝓞 F) F := fun i ↦ r₁ i * c₁₀ i
      refine ⟨γ₁, u₂ * diagonalGL a₁ * k₀, (hfac₀ ▸ hred₁).symm, fun v hvT ↦ ?_⟩
      have hvS : v ∉ S_Ω := fun hv ↦ hvT (hS_sub hv)
      have hu₂_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₂
      have hu₂_v_upper : adelicFinProj F (m + 1) v u₂ ∈
          TauCeti.upperUnitriangularGroup (Fin (m + 1)) (v.adicCompletion F) := by
        rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
        exact ⟨fun a b hab ↦ by simp [hu₂_tri.isUpperTriangular hab],
          fun a ↦ by simp [hu₂_tri.apply_diag a]⟩
      have hu₂_v := mem_localHyperspecialSubgroup_of_upper_int hu₂_v_upper
        (fun a b hab ↦ FiniteAdeleRing.mem_integralAdeles.mp (hu₂_int a b hab) v)
      have hr₁_v : adelicFinProj F (m + 1) v (diagonalGL r₁) = 1 :=
        Units.ext (Matrix.ext fun i j ↦ by
          simp only [adelicFinProj_val_apply, coe_diagonalGL, Matrix.diagonal_apply, Units.val_one,
            Matrix.one_apply, r₁]
          split_ifs with hij
          · exact congrFun (congrArg Subtype.val (realUnitsToIdele_val_snd (𝓞 F) F _)) v
          · rfl)
      have hc₁₀_int (d : Fin (m + 1) → IdeleGroup (𝓞 F) F)
          (hd : ∀ i, ((d i : AdeleRing (𝓞 F) F).2) v ∈ v.adicCompletionIntegers F)
          (i j : Fin (m + 1)) :
          (adelicFinProj F (m + 1) v (diagonalGL d)).val i j ∈ v.adicCompletionIntegers F := by
        simp only [adelicFinProj_val_apply, coe_diagonalGL, Matrix.diagonal_apply]
        split_ifs with hij
        · exact hij ▸ hd i
        · exact zero_mem _
      have hc₁₀_v : adelicFinProj F (m + 1) v (diagonalGL c₁₀) ∈
          localHyperspecialSubgroup F (m + 1) v := by
        rw [SphericalShintani.mem_localHyperspecialSubgroup_iff_entries, ← map_inv, diagonalGL_inv]
        exact ⟨hc₁₀_int c₁₀ (fun i ↦ hS_Ω _ (Set.mem_union_left _ ⟨c₁₀ i, hc₁₀ i, rfl⟩) v hvS),
          hc₁₀_int _ (fun i ↦ hS_Ω _ (Set.mem_union_right _ ⟨c₁₀ i, hc₁₀ i, rfl⟩) v hvS)⟩
      have ha₁_v : adelicFinProj F (m + 1) v (diagonalGL a₁) ∈
          localHyperspecialSubgroup F (m + 1) v := by
        dsimp only [a₁]
        rw [diagonalGL_mul, map_mul, hr₁_v, one_mul]
        exact hc₁₀_v
      rw [map_mul, map_mul]
      exact mul_mem (mul_mem hu₂_v ha₁_v) ((mem_adelicMaximalCompact_iff.mp hk₀).2 v)
    obtain ⟨γ_F, u₃, a₂, k₁, hu₃, hk₁, hg₂_fac, hratio_a₂⟩ := hStep g₁ hg₁_out
    obtain ⟨γ₂, u_fin_final, t, ht, c₁, hu_final_grp, hu_final_D, hc₁, ht_pow, hred₂⟩ :=
      exists_diag_unipotent_reduction hΩ₁_rep hD_approx hu₃ a₂ k₁
    let γ_total : GL (Fin (m + 1)) F := (γ₂ * γ_F⁻¹ * γ₁)⁻¹
    refine ⟨γ_total, u_fin_final, t, ht, c₁, k₁, ⟨hu_final_grp, hu_final_D⟩,
      fun i hi ↦ ?_, hc₁, hk₁, ?_⟩
    · let idx₀ : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
      let idx₁ : Fin (m + 1) := ⟨i + 1, hi⟩
      have hrpow := Real.rpow_le_rpow (pow_nonneg (ht idx₁).le dF)
        (ht_pow idx₁ ▸ ht_pow idx₀ ▸ hratio_a₂ i hi) (inv_nonneg.mpr hdF_pos.le)
      rw [Real.mul_rpow hC_hm_pos.le (pow_nonneg (ht idx₀).le dF),
        ← Real.rpow_natCast (t idx₁) dF, ← Real.rpow_mul (ht idx₁).le,
        ← Real.rpow_natCast (t idx₀) dF, ← Real.rpow_mul (ht idx₀).le,
        mul_inv_cancel₀ hdF_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hc_F_pos.le
      have hc_cancel : c_F * C_hm ^ ((dF : ℝ)⁻¹) = 1 := by
        dsimp [c_F]
        rw [← Real.rpow_add hC_hm_pos, neg_add_cancel, Real.rpow_zero]
      rwa [← mul_assoc, hc_cancel, one_mul] at hmul
    · have hg_chain : rationalGLHom (𝓞 F) F (m + 1) (γ₂ * γ_F⁻¹ * γ₁) * g =
          u_fin_final *
            diagonalGL (fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t i) (ht i).ne') * c₁ i) *
            k₁ := by
        rw [show rationalGLHom (𝓞 F) F (m + 1) (γ₂ * γ_F⁻¹ * γ₁) * g =
          rationalGLHom (𝓞 F) F (m + 1) γ₂ * (rationalGLHom (𝓞 F) F (m + 1) γ_F⁻¹ * g₁) by
            rw [hg₁_eq, map_mul, map_mul, mul_assoc, mul_assoc], hg₂_fac, hred₂]
      calc g = (rationalGLHom (𝓞 F) F (m + 1) (γ₂ * γ_F⁻¹ * γ₁))⁻¹ *
                (rationalGLHom (𝓞 F) F (m + 1) (γ₂ * γ_F⁻¹ * γ₁) * g) :=
              (inv_mul_cancel_left _ g).symm
        _ = rationalGLHom (𝓞 F) F (m + 1) γ_total * u_fin_final *
              diagonalGL (fun i ↦ realUnitsToIdele (𝓞 F) F (Units.mk0 (t i) (ht i).ne') * c₁ i) *
              k₁ := by
              rw [hg_chain, ← map_inv]
              dsimp [γ_total]
              group
end SiegelReduction

/-! ### 3. Archimedean-Finite $\mathrm{GL}_n$ Splitting and Lifted Right Haar Measure -/

section AdelicGLSplittingAndHaar
/-- Group splitting $\mathrm{GL}_n(\mathbb{A}_F) \simeq^\ast \mathrm{GL}_n(F_\infty) \times
\mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$ identifying $F_\infty$ with `mixedSpace F`. -/
@[expose]
def adelicGLProdEquiv (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (AdeleRing (𝓞 F) F) ≃*
      GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) ×
        GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
  let rfst := RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  let rsnd := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  (Units.mapEquiv
    ({ toFun := fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦
         (M.map Prod.fst, M.map Prod.snd)
       invFun := fun P ↦ Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
       left_inv := fun M ↦ Matrix.ext fun _ _ ↦ Prod.eta _
       right_inv := fun _ ↦ Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl)
       map_mul' := fun x y ↦ Prod.ext
         (Matrix.ext fun i k ↦ by
           dsimp only [Prod.mk_mul_mk]
           rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
           exact map_sum rfst (fun j ↦ x i j * y j k) Finset.univ)
         (Matrix.ext fun i k ↦ by
           dsimp only [Prod.mk_mul_mk]
           rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
           exact map_sum rsnd (fun j ↦ x i j * y j k) Finset.univ)
       map_add' := fun _ _ ↦ Prod.ext (Matrix.ext fun _ _ ↦ rfl)
         (Matrix.ext fun _ _ ↦ rfl) } : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ≃+*
         Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) ×
           Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)).toMulEquiv).trans
    (MulEquiv.prodUnits.trans
      ((Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace F).mapMatrix.toMulEquiv).prodCongr
        (MulEquiv.refl _)))

/-- Archimedean factor embedding $\mathrm{GL}_n(F_\infty) \to^\ast \mathrm{GL}_n(\mathbb{A}_F)$
with trivial finite-adele component. -/
@[expose]
def embedMixedGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  (adelicGLProdEquiv F n).symm.toMonoidHom.comp (MonoidHom.inl _ _)

/-- `adelicGLProdEquiv` maps `embedMixedGL F n m` to `(m, 1)`. -/
@[simp, grind =] theorem adelicGLProdEquiv_embedMixedGL {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (m : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    adelicGLProdEquiv F n (embedMixedGL F n m) = (m, 1) := by
  simp [embedMixedGL]

/-- Finite-adele factor embedding $\mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}}) \to^\ast
\mathrm{GL}_n(\mathbb{A}_F)$ with trivial archimedean component. -/
@[expose]
def embedFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F) →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  (adelicGLProdEquiv F n).symm.toMonoidHom.comp (MonoidHom.inr _ _)

/-- Archimedean and finite-adele factor embeddings commute in $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem embedMixedGL_comm_embedFinGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (m : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F))
    (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    embedMixedGL F n m * embedFinGL F n k = embedFinGL F n k * embedMixedGL F n m := by
  simp [embedMixedGL, embedFinGL, ← map_mul]

/-- Product of archimedean and finite-adele embeddings equals `(adelicGLProdEquiv F n).symm`. -/
theorem embedMixedGL_mul_embedFinGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (m : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F))
    (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    embedMixedGL F n m * embedFinGL F n k = (adelicGLProdEquiv F n).symm (m, k) := by
  simp [embedMixedGL, embedFinGL, ← map_mul]

/-- Decomposition of any $g \in \mathrm{GL}_n(\mathbb{A}_F)$ into its archimedean and finite-adele
factors. -/
theorem eq_embedMixedGL_mul_embedFinGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    g = embedMixedGL F n (adelicGLProdEquiv F n g).1 *
      embedFinGL F n (adelicGLProdEquiv F n g).2 := by
  rw [embedMixedGL_mul_embedFinGL, Prod.mk.eta, MulEquiv.symm_apply_apply]

/-- Moving a finite-adele factor past $g_0 \in \mathrm{GL}_n(\mathbb{A}_F)$ conjugates by the
finite-adele projection of $g_0$. -/
theorem embedFinGL_mul_conj {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (z : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    embedFinGL F n z * g₀ =
      g₀ * embedFinGL F n (((adelicGLProdEquiv F n g₀).2)⁻¹ * z * (adelicGLProdEquiv F n g₀).2) :=
  (adelicGLProdEquiv F n).injective (Prod.ext
    (by simp [embedFinGL, map_mul])
    (by simp [embedFinGL, map_mul, mul_assoc]))

/-- Continuity of `adelicGLProdEquiv F n`. -/
theorem continuous_adelicGLProdEquiv (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (adelicGLProdEquiv F n) := by
  have hm : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (adelicGLProdEquiv F n g).1) :=
    (show (fun g ↦ (adelicGLProdEquiv F n g).1) = Matrix.GeneralLinearGroup.map
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
          (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) from
      funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ rfl)) ▸
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
        continuous_fst).generalLinearGroup_map
  have hf : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (adelicGLProdEquiv F n g).2) :=
    (show (fun g ↦ (adelicGLProdEquiv F n g).2) = Matrix.GeneralLinearGroup.map
        (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) from
      funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ rfl)) ▸ continuous_snd.generalLinearGroup_map
  exact hm.prodMk hf

private lemma continuous_adelicGLProdEquiv_symm (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (adelicGLProdEquiv F n).symm := by
  let combine : Matrix (Fin n) (Fin n) (NumberField.mixedEmbedding.mixedSpace F) ×
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun P ↦ Matrix.of fun i j ↦ ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (P.1 i j), P.2 i j)
  have hcomb : Continuous combine := continuous_matrix fun i j ↦
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F).comp
      ((continuous_id.matrix_elem i j).comp continuous_fst)).prodMk
      ((continuous_id.matrix_elem i j).comp continuous_snd)
  have hval : (Units.val ∘ (adelicGLProdEquiv F n).symm) =
      combine ∘ Prod.map Units.val Units.val :=
    funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  have hinv : (fun p ↦ (((adelicGLProdEquiv F n).symm p)⁻¹ : GL (Fin n) _).val) =
      combine ∘ Prod.map (Units.val ∘ Inv.inv) (Units.val ∘ Inv.inv) :=
    funext fun p ↦ (congrArg Units.val (map_inv (adelicGLProdEquiv F n).symm p).symm).trans
      (Matrix.ext fun _ _ ↦ rfl)
  rw [Units.continuous_iff, hval, hinv]
  exact ⟨hcomb.comp (Units.continuous_val.prodMap Units.continuous_val),
    hcomb.comp ((Units.continuous_val.comp continuous_inv).prodMap
      (Units.continuous_val.comp continuous_inv))⟩

/-- Continuity of `embedMixedGL F n`. -/
theorem continuous_embedMixedGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (embedMixedGL F n) :=
  (continuous_adelicGLProdEquiv_symm F n).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `embedFinGL F n`. -/
theorem continuous_embedFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (embedFinGL F n) :=
  (continuous_adelicGLProdEquiv_symm F n).comp (continuous_const.prodMk continuous_id)

private lemma isLeftSubgroupInvariant_bot {G M : Type*} [Group G] (ψ : G → M) :
    IsLeftSubgroupInvariant (⊥ : Subgroup G) ψ :=
  fun h hh x ↦ by rw [Subgroup.mem_bot.mp hh, one_mul]

/-- Given a discrete subgroup $H \le G$ of a second-countable locally compact Hausdorff group $G$
and a finite open-positive right-invariant Borel measure $\mu$ on $H \backslash G$, there exists a
right-invariant Borel measure $\nu$ on $G$ whose inversion $\nu^{-1}$ is a left Haar measure and
which unfolds quotient series integrals on $H \backslash G$. -/
theorem exists_liftedRightHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)]
    (μ : Measure (RightCosetQuotient H)) [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ]
    (hμ : IsRightInvariantCosetMeasure H μ) :
    ∃ ν : Measure G, ν.IsMulRightInvariant ∧ ν.inv.IsHaarMeasure ∧
      (∀ φ : G → ℝ≥0∞, Measurable φ →
        ∫⁻ z, leftCosetEval H (QuotientHaar.quotientSubgroupSum (⊥ : Subgroup G) H φ) z ∂μ =
          ∫⁻ g, φ g ∂ν) ∧
      (∀ f : G → ℂ, Integrable f ν →
        ∫ z, leftCosetEval H (QuotientHaar.quotientSubgroupSum (⊥ : Subgroup G) H f) z ∂μ =
          ∫ g, f g ∂ν) := by
  have : BorelSpace (RightCosetQuotient (⊥ : Subgroup G)) :=
    ⟨QuotientHaar.quotientMeasurableSpace_eq_borel (⊥ : Subgroup G)⟩
  let e_bot : G ≃ₜ RightCosetQuotient (⊥ : Subgroup G) :=
    { toFun := Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup G))
      invFun := Quotient.lift id fun _ _ hab ↦
        (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (QuotientGroup.rightRel_apply.mp hab))).symm
      left_inv := fun _ ↦ rfl, right_inv := fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
      continuous_toFun := continuous_quot_mk
      continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_id }
  let μ₀ := QuotientHaar.unfoldCosetMeasure (bot_le : (⊥ : Subgroup G) ≤ H) μ
  have : SigmaFinite μ₀ := QuotientHaar.sigmaFinite_unfoldCosetMeasure bot_le μ
  have : μ₀.IsOpenPosMeasure := QuotientHaar.isOpenPosMeasure_unfoldCosetMeasure bot_le μ
  let ν : Measure G := μ₀.map e_bot.symm
  have : SigmaFinite ν := e_bot.symm.toMeasurableEquiv.sigmaFinite_map
  have hν_open : ν.IsOpenPosMeasure :=
    e_bot.symm.continuous.isOpenPosMeasure_map e_bot.symm.surjective
  have hmp : MeasurePreserving e_bot.symm μ₀ ν := ⟨e_bot.symm.continuous.measurable, rfl⟩
  have hν_right : ν.IsMulRightInvariant := ⟨fun g₀ ↦ by
    have hinter : (· * g₀) ∘ e_bot.symm = e_bot.symm ∘ rightMulCoset ⊥ g₀ :=
      funext fun y ↦ Quotient.inductionOn y fun _ ↦ rfl
    have hrmc_eq : (rightMulCoset (⊥ : Subgroup G) g₀ : RightCosetQuotient ⊥ → _) =
        e_bot ∘ (· * g₀) ∘ e_bot.symm := funext fun y ↦ Quotient.inductionOn y fun _ ↦ rfl
    have hrmc : Measurable (rightMulCoset (⊥ : Subgroup G) g₀) := hrmc_eq ▸
      (e_bot.continuous.comp ((continuous_mul_const g₀).comp e_bot.symm.continuous)).measurable
    dsimp only [ν]
    rw [Measure.map_map (measurable_mul_const g₀) e_bot.symm.continuous.measurable, hinter,
      ← Measure.map_map e_bot.symm.continuous.measurable hrmc,
      QuotientHaar.isRightInvariant_unfoldCosetMeasure bot_le μ hμ g₀]⟩
  have hunfold_le (φ : G → ℝ≥0∞) (hφ : Measurable φ) :
      ∫⁻ z, leftCosetEval H (QuotientHaar.quotientSubgroupSum (⊥ : Subgroup G) H φ) z ∂μ =
        ∫⁻ g, φ g ∂ν := by
    rw [QuotientHaar.lintegral_quotientSubgroupSum bot_le μ hφ (isLeftSubgroupInvariant_bot φ),
      ← hmp.lintegral_comp_emb e_bot.symm.toMeasurableEquiv.measurableEmbedding φ]
    exact lintegral_congr fun z ↦
      Quotient.inductionOn z fun g ↦ leftCosetEval_mk (isLeftSubgroupInvariant_bot φ) g
  obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set H))
  have h1V₀ : (1 : G) ∈ V₀ := show ((1 : H) : G) ∈ V₀ from Set.mem_preimage.mp (by
    rw [hV₀_eq]
    rfl)
  obtain ⟨W₁, W₂, hW₁, hW₂, h1W₁, h1W₂, hW_sub⟩ := isOpen_prod_iff.mp
    (hV₀_open.preimage (continuous_fst.mul continuous_snd.inv)) 1 1 (by simpa using h1V₀)
  let U₁ : Set G := W₁ ∩ W₂
  have hU₁_open : IsOpen U₁ := hW₁.inter hW₂
  let φ₁ : G → ℝ≥0∞ := U₁.indicator (1 : G → ℝ≥0∞)
  have hsum_le (g : G) :
      QuotientHaar.quotientSubgroupSum (⊥ : Subgroup G) H φ₁ g ≤ 1 := by
    let fn : H → ℝ≥0∞ := fun h ↦ φ₁ ((h : G) * g)
    have hinv_s : IsLeftSubgroupInvariant ((⊥ : Subgroup G).subgroupOf H) fn := fun k hk m ↦ by
      have hk1 : k = 1 := Subtype.ext (Subgroup.mem_bot.mp (Subgroup.mem_subgroupOf.mp hk))
      change fn (k * m) = fn m
      rw [hk1, one_mul]
    change (∑' q, leftCosetEval ((⊥ : Subgroup G).subgroupOf H) fn q) ≤ 1
    by_cases hex : ∃ q, leftCosetEval ((⊥ : Subgroup G).subgroupOf H) fn q ≠ 0
    · obtain ⟨q₀, hq₀⟩ := hex
      obtain ⟨h₀, rfl⟩ := Quotient.exists_rep q₀
      have hq₀_eval := (leftCosetEval_mk hinv_s h₀).symm.trans_ne hq₀
      have hh₀U : (h₀ : G) * g ∈ U₁ := (Set.indicator_apply_ne_zero.mp hq₀_eval).1
      rw [tsum_eq_single (Quotient.mk (QuotientGroup.rightRel _) h₀)]
      · exact (leftCosetEval_mk hinv_s h₀).trans_le (Set.indicator_le_self _ _ _)
      · intro q
        refine Quotient.inductionOn q fun h hq ↦ ?_
        rw [leftCosetEval_mk hinv_s h]
        refine Set.indicator_of_notMem (fun hhU ↦ hq ?_) _
        have hmemV : ((h * h₀⁻¹ : H) : G) ∈ V₀ :=
          (show ((h * h₀⁻¹ : H) : G) = ((h : G) * g) * ((h₀ : G) * g)⁻¹ by
            rw [Subgroup.coe_mul, Subgroup.coe_inv]
            group) ▸ Set.mem_preimage.mp
              (@hW_sub ((h : G) * g, (h₀ : G) * g) ⟨hhU.1, hh₀U.2⟩)
        have hh1 : h * h₀⁻¹ ∈ ({1} : Set H) := by
          rw [← hV₀_eq]
          exact hmemV
        exact congrArg (Quotient.mk _) (mul_inv_eq_one.mp (Set.mem_singleton_iff.mp hh1))
    · simp only [not_exists, not_not] at hex
      rw [funext hex, tsum_zero]
      exact zero_le_one
  have hν_U₁_lt : ν U₁ < (⊤ : ℝ≥0∞) := by
    rw [← lintegral_indicator_one hU₁_open.measurableSet,
      ← hunfold_le φ₁ (measurable_const.indicator hU₁_open.measurableSet)]
    refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun z ↦ Quotient.inductionOn z fun g ↦
      (leftCosetEval_mk (QuotientHaar.isLeftSubgroupInvariant_quotientSubgroupSum
        (isLeftSubgroupInvariant_bot _)) g).trans_le (hsum_le g)).trans_lt ?_
    rw [lintegral_const, one_mul]
    exact measure_lt_top μ Set.univ
  obtain ⟨K₀⟩ := PositiveCompacts.nonempty' (α := G)
  have hν_eq : ν = (ν.inv K₀) • (Measure.haarMeasure K₀).inv := (Measure.inv_inv ν).symm.trans
    ((congrArg Measure.inv (Measure.haarMeasure_unique ν.inv K₀)).trans
      (Measure.map_smul (ν.inv K₀) continuous_inv.measurable.aemeasurable))
  have hη_open : (Measure.haarMeasure K₀).inv.IsOpenPosMeasure :=
    continuous_inv.isOpenPosMeasure_map inv_surjective
  have hη_ne : (Measure.haarMeasure K₀).inv U₁ ≠ 0 :=
    (hU₁_open.measure_pos _ ⟨1, h1W₁, h1W₂⟩).ne'
  have hc_top : ν.inv K₀ ≠ (⊤ : ℝ≥0∞) := fun htop ↦ lt_irrefl (⊤ : ℝ≥0∞) (by
    rw [hν_eq, smul_apply, smul_eq_mul, htop, ENNReal.top_mul hη_ne] at hν_U₁_lt
    exact hν_U₁_lt)
  have hν_inv_haar : ν.inv.IsHaarMeasure :=
    { toIsMulLeftInvariant := inferInstance
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.haarMeasure_unique ν.inv K₀, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_top) hK.measure_lt_top⟩
      toIsOpenPosMeasure := continuous_inv.isOpenPosMeasure_map inv_surjective }
  refine ⟨ν, hν_right, hν_inv_haar, hunfold_le, fun f hf ↦ ?_⟩
  have hfeq : f ∘ e_bot.symm = leftCosetEval (⊥ : Subgroup G) f :=
    funext fun z ↦
      Quotient.inductionOn z fun g ↦ (leftCosetEval_mk (isLeftSubgroupInvariant_bot f) g).symm
  have hf₀ : Integrable (leftCosetEval (⊥ : Subgroup G) f) μ₀ :=
    hfeq ▸ (hmp.integrable_comp_emb e_bot.symm.toMeasurableEquiv.measurableEmbedding).mpr hf
  rw [QuotientHaar.integral_quotientSubgroupSum_complex bot_le μ (isLeftSubgroupInvariant_bot f)
    hf₀, ← hmp.integral_comp e_bot.symm.toMeasurableEquiv.measurableEmbedding f]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (congrFun hfeq z).symm)
end AdelicGLSplittingAndHaar

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SiegelDecay

end PaperLib
