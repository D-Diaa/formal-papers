/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
public import PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Algebra.Homology.TotalComplex.Homotopy

import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.Data.Fin.Basic

/-!
# Arithmetic `GL_N(𝓞 F)` Action, Chain-Orbit Bounds, and Voronoï Star Nerve Acyclicity

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the equivariant and homological nerve properties of the Voronoï face poset `VoronoiFace F N`:

1. **Greatest Voronoï Faces and Arithmetic `GL_N(𝓞 F)` Action**: greatest-face star closure
   `exists_top_face`, dual-primal Hermitian congruence, full-rank lattice frames `face_has_frame`,
   level-`3` freeness `free_cong_face`, Carathéodory face bases `exists_face_basis`, and strict
   chain orbit bounds `face_orbit_bound`.
2. **Čech–Singular Nerve Bicomplex (`poset_quasi_iso`)**: small-simplex incidence bicomplex proving
   quasi-isomorphism of the augmented Voronoï face poset chain complex `posetAug F N` over `ℤ`.
-/

public noncomputable section

open PaperLib.AlgebraicKTheory.SimplicialPoset CategoryTheory Finset Function Limits Matrix Module
open NumberField Set Submodule TopologicalSpace
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open scoped BigOperators ComplexOrder Matrix NumberField Pointwise RealInnerProductSpace Simplicial
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve

/-! ### 1. Greatest Voronoï Star Faces and Arithmetic `GL_N(𝓞 F)` Action -/

/-- Greatest Voronoï face containing all faces whose dual stars cover a nonempty subset `K`
(`\label{thm:vt-vsn-top}`). -/
theorem exists_top_face (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (Sz : VoronoiFace F N)
    {K : Set ↥(archCone F N)} (hKne : K.Nonempty) (hK_sub : K ⊆ voronoiStar F Sz) :
    ∃ Smax : VoronoiFace F N, K ⊆ voronoiStar F Smax ∧
      ∀ S : VoronoiFace F N, K ⊆ voronoiStar F S → S ≤ Smax := by
  classical
  obtain ⟨xz, hxzK⟩ := hKne
  let Ifin : Finset (Fin N → 𝓞 F) :=
    (faceFinset F hN xz.2).filter fun v ↦ ∀ x : ↥K, v ∈ faceSet F x.1.1
  have hSz_sub : Sz.vecs ⊆ Ifin := fun v hv ↦ Finset.mem_filter.mpr
    ⟨((mem_star_sub F hN Sz xz).mp (hK_sub hxzK)) hv, fun x ↦ (hK_sub x.2) v hv⟩
  obtain ⟨_, yz, hyz_arg, hyz_eq⟩ := exists_argmin_eq F hN xz.2
  let D : Finset (Fin N → 𝓞 F) := faceFinset F hN xz.2 \ Ifin
  have hex_y : ∀ v : ↥D, ∃ y, (y ∈ archCone F N ∧ archMin F (fromHerm y) = 1) ∧
      (Ifin : Set (Fin N → 𝓞 F)) ⊆ archMinVecs F (fromHerm y) ∧
        inner ℝ (rankOneHerm F v.1) y ≠ 1 := fun v ↦ by
    have hv_xz := (Finset.mem_sdiff.mp v.2).1
    have hnot_all : ¬ ∀ x : ↥K, v.1 ∈ faceSet F x.1.1 :=
      fun hall ↦ (Finset.mem_sdiff.mp v.2).2 (Finset.mem_filter.mpr ⟨hv_xz, hall⟩)
    push Not at hnot_all
    obtain ⟨xk, hxk_not⟩ := hnot_all
    obtain ⟨_, yk, hyk_arg, hyk_eq⟩ := exists_argmin_eq F hN xk.1.2
    have hyk_bdry := (argmin_nonempty_bdry F hN xk.1.2).2.1 yk hyk_arg
    refine ⟨yk, hyk_bdry, fun u hu ↦ hyk_eq ▸ (Finset.mem_filter.mp hu).2 xk, fun heq_one ↦ ?_⟩
    apply hxk_not
    rw [← hyk_eq, mem_archMinVecs_iff, hyk_bdry.2, ← inner_rankOne]
    exact ⟨((mem_faceFinset F hN xz.2 v.1).mp hv_xz).1, heq_one⟩
  choose yOf hyOf_bdry hyOf_I hyOf_ne using hex_y
  let Pset : Set ↥(hermSubspace F N) :=
    {y | y ∈ ryshkovSet F N ∧ ∀ u ∈ Ifin, inner ℝ (rankOneHerm F u) y = 1}
  have hP_mid : ∀ a ∈ Pset, ∀ b ∈ Pset, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ Pset :=
    fun a ha b hb ↦ ⟨(ryshkov_midpoint F hN ha.1 hb.1).1, fun u hu ↦
      ((ryshkov_midpoint F hN ha.1 hb.1).2 u
        (((mem_faceFinset F hN xz.2 u).mp (Finset.mem_filter.mp hu).1).1)).mpr
        ⟨ha.2 u hu, hb.2 u hu⟩⟩
  have hyz_P : yz ∈ Pset := ⟨hyz_arg.1, fun u hu ↦
    ((mem_faceSet F xz.1 u).mp ((mem_faceFinset F hN xz.2 u).mp
      (Finset.mem_filter.mp hu).1)).2 yz hyz_arg⟩
  have hyOf_P : ∀ d : ↥D, yOf d ∈ Pset := fun d ↦ ⟨⟨(hyOf_bdry d).1, (hyOf_bdry d).2.ge⟩,
    fun u hu ↦ by
      have hum := (mem_archMinVecs_iff F (fromHerm (yOf d)) u).mp (hyOf_I d hu)
      rw [inner_rankOne, hum.2, (hyOf_bdry d).2]⟩
  obtain ⟨yK, hyK_P, hyK_iff⟩ := ryshkov_fold_mid F hN (P := Pset) (fun _ hy ↦ hy.1)
    hP_mid Finset.univ ⟨none, Finset.mem_univ none⟩ (Option.elim' yz yOf)
    (fun o _ ↦ Option.casesOn o hyz_P hyOf_P)
  obtain ⟨qz, hqz, hSz_eq⟩ := face_vecs_eq F hN Sz
  let qstar : ↥(hermSubspace F N) := qz + ∑ u ∈ Ifin, rankOneHerm F u
  have hyK_in_qz : yK ∈ ryshkovArgmin F qz :=
    cone_mem_argmin F (cone_of_face F hN hqz) hyK_P.1 fun u hu ↦
      ⟨((mem_faceFinset F hN hqz u).mp hu).1, hyK_P.2 u (hSz_sub ((hSz_eq hqz).symm ▸ hu))⟩
  have hyK_in_qstar : yK ∈ ryshkovArgmin F qstar := ⟨hyK_P.1, fun z hz ↦ by
    dsimp only [qstar]
    rw [inner_add_left, inner_add_left, sum_inner, sum_inner]
    refine add_le_add (hyK_in_qz.2 z hz) (Finset.sum_le_sum fun u hu ↦ ?_)
    rw [hyK_P.2 u hu, inner_rankOne]
    exact hz.2.trans (archMin_le_archTraceEval F hz.1
      ((mem_faceFinset F hN xz.2 u).mp (Finset.mem_filter.mp hu).1).1)⟩
  have hface_qstar : faceSet F qstar = (Ifin : Set (Fin N → 𝓞 F)) := Set.ext fun v ↦ by
    rw [mem_faceSet]
    refine ⟨fun ⟨hv_ne, hv_all⟩ ↦ ?_, fun hvI ↦ ?_⟩
    · have hall := (hyK_iff v hv_ne).mp (hv_all yK hyK_in_qstar)
      have hyz_bdry := (argmin_nonempty_bdry F hN xz.2).2.1 yz hyz_arg
      have hv_xz : v ∈ faceFinset F hN xz.2 := by
        rw [mem_faceFinset, ← hyz_eq, mem_archMinVecs_iff, hyz_bdry.2, ← inner_rankOne]
        exact ⟨hv_ne, hall none (Finset.mem_univ _)⟩
      by_contra hv_notI
      exact hyOf_ne ⟨v, Finset.mem_sdiff.mpr ⟨hv_xz, hv_notI⟩⟩ (hall (some _) (Finset.mem_univ _))
    · have hv_ne : v ≠ 0 := ((mem_faceFinset F hN xz.2 v).mp (Finset.mem_filter.mp hvI).1).1
      refine ⟨hv_ne, fun y hy ↦ ?_⟩
      have hge_v : 1 ≤ inner ℝ (rankOneHerm F v) y :=
        inner_rankOne F v y ▸ hy.1.2.trans (archMin_le_archTraceEval F hy.1.1 hv_ne)
      by_contra hne_one
      have hle_qstar := hy.2 yK hyK_P.1
      dsimp only [qstar] at hle_qstar
      rw [inner_add_left, inner_add_left, sum_inner, sum_inner] at hle_qstar
      have hsum_lt : ∑ u ∈ Ifin, inner ℝ (rankOneHerm F u) yK <
          ∑ u ∈ Ifin, inner ℝ (rankOneHerm F u) y := by
        refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨v, hvI, by
          rw [hyK_P.2 v hvI]
          exact lt_of_le_of_ne hge_v (Ne.symm hne_one)⟩
        rw [hyK_P.2 u hu, inner_rankOne]
        exact hy.1.2.trans (archMin_le_archTraceEval F hy.1.1
          ((mem_faceFinset F hN xz.2 u).mp (Finset.mem_filter.mp hu).1).1)
      linarith [hyK_in_qz.2 y hy.1]
  exact ⟨⟨Ifin, qstar, cone_add_sum F hqz Ifin, hface_qstar.symm⟩,
    fun x hxK v hvI ↦ (Finset.mem_filter.mp hvI).2 ⟨x, hxK⟩,
    fun S hS v hvS ↦ Finset.mem_filter.mpr
      ⟨((mem_star_sub F hN S xz).mp (hS hxzK)) hvS, fun x ↦ hS x.2 v hvS⟩⟩

/-- Image of a finite set of lattice vectors under `g : GL (Fin N) (𝓞 F)`
(`\label{def:vt-vsn-action}`). -/
@[expose]
def vecImg (F : Type) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (A : Finset (Fin N → 𝓞 F)) : Finset (Fin N → 𝓞 F) :=
  @Finset.image _ _ (Classical.decEq (Fin N → 𝓞 F)) (fun v ↦ g.val *ᵥ v) A

/-- Membership characterization for `vecImg F g A` (`\label{def:vt-vsn-action}`). -/
theorem mem_vecImg (F : Type) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (A : Finset (Fin N → 𝓞 F)) (w : Fin N → 𝓞 F) :
    w ∈ vecImg F g A ↔ ∃ v ∈ A, g.val *ᵥ v = w :=
  @Finset.mem_image _ _ (Classical.decEq (Fin N → 𝓞 F)) _ _ _

private theorem exists_congHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (hconj : ∀ σ : F →+* ℂ, A (ComplexEmbedding.conjugate σ) = (A σ).map star)
    (q : ↥(hermSubspace F N)) :
    ∃ q' : ↥(hermSubspace F N), fromHerm q' = fun σ ↦ A σ * fromHerm q σ * (A σ)ᴴ := by
  refine exists_herm_family F (fun σ ↦ A σ * fromHerm q σ * (A σ)ᴴ) (fun σ ↦ ?_) (fun σ ↦ ?_)
  · have hq1 : (fromHerm q σ)ᴴ = fromHerm q σ := (q.2.1 σ).eq
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hq1, Matrix.mul_assoc]
  · have hq2 : fromHerm q (ComplexEmbedding.conjugate σ) = (fromHerm q σ).map star := q.2.2 σ
    have hAh : (A (ComplexEmbedding.conjugate σ))ᴴ = (A σ)ᴴ.map star := by
      rw [hconj σ]; ext i j; simp
    change A (ComplexEmbedding.conjugate σ) * fromHerm q (ComplexEmbedding.conjugate σ) *
      (A (ComplexEmbedding.conjugate σ))ᴴ = (A σ * fromHerm q σ * (A σ)ᴴ).map star
    rw [hAh, hconj σ, hq2]; ext i j; simp [Matrix.mul_apply]

private theorem gl_map_conj (F : Type) [Field F] {N : ℕ} (g : GL (Fin N) (𝓞 F)) (σ : F →+* ℂ) :
    g.val.map ((ComplexEmbedding.conjugate σ).comp (algebraMap (𝓞 F) F)) =
      (g.val.map (σ.comp (algebraMap (𝓞 F) F))).map star :=
  Matrix.ext fun _ _ ↦ by simp [ComplexEmbedding.conjugate_coe_eq]

private def dualHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) : ↥(hermSubspace F N) :=
  (exists_congHerm F (fun σ ↦ g.val.map (σ.comp (algebraMap (𝓞 F) F))) (gl_map_conj F g) q).choose

private theorem dualHerm_eval (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) :
    fromHerm (dualHerm F g q) = fun σ ↦ (g.val.map (σ.comp (algebraMap (𝓞 F) F))) *
      fromHerm q σ * (g.val.map (σ.comp (algebraMap (𝓞 F) F)))ᴴ :=
  (exists_congHerm F (fun σ ↦ g.val.map (σ.comp (algebraMap (𝓞 F) F)))
    (gl_map_conj F g) q).choose_spec

private theorem map_mul_inv (F : Type) [Field F] {N : ℕ} (g : GL (Fin N) (𝓞 F)) (σ : F →+* ℂ) :
    let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    (g.val.map φ) * (g⁻¹.val.map φ) = 1 ∧ (g⁻¹.val.map φ) * (g.val.map φ) = 1 := by
  intro φ
  have h1 := (φ.mapMatrix).map_mul g.val g⁻¹.val
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at h1
  have h2 := (φ.mapMatrix).map_mul g⁻¹.val g.val
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one] at h2
  exact ⟨h1.symm, h2.symm⟩

private theorem dualHerm_cone (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) :
    dualHerm F g q ∈ archCone F N := by
  refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ((dualHerm F g q).2.1 σ) fun x hx ↦ ?_,
    (dualHerm F g q).2.2⟩
  let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  let G := g.val.map φ
  have hinv : (g⁻¹.val.map φ)ᴴ * Gᴴ = 1 := by
    rw [← conjTranspose_mul, (map_mul_inv F g σ).1, conjTranspose_one]
  have hxG : Gᴴ *ᵥ x ≠ 0 := fun hz ↦ hx (by
    have h0 := congrArg ((g⁻¹.val.map φ)ᴴ *ᵥ ·) hz
    rwa [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] at h0)
  have heq : star x ⬝ᵥ (fromHerm (dualHerm F g q) σ *ᵥ x) =
      star (Gᴴ *ᵥ x) ⬝ᵥ (fromHerm q σ *ᵥ (Gᴴ *ᵥ x)) := by
    rw [dualHerm_eval]; dsimp only [G, φ]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_mulVec, conjTranspose_conjTranspose]
  change (0 : ℂ) < star x ⬝ᵥ (fromHerm (dualHerm F g q) σ *ᵥ x)
  rw [heq]; exact (hq.1 σ).dotProduct_mulVec_pos hxG

private theorem exists_primal (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) :
    ∃ y' : ↥(hermSubspace F N), fromHerm y' = archCongruence F g (fromHerm y) := by
  obtain ⟨y', hy'⟩ := exists_congHerm F (fun σ ↦ (g.val.map (σ.comp (algebraMap (𝓞 F) F)))ᴴ)
    (fun σ ↦ Matrix.ext fun _ _ ↦ by simp [conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq])
    y
  exact ⟨y', hy'.trans (funext fun σ ↦ by
    change _ * fromHerm y σ * ((g.val.map _)ᴴ)ᴴ = _ * fromHerm y σ * _
    rw [conjTranspose_conjTranspose])⟩

private def primalHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) : ↥(hermSubspace F N) :=
  (exists_primal F g y).choose

private theorem fromHerm_primal (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) :
    fromHerm (primalHerm F g y) = archCongruence F g (fromHerm y) :=
  (exists_primal F g y).choose_spec

private theorem primal_inv (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (y : ↥(hermSubspace F N)) :
    primalHerm F g⁻¹ (primalHerm F g y) = y :=
  fromHerm_inj <| by
    rw [fromHerm_primal, fromHerm_primal, ← archCongruence_mul, mul_inv_cancel, archCongruence_one]

private theorem primal_ryshkov (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (g : GL (Fin N) (𝓞 F)) {y : ↥(hermSubspace F N)} (hy : y ∈ ryshkovSet F N) :
    primalHerm F g y ∈ ryshkovSet F N := by
  have hcone : primalHerm F g y ∈ archCone F N := by
    change IsArchMetric F N (fromHerm (primalHerm F g y))
    rw [fromHerm_primal]; exact isArchMetric_archCongruence F g hy.1
  obtain ⟨_, ⟨vz, hvz⟩, _⟩ := archMin_pos_and_finite F hN hcone
  refine ⟨hcone, ?_⟩
  rw [← hvz.2, fromHerm_primal, archTraceEval_archCongruence]
  exact hy.2.trans (archMin_le_archTraceEval F hy.1 fun hz ↦ hvz.1 (by
    have h0 := congrArg (g⁻¹.val *ᵥ ·) hz
    rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h0))

private theorem inner_dual_primal (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q y : ↥(hermSubspace F N)) :
    inner ℝ (dualHerm F g q) (primalHerm F g⁻¹ y) = inner ℝ q y := by
  rw [inner_eq_trace, inner_eq_trace]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [dualHerm_eval, fromHerm_primal]
  let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  let G := g.val.map φ; let Gi := g⁻¹.val.map φ
  have hGiG : Gi * G = 1 := (map_mul_inv F g σ).2
  have hGGiH : Gᴴ * Giᴴ = 1 := by rw [← conjTranspose_mul, hGiG, conjTranspose_one]
  change (((G * fromHerm q σ * Gᴴ) * (Giᴴ * fromHerm y σ * Gi)).trace).re = _
  have hprod : (G * fromHerm q σ * Gᴴ) * (Giᴴ * fromHerm y σ * Gi) =
      (G * (fromHerm q σ * fromHerm y σ)) * Gi := by
    calc (G * fromHerm q σ * Gᴴ) * (Giᴴ * fromHerm y σ * Gi)
        = G * fromHerm q σ * (Gᴴ * Giᴴ) * fromHerm y σ * Gi := by simp only [Matrix.mul_assoc]
      _ = (G * (fromHerm q σ * fromHerm y σ)) * Gi := by
          rw [hGGiH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGiG, Matrix.one_mul]

private theorem dual_rank_eq (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (v : Fin N → 𝓞 F) :
    dualHerm F g (rankOneHerm F v) = rankOneHerm F (g.val *ᵥ v) :=
  ext_inner_right ℝ fun y ↦ by
    conv_lhs => rw [← primal_inv F g y]
    rw [inner_dual_primal, inner_rankOne, fromHerm_primal, archTraceEval_archCongruence,
      ← inner_rankOne]

private theorem faceSet_dual (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (q : ↥(hermSubspace F N)) :
    faceSet F (dualHerm F g q) = (fun v ↦ g.val *ᵥ v) '' faceSet F q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext w; simp [mem_faceSet, Subsingleton.elim w 0]
  · have hdual_inv : ∀ (h : GL (Fin N) (𝓞 F)) (p : ↥(hermSubspace F N)),
        dualHerm F h⁻¹ (dualHerm F h p) = p := fun h p ↦ ext_inner_right ℝ fun y ↦ by
      conv_lhs => rw [← primal_inv F h⁻¹ y]
      rw [inner_dual_primal F h⁻¹ (dualHerm F h p) (primalHerm F h⁻¹ y), inner_dual_primal F h p y]
    have hsub : ∀ (h : GL (Fin N) (𝓞 F)) (p : ↥(hermSubspace F N)),
        (fun v ↦ h.val *ᵥ v) '' faceSet F p ⊆ faceSet F (dualHerm F h p) := by
      rintro h p _ ⟨v, hv, rfl⟩
      have hvm := (mem_faceSet F p v).mp hv
      have hgv_ne : h.val *ᵥ v ≠ 0 := fun hz ↦ hvm.1 (by
        have h0 := congrArg (h⁻¹.val *ᵥ ·) hz
        rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h0)
      refine (mem_faceSet F _ _).mpr ⟨hgv_ne, fun y hy ↦ ?_⟩
      have hy_back : primalHerm F h y ∈ ryshkovArgmin F p :=
        ⟨primal_ryshkov F hN h hy.1, fun z hz ↦ by
          have hle := hy.2 (primalHerm F h⁻¹ z) (primal_ryshkov F hN h⁻¹ hz)
          rw [inner_dual_primal] at hle
          rwa [← inner_dual_primal F h p (primalHerm F h y), primal_inv]⟩
      have hv_one := hvm.2 (primalHerm F h y) hy_back
      rwa [← dual_rank_eq, ← primal_inv F h y, inner_dual_primal]
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (hsub g q)
    have himg := hsub g⁻¹ (dualHerm F g q) ⟨w, hw, rfl⟩
    rw [hdual_inv g q] at himg
    exact ⟨g⁻¹.val *ᵥ w, himg, by simp [mulVec_mulVec]⟩

/-- Arithmetic `GL_N(𝓞 F)` action on `VoronoiFace F N` by vector multiplication and dual
Hermitian congruence (`\label{def:vt-vsn-action}`). -/
instance instFaceAction (F : Type) [Field F] [NumberField F] (N : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (VoronoiFace F N) where
  smul g S :=
    { vecs := vecImg F g S.vecs
      witness := by
        obtain ⟨q, hq, hset⟩ := S.witness
        refine ⟨dualHerm F g q, dualHerm_cone F g hq, ?_⟩
        rw [faceSet_dual F g q, ← hset]; ext w; simp [mem_vecImg] }
  one_smul S := VoronoiFace.ext (Finset.ext fun w ↦ by
    change w ∈ vecImg F 1 S.vecs ↔ w ∈ S.vecs; simp [mem_vecImg])
  mul_smul g₁ g₂ S := VoronoiFace.ext (Finset.ext fun w ↦ by
    change w ∈ vecImg F (g₁ * g₂) S.vecs ↔ w ∈ vecImg F g₁ (vecImg F g₂ S.vecs)
    simp only [mem_vecImg]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨g₂.val *ᵥ v, ⟨v, hv, rfl⟩, h ▸ mulVec_mulVec v g₁.val g₂.val⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, h ▸ (mulVec_mulVec v g₁.val g₂.val).symm⟩⟩)

/-- Strict monotonicity of the `GL_N(𝓞 F)` action on `VoronoiFace F N`
(`\label{def:vt-vsn-action}`). -/
theorem smul_strictMono (F : Type) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) : StrictMono (fun S : VoronoiFace F N ↦ g • S) := by
  intro S₁ S₂ hlt
  have hlt' : S₁.vecs ⊂ S₂.vecs := hlt
  change vecImg F g S₁.vecs ⊂ vecImg F g S₂.vecs
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (mem_vecImg F g S₁.vecs w).mp hw
    exact (mem_vecImg F g S₂.vecs _).mpr ⟨v, hlt'.subset hv, rfl⟩
  · obtain ⟨v, hv₂, hv₁⟩ := Finset.exists_of_ssubset hlt'
    obtain ⟨u, hu₁, huv⟩ := (mem_vecImg F g S₁.vecs _).mp
      (heq ▸ (mem_vecImg F g S₂.vecs _).mpr ⟨v, hv₂, rfl⟩)
    exact hv₁ ((by simpa [mulVec_mulVec] using congrArg (g⁻¹.val *ᵥ ·) huv : u = v) ▸ hu₁)

/-- Induced `GL_N(𝓞 F)` action on strict chains `StrictChain (VoronoiFace F N) k`
(`\label{def:vt-vsn-action}`). -/
instance instChainAction (F : Type) [Field F] [NumberField F]
    (N k : ℕ) : MulAction (GL (Fin N) (𝓞 F)) (StrictChain (VoronoiFace F N) k) where
  smul g σ := ⟨fun a ↦ g • σ a, (smul_strictMono F g).comp σ.strictMono'⟩
  one_smul σ := StrictChain.ext (funext fun a ↦ one_smul _ (σ a))
  mul_smul g₁ g₂ σ := StrictChain.ext (funext fun a ↦ mul_smul g₁ g₂ (σ a))

/-- Existence of a full-rank `𝓞 F`-frame among the minimal vectors of any `VoronoiFace F N`
(`\label{thm:vt-vsn-orbit}`). -/
theorem face_has_frame (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F N) :
    ∃ M : Matrix (Fin N) (Fin N) (𝓞 F), (∀ j : Fin N, M.col j ∈ S.vecs) ∧ M.det ≠ 0 := by
  classical
  obtain ⟨q, hq, hS_eq⟩ := face_vecs_eq F hN S
  obtain ⟨c, _, hq_sum⟩ := cone_of_face F hN hq
  let toF : (Fin N → 𝓞 F) → (Fin N → F) := fun v i ↦ algebraMap (𝓞 F) F (v i)
  let VF : Set (Fin N → F) := toF '' (S.vecs : Set (Fin N → 𝓞 F))
  obtain ⟨Bset, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent F VF
  have _ : Fintype ↥Bset := Set.Finite.fintype ((S.vecs.finite_toSet.image toF).subset hB_sub)
  have hcard : Fintype.card ↥Bset = N := by
    refine le_antisymm (by simpa [Module.finrank_fin_fun] using hB_li.fintype_card_le_finrank) ?_
    by_contra hlt_N
    let K : Matrix ↥Bset (Fin N) F := Matrix.of fun b i ↦ b.1 i
    have hker_ne : LinearMap.ker K.mulVecLin ≠ ⊥ := fun hbot ↦ hlt_N (by
      simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using
        LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
    obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hvan_W : Submodule.span F VF ≤ LinearMap.ker
        ({ toFun := fun u : Fin N → F ↦ ∑ i : Fin N, u i * a i
           map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] } : (Fin N → F) →ₗ[F] F) := by
      rw [← hB_span, Submodule.span_le]
      exact fun u hu ↦ by simpa [K, mulVec, dotProduct] using congrFun ha_ker ⟨u, hu⟩
    obtain ⟨σz⟩ := (inferInstance : Nonempty (F →+* ℂ))
    let x : Fin N → ℂ := fun i ↦ star (σz (a i))
    have hx_ne : x ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha_ne
      exact fun hx0 ↦ hi (RingHom.injective σz
        ((star_eq_zero.mp (congrFun hx0 i)).trans (map_zero σz).symm))
    have hv_orth : ∀ v ∈ S.vecs, fromHerm (rankOneHerm F v) σz *ᵥ x = 0 := fun v hv ↦ by
      have hF : ∑ j : Fin N, toF v j * a j = 0 := hvan_W (Submodule.subset_span ⟨v, hv, rfl⟩)
      have hsum0 : ∑ j : Fin N, star (σz (toF v j)) * x j = 0 := by
        simpa [x, star_sum, star_mul'] using congrArg (star ∘ σz) hF
      ext i
      simpa [toF, mulVec, dotProduct, rankOne_eval, mul_assoc, ← Finset.mul_sum] using
        congrArg (σz (toF v i) * ·) hsum0
    have hq_quad0 : star x ⬝ᵥ (fromHerm q σz *ᵥ x) = 0 := by
      rw [hq_sum, fromHerm_sum, Finset.sum_apply, sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨v, hv_face, rfl⟩ := Finset.mem_image.mp hr
      have hsc : c (rankOneHerm F v) • fromHerm (rankOneHerm F v) σz =
          (c (rankOneHerm F v) : ℂ) • fromHerm (rankOneHerm F v) σz :=
        Matrix.ext fun _ _ ↦ Complex.real_smul
      change star x ⬝ᵥ ((c (rankOneHerm F v) • fromHerm (rankOneHerm F v) σz) *ᵥ x) = 0
      rw [hsc, smul_mulVec, dotProduct_smul, hv_orth v ((hS_eq hq).symm ▸ hv_face),
        dotProduct_zero, smul_zero]
    exact lt_irrefl (0 : ℂ) (hq_quad0 ▸ (hq.1 σz).dotProduct_mulVec_pos hx_ne)
  let eqvN : Fin N ≃ ↥Bset := (Fintype.equivFinOfCardEq hcard).symm
  choose colOf hcol_mem hcol_eq using fun j : Fin N ↦ hB_sub (eqvN j).2
  let M : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of fun i j ↦ colOf j i
  refine ⟨M, fun j ↦ (show M.col j = colOf j from rfl).symm ▸ hcol_mem j, fun hdet0 ↦ ?_⟩
  let MF : Matrix (Fin N) (Fin N) F := M.map (algebraMap (𝓞 F) F)
  have hMF_det0 : MF.det = 0 := by
    change ((algebraMap (𝓞 F) F).mapMatrix M).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hcol_MF : MF.col = Subtype.val ∘ eqvN := funext fun j ↦ funext fun i ↦ congrFun (hcol_eq j) i
  have hli_cols : LinearIndependent F MF.col := hcol_MF ▸ hB_li.comp eqvN eqvN.injective
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMF_det0
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_cols v
    (funext fun i ↦ by simpa [mulVec, dotProduct, mul_comm] using congrFun hv0 i)))

/-- Triviality of level-`3` congruence stabilizers on `VoronoiFace F N`
(`\label{thm:vt-vsn-orbit}`). -/
theorem free_cong_face (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F N) :
    MulAction.stabilizer (congThreeKer F N) S = ⊥ := by
  classical
  obtain ⟨M, hcols, hdet⟩ := face_has_frame F hN S
  have hadj_id := Matrix.mul_adjugate M
  let actCols : MulAction.stabilizer (congThreeKer F N) S → (Fin N → ↥S.vecs) :=
    fun γ j ↦ ⟨γ.1.1.val *ᵥ M.col j, by
      have heq : (γ.1.1 • S).vecs = S.vecs := congrArg VoronoiFace.vecs γ.2
      exact heq ▸ (mem_vecImg F γ.1.1 S.vecs _).mpr ⟨M.col j, hcols j, rfl⟩⟩
  have _ : Finite (MulAction.stabilizer (congThreeKer F N) S) :=
    Finite.of_injective actCols fun γ₁ γ₂ hact ↦ Subtype.ext (Subtype.ext (Units.ext (by
      have hdiff_M : (γ₁.1.1.val - γ₂.1.1.val) * M = 0 := Matrix.ext fun i j ↦ by
        have hij := congrFun (congrArg Subtype.val (congrFun hact j)) i
        simp only [actCols, mulVec, dotProduct] at hij
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hij
      have hadj := congrArg (· * M.adjugate) hdiff_M
      rw [Matrix.mul_assoc, hadj_id, Matrix.mul_smul, Matrix.mul_one, zero_mul] at hadj
      exact Matrix.ext fun i j ↦ sub_eq_zero.mp ((by
        simpa only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
          mul_eq_zero] using congrArg (fun X ↦ X i j) hadj :
          M.det = 0 ∨ _).resolve_left hdet))))
  rw [eq_bot_iff]
  intro γ hγ
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨γ, hγ⟩ : MulAction.stabilizer (congThreeKer F N) S))
  exact Subtype.ext (eq_one_of_mem_congruenceKer_oddPrime F Nat.prime_three (by norm_num)
    γ.2 hm (congrArg (fun x : MulAction.stabilizer (congThreeKer F N) S ↦ x.1.1) hpow))

/-- Carathéodory minimal-vector generating subset of size `≤ [F : ℚ] * N ^ 2` inside any
`VoronoiFace F N` (`\label{thm:vt-vsn-orbit}`). -/
theorem exists_face_basis (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F N) :
    ∃ Bz ⊆ S.vecs, Bz.card ≤ Module.finrank ℚ F * N ^ 2 ∧
      ∀ T : VoronoiFace F N, Bz ⊆ T.vecs → S ≤ T := by
  classical
  obtain ⟨qS, hqS, hS_eq⟩ := face_vecs_eq F hN S
  obtain ⟨B, hB_sub, hB_li, c, hc_pos, hqS_sum⟩ := cone_linIndep _ (cone_of_face F hN hqS)
  have hex_pre : ∀ b : ↥B, ∃ u ∈ S.vecs, rankOneHerm F u = b.1 := fun b ↦ by
    obtain ⟨u, hu_face, heq⟩ := Finset.mem_image.mp (hB_sub b.2)
    exact ⟨u, (hS_eq hqS).symm ▸ hu_face, heq⟩
  choose uOf hu_mem hu_eq using hex_pre
  let Bz : Finset (Fin N → 𝓞 F) := Finset.univ.image uOf
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  have hBz_card : Bz.card ≤ Module.finrank ℚ F * N ^ 2 := by
    have hli_le := hB_li.fintype_card_le_finrank
    rw [Fintype.card_coe] at hli_le
    exact (Finset.card_image_le.trans_eq (Fintype.card_coe B)).trans
      (hli_le.trans (finrank_herm_le F N))
  have hqS_cone : qS ∈ finCone (Bz.image (rankOneHerm F)) :=
    finCone_mono (fun x hx ↦ Finset.mem_image.mpr
      ⟨uOf ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x, hx⟩ : ↥B)), hu_eq ⟨x, hx⟩⟩)
      ⟨c, fun b hb ↦ (hc_pos b hb).le, hqS_sum⟩
  refine ⟨Bz, fun u hu ↦ ?_, hBz_card, fun T hBz_T ↦ ?_⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu
    exact hu_mem b
  · obtain ⟨qT, hqT, hT_eq⟩ := face_vecs_eq F hN T
    change S.vecs ⊆ T.vecs
    rw [hS_eq hqS, hT_eq hqT, face_sub_iff F hN hqS hqT]
    exact finCone_mono (Finset.image_subset_image (hT_eq hqT ▸ hBz_T)) hqS_cone

/-- Explicit discriminant bound on `congThreeKer F N`-orbits of strict Voronoï face chains
(`\label{thm:vt-vsn-orbit}`). -/
theorem face_orbit_bound (F : Type) [Field F] [NumberField F] {N k : ℕ}
    (hN : 1 ≤ N)
    (hk_le : k ≤ 2 * (Module.finrank ℚ F * N ^ 2)) :
    Finite (MulAction.orbitRel.Quotient (congThreeKer F N) (StrictChain (VoronoiFace F N) k)) ∧
      Nat.card (MulAction.orbitRel.Quotient (congThreeKer F N)
          (StrictChain (VoronoiFace F N) k)) ≤
        (2 * (NumberField.discr F).natAbs) ^ (52 * (Module.finrank ℚ F * N) ^ 6) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  let m : ℕ := d * N
  let T : ℕ := 2 * (NumberField.discr F).natAbs
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN
  have hD : 1 ≤ (NumberField.discr F).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hT : 2 ≤ T := by omega
  let OrbZero := MulAction.orbitRel.Quotient (congThreeKer F N) (VoronoiFace F N)
  have hzero_bound : Finite OrbZero ∧ Nat.card OrbZero ≤ T ^ (48 * m ^ 6) := by
    have hcell_of : ∀ o : OrbZero, ∃ C : MinCell F N, C.verts ⊆ o.out.vecs ∧
        ∀ W : VoronoiFace F N, C.verts ⊆ W.vecs → o.out ≤ W := fun o ↦ by
      obtain ⟨Bz, hBz_sub, hBz_card, hBz_min⟩ := exists_face_basis F hN o.out
      obtain ⟨qS, hqS, hS_eq⟩ := face_vecs_eq F hN o.out
      obtain ⟨M, hM_cols, hM_det⟩ := face_has_frame F hN o.out
      obtain ⟨_, ys, hys_arg, hys_eq⟩ := exists_argmin_eq F hN hqS
      have hys_bdry := (argmin_nonempty_bdry F hN hqS).2.1 ys hys_arg
      let Cverts : Finset (Fin N → 𝓞 F) := Bz ∪ Finset.univ.image M.col
      have hC_sub : Cverts ⊆ o.out.vecs := Finset.union_subset hBz_sub
        (Finset.image_subset_iff.mpr fun j _ ↦ hM_cols j)
      have hC_card : Cverts.card ≤ N + d * N ^ 2 := by
        have hm_le : (Finset.univ.image M.col).card ≤ N :=
          Finset.card_image_le.trans_eq (Fintype.card_fin N)
        dsimp only [d] at hBz_card ⊢
        exact (Finset.card_union_le Bz _).trans (by omega)
      exact ⟨⟨Cverts, hC_card,
        ⟨M, fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          hM_det⟩,
        ⟨fromHerm ys, hys_bdry.1, fun v hv ↦ by
          rw [hys_eq, ← mem_faceFinset F hN hqS, ← hS_eq hqS]
          exact hC_sub hv⟩⟩,
        hC_sub, fun W hW ↦ hBz_min W (Finset.subset_union_left.trans hW)⟩
    choose cellOf hcell_sub hcell_min using hcell_of
    let toCong : OrbZero → CongSimplex F N 0 := fun o ↦
      Quotient.mk'' ⟨fun _ ↦ cellOf o, fun _ _ hab ↦ absurd hab (by omega)⟩
    have hinj_zero : Function.Injective toCong := fun o₁ o₂ heq ↦ by
      obtain ⟨γ, hγ_chain⟩ := Quotient.exact heq.symm
      have hγ_cell : γ • cellOf o₁ = cellOf o₂ :=
        congrArg (fun τ : NerveSimplex F N 0 ↦ τ 0) hγ_chain
      have himg_mono : ∀ (g : GL (Fin N) (𝓞 F)) {A B : Finset (Fin N → 𝓞 F)},
          A ⊆ B → vecImg F g A ⊆ vecImg F g B := fun g _ _ hAB _ hw ↦ by
        obtain ⟨u, hu, rfl⟩ := (mem_vecImg F g _ _).mp hw
        exact (mem_vecImg F g _ _).mpr ⟨u, hAB hu, rfl⟩
      have hle_21 : o₂.out ≤ γ.1 • o₁.out := hcell_min o₂ (γ.1 • o₁.out)
        (congrArg MinCell.verts hγ_cell ▸ himg_mono γ.1 (hcell_sub o₁))
      have hle_12 : o₁.out ≤ γ⁻¹.1 • o₂.out := hcell_min o₁ (γ⁻¹.1 • o₂.out)
        (congrArg MinCell.verts (inv_smul_eq_iff.mpr hγ_cell.symm) ▸ himg_mono γ⁻¹.1 (hcell_sub o₂))
      have hle_12' : γ.1 • o₁.out ≤ o₂.out := by
        simpa [mul_smul] using (smul_strictMono F γ.1).monotone hle_12
      rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
      have hrel : MulAction.orbitRel (congThreeKer F N) (VoronoiFace F N) o₂.out o₁.out :=
        ⟨γ, le_antisymm hle_12' hle_21⟩
      exact (Quotient.sound hrel).symm
    obtain ⟨hfin_cs, hcard_cs⟩ := finite_and_card_congSimplex F hN 0
    have _ : Finite (CongSimplex F N 0) := hfin_cs
    exact ⟨Finite.of_injective toCong hinj_zero,
      (Nat.card_le_card_of_injective toCong hinj_zero).trans hcard_cs⟩
  have _ : Finite OrbZero := hzero_bound.1
  let _ : Fintype OrbZero := Fintype.ofFinite OrbZero
  let OrbK := MulAction.orbitRel.Quotient (congThreeKer F N) (StrictChain (VoronoiFace F N) k)
  let topOrb : OrbK → OrbZero := Quotient.map' (fun σ ↦ σ (Fin.last k))
    fun _ _ ⟨γ, hγ⟩ ↦ ⟨γ, congrArg (fun τ : StrictChain _ k ↦ τ (Fin.last k)) hγ⟩
  have hex_align : ∀ o : OrbK, ∃ γ : congThreeKer F N,
      (γ • o.out) (Fin.last k) = (topOrb o).out := fun o ↦ by
    have hq : (Quotient.mk'' (o.out (Fin.last k)) : OrbZero) = topOrb o := by
      conv_rhs => rw [← Quotient.out_eq o]
      rfl
    obtain ⟨γ, hγ⟩ := Quotient.exact (hq.trans (Quotient.out_eq (topOrb o)).symm)
    exact ⟨γ⁻¹, inv_smul_eq_iff.mpr hγ.symm⟩
  choose γAlign hγAlign using hex_align
  let L : ℕ := d * N ^ 2
  let CodeType := Σ c : OrbZero, Fin k → Fin L → Option ↥(c.out.vecs)
  choose bSet hb_sub hb_card hb_le using fun S : VoronoiFace F N ↦ exists_face_basis F hN S
  let encodeK : OrbK → CodeType := fun o ↦
    let c := topOrb o
    let σ := γAlign o • o.out
    ⟨c, fun a idx ↦
      let B := bSet (σ a.castSucc)
      let eqv := B.equivFin
      if h : idx.val < B.card then
        some ⟨(eqv.symm ⟨idx.val, h⟩).1, hγAlign o ▸
          (σ.strictMono'.monotone (Fin.le_last a.castSucc) (hb_sub _ (eqv.symm ⟨idx.val, h⟩).2))⟩
      else none⟩
  have hinjK : Function.Injective encodeK := fun o₁ o₂ henc ↦ by
    have hc_eq : topOrb o₁ = topOrb o₂ := congrArg Sigma.fst henc
    let σ₁ := γAlign o₁ • o₁.out
    let σ₂ := γAlign o₂ • o₂.out
    have hσ_eq : σ₁ = σ₂ := StrictChain.ext (funext fun i ↦ Fin.lastCases
      (by rw [show σ₁ (Fin.last k) = (topOrb o₁).out from hγAlign o₁,
        show σ₂ (Fin.last k) = (topOrb o₂).out from hγAlign o₂, hc_eq])
      (fun a ↦ by
        have hmem_code : ∀ (o : OrbK) (u : Fin N → 𝓞 F),
            u ∈ bSet ((γAlign o • o.out) a.castSucc) ↔
              ∃ idx : Fin L, ((encodeK o).2 a idx).map Subtype.val = some u := fun o u ↦ by
          let B := bSet ((γAlign o • o.out) a.castSucc)
          let eqv := B.equivFin
          refine ⟨fun huB ↦ ⟨⟨(eqv ⟨u, huB⟩).val, (eqv ⟨u, huB⟩).isLt.trans_le (hb_card _)⟩, ?_⟩,
            fun ⟨idx, hsome⟩ ↦ ?_⟩
          · dsimp only [encodeK]
            split_ifs with hlt
            · exact congrArg Option.some (congrArg Subtype.val (eqv.symm_apply_apply ⟨u, huB⟩))
            · exact absurd (eqv ⟨u, huB⟩).isLt hlt
          · dsimp only [encodeK] at hsome
            split_ifs at hsome with hlt
            · simp only [Option.map_some, Option.some.injEq] at hsome
              exact hsome ▸ (eqv.symm ⟨idx.val, hlt⟩).2
            · nomatch hsome
        have hB_eq : bSet (σ₁ a.castSucc) = bSet (σ₂ a.castSucc) := Finset.ext fun u ↦ by
          rw [hmem_code o₁ u, hmem_code o₂ u]
          exact exists_congr fun idx ↦ by
            rw [congrArg (fun p : CodeType ↦ (p.2 a idx).map Subtype.val) henc]
        exact le_antisymm
          (hb_le (σ₁ a.castSucc) (σ₂ a.castSucc) (hB_eq ▸ hb_sub _))
          (hb_le (σ₂ a.castSucc) (σ₁ a.castSucc) (hB_eq.symm ▸ hb_sub _))) i)
    rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
    have hrel : MulAction.orbitRel (congThreeKer F N) (StrictChain (VoronoiFace F N) k)
        o₂.out o₁.out := ⟨(γAlign o₂)⁻¹ * γAlign o₁, by
      change ((γAlign o₂)⁻¹ * γAlign o₁) • o₁.out = o₂.out
      rw [mul_smul, inv_smul_eq_iff]
      exact hσ_eq⟩
    exact (Quotient.sound hrel).symm
  refine ⟨Finite.of_injective encodeK hinjK, ?_⟩
  have hfiber_le : ∀ c : OrbZero,
      Fintype.card (Fin k → Fin L → Option ↥(c.out.vecs)) ≤ T ^ (4 * m ^ 5) := fun c ↦ by
    obtain ⟨q_c, hq_c, hc_eq⟩ := face_vecs_eq F hN c.out
    obtain ⟨_, ys_c, hys_arg, hys_eq⟩ := exists_argmin_eq F hN hq_c
    have hys_bdry := (argmin_nonempty_bdry F hN hq_c).2.1 ys_c hys_arg
    have hc_card : c.out.vecs.card ≤ 3 ^ m := by
      have hnc : c.out.vecs.card = (archMinVecs F (fromHerm ys_c)).ncard := by
        rw [hys_eq, ← Set.Finite.coe_toFinset (argmin_nonempty_bdry F hN hq_c).2.2,
          Set.ncard_coe_finset]
        exact congrArg Finset.card (hc_eq hq_c)
      exact hnc.trans_le (ncard_archMinVecs_le_three_pow F hN hys_bdry.1)
    have hopt_le : Fintype.card (Option ↥(c.out.vecs)) ≤ 2 ^ (2 * m) := by
      rw [Fintype.card_option, Fintype.card_coe]
      calc c.out.vecs.card + 1 ≤ 3 ^ m + 1 := Nat.add_le_add_right hc_card 1
        _ ≤ 4 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega : m ≠ 0)
        _ = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hL_m2 : L ≤ m ^ 2 :=
      (Nat.mul_le_mul_right _ (sq d ▸ Nat.le_mul_self d)).trans_eq (mul_pow d N 2).symm
    have hkL_m4 : k * L ≤ 2 * m ^ 4 :=
      (Nat.mul_le_mul (hk_le.trans (Nat.mul_le_mul_left 2 hL_m2)) hL_m2).trans_eq (by ring)
    calc Fintype.card (Fin k → Fin L → Option ↥(c.out.vecs))
        = (Fintype.card (Option ↥(c.out.vecs))) ^ (k * L) := by
            simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
            rw [← pow_mul, mul_comm L k]
      _ ≤ (2 ^ (2 * m)) ^ (2 * m ^ 4) := (Nat.pow_le_pow_left hopt_le _).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by norm_num)) hkL_m4)
      _ = 2 ^ (4 * m ^ 5) := by
            rw [← pow_mul]
            ring_nf
      _ ≤ T ^ (4 * m ^ 5) := Nat.pow_le_pow_left hT _
  have hcode_card : Nat.card CodeType ≤ T ^ (52 * m ^ 6) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc ∑ c : OrbZero, Fintype.card (Fin k → Fin L → Option ↥(c.out.vecs))
        ≤ ∑ _ : OrbZero, T ^ (4 * m ^ 5) := Finset.sum_le_sum fun c _ ↦ hfiber_le c
      _ = Fintype.card OrbZero * T ^ (4 * m ^ 5) := by simp
      _ ≤ T ^ (48 * m ^ 6) * T ^ (4 * m ^ 5) :=
          Nat.card_eq_fintype_card (α := OrbZero) ▸ Nat.mul_le_mul_right _ hzero_bound.2
      _ = T ^ (48 * m ^ 6 + 4 * m ^ 5) := (pow_add T _ _).symm
      _ ≤ T ^ (52 * m ^ 6) := by
          have hm5 : m ^ 5 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by omega)
          exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.card_le_card_of_injective encodeK hinjK).trans hcode_card

/-! ### 2. Čech–Singular Nerve Bicomplex and Acyclicity of `VoronoiFace F N` -/

/-- Involution cancellation of alternating simplicial double sums (`\label{thm:vt-vsn-nerve}`). -/
theorem alt_double_sum {A : Type*} [AddCommGroup A] {n : ℕ}
    (term : Fin (n + 3) → Fin (n + 2) → A)
    (hcomm : ∀ q : Fin (n + 3) × Fin (n + 2),
      term (q.1.succAbove q.2) (q.2.predAbove q.1) = term q.1 q.2) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (-1 : ℤ) ^ (i.val + j.val) • term i j) = 0 := by
  rw [← Fintype.sum_prod_type']
  let f : Fin (n + 3) × Fin (n + 2) → A :=
    fun q ↦ (-1 : ℤ) ^ (q.1.val + q.2.val) • term q.1 q.2
  change ∑ q : Fin (n + 3) × Fin (n + 2), f q = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ q.1.val ≤ q.2.val) f]
  let Slo := Finset.univ.filter fun q : Fin (n + 3) × Fin (n + 2) ↦ q.1.val ≤ q.2.val
  let Shi := Finset.univ.filter fun q : Fin (n + 3) × Fin (n + 2) ↦ ¬ (q.1.val ≤ q.2.val)
  let swap : ↥Slo ≃ ↥Shi :=
    { toFun := fun q ↦ ⟨(q.1.1.succAbove q.1.2, q.1.2.predAbove q.1.1), by
        have hle := (Finset.mem_filter.mp q.2).2
        simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succAbove,
          Fin.val_predAbove]; split_ifs <;> omega⟩
      invFun := fun q ↦ ⟨(q.1.1.succAbove q.1.2, q.1.2.predAbove q.1.1), by
        have hgt := (Finset.mem_filter.mp q.2).2
        simp only [Slo, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succAbove,
          Fin.val_predAbove]; split_ifs <;> omega⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext (Fin.succAbove_succAbove_predAbove q.1.1 q.1.2)
        (Fin.predAbove_predAbove_succAbove q.1.1 q.1.2))
      right_inv := fun q ↦ Subtype.ext (Prod.ext (Fin.succAbove_succAbove_predAbove q.1.1 q.1.2)
        (Fin.predAbove_predAbove_succAbove q.1.1 q.1.2)) }
  have hneg : ∑ q ∈ Shi, f q = - ∑ q ∈ Slo, f q := by
    rw [← Finset.sum_coe_sort Shi f, ← Finset.sum_coe_sort Slo f, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv swap _ _ fun q ↦ ?_).symm
    have hle : q.1.1.val ≤ q.1.2.val := (Finset.mem_filter.mp q.2).2
    have hexp : (q.1.1.succAbove q.1.2).val + (q.1.2.predAbove q.1.1).val =
        (q.1.1.val + q.1.2.val) + 1 := by
      simp only [Fin.val_succAbove, Fin.val_predAbove]; split_ifs <;> omega
    dsimp only [f, swap, Equiv.coe_fn_mk]
    rw [hcomm q.1, hexp, pow_succ, mul_neg_one, neg_smul]
  change (∑ q ∈ Slo, f q) + (∑ q ∈ Shi, f q) = 0; rw [hneg, add_neg_cancel]

private theorem quasi_row_aug
    (K : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    {E : ChainComplex (ModuleCat.{0} ℤ) ℕ} (ε : K.X 0 ⟶ E) (hε : K.d 1 0 ≫ ε = 0)
    (hsurj : ∀ r : ℕ, Function.Surjective (ε.f r).hom)
    (hkerZ : ∀ (r : ℕ) (z : (K.X 0).X r), ε.f r z = 0 → ∃ b : (K.X 1).X r, (K.d 1 0).f r b = z)
    (hkerS : ∀ (r p : ℕ) (z : (K.X (p + 1)).X r), (K.d (p + 1) p).f r z = 0 →
      ∃ b : (K.X (p + 2)).X r, (K.d (p + 2) (p + 1)).f r b = z) :
    QuasiIso (K.totalAugmentation ε hε) := by
  let φ : K ⟶ (ChainComplex.single₀ (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj E :=
    (ChainComplex.toSingle₀Equiv K E).symm ⟨ε, hε⟩
  have hφ0 : φ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E).hom = ε :=
    (congrArg (· ≫ _) (ChainComplex.toSingle₀Equiv_symm_apply_f_zero ε hε)).trans
      (Category.comp_id ε)
  refine HomologicalComplex₂.quasiIso_totalAugmentation_of_rows_of_quasiIso φ (fun r ↦ ?_)
    (𝟙 E) hε (by rw [hφ0, Category.comp_id])
  let ev := HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) r
  let isoS := (HomologicalComplex.singleMapHomologicalComplex ev (ComplexShape.down ℕ) 0).app E
  rw [← quasiIso_iff_comp_right _ isoS.hom]
  let ψ := (ev.mapHomologicalComplex (ComplexShape.down ℕ)).map φ ≫ isoS.hom
  let isoX := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (E.X r)
  have hψ0 : ψ.f 0 ≫ isoX.hom = ε.f r := by
    change (ev.map (φ.f 0) ≫ ((HomologicalComplex.singleMapHomologicalComplex ev
      (ComplexShape.down ℕ) 0).hom.app E).f 0) ≫ isoX.hom = ε.f r
    rw [Category.assoc, HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    dsimp only [ev, HomologicalComplex.eval_obj, isoX]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← (HomologicalComplex.eval
      (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) r).map_comp, hφ0]; rfl
  refine ⟨fun m ↦ ?_⟩
  cases m with
  | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      have hcomp0 : (K.d 1 0).f r ≫ ε.f r = 0 := by
        rw [← HomologicalComplex.comp_f, hε, HomologicalComplex.zero_f]
      have hex : (ShortComplex.mk ((K.d 1 0).f r) (ε.f r) hcomp0).Exact :=
        (ShortComplex.moduleCat_exact_iff _).mpr (hkerZ r)
      refine ⟨(ShortComplex.exact_iff_of_iso ?_).mp hex, ?_⟩
      · refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) isoX.symm (by simp) ?_
        dsimp only [HomologicalComplex.shortComplexFunctor'_map_τ₂]
        rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ← hψ0, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      · rw [HomologicalComplex.shortComplexFunctor'_map_τ₂, show ψ.f 0 = ε.f r ≫ isoX.inv by
          rw [← hψ0, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
        have _ : Epi (ε.f r) := (ModuleCat.epi_iff_surjective _).mpr (hsurj r); exact epi_comp _ _
  | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]; exact hkerS r m

private theorem fiber_sum_eq {W I : Type} [DecidableEq I] {M : I → Type}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℤ (M i)] (idx : W → I)
    (lift : ∀ i, M i →ₗ[ℤ] (W →₀ ℤ)) (proj : ∀ i, (W →₀ ℤ) →ₗ[ℤ] M i)
    (hsingle : ∀ (w : W) (c : ℤ) (i : I),
      lift i (proj i (Finsupp.single w c)) = if idx w = i then Finsupp.single w c else 0)
    (z : W →₀ ℤ) :
    ∑ i ∈ z.support.image idx, lift i (proj i z) = z := by
  classical
  suffices hS : ∀ (S : Finset I), (∀ w ∈ z.support, idx w ∈ S) →
      ∑ i ∈ S, lift i (proj i z) = z from hS _ fun w hw ↦ Finset.mem_image_of_mem idx hw
  refine z.induction (fun _ _ ↦ by simp) fun w c z' hw hc ih S hS ↦ ?_
  have hwS : idx w ∈ S := hS w (Finsupp.mem_support_iff.mpr (by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hw, add_zero]
    exact hc))
  have hz'S : ∀ u ∈ z'.support, idx u ∈ S := fun u hu ↦ hS u (Finsupp.mem_support_iff.mpr (by
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (fun (he : w = u) ↦ hw (he ▸ hu)),
      zero_add]
    exact Finsupp.mem_support_iff.mp hu))
  have h1 : ∑ i ∈ S, lift i (proj i (Finsupp.single w c)) = Finsupp.single w c := by
    simp_rw [hsingle w c]; rw [Finset.sum_ite_eq S (idx w), ite_eq_left hwS]
  have h2 : ∑ i ∈ S, lift i (proj i (Finsupp.single w c + z')) =
      (∑ i ∈ S, lift i (proj i (Finsupp.single w c))) + ∑ i ∈ S, lift i (proj i z') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add]
  rw [h2, h1, ih S hz'S]

/-- Exposed simplicial face map omitting vertex `i` of a strict `(p + 1)`-chain
(`\label{def:vt-vsn-carriers}`). -/
@[expose]
def voronoiFace {P : Type*} [Preorder P] {p : ℕ} (i : Fin (p + 2))
    (σ : StrictChain P (p + 1)) : StrictChain P p :=
  ⟨σ ∘ i.succAbove, σ.strictMono'.comp (Fin.strictMono_succAbove i)⟩

/-- Exposed alternating simplicial boundary on `PosetChain P` (`\label{def:vt-vsn-carriers}`). -/
@[expose]
def voronoiBoundary {P : Type*} [Preorder P] (p : ℕ) :
    PosetChain P (p + 1) →ₗ[ℤ] PosetChain P p :=
  Finsupp.linearCombination ℤ fun σ : StrictChain P (p + 1) ↦
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (voronoiFace i σ) (1 : ℤ)

/-- Evaluation of `voronoiBoundary` on a single strict `(p + 1)`-chain
(`\label{thm:vt-vsn-nerve}`). -/
@[simp]
theorem voronoiBoundary_single {P : Type*} [Preorder P] (p : ℕ) (σ : StrictChain P (p + 1))
    (n : ℤ) : voronoiBoundary p (Finsupp.single σ n) =
      n • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (voronoiFace i σ) (1 : ℤ) := by
  simp only [voronoiBoundary, Finsupp.linearCombination_single]

/-- Chain-complex identity `voronoiBoundary p ∘ voronoiBoundary (p + 1) = 0`
(`\label{thm:vt-vsn-nerve}`). -/
theorem voronoiBoundary_comp_voronoiBoundary {P : Type*} [Preorder P] (p : ℕ) :
    (voronoiBoundary (P := P) p).comp (voronoiBoundary (p + 1)) = 0 :=
  Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
      voronoiBoundary_single, map_sum, map_zsmul, Finset.smul_sum, smul_smul, one_mul, ← pow_add]
    exact alt_double_sum (fun i j ↦ Finsupp.single (voronoiFace j (voronoiFace i σ)) (1 : ℤ))
      fun q ↦ congrArg (Finsupp.single · (1 : ℤ)) (StrictChain.ext (funext fun k ↦
        congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)))

/-- Augmentation annihilation `augment ∘ voronoiBoundary 0 = 0` (`\label{thm:vt-vsn-nerve}`). -/
theorem augment_comp_voronoiBoundary {P : Type*} [Preorder P] :
    (augment (P := P)).comp (voronoiBoundary 0) = 0 :=
  Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
      voronoiBoundary_single, one_smul]
    rw [Fin.sum_univ_two]; simp

private def constChain0 {P : Type} [Preorder P] (c : P) : StrictChain P 0 :=
  ⟨fun _ ↦ c, fun a b hab ↦ absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt hab)⟩

private def snocTop {P : Type} [PartialOrder P] (c : P) (hc : ∀ x : P, x ≤ c) {p : ℕ}
    (σ : StrictChain P p) (hne : σ (Fin.last p) ≠ c) : StrictChain P (p + 1) :=
  ⟨fun k ↦ if hk : k.val < p + 1 then σ ⟨k.val, hk⟩ else c, fun a b hab ↦ by
    have hab' : a.val < b.val := hab; have hb_lt : b.val < p + 2 := b.isLt
    dsimp only; split_ifs with ha hb hb
    · exact σ.strictMono' (Fin.lt_def.mpr hab')
    · exact lt_of_le_of_lt (σ.strictMono'.monotone (Fin.le_last ⟨a.val, ha⟩))
        (lt_of_le_of_ne (hc _) hne)
    · omega
    · omega⟩

private def upperConeOp {P : Type} [PartialOrder P] [DecidableEq P] (c : P) (hc : ∀ x : P, x ≤ c)
    (p : ℕ) : PosetChain P p →ₗ[ℤ] PosetChain P (p + 1) :=
  Finsupp.linearCombination ℤ fun σ : StrictChain P p ↦
    if h : σ (Fin.last p) = c then 0
    else (-1 : ℤ) ^ (p + 1) • Finsupp.single (snocTop c hc σ h) (1 : ℤ)

private theorem upper_cone_exact_zero {P : Type} [PartialOrder P] [DecidableEq P] (c : P)
    (hc : ∀ x : P, x ≤ c) (z : PosetChain P 0) (hz : augment z = 0) :
    voronoiBoundary 0 (upperConeOp c hc 0 z) = z := by
  have hlin : (voronoiBoundary 0).comp (upperConeOp c hc 0) =
      LinearMap.id - (LinearMap.id.smulRight (Finsupp.single (constChain0 c) (1 : ℤ))).comp
        augment := Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, Finsupp.lsingle_apply, upperConeOp,
      Finsupp.linearCombination_single, one_smul, augment_single]
    by_cases h : σ (Fin.last 0) = c
    · rw [dite_eq_left h, map_zero, show σ = constChain0 c from
        StrictChain.ext (funext fun i ↦ (congrArg σ (Fin.eq_zero i)).trans h), sub_self]
    · rw [dite_eq_right h, pow_one, neg_one_smul, map_neg, voronoiBoundary_single, one_smul,
        Fin.sum_univ_two, show voronoiFace 0 (snocTop c hc σ h) = constChain0 c from
          StrictChain.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl),
        show voronoiFace 1 (snocTop c hc σ h) = σ from
          StrictChain.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)]
      simp [sub_eq_add_neg, add_comm]
  have hv := LinearMap.congr_fun hlin z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, hz, zero_smul, sub_zero] at hv; exact hv

private theorem upper_cone_exact_succ {P : Type} [PartialOrder P] [DecidableEq P] (c : P)
    (hc : ∀ x : P, x ≤ c) (m : ℕ) (z : PosetChain P (m + 1)) (hz : voronoiBoundary m z = 0) :
    voronoiBoundary (m + 1) (upperConeOp c hc (m + 1) z) = z := by
  have hlin : (voronoiBoundary (m + 1)).comp (upperConeOp c hc (m + 1)) +
      (upperConeOp c hc m).comp (voronoiBoundary m) = LinearMap.id :=
    Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Finsupp.lsingle_apply, upperConeOp, voronoiBoundary_single,
        Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul]
      by_cases h : σ (Fin.last (m + 1)) = c
      · rw [dite_eq_left h, map_zero, zero_add, Fin.sum_univ_castSucc]
        have hrest : ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j.castSucc : ℕ) •
            (if h' : voronoiFace j.castSucc σ (Fin.last m) = c then (0 : PosetChain P (m + 1))
             else (-1 : ℤ) ^ (m + 1) • Finsupp.single (snocTop c hc (voronoiFace j.castSucc σ) h')
               (1 : ℤ)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hj : voronoiFace j.castSucc σ (Fin.last m) = c := by
            change σ (j.castSucc.succAbove (Fin.last m)) = c
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)),
              Fin.succ_last, h]
          rw [dite_eq_left hj, smul_zero]
        have hlt : voronoiFace (Fin.last (m + 1)) σ (Fin.last m) ≠ c := by
          change σ ((Fin.last (m + 1)).succAbove (Fin.last m)) ≠ c
          rw [Fin.succAbove_last, ← h]; exact ne_of_lt (σ.strictMono' (Fin.castSucc_lt_last _))
        have hrec : snocTop c hc (voronoiFace (Fin.last (m + 1)) σ) hlt = σ :=
          StrictChain.ext (funext fun k ↦ by
            change (if hk : k.val < m + 1 then σ ((Fin.last (m + 1)).succAbove ⟨k.val, hk⟩)
              else c) = σ k
            split_ifs with hk
            · rw [Fin.succAbove_last]; exact congrArg σ (Fin.ext rfl)
            · rw [show k = Fin.last (m + 1) from Fin.ext (by have := k.isLt; simp; omega), h])
        rw [hrest, zero_add, dite_eq_right hlt, hrec, Fin.val_last, smul_smul, ← pow_add,
          ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      · rw [dite_eq_right h, map_zsmul, voronoiBoundary_single, one_smul, Fin.sum_univ_castSucc,
          smul_add, smul_smul, Fin.val_last, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul, show voronoiFace (Fin.last (m + 2)) (snocTop c hc σ h) = σ from
            StrictChain.ext (funext fun k ↦ by
              change (if hk : ((Fin.last (m + 2)).succAbove k).val < m + 2 then _ else c) = σ k
              rw [Fin.succAbove_last]; exact dite_eq_left k.isLt),
          Finset.smul_sum, add_right_comm]
        rw [show (∑ j : Fin (m + 2), (-1 : ℤ) ^ (m + 2) • (-1 : ℤ) ^ (j.castSucc : ℕ) •
            Finsupp.single (voronoiFace j.castSucc (snocTop c hc σ h)) (1 : ℤ)) +
            ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
              (if h' : voronoiFace j σ (Fin.last m) = c then 0
               else (-1 : ℤ) ^ (m + 1) • Finsupp.single (snocTop c hc (voronoiFace j σ) h')
                 (1 : ℤ)) = 0 by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjne : voronoiFace j σ (Fin.last m) ≠ c := ne_of_lt <| lt_of_le_of_lt
            (σ.strictMono'.monotone (Fin.le_last _)) (lt_of_le_of_ne (hc _) h)
          have hface : voronoiFace j.castSucc (snocTop c hc σ h) =
              snocTop c hc (voronoiFace j σ) hjne := StrictChain.ext (funext fun k ↦ by
            by_cases hk : k.val < m + 1
            · let k₀ : Fin (m + 1) := ⟨k.val, hk⟩
              have hja : j.castSucc.succAbove k₀.castSucc = (j.succAbove k₀).castSucc := by
                rcases lt_or_ge k₀.castSucc j with hlt | hle
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
                    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
                · rw [Fin.succAbove_of_le_castSucc _ _ hle,
                    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle)]; rfl
              rw [show k = k₀.castSucc from Fin.ext rfl]
              change (if h1 : (j.castSucc.succAbove k₀.castSucc).val < m + 2 then _ else c) =
                (if h2 : k₀.castSucc.val < m + 1 then _ else c)
              rw [hja, Fin.val_castSucc, Fin.val_castSucc, dite_eq_left (j.succAbove k₀).isLt,
                dite_eq_left k₀.isLt]; rfl
            · rw [show k = Fin.last (m + 1) from Fin.ext (by have := k.isLt; simp; omega)]
              change (if h1 : (j.castSucc.succAbove (Fin.last (m + 1))).val < m + 2 then _ else c) =
                (if h2 : (Fin.last (m + 1)).val < m + 1 then _ else c)
              have hjle := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
              rw [Fin.succAbove_of_le_castSucc _ _ hjle, Fin.succ_last, dite_eq_right (by simp),
                dite_eq_right (by simp)])
          rw [dite_eq_right hjne, hface, smul_smul, smul_smul, Fin.val_castSucc, ← add_smul,
            show (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (j : ℕ) +
              (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (m + 1) = 0 by rw [pow_succ (-1 : ℤ) (m + 1)]; ring,
            zero_smul], zero_add]
  have hv := LinearMap.congr_fun hlin z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero,
    add_zero] at hv; exact hv

/-- Integral chain complex of strict chains in `VoronoiFace F N` (`\label{def:vt-vsn-nerve}`). -/
@[expose]
def posetCpx (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℤ (PosetChain (VoronoiFace F N) p))
    (fun p ↦ ModuleCat.ofHom (voronoiBoundary p))
    fun p ↦ ModuleCat.hom_ext (voronoiBoundary_comp_voronoiBoundary p)

/-- Differential evaluation of `posetCpx F N` (`\label{def:vt-vsn-nerve}`). -/
@[simp]
theorem posetCpx_d (F : Type) [Field F] [NumberField F] (N p : ℕ)
    (c : PosetChain (VoronoiFace F N) (p + 1)) :
    ((posetCpx F N).d (p + 1) p).hom c = voronoiBoundary p c := by
  dsimp only [posetCpx, ChainComplex.of]; rw [ChainComplex.of_d]; rfl

/-- Canonical augmentation `posetCpx F N ⟶ ℤ[0]` (`\label{def:vt-vsn-nerve}`). -/
@[expose]
def posetAug (F : Type) [Field F] [NumberField F] (N : ℕ) :
    posetCpx F N ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
  (ChainComplex.toSingle₀Equiv (posetCpx F N) (ModuleCat.of ℤ ℤ)).symm
    ⟨ModuleCat.ofHom augment, ModuleCat.hom_ext (LinearMap.ext fun c ↦
      (congrArg augment (posetCpx_d F N 0 c)).trans
        (LinearMap.congr_fun augment_comp_voronoiBoundary c))⟩

private theorem sset_face_comm (S : SSet.{0}) {r : ℕ} (q : Fin (r + 3) × Fin (r + 2))
    (x : S _⦋r + 2⦌) :
    S.δ (q.2.predAbove q.1) (S.δ (q.1.succAbove q.2) x) = S.δ q.2 (S.δ q.1 x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply]
  refine congrArg (fun f : S _⦋r + 2⦌ ⟶ S _⦋r⦌ ↦ f x) ?_
  dsimp only [SimplicialObject.δ]
  rw [← S.map_comp, ← S.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun α : ⦋r⦌ ⟶ ⦋r + 2⦌ ↦ S.map α.op)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
      Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)))

private structure IncCell (P : Type) [Preorder P] (S : SSet.{0})
    (mem : ∀ {r}, P → S _⦋r⦌ → Prop) (p r : ℕ) where
  chain : StrictChain P p
  simpObj : S _⦋r⦌
  memLast : mem (chain (Fin.last p)) simpObj

private theorem IncCell.ext {P : Type} [Preorder P] {S : SSet.{0}}
    {mem : ∀ {r}, P → S _⦋r⦌ → Prop} {p r : ℕ} {a b : IncCell P S mem p r}
    (hc : a.chain = b.chain) (hs : a.simpObj = b.simpObj) : a = b := by
  cases a; cases b; dsimp only at hc hs; subst hc; subst hs; rfl

private def incHoriz {P : Type} [Preorder P] {S : SSet.{0}} {mem : ∀ {r}, P → S _⦋r⦌ → Prop}
    (hanti : ∀ {a b : P}, a ≤ b → ∀ {r} (x : S _⦋r⦌), mem b x → mem a x)
    (p r : ℕ) (i : Fin (p + 2)) (w : IncCell P S mem (p + 1) r) : IncCell P S mem p r :=
  ⟨voronoiFace i w.chain, w.simpObj,
    hanti (w.chain.strictMono'.monotone (Fin.le_last (i.succAbove (Fin.last p))))
      w.simpObj w.memLast⟩

private def incVert {P : Type} [Preorder P] {S : SSet.{0}} {mem : ∀ {r}, P → S _⦋r⦌ → Prop}
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x))
    (p r : ℕ) (j : Fin (r + 2)) (w : IncCell P S mem p (r + 1)) : IncCell P S mem p r :=
  ⟨w.chain, S.δ j w.simpObj, hδ j (w.chain (Fin.last p)) w.simpObj w.memLast⟩

private def incVertLin {P : Type} [Preorder P] {S : SSet.{0}} {mem : ∀ {r}, P → S _⦋r⦌ → Prop}
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x))
    (p r : ℕ) : (IncCell P S mem p (r + 1) →₀ ℤ) →ₗ[ℤ] (IncCell P S mem p r →₀ ℤ) :=
  ∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) •
    Finsupp.linearCombination ℤ (fun w ↦ Finsupp.single (incVert hδ p r j w) (1 : ℤ))

private def incHorizLin {P : Type} [Preorder P] {S : SSet.{0}} {mem : ∀ {r}, P → S _⦋r⦌ → Prop}
    (hanti : ∀ {a b : P}, a ≤ b → ∀ {r} (x : S _⦋r⦌), mem b x → mem a x)
    (p r : ℕ) : (IncCell P S mem (p + 1) r →₀ ℤ) →ₗ[ℤ] (IncCell P S mem p r →₀ ℤ) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.linearCombination ℤ (fun w ↦ Finsupp.single (incHoriz hanti p r i w) (1 : ℤ))

private def incCol (P : Type) [Preorder P] (S : SSet.{0}) (mem : ∀ {r}, P → S _⦋r⦌ → Prop)
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x))
    (p : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun r ↦ ModuleCat.of ℤ (IncCell P S mem p r →₀ ℤ))
    (fun r ↦ ModuleCat.ofHom (incVertLin hδ p r)) fun r ↦
    ModuleCat.hom_ext (Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
      simp only [incVertLin, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.hom_ofHom,
        LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul,
        Finset.smul_sum, smul_smul, ← pow_add]
      exact alt_double_sum
        (fun i j ↦ Finsupp.single (incVert hδ p r j (incVert hδ p (r + 1) i w)) (1 : ℤ))
        fun q ↦ congrArg (Finsupp.single · (1 : ℤ))
          (IncCell.ext rfl (sset_face_comm S q w.simpObj)))

private theorem incCol_d (P : Type) [Preorder P] (S : SSet.{0}) (mem : ∀ {r}, P → S _⦋r⦌ → Prop)
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x))
    (p r : ℕ) (z : IncCell P S mem p (r + 1) →₀ ℤ) :
    ((incCol P S mem hδ p).d (r + 1) r).hom z = incVertLin hδ p r z := by
  dsimp only [incCol, ChainComplex.of]; rw [ChainComplex.of_d]; rfl

private def incBicpx (P : Type) [Preorder P] (S : SSet.{0}) (mem : ∀ {r}, P → S _⦋r⦌ → Prop)
    (hanti : ∀ {a b : P}, a ≤ b → ∀ {r} (x : S _⦋r⦌), mem b x → mem a x)
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x)) :
    HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (incCol P S mem hδ)
    (fun p ↦ ChainComplex.ofHom
      (fun r ↦ (ModuleCat.ofHom (incHorizLin hanti p r) :
        (incCol P S mem hδ (p + 1)).X r ⟶ (incCol P S mem hδ p).X r))
      fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
        have hlin : (incVertLin hδ p r).comp (incHorizLin hanti p (r + 1)) =
            (incHorizLin hanti p r).comp (incVertLin hδ (p + 1) r) :=
          Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
            simp only [incHorizLin, incVertLin, LinearMap.comp_apply, LinearMap.sum_apply,
              LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
              one_smul, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_comm]
              rfl
        exact (incCol_d P S mem hδ p r (incHorizLin hanti p (r + 1) z)).trans
          ((LinearMap.congr_fun hlin z).trans
            (congrArg (incHorizLin hanti p r) (incCol_d P S mem hδ (p + 1) r z).symm))))
    fun p ↦ by
      ext r : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      have hlin : (incHorizLin hanti p r).comp (incHorizLin hanti (p + 1) r) = 0 :=
        Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [incHorizLin, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.zero_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
            map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
          exact alt_double_sum
            (fun i j ↦ Finsupp.single (incHoriz hanti p r j (incHoriz hanti (p + 1) r i w)) (1 : ℤ))
            fun q ↦ congrArg (Finsupp.single · (1 : ℤ))
              (IncCell.ext (StrictChain.ext (funext fun k ↦ congrArg w.chain
                (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k))) rfl)
      exact LinearMap.congr_fun hlin z

private theorem incBicpx_d (P : Type) [Preorder P] (S : SSet.{0}) (mem : ∀ {r}, P → S _⦋r⦌ → Prop)
    (hanti : ∀ {a b : P}, a ≤ b → ∀ {r} (x : S _⦋r⦌), mem b x → mem a x)
    (hδ : ∀ {r} (j : Fin (r + 2)) (a : P) (x : S _⦋r + 1⦌), mem a x → mem a (S.δ j x))
    (p r : ℕ) (z : IncCell P S mem (p + 1) r →₀ ℤ) :
    (((incBicpx P S mem hanti hδ).d (p + 1) p).f r).hom z = incHorizLin hanti p r z := by
  dsimp only [incBicpx, ChainComplex.of]; rw [ChainComplex.of_d]; rfl

private theorem linComb_one {α M : Type} [AddCommMonoid M] [Module ℤ M] (f : α → M) (a : α) :
    Finsupp.linearCombination ℤ f (Finsupp.single a (1 : ℤ)) = f a := by
  rw [Finsupp.linearCombination_single, one_smul]

/-- Nerve acyclicity (`QuasiIso (posetAug F N)`) via the small-simplex Čech–singular bicomplex
(`\label{thm:vt-vsn-nerve}`). -/
theorem poset_quasi_iso (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) :
    QuasiIso (posetAug F N) := by
  classical
  let X : TopCat.{0} := TopCat.of ↥(archCone F N)
  have _ : ContractibleSpace X := (archCone_convex F N).2
  let U : VoronoiFace F N → Set X := voronoiStar F
  have hU : ∀ S, IsOpen (U S) := voronoiStar_open F hN
  have hcov : (⋃ S, U S) = Set.univ := voronoiStar_cover F hN
  let SX : SSet.{0} := (X.smallSingularSubcomplex U : SSet.{0})
  let memSX : ∀ {r}, VoronoiFace F N → SX _⦋r⦌ → Prop :=
    fun {r} S τ ↦ Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) τ.1) ⊆ U S
  have hantiSX : ∀ {a b : VoronoiFace F N}, a ≤ b → ∀ {r} (τ : SX _⦋r⦌),
      memSX b τ → memSX a τ := fun hle _ _ hτ ↦ Set.Subset.trans hτ (star_antitone F hle)
  have hδSX : ∀ {r} (j : Fin (r + 2)) (a : VoronoiFace F N) (τ : SX _⦋r + 1⦌),
      memSX a τ → memSX a (SX.δ j τ) := fun j _ τ hτ _ ⟨z, hzx⟩ ↦
    hzx ▸ hτ ⟨Convexity.StdSimplex.map (SimplexCategory.δ j) z,
      (TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.δ j) τ.1 z).symm⟩
  let K := incBicpx (VoronoiFace F N) SX memSX hantiSX hδSX
  let εSXLin (r : ℕ) :
      (IncCell (VoronoiFace F N) SX memSX 0 r →₀ ℤ) →ₗ[ℤ]
        ↑((SX.chainComplex (ModuleCat.of ℤ ℤ)).X r) :=
    Finsupp.linearCombination ℤ fun w ↦
      (SX.ιChainComplex (R := ModuleCat.of ℤ ℤ) w.simpObj).hom (1 : ℤ)
  let εSX : K.X 0 ⟶ SX.chainComplex (ModuleCat.of ℤ ℤ) :=
    ChainComplex.ofHom (fun r ↦ (ModuleCat.ofHom (εSXLin r) : (K.X 0).X r ⟶ _))
      fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
        have hlin : ((SX.chainComplex (ModuleCat.of ℤ ℤ)).d (r + 1) r).hom.comp (εSXLin (r + 1)) =
            (εSXLin r).comp (incVertLin hδSX 0 r) :=
          Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
            have hd := congrArg (fun g ↦ g.hom (1 : ℤ))
              (SSet.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) SX (n := r) w.simpObj)
            simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
              LinearMap.comp_apply, LinearMap.sum_apply] at hd
            simp only [εSXLin, incVertLin, incVert, LinearMap.comp_apply, LinearMap.sum_apply,
              LinearMap.smul_apply, Finsupp.lsingle_apply, linComb_one, map_sum, map_zsmul]
            exact hd
        exact (LinearMap.congr_fun hlin z).trans
          (congrArg (εSXLin r) (incCol_d (VoronoiFace F N) SX memSX hδSX 0 r z).symm))
  have hεSX : K.d 1 0 ≫ εSX = 0 := by
    ext r : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    have hlin : (εSXLin r).comp (incHorizLin hantiSX 0 r) = 0 :=
      Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
        simp only [εSXLin, incHorizLin, LinearMap.comp_apply, LinearMap.zero_apply,
          Finsupp.lsingle_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two]
        simp [incHoriz]
    exact (congrArg (εSXLin r)
      (incBicpx_d (VoronoiFace F N) SX memSX hantiSX hδSX 0 r z)).trans (LinearMap.congr_fun hlin z)
  have hqSX : QuasiIso (K.totalAugmentation εSX hεSX) := by
    let PSub {r : ℕ} (τ : SX _⦋r⦌) : Type := {S : VoronoiFace F N // memSX S τ}
    have hcone_P : ∀ {r : ℕ} (τ : SX _⦋r⦌), ∃ c : PSub τ, ∀ x : PSub τ, x ≤ c := fun {r} τ ↦ by
      obtain ⟨Sz, hSz⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U τ.1).mp τ.2
      have hne : (Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) τ.1)).Nonempty :=
        ⟨_, Convexity.StdSimplex.single 0, rfl⟩
      obtain ⟨Smax, hSmax, hle⟩ := exists_top_face F hN Sz hne hSz
      exact ⟨⟨Smax, hSmax⟩, fun x ↦ hle x.1 x.2⟩
    let liftT {r : ℕ} (τ : SX _⦋r⦌) (p : ℕ) :
        PosetChain (PSub τ) p →ₗ[ℤ] (IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ) :=
      Finsupp.linearCombination ℤ fun σ ↦
        Finsupp.single ⟨⟨Subtype.val ∘ σ, Subtype.strictMono_coe _ |>.comp σ.strictMono'⟩, τ,
          (σ (Fin.last p)).2⟩ (1 : ℤ)
    let projT {r : ℕ} (τ : SX _⦋r⦌) (p : ℕ) :
        (IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ) →ₗ[ℤ] PosetChain (PSub τ) p :=
      Finsupp.linearCombination ℤ fun w ↦
        if h : w.simpObj = τ then
          Finsupp.single ⟨fun a ↦ ⟨w.chain a,
            hantiSX (w.chain.strictMono'.monotone (Fin.le_last a)) τ (h ▸ w.memLast)⟩,
            fun _ _ hab ↦ w.chain.strictMono' hab⟩ (1 : ℤ)
        else 0
    have hsum_T : ∀ {r p : ℕ} (z : IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ),
        ∑ τ ∈ z.support.image IncCell.simpObj, liftT τ p (projT τ p z) = z := fun {r p} z ↦
      fiber_sum_eq IncCell.simpObj (fun τ ↦ liftT τ p) (fun τ ↦ projT τ p) (fun w c τ ↦ by
        simp only [projT, Finsupp.linearCombination_single]
        split_ifs with h
        · subst h
          simp only [liftT, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
            mul_one]
          exact congrArg (Finsupp.single · c) (IncCell.ext (StrictChain.ext rfl) rfl)
        · simp) z
    have hlift_d : ∀ {r p : ℕ} (τ : SX _⦋r⦌) (c : PosetChain (PSub τ) (p + 1)),
        incHorizLin hantiSX p r (liftT τ (p + 1) c) = liftT τ p (voronoiBoundary p c) :=
      fun {r p} τ c ↦ by
      have hlin : (incHorizLin hantiSX p r).comp (liftT τ (p + 1)) =
          (liftT τ p).comp (voronoiBoundary p) :=
        Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
          simp only [incHorizLin, LinearMap.comp_apply, Finsupp.lsingle_apply, liftT,
            Finsupp.linearCombination_single, one_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            voronoiBoundary_single, map_sum, map_zsmul, incHoriz]
          exact Finset.sum_congr rfl fun i _ ↦
            congrArg (fun w ↦ (-1 : ℤ) ^ (i : ℕ) • Finsupp.single w (1 : ℤ))
              (IncCell.ext (StrictChain.ext rfl) rfl)
      exact LinearMap.congr_fun hlin c
    have hproj_d : ∀ {r p : ℕ} (τ : SX _⦋r⦌)
        (z : IncCell (VoronoiFace F N) SX memSX (p + 1) r →₀ ℤ),
        voronoiBoundary p (projT τ (p + 1) z) = projT τ p (incHorizLin hantiSX p r z) :=
      fun {r p} τ z ↦ by
      have hlin : (voronoiBoundary p).comp (projT τ (p + 1)) =
          (projT τ p).comp (incHorizLin hantiSX p r) :=
        Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [incHorizLin, LinearMap.comp_apply, projT, Finsupp.lsingle_apply,
            Finsupp.linearCombination_single, one_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_zsmul]
          split_ifs with h
          · subst h
            simp only [voronoiBoundary_single, one_smul, incHoriz, ↓reduceDIte]
            exact Finset.sum_congr rfl fun i _ ↦
              congrArg (fun s ↦ (-1 : ℤ) ^ (i : ℕ) • Finsupp.single s (1 : ℤ))
                (StrictChain.ext rfl)
          · simp [incHoriz, h]
      exact LinearMap.congr_fun hlin z
    refine quasi_row_aug K εSX hεSX (fun r y ↦ ?_) (fun r z hz ↦ ?_) (fun r m z hz ↦ ?_)
    · let zf := SX.chainsLinearEquivFinsupp ℤ r y
      let x0 : IncCell (VoronoiFace F N) SX memSX 0 r →₀ ℤ :=
        ∑ τ ∈ zf.support, zf τ • liftT τ 0
          (Finsupp.single (constChain0 (hcone_P τ).choose) (1 : ℤ))
      refine ⟨x0, (SX.chainsLinearEquivFinsupp ℤ r).injective ?_⟩
      change SX.chainsLinearEquivFinsupp ℤ r (εSXLin r x0) = zf
      dsimp only [x0]
      rw [_root_.map_sum (εSXLin r), _root_.map_sum (SX.chainsLinearEquivFinsupp ℤ r)]
      refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans zf.sum_single
      simp only [εSXLin, liftT, map_zsmul, linComb_one]
      change zf τ • SX.chainsLinearEquivFinsupp ℤ r
        ((SX.ιChainComplex (R := ModuleCat.of ℤ ℤ) τ).hom (1 : ℤ)) = Finsupp.single τ (zf τ)
      rw [SSet.chainsLinearEquivFinsupp_ιChainComplex]
      simp
    · let z0 : IncCell (VoronoiFace F N) SX memSX 0 r →₀ ℤ := z
      have haug_zero : ∀ τ : SX _⦋r⦌, augment (projT τ 0 z0) = 0 := fun τ ↦ by
        have hlin : (Finsupp.lapply τ).comp
            ((SX.chainsLinearEquivFinsupp ℤ r).toLinearMap.comp (εSXLin r)) =
            augment.comp (projT τ 0) :=
          Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
              Finsupp.lapply_apply, εSXLin, projT, linComb_one]
            change (SX.chainsLinearEquivFinsupp ℤ r
              ((SX.ιChainComplex (R := ModuleCat.of ℤ ℤ) w.simpObj).hom (1 : ℤ))) τ = _
            rw [SSet.chainsLinearEquivFinsupp_ιChainComplex]
            by_cases h : w.simpObj = τ
            · subst h
              simp
            · simp [h, Ne.symm h]
        have hval := LinearMap.congr_fun hlin z0
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply] at hval
        rw [← hval, (show εSXLin r z0 = 0 from hz), map_zero, Finsupp.zero_apply]
      let bOf (τ : SX _⦋r⦌) : PosetChain (PSub τ) 1 :=
        upperConeOp (hcone_P τ).choose (hcone_P τ).choose_spec 0 (projT τ 0 z0)
      let bSum : IncCell (VoronoiFace F N) SX memSX 1 r →₀ ℤ :=
        ∑ τ ∈ z0.support.image IncCell.simpObj, liftT τ 1 (bOf τ)
      refine ⟨bSum, (incBicpx_d (VoronoiFace F N) SX memSX hantiSX hδSX 0 r bSum).trans ?_⟩
      dsimp only [bSum]
      rw [_root_.map_sum (incHorizLin hantiSX 0 r)]
      exact (Finset.sum_congr rfl fun τ _ ↦ (hlift_d τ _).trans
        (congrArg _ (upper_cone_exact_zero _ (hcone_P τ).choose_spec _ (haug_zero τ)))).trans
        (hsum_T z0)
    · let z0 : IncCell (VoronoiFace F N) SX memSX (m + 1) r →₀ ℤ := z
      have hz0 : incHorizLin hantiSX m r z0 = 0 :=
        (incBicpx_d (VoronoiFace F N) SX memSX hantiSX hδSX m r z0).symm.trans hz
      let bOf (τ : SX _⦋r⦌) : PosetChain (PSub τ) (m + 2) :=
        upperConeOp (hcone_P τ).choose (hcone_P τ).choose_spec (m + 1) (projT τ (m + 1) z0)
      let bSum : IncCell (VoronoiFace F N) SX memSX (m + 2) r →₀ ℤ :=
        ∑ τ ∈ z0.support.image IncCell.simpObj, liftT τ (m + 2) (bOf τ)
      refine ⟨bSum, (incBicpx_d (VoronoiFace F N) SX memSX hantiSX hδSX (m + 1) r bSum).trans ?_⟩
      dsimp only [bSum]
      rw [_root_.map_sum (incHorizLin hantiSX (m + 1) r)]
      exact (Finset.sum_congr rfl fun τ _ ↦ (hlift_d τ _).trans
        (congrArg _ (upper_cone_exact_succ _ (hcone_P τ).choose_spec m _
          (by rw [hproj_d τ z0, hz0, map_zero])))).trans (hsum_T z0)
  let εPosLin (p : ℕ) :
      (IncCell (VoronoiFace F N) SX memSX p 0 →₀ ℤ) →ₗ[ℤ] PosetChain (VoronoiFace F N) p :=
    Finsupp.linearCombination ℤ fun w ↦ Finsupp.single w.chain (1 : ℤ)
  let εPos : K.flip.X 0 ⟶ posetCpx F N :=
    ChainComplex.ofHom
      (fun p ↦ (ModuleCat.ofHom (εPosLin p) : (K.flip.X 0).X p ⟶ (posetCpx F N).X p))
      fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
        have hlin : (voronoiBoundary p).comp (εPosLin (p + 1)) =
            (εPosLin p).comp (incHorizLin hantiSX p 0) :=
          Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
            simp only [εPosLin, incHorizLin, LinearMap.comp_apply, LinearMap.sum_apply,
              LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
              one_smul, voronoiBoundary_single, map_sum, map_zsmul, incHoriz]
        exact (posetCpx_d F N p (εPosLin (p + 1) z)).trans
          ((LinearMap.congr_fun hlin z).trans
            (congrArg (εPosLin p)
              (incBicpx_d (VoronoiFace F N) SX memSX hantiSX hδSX p 0 z).symm)))
  have hεPos : K.flip.d 1 0 ≫ εPos = 0 := by
    ext p : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    have hlin : (εPosLin p).comp (incVertLin hδSX p 0) = 0 :=
      Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
        simp only [εPosLin, incVertLin, LinearMap.comp_apply, LinearMap.zero_apply,
          Finsupp.lsingle_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two]
        simp [incVert]
    exact (congrArg (εPosLin p)
      (incCol_d (VoronoiFace F N) SX memSX hδSX p 0 z)).trans (LinearMap.congr_fun hlin z)
  have hqPos : QuasiIso (K.flip.totalAugmentation εPos hεPos) := by
    let VOf {p : ℕ} (σ : StrictChain (VoronoiFace F N) p) : Opens X := ⟨U (σ (Fin.last p)), hU _⟩
    let YOf {p : ℕ} (σ : StrictChain (VoronoiFace F N) p) : TopCat.{0} :=
      (Opens.toTopCat X).obj (VOf σ)
    have hY_contr : ∀ {p : ℕ} (σ : StrictChain (VoronoiFace F N) p), ContractibleSpace (YOf σ) :=
      fun {p} σ ↦ voronoiStar_contractible F hN (σ (Fin.last p))
    let liftS {p : ℕ} (σ : StrictChain (VoronoiFace F N) p) (r : ℕ) :
        (((TauCeti.singularChains ℤ).obj (YOf σ)).X r) →ₗ[ℤ]
          (IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ) :=
      TauCeti.chainsDesc fun η ↦
        let τ₀ := (TopCat.toSSet.map (Opens.inclusion' (VOf σ))).app (Opposite.op ⦋r⦌) η
        have hsub : Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) τ₀) ⊆ VOf σ :=
          TopCat.range_toSSetObjEquiv_toSSet_map_inclusion'_subset η
        Finsupp.single
          ⟨σ, ⟨τ₀, (TopCat.mem_smallSingularSubcomplex_iff X U τ₀).mpr ⟨σ (Fin.last p), hsub⟩⟩,
            hsub⟩ (1 : ℤ)
    let projS {p : ℕ} (σ : StrictChain (VoronoiFace F N) p) (r : ℕ) :
        (IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ) →ₗ[ℤ]
          (((TauCeti.singularChains ℤ).obj (YOf σ)).X r) :=
      Finsupp.linearCombination ℤ fun w ↦
        if h : w.chain = σ then
          TauCeti.simplexChain (TopCat.toSSetObjCodRestrict (V := VOf σ) w.simpObj.1
            (show Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) w.simpObj.1) ⊆ ↑(VOf σ) from
              h ▸ w.memLast)) (1 : ℤ)
        else 0
    have hnat_δ : ∀ {p r : ℕ} (σ : StrictChain (VoronoiFace F N) p) (j : Fin (r + 2))
        (η : (TopCat.toSSet.obj (YOf σ)) _⦋r + 1⦌),
        ((TopCat.toSSet.map (Opens.inclusion' (VOf σ))).app (Opposite.op ⦋r⦌))
          (((TopCat.toSSet.obj (YOf σ)).δ j) η) =
          (TopCat.toSSet.obj X).δ j
            (((TopCat.toSSet.map (Opens.inclusion' (VOf σ))).app (Opposite.op ⦋r + 1⦌)) η) :=
      fun σ j η ↦ ConcreteCategory.congr_hom
        (SimplicialObject.δ_naturality (TopCat.toSSet.map (Opens.inclusion' (VOf σ))) j) η
    have hsum_S : ∀ {p r : ℕ} (z : IncCell (VoronoiFace F N) SX memSX p r →₀ ℤ),
        ∑ σ ∈ z.support.image IncCell.chain, liftS σ r (projS σ r z) = z := fun {p r} z ↦
      fiber_sum_eq IncCell.chain (fun σ ↦ liftS σ r) (fun σ ↦ projS σ r) (fun w c σ ↦ by
        simp only [projS, Finsupp.linearCombination_single]
        split_ifs with h
        · subst h
          have hw_sub : Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) w.simpObj.1) ⊆
              ↑(VOf w.chain) := w.memLast
          have hcod : ((TopCat.toSSet.map (Opens.inclusion' (VOf w.chain))).app (Opposite.op ⦋r⦌))
              (TopCat.toSSetObjCodRestrict (V := VOf w.chain) w.simpObj.1 hw_sub) = w.simpObj.1 :=
            TopCat.toSSet_map_inclusion'_toSSetObjCodRestrict (V := VOf w.chain) w.simpObj.1 hw_sub
          rw [(liftS w.chain r).map_smul, TauCeti.chainsDesc_simplexChain, one_smul]
          let τ₀ := (TopCat.toSSet.map (Opens.inclusion' (VOf w.chain))).app (Opposite.op ⦋r⦌)
            (TopCat.toSSetObjCodRestrict (V := VOf w.chain) w.simpObj.1 hw_sub)
          have hsub : Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) τ₀) ⊆ VOf w.chain :=
            TopCat.range_toSSetObjEquiv_toSSet_map_inclusion'_subset _
          have hcell : (⟨w.chain, ⟨τ₀, (TopCat.mem_smallSingularSubcomplex_iff X U τ₀).mpr
              ⟨w.chain (Fin.last p), hsub⟩⟩, hsub⟩ :
              IncCell (VoronoiFace F N) SX memSX p r) = w :=
            IncCell.ext rfl (Subtype.ext hcod)
          change c • Finsupp.single _ (1 : ℤ) = Finsupp.single w c
          rw [hcell, Finsupp.smul_single, smul_eq_mul, mul_one]
        · rw [(liftS σ r).map_smul, map_zero, smul_zero]) z
    have hlift_vd : ∀ {p r : ℕ} (σ : StrictChain (VoronoiFace F N) p)
        (c : ((TauCeti.singularChains ℤ).obj (YOf σ)).X (r + 1)),
        incVertLin hδSX p r (liftS σ (r + 1) c) =
          liftS σ r ((((TauCeti.singularChains ℤ).obj (YOf σ)).d (r + 1) r).hom c) :=
      fun {p r} σ c ↦ by
        have hlin : (incVertLin hδSX p r).comp (liftS σ (r + 1)) =
            (liftS σ r).comp (((TauCeti.singularChains ℤ).obj (YOf σ)).d (r + 1) r).hom :=
          TauCeti.singularChains_linearMap_ext fun η ↦ by
            simp only [incVertLin, LinearMap.comp_apply, TauCeti.singularChains_d_simplexChain,
              map_sum, map_zsmul, liftS, TauCeti.chainsDesc_simplexChain, one_smul,
              LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.linearCombination_single]
            exact Finset.sum_congr rfl fun j _ ↦
              congrArg (fun u ↦ (-1 : ℤ) ^ (j : ℕ) • Finsupp.single u (1 : ℤ))
                (IncCell.ext rfl (Subtype.ext (hnat_δ σ j η).symm))
        exact LinearMap.congr_fun hlin c
    have hproj_vd : ∀ {p r : ℕ} (σ : StrictChain (VoronoiFace F N) p)
        (z : IncCell (VoronoiFace F N) SX memSX p (r + 1) →₀ ℤ),
        (((TauCeti.singularChains ℤ).obj (YOf σ)).d (r + 1) r).hom (projS σ (r + 1) z) =
          projS σ r (incVertLin hδSX p r z) := fun {p r} σ z ↦ by
      have hlin : (((TauCeti.singularChains ℤ).obj (YOf σ)).d (r + 1) r).hom.comp
          (projS σ (r + 1)) = (projS σ r).comp (incVertLin hδSX p r) :=
        Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [incVertLin, LinearMap.comp_apply, projS, Finsupp.lsingle_apply, linComb_one,
            LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
          split_ifs with h
          · subst h
            refine (TauCeti.singularChains_d_simplexChain (X := YOf w.chain)
              (TopCat.toSSetObjCodRestrict (V := VOf w.chain) w.simpObj.1 w.memLast) (1 : ℤ)).trans
              (Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ (-1 : ℤ) ^ (j : ℕ) • u) ?_)
            simp only [incVert, ↓reduceDIte]
            have hw_sub : Set.range (X.toSSetObjEquiv (Opposite.op ⦋r + 1⦌) w.simpObj.1) ⊆
                ↑(VOf w.chain) := w.memLast
            exact congrArg (fun t ↦ TauCeti.simplexChain t (1 : ℤ))
              (TopCat.toSSetObjCodRestrict_eq (V := VOf w.chain)
                (show Set.range (X.toSSetObjEquiv (Opposite.op ⦋r⦌) (SX.δ j w.simpObj).1) ⊆
                  ↑(VOf w.chain) from hδSX j _ w.simpObj w.memLast)
                ((hnat_δ w.chain j _).trans (congrArg ((TopCat.toSSet.obj X).δ j)
                  (TopCat.toSSet_map_inclusion'_toSSetObjCodRestrict
                    (V := VOf w.chain) w.simpObj.1 hw_sub)))).symm
          · rw [map_zero]
            simp only [incVert, h, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun _ _ ↦
              @zsmul_zero _ (((TauCeti.singularChains ℤ).obj (YOf σ)).X
                r).isAddCommGroup.toSubtractionMonoid _).symm
      exact LinearMap.congr_fun hlin z
    refine quasi_row_aug K.flip εPos hεPos (fun p y ↦ ?_) (fun p z hz ↦ ?_) (fun p r z hz ↦ ?_)
    · let yf : PosetChain (VoronoiFace F N) p := y
      let ptOf (σ : StrictChain (VoronoiFace F N) p) : YOf σ :=
        Classical.choice (by have _ : ContractibleSpace (YOf σ) := hY_contr σ; infer_instance)
      let x0 : IncCell (VoronoiFace F N) SX memSX p 0 →₀ ℤ :=
        ∑ σ ∈ yf.support, yf σ •
          liftS σ 0 (TauCeti.simplexChain (TopCat.toSSetObj₀Equiv.symm (ptOf σ)) (1 : ℤ))
      refine ⟨x0, ?_⟩
      change εPosLin p x0 = yf; dsimp only [x0]; rw [_root_.map_sum (εPosLin p)]
      exact (Finset.sum_congr rfl fun σ _ ↦ by simp [εPosLin, liftS]).trans yf.sum_single
    · let z0 : IncCell (VoronoiFace F N) SX memSX p 0 →₀ ℤ := z
      have haug0 : ∀ σ : StrictChain (VoronoiFace F N) p,
          TauCeti.singularAugment ℤ (YOf σ) (projS σ 0 z0) = 0 := fun σ ↦ by
        have hlin : (Finsupp.lapply σ).comp (εPosLin p) =
            (TauCeti.singularAugment ℤ (YOf σ)).comp (projS σ 0) :=
          Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
            by_cases h : w.chain = σ
            · subst h; simp [εPosLin, projS, LinearMap.comp_apply]
            · simp [εPosLin, projS, LinearMap.comp_apply, h, Ne.symm h]
        have hval := LinearMap.congr_fun hlin z0
        simp only [LinearMap.comp_apply, Finsupp.lapply_apply] at hval
        rw [← hval, (show εPosLin p z0 = 0 from hz), Finsupp.zero_apply]
      choose bOf hbOf using fun σ : StrictChain (VoronoiFace F N) p ↦ by
        have _ : ContractibleSpace (YOf σ) := hY_contr σ
        exact TauCeti.singularChains_exists_d_eq_of_augment_eq_zero (YOf σ) (projS σ 0 z0) (haug0 σ)
      let bSum : IncCell (VoronoiFace F N) SX memSX p 1 →₀ ℤ :=
        ∑ σ ∈ z0.support.image IncCell.chain, liftS σ 1 (bOf σ)
      refine ⟨bSum, (incCol_d (VoronoiFace F N) SX memSX hδSX p 0 bSum).trans ?_⟩
      dsimp only [bSum]; rw [_root_.map_sum (incVertLin hδSX p 0)]
      exact (Finset.sum_congr rfl fun σ _ ↦ (hlift_vd σ _).trans (congrArg _ (hbOf σ))).trans
        (hsum_S z0)
    · let z0 : IncCell (VoronoiFace F N) SX memSX p (r + 1) →₀ ℤ := z
      have hz0 : incVertLin hδSX p r z0 = 0 :=
        (incCol_d (VoronoiFace F N) SX memSX hδSX p r z0).symm.trans hz
      choose bOf hbOf using fun σ : StrictChain (VoronoiFace F N) p ↦ by
        have _ : ContractibleSpace (YOf σ) := hY_contr σ
        exact TauCeti.singularChains_exists_d_eq_of_d_eq_zero (YOf σ) r (projS σ (r + 1) z0)
          (by rw [hproj_vd σ z0, hz0, map_zero])
      let bSum : IncCell (VoronoiFace F N) SX memSX p (r + 2) →₀ ℤ :=
        ∑ σ ∈ z0.support.image IncCell.chain, liftS σ (r + 2) (bOf σ)
      refine ⟨bSum, (incCol_d (VoronoiFace F N) SX memSX hδSX p (r + 1) bSum).trans ?_⟩
      dsimp only [bSum]; rw [_root_.map_sum (incVertLin hδSX p (r + 1))]
      exact (Finset.sum_congr rfl fun σ _ ↦ (hlift_vd σ _).trans (congrArg _ (hbOf σ))).trans
        (hsum_S z0)
  let mapι : SX.chainComplex (ModuleCat.of ℤ ℤ) ⟶ (TauCeti.singularChains ℤ).obj X :=
    SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of ℤ ℤ)
  let augX := TauCeti.singularChainsAugmentation ℤ X
  have _ : QuasiIso mapι :=
    TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι (ModuleCat.of ℤ ℤ) U hU hcov
  have _ : QuasiIso augX := TauCeti.quasiIso_singularChainsAugmentation ℤ X
  have _ : QuasiIso (mapι ≫ augX) := quasiIso_comp mapι augX
  have _ : QuasiIso (K.totalAugmentation εSX hεSX ≫ (mapι ≫ augX)) := quasiIso_comp _ _
  have _ : QuasiIso ((K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
    (K.totalAugmentation εSX hεSX ≫ (mapι ≫ augX))) := quasiIso_comp _ _
  let totPos := K.flip.totalAugmentation εPos hεPos
  have hcomm : (K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
      (K.totalAugmentation εSX hεSX ≫ (mapι ≫ augX)) = totPos ≫ posetAug F N := by
    refine HomologicalComplex.to_single_hom_ext (HomologicalComplex₂.total.hom_ext _ fun r p h ↦ ?_)
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ p = 0 := by change r + p = 0 at h; omega
    dsimp only [totPos]
    have htot_lhs : K.flip.ιTotal (ComplexShape.down ℕ) 0 0 0 h ≫
        ((K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
          (K.totalAugmentation εSX hεSX ≫ (mapι ≫ augX))).f 0 =
        εSX.f 0 ≫ (mapι.f 0 ≫ augX.f 0) := by
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc,
        show ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) 0 0 =
          1 from rfl, one_smul]
      exact HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc K εSX hεSX 0
        (mapι.f 0 ≫ augX.f 0)
    have htot_rhs : K.flip.ιTotal (ComplexShape.down ℕ) 0 0 0 h ≫
        (K.flip.totalAugmentation εPos hεPos ≫ posetAug F N).f 0 =
        εPos.f 0 ≫ (posetAug F N).f 0 := by
      rw [HomologicalComplex.comp_f]
      exact HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc K.flip εPos hεPos 0
        ((posetAug F N).f 0)
    rw [htot_lhs, htot_rhs,
      show augX.f 0 = ModuleCat.ofHom (TauCeti.singularAugment ℤ X) from
        TauCeti.singularChainsAugmentation_f_zero ℤ X,
      show (posetAug F N).f 0 = ModuleCat.ofHom augment from
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_)
    change TauCeti.singularAugment ℤ X ((mapι.f 0).hom (εSXLin 0 (Finsupp.single w 1))) =
      augment (εPosLin 0 (Finsupp.single w 1))
    have hmap0 : (mapι.f 0).hom
        ((SX.ιChainComplex (R := ModuleCat.of ℤ ℤ) w.simpObj).hom (1 : ℤ)) =
        TauCeti.simplexChain w.simpObj.1 (1 : ℤ) := by
      change (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of ℤ ℤ)).f 0
        (SX.ιChainComplex (R := ModuleCat.of ℤ ℤ) w.simpObj (1 : ℤ)) =
          (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) w.simpObj.1 (1 : ℤ)
      rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]; rfl
    rw [linComb_one _ w, hmap0]
    exact (TauCeti.singularAugment_simplexChain X w.simpObj.1 (1 : ℤ)).trans (by simp [εPosLin])
  have _ : QuasiIso (totPos ≫ posetAug F N) := hcomm ▸ inferInstance
  exact quasiIso_of_comp_left totPos (posetAug F N)

/-! ### 3. Concrete Ground Realizations over `ℚ` -/

/-- Ground producer over `ℚ` (`N = 1`) exercising `vecImg`, `instFaceAction`, `instChainAction`,
`posetCpx`, and `posetAug` (`\label{prop:vt-vsn-ground}`). -/
theorem rat_nerve_producers :
    vecImg ℚ (1 : GL (Fin 1) (𝓞 ℚ)) ∅ = ∅ ∧
      ((posetCpx ℚ 1).d 1 0).hom 0 = 0 ∧
      ∃ S : VoronoiFace ℚ 1,
        (1 : GL (Fin 1) (𝓞 ℚ)) • S = S ∧
          (1 : GL (Fin 1) (𝓞 ℚ)) • constStrictChainZero S = constStrictChainZero S ∧
          ((posetAug ℚ 1).f 0).hom (Finsupp.single (constStrictChainZero S) (1 : ℤ)) =
            (1 : ℤ) := by
  let S₀ : VoronoiFace ℚ 1 :=
    ⟨faceFinset ℚ le_rfl (std_mem_cone ℚ 1), stdHerm ℚ 1, std_mem_cone ℚ 1,
      Set.Finite.coe_toFinset _⟩
  have hp0 : (posetAug ℚ 1).f 0 = ModuleCat.ofHom augment :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine ⟨Finset.eq_empty_of_forall_notMem fun w hw ↦ by simp [mem_vecImg] at hw,
    map_zero _, S₀, one_smul _ S₀, one_smul _ _, ?_⟩
  rw [congrArg (fun g ↦ g.hom (Finsupp.single (constStrictChainZero S₀) (1 : ℤ))) hp0]
  change augment (Finsupp.single (constStrictChainZero S₀) (1 : ℤ)) = 1; simp

end PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve

end
