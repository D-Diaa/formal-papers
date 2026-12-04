/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
public import PaperLib.Topology.Manifold.HomologyManifold.Basic

import Mathlib.Algebra.Module.PID
import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import TauCeti.Analysis.Complex.CoordinateRealification

/-!
# Local Cohomological Criterion for Integral Homology Manifolds

This module proves, under standard Lean axioms, a general local cohomological criterion for
boundaryless integral homology `d`-manifolds (`PaperLib.TopologicalSpace.IsHomologyManifold d X`)
for arbitrary dimension `d : ℕ`.

Via the classification of finitely generated `ℤ`-modules and the relative Universal Coefficient
Theorem in singular cohomology (`PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient`),
finiteness of the local integral singular homology modules together with concentration of local
integral singular cohomology in degree `d` (`H^d ≅ ℤ` and `H^k = 0` for `k ≠ d`) forces
`Ext¹_ℤ(H_k, ℤ) = 0` in every degree, hence `H_d ≅ ℤ` and `H_k = 0` for `k ≠ d`. Combining this
with excision along open embeddings
(`PaperLib.Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff`)
and Dowker subspace monotonicity yields both a pointwise and global criterion on locally compact
Hausdorff spaces of finite covering dimension, together with ball-neighborhood corollaries for
relatively closed subsets of open sets in `EuclideanSpace ℝ (Fin m)` and
`EuclideanSpace ℂ (Fin m)`.

## Main results

- `PaperLib.TopologicalSpace.isHomologyInteriorPoint_of_local_singularCohomology`: pointwise local
  cohomological criterion for a homology `d`-manifold interior point in a `T₁` space.
- `PaperLib.TopologicalSpace.isHomologyManifold_of_local_singularCohomology`: global local
  cohomological criterion for a boundaryless homology `d`-manifold on a locally compact Hausdorff
  space of finite covering dimension.
- `PaperLib.TopologicalSpace.isHomologyManifold_of_local_singularCohomology_euclideanSpace`:
  ball-neighborhood corollary for relatively closed subsets of open sets in `ℝ^m`.
- `PaperLib.TopologicalSpace.isHomologyManifold_of_local_singularCohomology_complexEuclideanSpace`:
  ball-neighborhood corollary for relatively closed subsets of open sets in `ℂ^m`.

## References

- G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics, vol. 170, Springer-Verlag,
  New York, 1997, doi:10.1007/978-1-4612-0647-7.
- R. J. Daverman, *Decompositions of Manifolds*, AMS Chelsea Publishing, Providence, RI, 2007,
  doi:10.1090/chel/362.
- A. Dold, *Lectures on Algebraic Topology*, Classics in Mathematics, Springer-Verlag, Berlin,
  1995, doi:10.1007/978-3-642-67821-9.

## Tags

homology manifold, local homology, local cohomology, universal coefficient theorem,
covering dimension
-/

public section

open CategoryTheory Filter Function Limits Metric Set Topology
open scoped DirectSum

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace

section LocalCohomologicalHomologyManifold

private abbrev Z₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

private def moduleIsoOfLinearEquiv {M N : ModuleCat.{0} ℤ} (e : ↥M ≃ₗ[ℤ] ↥N) : M ≅ N :=
  { hom := ModuleCat.ofHom e.toLinearMap, inv := ModuleCat.ofHom e.symm.toLinearMap,
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply),
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply) }

private lemma fg_int_ext_torsion_and_free (M : ModuleCat.{0} ℤ) [Module.Finite ℤ ↥M] :
    (∃ N : ℤ, N ≠ 0 ∧ ∀ α : Abelian.Ext.{0} M Z₀ 1, N • α = 0) ∧
      (Subsingleton (Abelian.Ext.{0} M Z₀ 1) → ∃ r : ℕ, Nonempty (↥M ≃ₗ[ℤ] (Fin r → ℤ))) := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨φ₀⟩⟩ := Module.equiv_free_prod_directSum ℤ ↥M
  let q : ι → ℤ := fun i ↦ p i ^ e i
  have hq_ne (i : ι) : q i ≠ 0 := pow_ne_zero (e i) (hp i).ne_zero
  let φ : ↥M ≃ₗ[ℤ] (Fin r → ℤ) × (∀ i : ι, ℤ ⧸ Ideal.span {q i}) :=
    φ₀.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).prodCongr
      (DirectSum.linearEquivFunOnFintype ℤ ι fun i ↦ ℤ ⧸ Ideal.span {q i}))
  let P₁ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ι → ℤ)
  let P₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ((Fin r → ℤ) × (ι → ℤ))
  let Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ ((Fin r → ℤ) × (∀ i : ι, ℤ ⧸ Ideal.span {q i}))
  let fLin : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ) × (ι → ℤ) :=
    { toFun u := (0, fun i ↦ q i * u i),
      map_add' u v := Prod.ext rfl (funext fun i ↦ mul_add (q i) (u i) (v i)),
      map_smul' c u := Prod.ext (smul_zero c).symm (funext fun i ↦ by dsimp; ring) }
  let gLin : ((Fin r → ℤ) × (ι → ℤ)) →ₗ[ℤ] (Fin r → ℤ) × (∀ i : ι, ℤ ⧸ Ideal.span {q i}) :=
    { toFun x := (x.fst, fun i ↦ Ideal.Quotient.mk (Ideal.span {q i}) (x.snd i)),
      map_add' _ _ := Prod.ext rfl (funext fun _ ↦ map_add _ _ _),
      map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ map_zsmul _ _ _) }
  have hfg : (ModuleCat.ofHom fLin : P₁ ⟶ P₀) ≫ (ModuleCat.ofHom gLin : P₀ ⟶ Q) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun u ↦ Prod.ext rfl (funext fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨u i, rfl⟩)))
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk _ _ hfg
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S).mpr fun ⟨v, w⟩ hvw ↦ by
        have hw (i : ι) : q i ∣ w i := Ideal.mem_span_singleton.mp
          (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.snd hvw) i))
        exact ⟨fun i ↦ (hw i).choose,
          Prod.ext (congrArg Prod.fst hvw).symm (funext fun i ↦ (hw i).choose_spec.symm)⟩
      mono_f := (ModuleCat.mono_iff_injective S.f).mpr fun _ _ h12 ↦
        funext fun i ↦ mul_left_cancel₀ (hq_ne i) (congrFun (congrArg Prod.snd h12) i)
      epi_g := (ModuleCat.epi_iff_surjective S.g).mpr fun ⟨v, c⟩ ↦
        ⟨(v, fun i ↦ Quotient.out (c i)), Prod.ext rfl (funext fun i ↦ Quotient.out_eq (c i))⟩ }
  have : Module.Free ℤ P₀ := inferInstanceAs (Module.Free ℤ ((Fin r → ℤ) × (ι → ℤ)))
  have : Projective S.X₂ := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ P₀)
  let eCok := TauCeti.homCokernelEquivExt ℤ hS Z₀
  let eTrans := TauCeti.extAddEquivOfIso (moduleIsoOfLinearEquiv (N := Q) φ).symm (Iso.refl Z₀) 1
  refine ⟨?_, fun hsub ↦ ?_⟩
  · refine ⟨∏ i : ι, q i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne i, fun α ↦ ?_⟩
    obtain ⟨c, hc⟩ := eCok.surjective (eTrans.symm α)
    rw [show α = eTrans (eCok c) by rw [hc, eTrans.apply_symm_apply], ← map_zsmul, ← map_zsmul]
    induction c using Submodule.Quotient.induction_on with
    | _ β =>
      suffices h0 : (∏ i : ι, q i) • (Submodule.Quotient.mk β : TauCeti.HomCokernel ℤ S.f Z₀) = 0 by
        rw [h0, map_zero, map_zero]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      let m_div (i : ι) : q i ∣ ∏ j : ι, q j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      let ψLin : ((Fin r → ℤ) × (ι → ℤ)) →ₗ[ℤ] ULift.{0} ℤ := ∑ i : ι, (m_div i).choose •
        (LinearMap.toSpanSingleton ℤ (ULift.{0} ℤ) (β (Pi.single i 1))).comp
          ((LinearMap.proj i).comp (LinearMap.snd ℤ _ _))
      refine ⟨ModuleCat.ofHom ψLin, ModuleCat.hom_ext (LinearMap.ext fun u ↦ ?_)⟩
      have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change ψLin (0, fun i ↦ q i * u i) = (∏ j : ι, q j) • β u
      conv_rhs => rw [hu, map_sum, Finset.smul_sum]
      simp only [ψLin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, smul_smul, smul_smul]; congr 1
      calc (m_div i).choose * (q i * u i) = (q i * (m_div i).choose) * u i := by ring
        _ = (∏ j : ι, q j) * u i := by rw [← (m_div i).choose_spec]
  · have hsub_cok : Subsingleton (TauCeti.HomCokernel ℤ S.f Z₀) :=
      eCok.toEquiv.subsingleton_congr.mpr (eTrans.toEquiv.subsingleton_congr.mpr hsub)
    have hunit (i : ι) : IsUnit (q i) := by
      let β_i : P₁ ⟶ Z₀ := ModuleCat.ofHom
        { toFun u := ⟨u i⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      obtain ⟨ψ, hψ⟩ : β_i ∈ LinearMap.range (Linear.leftComp ℤ Z₀ S.f) := by
        rw [← Submodule.Quotient.mk_eq_zero]; exact hsub_cok.elim _ 0
      have heval := congrArg (fun h : P₁ ⟶ Z₀ ↦ (h (Pi.single i 1)).down) hψ
      have hf_single : fLin (Pi.single i 1) = q i • ((0 : Fin r → ℤ), Pi.single i (1 : ℤ)) :=
        Prod.ext (smul_zero (q i)).symm (funext fun j ↦ by
          by_cases hij : j = i <;> simp [fLin, Pi.single_apply, hij])
      have h1 : (β_i (Pi.single i 1)).down = 1 := by simp [β_i]
      have h2 : ((Linear.leftComp ℤ Z₀ S.f ψ) (Pi.single i 1)).down =
          q i * (ψ ((0 : Fin r → ℤ), Pi.single i 1)).down := by
        change (ψ (fLin (Pi.single i 1))).down = _; rw [hf_single, map_zsmul]; rfl
      rw [h1, h2] at heval; exact isUnit_of_dvd_one ⟨_, heval.symm⟩
    have (i : ι) : Subsingleton (ℤ ⧸ Ideal.span {q i}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr (hunit i))
    exact ⟨r, ⟨φ.trans (LinearEquiv.ofBijective (LinearMap.fst ℤ _ _)
      ⟨fun a b hab ↦ Prod.ext hab (Subsingleton.elim a.snd b.snd), fun v ↦ ⟨(v, 0), rfl⟩⟩)⟩⟩

private noncomputable def homFromPiAddEquiv (M : ModuleCat.{0} ℤ) {r : ℕ}
    (eM : ↥M ≃ₗ[ℤ] (Fin r → ℤ)) : (M ⟶ Z₀) ≃+ (Fin r → ℤ) :=
  (((ModuleCat.homLinearEquiv (R := ℤ)).trans
    (eM.arrowCongr (ULift.moduleEquiv (R := ℤ) (M := ℤ)))).trans
    (LinearEquiv.piRing ℤ ℤ (Fin r) ℤ)).toAddEquiv

private lemma rank_zero_of_subsingleton_hom {M : ModuleCat.{0} ℤ} {r : ℕ}
    (eM : ↥M ≃ₗ[ℤ] (Fin r → ℤ)) (hsub : Subsingleton (M ⟶ Z₀)) : IsZero M := by
  have hsub_hom := (homFromPiAddEquiv M eM).toEquiv.subsingleton_congr.mp hsub
  rcases r with _ | _
  · have : Subsingleton ↥M := eM.toEquiv.subsingleton_congr.mpr inferInstance
    exact ModuleCat.isZero_of_subsingleton M
  · exact False.elim (zero_ne_one (congrFun (hsub_hom.elim (fun _ ↦ 0) (fun _ ↦ 1)) 0))

private lemma rank_one_of_iso_hom {M : ModuleCat.{0} ℤ} {r : ℕ}
    (eM : ↥M ≃ₗ[ℤ] (Fin r → ℤ)) (hiso : Nonempty ((M ⟶ Z₀) ≃+ ℤ)) :
    Nonempty (M ≅ Z₀) := by
  rcases r with _ | _ | r''
  · let ψ : (Fin 0 → ℤ) ≃+ ℤ := (homFromPiAddEquiv M eM).symm.trans hiso.some
    exact False.elim (zero_ne_one (ψ.symm.injective (Subsingleton.elim (ψ.symm 0) (ψ.symm 1))))
  · let e1 : (Fin 1 → ℤ) ≃ₗ[ℤ] ℤ :=
      { toFun u := u 0, map_add' _ _ := rfl, map_smul' _ _ := rfl, invFun m := fun _ ↦ m,
        left_inv u := by ext i; rw [Fin.eq_zero i], right_inv _ := rfl }
    exact ⟨moduleIsoOfLinearEquiv (N := Z₀)
      (eM.trans (e1.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm))⟩
  · exfalso
    let ψ : (Fin (r'' + 2) → ℤ) ≃+ ℤ := (homFromPiAddEquiv M eM).symm.trans hiso.some
    let i0 : Fin (r'' + 2) := ⟨0, by omega⟩; let i1 : Fin (r'' + 2) := ⟨1, by omega⟩
    have h10 : i1 ≠ i0 := fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
    let v₀ : Fin (r'' + 2) → ℤ := fun j ↦ if j = i0 then 1 else 0
    let v₁ : Fin (r'' + 2) → ℤ := fun j ↦ if j = i1 then 1 else 0
    have ha_ne : ψ v₀ ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [v₀] using congrFun (ψ.map_eq_zero_iff.mp h) i0)
    let w : Fin (r'' + 2) → ℤ := fun j ↦ ψ v₁ * v₀ j - ψ v₀ * v₁ j
    have hw_eq : w = ψ v₁ • v₀ - ψ v₀ • v₁ := by ext j; simp [w, zsmul_eq_mul]
    have hw_z : ψ w = 0 := by
      rw [hw_eq, map_sub, map_zsmul, map_zsmul, Int.zsmul_eq_mul, Int.zsmul_eq_mul,
        Int.mul_comm (ψ v₁) (ψ v₀), sub_self]
    have hw1 : w i1 = 0 := congrFun (ψ.map_eq_zero_iff.mp hw_z) i1
    simp only [w, v₀, v₁, h10, ite_false, ite_true, mul_zero, mul_one, zero_sub,
      neg_eq_zero] at hw1
    exact ha_ne hw1

private def cohomConcrEquiv (P : TopPair.{0}) (n : ℕ) :
    ↥(@TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P Z₀ ℤ
        Int.instCommRing.toRing ModuleCat.instLinear Z₀ n) ≃+
      ↥(P.singularCohomology Z₀ ℤ Z₀ n) :=
  { toFun x := x, invFun x := x, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl }

private lemma local_homology_from_cohomology (P : TopPair.{0}) (d : ℕ)
    (hfin : ∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z₀ k))
    (htop : Nonempty (P.singularCohomology Z₀ ℤ Z₀ d ≅ Z₀))
    (hne : ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z₀ ℤ Z₀ k)) :
    Nonempty (P.singularHomology Z₀ d ≅ Z₀) ∧
      ∀ k : ℕ, k ≠ d → IsZero (P.singularHomology Z₀ k) := by
  have : Module.Projective ℤ Z₀ :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
  have hext_sub (k : ℕ) : Subsingleton (Abelian.Ext.{0} (P.singularHomology Z₀ k) Z₀ 1) := by
    have := hfin k
    let ιExt : Abelian.Ext.{0} (P.singularHomology Z₀ k) Z₀ 1 →+
        ↥(P.singularCohomology Z₀ ℤ Z₀ (k + 1)) :=
      (cohomConcrEquiv P (k + 1)).toAddMonoidHom.comp
        (P.singularExtToCohomology Z₀ Z₀ k).toAddMonoidHom
    have hinj : Function.Injective ιExt :=
      (cohomConcrEquiv P (k + 1)).injective.comp (P.singularExtToCohomology_injective Z₀ Z₀ k)
    by_cases hkd : k + 1 = d
    · subst hkd
      obtain ⟨N, hN_ne, hN_kill⟩ := (fg_int_ext_torsion_and_free (P.singularHomology Z₀ k)).left
      let eIso : ↥(P.singularCohomology Z₀ ℤ Z₀ (k + 1)) ≃+ ℤ :=
        htop.some.toLinearEquiv.toAddEquiv.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toAddEquiv
      refine subsingleton_of_forall_eq 0 fun α ↦ hinj ?_
      have hN0 : N * eIso (ιExt α) = 0 := by
        calc N * eIso (ιExt α) = N • eIso (ιExt α) := (zsmul_eq_mul _ _).symm
          _ = eIso (ιExt (N • α)) := by rw [← map_zsmul eIso, ← map_zsmul ιExt]
          _ = 0 := by rw [hN_kill α, map_zero, map_zero]
      rw [map_zero]; exact eIso.map_eq_zero_iff.mp ((mul_eq_zero.mp hN0).resolve_left hN_ne)
    · exact subsingleton_of_forall_eq 0 fun α ↦ hinj
        ((ModuleCat.subsingleton_of_isZero (hne (k + 1) hkd)).elim _ _)
  have hfree (k : ℕ) : ∃ r : ℕ, Nonempty (↥(P.singularHomology Z₀ k) ≃ₗ[ℤ] (Fin r → ℤ)) := by
    have := hfin k; exact (fg_int_ext_torsion_and_free (P.singularHomology Z₀ k)).right (hext_sub k)
  have hhom_equiv (k : ℕ) :
      Nonempty (↥(P.singularCohomology Z₀ ℤ Z₀ k) ≃+ (P.singularHomology Z₀ k ⟶ Z₀)) := by
    cases k with
    | zero => exact ⟨(P.singularKroneckerZeroEquiv (R := Z₀) (M := Z₀) ℤ).toAddEquiv⟩
    | succ m =>
      let κ := (@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _ Z₀ Z₀ P ℤ
        Int.instCommRing.toRing ModuleCat.instLinear (m + 1)).toAddMonoidHom
      have hex := P.exact_singularExtToCohomology_singularKronecker Z₀ Z₀ m
      have hsurj : Function.Surjective κ :=
        P.singularKronecker_surjective (R := Z₀) (M := Z₀) (m + 1)
      have hinj : Function.Injective κ := by
        rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨e, rfl⟩ := (hex x).mp hx
        exact ((hext_sub m).elim e 0).symm ▸ map_zero _
      exact ⟨(cohomConcrEquiv P (m + 1)).symm.trans (AddEquiv.ofBijective κ ⟨hinj, hsurj⟩)⟩
  refine ⟨?_, fun k hkd ↦ ?_⟩
  · obtain ⟨r, ⟨eM⟩⟩ := hfree d; obtain ⟨eH⟩ := hhom_equiv d
    exact rank_one_of_iso_hom eM ⟨eH.symm.trans
      (htop.some.toLinearEquiv.toAddEquiv.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toAddEquiv)⟩
  · obtain ⟨r, ⟨eM⟩⟩ := hfree k; obtain ⟨eH⟩ := hhom_equiv k
    exact rank_zero_of_subsingleton_hom eM
      (eH.toEquiv.subsingleton_congr.mp (ModuleCat.subsingleton_of_isZero (hne k hkd)))

/-- **Pointwise local cohomological criterion for homology interior points**: in a `T₁` space `X`,
if an open neighborhood `W` of `x` has finitely generated integral local singular homology
`H_k(W, W \ {x}; ℤ)` in all degrees and integral local singular cohomology concentrated in degree
`d` (`H^d ≅ ℤ` and `H^k = 0` for `k ≠ d`), then `x` is a homology `d`-manifold interior point of
`X`. -/
theorem isHomologyInteriorPoint_of_local_singularCohomology {d : ℕ}
    {X : Type 0} [TopologicalSpace X] [T1Space X] {x : X}
    {W : Set X} (hW : IsOpen W) (hxW : x ∈ W)
    (hfin : let xW : TopCat.of ↥W := ⟨x, hxW⟩
      let P := TopPair.ofSubset ({xW}ᶜ : Set (TopCat.of ↥W))
      let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
      ∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z k))
    (htop : let xW : TopCat.of ↥W := ⟨x, hxW⟩
      let P := TopPair.ofSubset ({xW}ᶜ : Set (TopCat.of ↥W))
      let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
      Nonempty (P.singularCohomology Z ℤ Z d ≅ Z))
    (hne : let xW : TopCat.of ↥W := ⟨x, hxW⟩
      let P := TopPair.ofSubset ({xW}ᶜ : Set (TopCat.of ↥W))
      let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
      ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z ℤ Z k)) :
    IsHomologyInteriorPoint d X x := by
  let xW : ↥W := ⟨x, hxW⟩
  rw [show x = (Subtype.val : ↥W → X) xW from rfl,
    ← PaperLib.Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff
      hW.isOpenEmbedding_subtypeVal xW,
    isHomologyInteriorPoint_iff]
  exact local_homology_from_cohomology
    (TopPair.ofSubset ({xW}ᶜ : Set (TopCat.of ↥W))) d hfin htop hne

/-- **Global local cohomological criterion for integral homology manifolds**: a locally compact
Hausdorff space `X` of finite Lebesgue covering dimension in which every point `x` admits an open
neighborhood `W` with finitely generated `H_k(W, W \ {x}; ℤ)` for all `k` and
`H^k(W, W \ {x}; ℤ)` isomorphic to `ℤ` for `k = d` and `0` for `k ≠ d` is a boundaryless homology
`d`-manifold. -/
theorem isHomologyManifold_of_local_singularCohomology {d : ℕ}
    {X : Type 0} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (hdim : HasFiniteCoveringDim X)
    (hloc : ∀ x : X, ∃ (W : Set X) (_ : IsOpen W) (hxW : x ∈ W),
      let xW : TopCat.of ↥W := ⟨x, hxW⟩
      let P := TopPair.ofSubset ({xW}ᶜ : Set (TopCat.of ↥W))
      let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
      (∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z k)) ∧
        Nonempty (P.singularCohomology Z ℤ Z d ≅ Z) ∧
        ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z ℤ Z k)) :
    IsHomologyManifold d X := by
  refine ⟨inferInstance, inferInstance, hdim, fun x ↦ ?_⟩
  obtain ⟨W, hW, hxW, hfin, htop, hne⟩ := hloc x
  exact isHomologyInteriorPoint_of_local_singularCohomology hW hxW hfin htop hne

private lemma isHomologyManifold_of_ball_local_singularCohomology {d : ℕ}
    {E : Type 0} [MetricSpace E] [LocallyCompactSpace E] [TotallyNormalSpace E]
    (hdimE : HasFiniteCoveringDim E)
    {U V : Set E} (hU : IsOpen U) (hVU : V ⊆ U) (hV : IsClosed ((↑) ⁻¹' V : Set U))
    (hloc : ∀ x : V, ∃ (ε : ℝ) (hε : 0 < ε),
      Metric.ball x.val ε ⊆ U ∧
        let B_V : TopCat.{0} := TopCat.of ↥(Metric.ball x.val ε ∩ V)
        let x_B : B_V := ⟨x.val, Metric.mem_ball_self hε, x.property⟩
        let P := TopPair.ofSubset ({x_B}ᶜ : Set B_V)
        let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
        (∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z k)) ∧
          Nonempty (P.singularCohomology Z ℤ Z d ≅ Z) ∧
          ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z ℤ Z k)) :
    IsHomologyManifold d V := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : LocallyCompactSpace ↥((↑) ⁻¹' V : Set U) := hV.locallyCompactSpace
  have hLC : LocallyCompactSpace V :=
    (Set.subtypePreimageHomeomorph hVU).symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨D, hD⟩ := hdimE
  have hdimV : HasFiniteCoveringDim V := (hasCoveringDimLE_subtype V hD).hasFiniteCoveringDim
  refine ⟨hLC, inferInstance, hdimV, fun x ↦ ?_⟩
  obtain ⟨ε, hε, -, hfin, htop, hne⟩ := hloc x
  let j : ↥(Metric.ball x.val ε ∩ V) → ↥V := fun y ↦ ⟨y.val, y.property.right⟩
  have hj_open : IsOpenEmbedding j :=
    ⟨⟨Topology.IsInducing.subtypeVal.of_comp_iff.mp Topology.IsInducing.subtypeVal,
        fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : ↥V → E) hab)⟩,
      (Set.ext fun z ↦
          ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property.left, fun hz ↦ ⟨⟨z.val, hz, z.property⟩, rfl⟩⟩ :
        range j = (Subtype.val : V → E) ⁻¹' Metric.ball x.val ε) ▸
        isOpen_ball.preimage continuous_subtype_val⟩
  let x_B : ↥(Metric.ball x.val ε ∩ V) := ⟨x.val, Metric.mem_ball_self hε, x.property⟩
  rw [show x = j x_B from rfl,
    ← PaperLib.Topology.IsOpenEmbedding.isHomologyInteriorPoint_iff hj_open x_B,
    isHomologyInteriorPoint_iff]
  exact local_homology_from_cohomology
    (TopPair.ofSubset ({x_B}ᶜ : Set (TopCat.of ↥(Metric.ball x.val ε ∩ V)))) d hfin htop hne

/-- **Real Euclidean local cohomological criterion for integral homology manifolds**: a relatively
closed subset `V` of an open set `U ⊆ ℝ^m` whose local ball intersections `B_ε(x) ∩ V` have
finitely generated integral local singular homology in all degrees and local integral singular
cohomology concentrated in degree `d` (`H^d ≅ ℤ` and `H^k = 0` for `k ≠ d`) is a boundaryless
homology `d`-manifold. -/
theorem isHomologyManifold_of_local_singularCohomology_euclideanSpace {m d : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hVU : V ⊆ U)
    (hV : IsClosed ((↑) ⁻¹' V : Set U))
    (hloc : ∀ x : V, ∃ (ε : ℝ) (hε : 0 < ε),
      Metric.ball x.val ε ⊆ U ∧
        let B_V : TopCat.{0} := TopCat.of ↥(Metric.ball x.val ε ∩ V)
        let x_B : B_V := ⟨x.val, Metric.mem_ball_self hε, x.property⟩
        let P := TopPair.ofSubset ({x_B}ᶜ : Set B_V)
        let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
        (∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z k)) ∧
          Nonempty (P.singularCohomology Z ℤ Z d ≅ Z) ∧
          ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z ℤ Z k)) :
    IsHomologyManifold d V := by
  have : TotallyNormalSpace (EuclideanSpace ℝ (Fin m)) :=
    PerfectlyNormalSpace.toTotallyNormalSpace
  exact isHomologyManifold_of_ball_local_singularCohomology
    (hasCoveringDimLE_euclideanSpace m).hasFiniteCoveringDim hU hVU hV hloc

/-- **Complex Euclidean local cohomological criterion for integral homology manifolds**: a
relatively closed subset `V` of an open set `U ⊆ ℂ^m` whose local ball intersections `B_ε(x) ∩ V`
have finitely generated integral local singular homology in all degrees and local integral singular
cohomology concentrated in degree `d` (`H^d ≅ ℤ` and `H^k = 0` for `k ≠ d`) is a boundaryless
homology `d`-manifold. -/
theorem isHomologyManifold_of_local_singularCohomology_complexEuclideanSpace {m d : ℕ}
    {U V : Set (EuclideanSpace ℂ (Fin m))} (hU : IsOpen U) (hVU : V ⊆ U)
    (hV : IsClosed ((↑) ⁻¹' V : Set U))
    (hloc : ∀ x : V, ∃ (ε : ℝ) (hε : 0 < ε),
      Metric.ball x.val ε ⊆ U ∧
        let B_V : TopCat.{0} := TopCat.of ↥(Metric.ball x.val ε ∩ V)
        let x_B : B_V := ⟨x.val, Metric.mem_ball_self hε, x.property⟩
        let P := TopPair.ofSubset ({x_B}ᶜ : Set B_V)
        let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
        (∀ k : ℕ, Module.Finite ℤ ↥(P.singularHomology Z k)) ∧
          Nonempty (P.singularCohomology Z ℤ Z d ≅ Z) ∧
          ∀ k : ℕ, k ≠ d → IsZero (P.singularCohomology Z ℤ Z k)) :
    IsHomologyManifold d V := by
  let eReal : EuclideanSpace ℂ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin (2 * m)) :=
    (((EuclideanSpace.equiv (Fin m) ℂ).toHomeomorph.trans
      (TauCeti.complexPiEquivRealPi m).toHomeomorph)).trans
      (EuclideanSpace.equiv (Fin (2 * m)) ℝ).symm.toHomeomorph
  have : LocallyCompactSpace (EuclideanSpace ℂ (Fin m)) :=
    eReal.isClosedEmbedding.locallyCompactSpace
  have : TotallyNormalSpace (EuclideanSpace ℂ (Fin m)) :=
    PerfectlyNormalSpace.toTotallyNormalSpace
  have hdim : HasFiniteCoveringDim (EuclideanSpace ℂ (Fin m)) :=
    ((eReal.hasCoveringDimLE (2 * m)).mpr
      (hasCoveringDimLE_euclideanSpace (2 * m))).hasFiniteCoveringDim
  exact isHomologyManifold_of_ball_local_singularCohomology hdim hU hVU hV hloc

end LocalCohomologicalHomologyManifold

end PaperLib.TopologicalSpace
